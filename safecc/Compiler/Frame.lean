-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Stk
import safecc.Compiler.Allocate
import safecc.Compiler.Fold
import safecc.Fast

/-!
# Pass 9: frames

A translation of the stack-pointer language (`safecc.Compiler.Stk`) into
itself after which no instruction names a stack slot: the slots of an
activation lie in its *frame*, on a second stack (see
`docs/planning/04-compiler.md`, pass 9).

* **Frames.** The frames' stack grows up from an address above the
  buffers of struct values, outside every object, so no access of the
  program reaches it (as in SafeStack, Kuznetsov et al., "Code-Pointer
  Integrity", OSDI 2014). Register `tp` (`x4`) holds the end of the
  current frame. A function's prologue moves it up by the frame's size,
  and its return moves it back down; the frame's size is what the
  platform charges a call of the function (`Platform.frame`), so the
  frames in use take exactly the bytes the semantics counts.
* **Slots.** Slot `l` (`32 ≤ l`) takes `room` bytes at
  `(l - 32) * room` from the start of the frame: room for a word or a
  struct value, the largest a `copy` puts in a slot. A frame holds the
  function's slots and a word for the return address (stored by pass 10),
  rounded up to 16 bytes.
* **Instructions.** A slot read as a word is loaded into a scratch
  register first (`t5` or `t6`, which the register allocator never
  uses); a slot written as a word is stored from one after. A move
  between slots copies the slot's bytes, and a `copy` to or from a slot
  goes to its bytes in the frame.
* **Nodes.** Source node `n` becomes target node `4 * n`, followed by the
  nodes the expansion of its instruction needs (at most four in all); the
  prologue follows the last.
-/

namespace safecc.Compiler.Frame

open safecc.C (Ident CType)
open Sel (Op)
open Stk (Instr Graph Place)
open Cfg (Node)

/-- The scratch registers `t5` and `t6` (`x30`, `x31`). -/
def t5 : Nat := 30
def t6 : Nat := 31

/-- The registers the program must not name: `gp`, `tp`, `t5`, `t6`. -/
def reserved (l : Nat) : Bool := l == Stk.gp || l == Stk.tp || l == t5 || l == t6

/-! ## Layout -/

/-- The locations a place names. -/
def Place.locs : Place → List Nat
  | .mem t _ => [t]
  | .slot l => [l]
  | _ => []

/-- The locations an instruction names. -/
def Instr.locs : Instr → List Nat
  | .op o _ => Allocate.Op.uses o ++ o.dest.toList
  | .cond t .. | .jumpTable t .. => [t]
  | .ret _ (some t) => [t]
  | .copy d s _ _ _ => Place.locs d ++ Place.locs s
  | .ldf d _ _ => [d]
  | .stf _ a _ => [a]
  | _ => []

/-- The number of slots up to location `l`: `l - 31` for slot `l`. -/
def Instr.maxSlot (i : Instr) : Nat := (Instr.locs i).foldl (fun n l => max n (l - 31)) 0

/-- The number of stack slots a function names: slots `32` to `31 + n`. -/
def nslots (g : Graph) : Nat := g.code.foldl (fun n i => max n (Instr.maxSlot i)) 0

/-- Whether a place is a slot. -/
def Place.isSlot : Place → Bool
  | .slot _ => true
  | _ => false

/-- The bytes a `copy` puts in or takes from a slot. -/
def copyRoom : Instr → Nat
  | .copy d s k _ _ => if Place.isSlot d || Place.isSlot s then k else 0
  | _ => 0

/-- The largest struct value a `copy` puts in or takes from a slot. -/
def slotCopy (g : Graph) : Nat := g.code.foldl (fun n i => max n (copyRoom i)) 0

/-- `n` rounded up to a multiple of `a`. -/
def roundUp (a n : Nat) : Nat := (n + a - 1) / a * a

/-- The bytes of a slot in a program whose words take `w` bytes: a word or
the largest struct value a slot receives, rounded up to 8. -/
def room (w : Nat) (prog : Stk.Program) : Nat :=
  roundUp 8 (prog.funs.foldl (fun n f => max n (slotCopy f.body)) w)

/-- The bytes of a function's frame: its slots and a word for the return
address, rounded up to 16. -/
def frameSize (w r : Nat) (g : Graph) : Nat := roundUp 16 (nslots g * r + w)

/-- How far from `gp` a place reaches with `k` bytes. -/
def Place.reach (k : Nat) : Place → Nat
  | .buf off => off + k
  | _ => 0

/-- How far from `gp` an instruction reaches. -/
def bufReach : Instr → Nat
  | .copy d s k _ _ => max (Place.reach k d) (Place.reach k s)
  | _ => 0

/-- How far from `gp` a function's copies reach. -/
def bufEndF (g : Graph) : Nat := g.code.foldl (fun n i => max n (bufReach i)) 0

/-- The end of the buffers of struct values, from `gp`: the furthest any
`copy` reaches. -/
def bufEnd (prog : Stk.Program) : Nat := prog.funs.foldl (fun n f => max n (bufEndF f.body)) 0

/-- A function's layout: the bytes of a slot and of the frame. -/
structure Lay where
  room : Nat
  size : Nat

/-- The offset of slot `l` from `tp`, the end of the frame. -/
def Lay.off (L : Lay) (l : Nat) : Int := (((l - 32) * L.room : Nat) : Int) - L.size

/-! ## The translation -/

/-- The target node of source node `n`. -/
def node (n : Node) : Node := 4 * n

/-- Instructions waiting for the node that follows them. -/
abbrev Seq := List (Node → Instr)

/-- An operation with its uses renamed by `f` and its destination by `g`. -/
def Op.map (f g : Nat → Nat) : Op → Op
  | .li d n => .li (g d) n
  | .mv d a => .mv (g d) (f a)
  | .alu o d a b => .alu o (g d) (f a) (f b)
  | .alui o d a i => .alui o (g d) (f a) i
  | .ext d a s w => .ext (g d) (f a) s w
  | .la d x => .la (g d) x
  | .lfun d x => .lfun (g d) x
  | .toInt d a b => .toInt (g d) (f a) b
  | .toPtr d a => .toPtr (g d) (f a)
  | .load d t a off => .load (g d) t (f a) off
  | .store t a off b => .store t (f a) off (f b)
  | .vload d k a => .vload (g d) k (f a)
  | .vstore k a b => .vstore k (f a) (f b)
  | .call d fty h args => .call (g d) fty (h.map f) (args.map f)

variable (L : Lay)

/-- Read location `l` as a word: a register, or a slot loaded into `x`. -/
def readLoc (l x : Nat) : Seq × Nat :=
  if 32 ≤ l then ([fun (nx : Node) => .ldf x (L.off l) nx], x) else ([], l)

/-- The first slot an operation reads, and the first other one. -/
def slot1 (o : Op) : Option Nat := (Allocate.Op.uses o).find? (32 ≤ ·)
def slot2 (o : Op) : Option Nat :=
  (Allocate.Op.uses o).find? fun l => 32 ≤ l && some l != slot1 o

/-- Where an operation reads location `l`: `t5` for its first slot, `t6`
for its second, the register itself otherwise. -/
def ren (o : Op) (l : Nat) : Nat :=
  if some l = slot1 o then t5 else if some l = slot2 o then t6 else l

/-- Load the slots an operation reads. -/
def loads (o : Op) : Seq :=
  (slot1 o).toList.map (fun l nx => .ldf t5 (L.off l) nx) ++
    (slot2 o).toList.map (fun l nx => .ldf t6 (L.off l) nx)

/-- A place of a `copy` whose location, if a slot, is loaded into `x`. -/
def place (p : Place) (x : Nat) : Seq × Place :=
  match p with
  | .mem t off => let r := readLoc L t x; (r.1, .mem r.2 off)
  | .slot l => ([], .frame (L.off l))
  | p => ([], p)

/-- The instructions for an operation other than a move and a call. -/
def trOp (o : Op) (s : Node) : Seq :=
  match o.dest with
  | some d =>
    if 32 ≤ d then
      loads L o ++ [fun (nx : Node) => .op (Op.map (ren o) (fun _ => t5) o) nx,
        fun (_ : Node) => .stf (L.off d) t5 (node s)]
    else loads L o ++ [fun (_ : Node) => .op (Op.map (ren o) id o) (node s)]
  | none => loads L o ++ [fun (_ : Node) => .op (Op.map (ren o) id o) (node s)]

/-- The instructions for one source instruction. -/
def trInstr : Instr → Seq
  | .jump n s => [fun (_ : Node) => .jump n (node s)]
  | .alloc n s => [fun (_ : Node) => .alloc n (node s)]
  | .op (.mv d a) s =>
    if d < 32 then
      if a < 32 then [fun (_ : Node) => .op (.mv d a) (node s)]
      else [fun (_ : Node) => .ldf d (L.off a) (node s)]
    else if a < 32 then [fun (_ : Node) => .stf (L.off d) a (node s)]
    else [fun (_ : Node) => .copy (.frame (L.off d)) (.frame (L.off a)) L.room 8 (node s)]
  | .op (.call _ fty (.tmp f) _) s =>
    let r := readLoc L f t5
    r.1 ++ [fun (_ : Node) => .op (.call (Abi.argReg 0) fty (.tmp r.2) []) (node s)]
  | .op (.call _ fty (.fn f) _) s =>
    [fun (_ : Node) => .op (.call (Abi.argReg 0) fty (.fn f) []) (node s)]
  | .op o s => trOp L o s
  | .cond t s1 s2 =>
    let r := readLoc L t t5
    r.1 ++ [fun (_ : Node) => .cond r.2 (node s1) (node s2)]
  | .jumpTable t cases dflt =>
    let r := readLoc L t t5
    r.1 ++ [fun (_ : Node) => .jumpTable r.2 (cases.map fun c => (c.1, node c.2)) (node dflt)]
  | .ret n t =>
    let r := match t with
      | some t => let r := readLoc L t t5; (r.1, some r.2)
      | none => ([], none)
    r.1 ++ [fun (nx : Node) => .op (.alui .add Stk.tp Stk.tp (-(L.size : Int))) nx,
      fun (_ : Node) => .ret n r.2]
  | .copy dst src n al s =>
    let d := place L dst t5
    let r := place L src t6
    d.1 ++ r.1 ++ [fun (_ : Node) => .copy d.2 r.2 n al (node s)]
  | .exit => [fun (_ : Node) => .exit]
  | .ldf .. | .stf .. | .unreachable => [fun (_ : Node) => .unreachable]

/-- The translated body: the expansion of node `n` from `4 * n`, then the
prologue, which takes the frame. -/
def trBody (g : Graph) : Graph :=
  let N := g.code.size
  { code := (List.range (4 * N + 1)).toArray.map fun i =>
      if i < 4 * N then
        match g.code[i / 4]? with
        | some ins => ((trInstr L ins)[i % 4]?.map fun f => f (i + 1)).getD .unreachable
        | none => .unreachable
      else .op (.alui .add Stk.tp Stk.tp L.size) (node g.entry)
    entry := 4 * N }

/-! ## The check -/

/-- A place the translation supports: no frame yet, a slot only from 32
on. -/
def placeOk : Place → Bool
  | .frame _ => false
  | .slot l => 32 ≤ l
  | _ => true

/-- An instruction the translation supports: it names no reserved
register and no frame, loads and stores no struct value (`Agg` turned
those into copies), and expands to at most four instructions. -/
def instrOk : Instr → Bool
  | .op (.load _ (.composite ..) _ _) _ | .op (.store (.composite ..) _ _ _) _ => false
  | .copy d s _ _ _ => placeOk d && placeOk s
  | .ldf .. | .stf .. => false
  | _ => true

def funOk (g : Graph) : Bool :=
  g.entry < g.code.size &&
    g.code.all fun i => instrOk i && (Instr.locs i).all fun l => !reserved l

/-- The layout of a function in a program whose slots take `r` bytes. -/
def layOf (w r : Nat) (f : Stk.FunDef) : Lay := ⟨r, frameSize w r f.body⟩

/-- The frame sizes of a program's functions, which the platform must charge
calls (`Platform.frame`). -/
def sizes (t : safecc.Target) (prog : Stk.Program) (name : Ident) : Nat :=
  let w := t.dataModel.sizeofPointer
  match prog.funs.find? (·.name == name) with
  | some f => frameSize w (room w prog) f.body
  | none => 0

/-- The frame sizes of a program's functions in a hash table, for the
compiled compiler: `sizes` goes through the program for every name. -/
def sizeTable (t : safecc.Target) (prog : Stk.Program) : Std.HashMap Ident Nat :=
  let w := t.dataModel.sizeofPointer
  let r := room w prog
  table (prog.funs.map fun f => (f.name, frameSize w r f.body))

/-- The size that a table gives a name. -/
def sizeIn (tab : Std.HashMap Ident Nat) (name : Ident) : Nat := (tab[name]?).getD 0

theorem sizes_eq_table (t : safecc.Target) (prog : Stk.Program) :
    sizes t prog = sizeIn (sizeTable t prog) := by
  funext name
  simp only [sizes, sizeTable, sizeIn, table_get]
  induction prog.funs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.find?_cons, List.map_cons, List.lookup_cons]
    rw [show (name == f.name) = (f.name == name) from Bool.beq_comm]
    cases f.name == name with
    | true => rfl
    | false => exact ih

/-- Put the slots of a program for target `t` in frames, or say which function the
translation does not support. The functions must have distinct names, so
that `sizes` gives each its own frame size (§6.9p5: an external definition
is unique). -/
def trFrames (t : safecc.Target) (prog : Stk.Program) : Except String Stk.Program :=
  let w := t.dataModel.sizeofPointer
  let r := room w prog
  if !(prog.funs.map (·.name)).Nodup then .error "frame: two functions share a name" else
  match prog.funs.find? fun f => !funOk f.body with
  | some f => .error s!"frame: {f.name} names a reserved register or a frame"
  | none => .ok { prog with funs := prog.funs.map fun f =>
      { f with body := trBody (layOf w r f) f.body } }

/-- `trFrames` for the compiled compiler: the names go to a hash set. -/
def trFramesFast (t : safecc.Target) (prog : Stk.Program) : Except String Stk.Program :=
  let w := t.dataModel.sizeofPointer
  let r := room w prog
  if !distinct (prog.funs.map (·.name)) then .error "frame: two functions share a name" else
  match prog.funs.find? fun f => !funOk f.body with
  | some f => .error s!"frame: {f.name} names a reserved register or a frame"
  | none => .ok { prog with funs := prog.funs.map fun f =>
      { f with body := trBody (layOf w r f) f.body } }

@[csimp] theorem trFrames_eq_fast : @trFrames = @trFramesFast := by
  funext t prog
  simp only [trFrames, trFramesFast, distinct_eq]

/-- Passes 9 and 9b: the slots in frames, then the addresses of variables in the
loads and stores that use them (`safecc.Compiler.Fold`). -/
def trProg (t : safecc.Target) (prog : Stk.Program) : Except String Stk.Program :=
  (trFrames t prog).map Fold.trProg

end safecc.Compiler.Frame
