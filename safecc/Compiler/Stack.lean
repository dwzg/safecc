-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Stk
import safecc.Compiler.Allocate
import safecc.Compiler.Select

/-!
# Pass 8: objects on a stack

Translate the calling-convention language (`safecc.Compiler.Abi`, run on
raw memory by `safecc.Compiler.Raw`) into the stack-pointer language
(`safecc.Compiler.Stk`); see `docs/planning/04-compiler.md`, pass 8.

With the stack oracle (`Placement.stack`), an object of `s` bytes goes
`room s` bytes below the lowest live object: one byte away and aligned to
16. The lifetimes of automatic objects nest (§6.2.4p6), so at each node of
a function the objects in scope lie at fixed offsets below the stack
pointer at the function's entry, its *frame base*. A **layout** records,
for one node, the offset of every variable in scope below the frame base,
the bytes each open block takes, and the *depth*: the bytes in use, so that
the stack pointer is the frame base minus the depth.

The layouts are computed by a search from the entry and then checked
(`check`): the entry has the layout of the parameters, and every successor
of a node has the layout the node's instruction leads to. A function whose
scopes do not nest fails the check, and the compiler stops. Each node keeps
its index:

* `enter decls s` becomes `alloc n s`, for the `n` bytes of the block
  (`jump 0 s` if there are none);
* `jump k s`, which closes `k` blocks, becomes `jump n s`, freeing their
  bytes, and `uninit x t s` becomes `jump 0 s`;
* `la d x` of a variable `x` in scope becomes `alui add d sp off`, where
  `off` is the depth minus `x`'s offset;
* `ret t` becomes `ret n t`, freeing the whole depth.

A prologue after the last node allocates the parameters and stores the
arguments from `a0`, `a1`, …, then continues at the old entry.
-/

namespace safecc.Compiler.Stack

open safecc.C (Ident CType)
open Sel (Op Instr Graph)
open Cfg (Node)

/-- The bytes an object of `s` bytes takes on the stack: below the
previous one, at least one byte away, aligned to 16 (`Placement.stack`). -/
def room (s : Nat) : Nat := (max s 1 + 16) / 16 * 16

/-- The layout at a node: the variables in scope with their offsets below
the frame base (innermost first, as in an environment), the open blocks
(innermost first) with their bytes and the variables in scope outside
them, and the depth. -/
structure Lay where
  env : List (Ident × Nat)
  scopes : List (Nat × List (Ident × Nat))
  depth : Nat
  deriving DecidableEq, Inhabited

variable (sz : CType → Nat)

/-- Place declarations below depth `d`, as `allocObjects` allocates them:
the variables in scope, and the new depth. -/
def place : List (Ident × CType) → List (Ident × Nat) → Nat → List (Ident × Nat) × Nat
  | [], env, d => (env, d)
  | (x, t) :: ds, env, d => place ds ((x, d + room (sz t)) :: env) (d + room (sz t))

/-- The layout after a block with declarations `decls` is entered. -/
def Lay.enter (L : Lay) (decls : List (Ident × CType)) : Lay :=
  let r := place sz decls L.env L.depth
  { env := r.1, scopes := (r.2 - L.depth, L.env) :: L.scopes, depth := r.2 }

/-- The layout after `k` blocks are closed, if there are that many. -/
def Lay.pop : Lay → Nat → Option Lay
  | L, 0 => some L
  | ⟨_, [], _⟩, _ + 1 => none
  | ⟨_, (n, env) :: sc, d⟩, k + 1 => Lay.pop ⟨env, sc, d - n⟩ k

/-- The layout at the entry: the parameters, and no block. -/
def entryLay (params : List (Ident × CType)) : Lay :=
  let r := place sz params [] 0
  { env := r.1, scopes := [], depth := r.2 }

/-- The successors of an instruction at a node with layout `L`, with their
layouts. -/
def succs (L : Lay) : Instr → List (Node × Lay)
  | .jump k s =>
    match L.pop k with
    | some L' => [(s, L')]
    | none => []
  | .op _ s => [(s, L)]
  | .cond _ s1 s2 => [(s1, L), (s2, L)]
  | .jumpTable _ cases dflt => cases.map (fun c => (c.2, L)) ++ [(dflt, L)]
  | .enter decls s => [(s, L.enter sz decls)]
  | .uninit _ _ s => [(s, L)]
  | .ret _ | .exit _ => []
  | .unreachable => []

/-- Give the unvisited successors of the nodes in `work` their layouts,
then theirs, for at most `fuel` nodes. -/
def search (g : Graph) : Nat → List Node → Array (Option Lay) → Array (Option Lay)
  | 0, _, lay => lay
  | _ + 1, [], lay => lay
  | fuel + 1, n :: work, lay =>
    match lay[n]?.join, g.code[n]? with
    | some L, some i =>
      let r := (succs sz L i).foldl (fun (acc : Array (Option Lay) × List Node) e =>
        match acc.1[e.1]? with
        | some none => (acc.1.set! e.1 (some e.2), e.1 :: acc.2)
        | _ => acc) (lay, work)
      search g fuel r.2 r.1
    | _, _ => search g fuel work lay

/-- The layouts of a function's nodes, by search from the entry. Every node
enters the work list at most once, when it gets its layout. -/
def layouts (g : Graph) (params : List (Ident × CType)) : Array (Option Lay) :=
  let lay := (Array.replicate g.code.size none).set! g.entry (some (entryLay sz params))
  search sz g (g.code.size + 1) [g.entry] lay

/-- The check of the layouts: the entry has the layout of the parameters,
every successor of a node with a layout has the layout the node's
instruction leads to, no instruction mentions the stack pointer, and an
`exit` takes its status from `a0`, where pass 6 puts it. -/
def check (g : Graph) (params : List (Ident × CType)) (lay : Array (Option Lay)) : Bool :=
  lay[g.entry]?.join == some (entryLay sz params) &&
  ((List.range g.code.size).all fun n =>
    match lay[n]?.join, g.code[n]? with
    | some L, some i => (succs sz L i).all fun e => lay[e.1]?.join == some e.2
    | _, _ => true) &&
  g.code.all fun i => (Allocate.Instr.temps i).all (· != Stk.sp) &&
    match i with
    | .exit t => t == Abi.argReg 0
    | _ => true

/-- Translate the instruction at a node with layout `L`. -/
def trInstr (L : Lay) : Instr → Stk.Instr
  | .jump k s =>
    match L.pop k with
    | some L' => .jump (L.depth - L'.depth) s
    -- there are not as many blocks: the source stops here
    | none => .unreachable
  | .op (.la d x) s =>
    match L.env.lookup x with
    | some off => .op (.alui .add d Stk.sp ((L.depth - off : Nat) : Int)) s
    | none => .op (.la d x) s
  | .op o s => .op o s
  | .cond t s1 s2 => .cond t s1 s2
  | .jumpTable t cases dflt => .jumpTable t cases dflt
  | .enter decls s =>
    let n := (L.enter sz decls).depth - L.depth
    if n = 0 then .jump 0 s else .alloc n s
  | .uninit _ _ s => .jump 0 s
  | .ret t => .ret L.depth t
  -- the status is in `a0` (`check`)
  | .exit _ => .exit
  | .unreachable => .unreachable

/-- Operations in sequence from node `next` on, ending at `s`. -/
def chain : List Op → Node → Nat → List Stk.Instr
  | [], _, _ => []
  | [o], s, _ => [.op o s]
  | o :: os, s, next => .op o next :: chain os s (next + 1)

/-- The stores of the arguments `a0`, `a1`, … to the parameters, whose
layout is `L`. -/
def argStores (params : List (Ident × CType)) (L : Lay) : List Op :=
  params.zipIdx.map fun ((x, t), i) =>
    .store t Stk.sp ((L.depth - (L.env.lookup x).getD 0 : Nat) : Int) (Abi.argReg i)

/-- The prologue, at node `n`: allocate the parameters, store the
arguments, continue at `entry`. -/
def prologue (params : List (Ident × CType)) (n : Nat) (entry : Node) : List Stk.Instr :=
  let L := entryLay sz params
  match argStores params L with
  | [] => [.jump 0 entry]
  | ops => .alloc L.depth (n + 1) :: chain ops entry (n + 2)

/-- Translate a function body with parameters `params`. -/
def trBody (params : List (Ident × CType)) (g : Graph) : Stk.Graph :=
  let lay := layouts sz g params
  let code := (List.range g.code.size).map fun n =>
    match lay[n]?.join, g.code[n]? with
    | some L, some i => trInstr sz L i
    | _, _ => .unreachable
  { code := (code ++ prologue sz params g.code.size g.entry).toArray, entry := g.code.size }

/-- Translate a function. -/
def trFun (f : Sel.FunDef) : Stk.FunDef := { f with body := trBody sz f.params f.body }

/-- Whether a function's layouts pass the check. -/
def funOk (f : Sel.FunDef) : Bool := check sz f.body f.params (layouts sz f.body f.params)

/-- The size of a type on target `t` in a program with composites `cs`; 0
for a type without one, which no successful allocation has. -/
def sizeOf (t : safecc.Target) (cs : List safecc.C.CompositeDef) (ty : CType) : Nat :=
  ((safecc.C.sizeAlign t.dataModel (Select.tenvOf t.dataModel cs) ty).map (·.1)).getD 0

/-- Translate a program for target `t`, or say which function's scopes do
not nest. -/
def trProg (t : safecc.Target) (prog : Sel.Program) : Except String Stk.Program :=
  let sz := sizeOf t prog.composites
  match prog.funs.find? fun f => !funOk sz f with
  | some f => .error s!"stack: the scopes of {f.name} do not nest"
  | none => .ok { prog with funs := prog.funs.map (trFun sz) }

/-- `trBody` with the layouts given. -/
def trBodyWith (sz : CType → Nat) (params : List (Ident × CType)) (g : Graph)
    (lay : Array (Option Lay)) : Stk.Graph :=
  let code := (List.range g.code.size).map fun n =>
    match lay[n]?.join, g.code[n]? with
    | some L, some i => trInstr sz L i
    | _, _ => .unreachable
  { code := (code ++ prologue sz params g.code.size g.entry).toArray, entry := g.code.size }

/-- `trProg` on a list of functions, with the layouts of each found once;
`acc` holds the functions done, the last one first. -/
def trFunsFast (sz : CType → Nat) :
    List Sel.FunDef → List Stk.FunDef → Except String (List Stk.FunDef)
  | [], acc => .ok acc.reverse
  | f :: fs, acc =>
    let lay := layouts sz f.body f.params
    if check sz f.body f.params lay then
      trFunsFast sz fs ({ f with body := trBodyWith sz f.params f.body lay } :: acc)
    else .error s!"stack: the scopes of {f.name} do not nest"

theorem trFunsFast_eq (sz : CType → Nat) : ∀ (fs : List Sel.FunDef) (acc : List Stk.FunDef),
    trFunsFast sz fs acc =
    match fs.find? fun f => !funOk sz f with
    | some f => .error s!"stack: the scopes of {f.name} do not nest"
    | none => .ok (acc.reverse ++ fs.map (trFun sz))
  | [], acc => by simp [trFunsFast]
  | f :: fs, acc => by
    simp only [trFunsFast, List.find?_cons, funOk]
    cases check sz f.body f.params (layouts sz f.body f.params) with
    | false => rfl
    | true =>
      simp only [↓reduceIte, Bool.not_true, trFunsFast_eq sz fs, funOk]
      cases fs.find? fun f => !check sz f.body f.params (layouts sz f.body f.params) with
      | some _ => rfl
      | none => simp only [List.reverse_cons, List.append_assoc, List.map_cons]; rfl

/-- `trProg` for the compiled compiler: `trProg` finds the layouts of a
function to check them and again to use them, and lays out the structures
of the program for every size it needs. -/
def trProgFast (t : safecc.Target) (prog : Sel.Program) : Except String Stk.Program :=
  let tenv := Select.tenvOf t.dataModel prog.composites
  let sz : CType → Nat := fun ty => ((safecc.C.sizeAlign t.dataModel tenv ty).map (·.1)).getD 0
  match trFunsFast sz prog.funs [] with
  | .ok funs => .ok { prog with funs }
  | .error e => .error e

@[csimp] theorem trProg_eq_fast : @trProg = @trProgFast := by
  funext t prog
  show _ = (match trFunsFast (sizeOf t prog.composites) prog.funs [] with
    | .ok funs => .ok { prog with funs }
    | .error e => .error e : Except String Stk.Program)
  unfold trProg
  dsimp only
  rw [trFunsFast_eq]
  cases prog.funs.find? fun f => !funOk (sizeOf t prog.composites) f <;> rfl

end safecc.Compiler.Stack
