-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Frame
import safecc.Fast
import safecc.Rv.Fetch
import safecc.Rv.Start
import safecc.Rv.Exit
import safecc.Rv.Print

/-!
# Pass 10: emitting RISC-V instructions

The stack-pointer language after pass 9 (`safecc.Compiler.Frame`) becomes
RISC-V code for the machine model `safecc.Rv`
(`docs/planning/04-compiler.md`, "Pass 10").

* **Nodes.** Each node becomes a short sequence of instructions, which
  ends by jumping to its successor unless that lies next ("Control"). A
  function's sequences lie one after another in the text region; their
  lengths do not depend on any address, so the layout comes first and the
  jumps are resolved after it.
* **Registers.** Stack-pointer registers are machine registers. `t4`
  (`x29`) is the pass's scratch register, and `ra` (`x1`) the link
  register; the program names neither, nor `x0` (`check`).
* **Return addresses.** The prologue's increment of `tp` by the frame size
  `S` is followed by a store of `ra` at `tp + R - W`, where `R` is the
  platform's room for frames (`frameRoom`); the decrement before a `ret` is
  preceded by its load. The return addresses thus lie in a region of their
  own, `R` bytes above the frames, which the stack-pointer machine never
  reaches: its memory says nothing about those bytes. `check` makes sure
  that the frame is open (`tp` at its end) exactly between the store and
  the load.
* **Function addresses.** A function's address (its one-byte allocation,
  §6.3.2.1p4) holds a *trampoline*, `auipc t4` and `jalr x0`, to its code:
  a call through a pointer is `jalr ra, 0(f)`. A call of a function by its
  name goes to its code, by `jal ra`, or by `auipc ra` and `jalr ra` in a
  program whose code is too long for that (`callTo`). The trampolines lie
  just below the text, away
  from every object (`Placement.stack`, `Platform.code`), so that no
  memory the program writes is on a page with code (`safecc.Compiler.EmitElf`).
* **Control.** A function's nodes lie in the order of a depth-first walk
  from its entry (`orderOf`, `code`), so that most nodes are followed by
  their successor. A node that continues at the node that lies next ends
  without a jump (`fallsTo`, `seq`), and one that does nothing else, like a
  move of a register to itself, has no code; a conditional node skips its one
  jump when either successor lies next. The order is not trusted:
  `fallsTo` and `covers` check the places they use. A jump is `jal x0`, which reaches 1 MiB; in a
  function whose code may be longer (`isFar`) every jump is `auipc t4`
  and `jalr x0` (`goto`).
* **Linking** (`link`) resolves the addresses of objects and functions from
  start-up, places the code from the text base, and refuses an
  instruction its immediates do not fit (`Rv.Instr.valid`). The proof
  then needs no range argument.
-/

namespace safecc.Compiler.Emit

open safecc.C (Ident CType IntKind Ctx DataModel)
open Rv (Instr Reg ROp IOp BrOp LdOp StOp)
open Stk (Place Graph)
open Sel (Op AluOp)
open Cfg (Node)

/-! ## Registers -/

/-- Register `x{l}` of a location below 32. -/
def reg (l : Nat) : Reg := ⟨l % 32, Nat.mod_lt _ (by decide)⟩

def zero : Reg := 0
def ra : Reg := 1
def a0 : Reg := 10
def t4 : Reg := 29

/-- The registers the program must not name: `x0`, `ra` and `t4`. -/
def owned (l : Nat) : Bool := l == 0 || l == 1 || l == 29

/-! ## Instructions with addresses to resolve -/

/-- An instruction once the address of every node (`L`) and its own
address (`a`) are known. -/
abbrev Item := (Node → Nat) → Nat → Instr

def fixed (i : Instr) : Item := fun _ _ => i

/-- Jump to node `s`, within 1 MiB. -/
def jmp (s : Node) : Item := fun L a => .jal zero ((L s : Int) - a)

/-- The first instruction of a jump to node `s` at any distance: `t4`
gets the address of `s` but for its low 12 bits. -/
def farHi (s : Node) : Item := fun L a =>
  let d : Int := (L s : Int) - a
  .auipc t4 ((d - Int.bmod d 4096) / 4096)

/-- The second instruction, 4 bytes after the first: the jump, with the
low 12 bits. -/
def farLo (s : Node) : Item := fun L a =>
  let d : Int := (L s : Int) - (a - 4 : Nat)
  .jalr zero t4 (Int.bmod d 4096)

/-- A jump to node `s`: one instruction, or two in a function whose code
is too long for a `jal` (`far`). It may change `t4`. -/
def goto (far : Bool) (s : Node) : List Item := if far then [farHi s, farLo s] else [jmp s]

/-- The instructions of a jump. -/
def gotoLen (far : Bool) : Nat := if far then 2 else 1

/-- The end of a node that continues at `s`: nothing where `s` lies next
(`ft`), else a jump. -/
def tail (far : Bool) (ft : Node → Bool) (s : Node) : List Item :=
  if ft s then [] else goto far s

/-- The items of a node of straight-line instructions `pre` that
continues at `s`. A node without instructions whose successor lies next
has no code: it has the address of its successor. -/
def seq (far : Bool) (ft : Node → Bool) (pre : List Instr) (s : Node) : List Item :=
  pre.map fixed ++ tail far ft s

/-! ## Constants -/

/-- Build `v` in `d`, 12 bits at a time from the top: `lui` and `addi`
for a 32-bit value, otherwise the upper bits shifted left by 12 and the
low 12 bits added. `k` bounds the depth; `link` checks that the
immediates fit. -/
def liGo (d : Reg) : Nat → Int → List Instr
  | 0, v => [.opimm .addi d zero v]
  | k + 1, v =>
    if Rv.fits 12 v then [.opimm .addi d zero v]
    else
      let lo := Int.bmod v 4096
      let hi := (v - lo) / 4096
      let low := if lo = 0 then [] else [.opimm .addi d d lo]
      if Rv.fits 20 hi then .lui d hi :: low
      else liGo d k hi ++ .opimm .slli d d 12 :: low

/-- `d := n` for an `X`-bit word `n`. -/
def li (X : Nat) (d : Reg) (n : Nat) : List Instr := liGo d 6 (Rv.asSigned X (n % 2 ^ X))

/-! ## Operations -/

variable (X : Nat)

/-- The register-register instruction of an operation. -/
def rop : AluOp → ROp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .divu => .divu
  | .rem => .rem | .remu => .remu | .sll => .sll | .srl => .srl | .sra => .sra
  | .slt => .slt | .sltu => .sltu | .and => .and | .or => .or | .xor => .xor

/-- The register-immediate instruction of an operation with immediate
`imm`, if there is one that takes it as it is. -/
def iop (o : AluOp) (imm : Int) : Option IOp :=
  match o with
  | .add => some .addi
  | .slt => some .slti
  | .sltu => some .sltiu
  | .and => some .andi
  | .or => some .ori
  | .xor => some .xori
  | .sll => if 0 ≤ imm ∧ imm < X then some .slli else none
  | .srl => if 0 ≤ imm ∧ imm < X then some .srli else none
  | .sra => if 0 ≤ imm ∧ imm < X then some .srai else none
  | _ => none

/-- `d := a`: nothing if they are the same register. -/
def mvTo (d a : Reg) : List Instr := if d = a then [] else [.opimm .addi d a 0]

/-- `d := a o imm`: one instruction when the immediate fits it, else the
immediate in `t4` first; nothing where it adds 0 to a register. -/
def aluImm (o : AluOp) (d a : Reg) (imm : Int) : List Instr :=
  if o = .add ∧ d = a ∧ imm = 0 then [] else
  match iop X o imm with
  | some io => if Rv.fits 12 imm || io = .slli || io = .srli || io = .srai
      then [.opimm io d a imm]
      else li X t4 (Sel.ofInt X imm) ++ [.op (rop o) d a t4]
  | none => li X t4 (Sel.ofInt X imm) ++ [.op (rop o) d a t4]

/-- The low `w` bits of `a`, sign- or zero-extended, in `d`. -/
def extend (d a : Reg) (signed : Bool) (w : Nat) : List Instr :=
  if w = 0 then [.opimm .addi d zero 0]
  else if X ≤ w then mvTo d a
  else [.opimm .slli d a (X - w : Nat), .opimm (if signed then .srai else .srli) d d (X - w : Nat)]

/-- `k` at the address `rs + off`: one instruction when the offset fits.
Otherwise the address but for the low 12 bits of the offset goes to the
scratch register `rt` first, by `lui` and `add`, and `k` takes these bits;
or, for an offset that is too large for a `lui`, all of it. -/
def through (rt rs : Reg) (off : Int) (k : Reg → Int → Instr) : List Instr :=
  let lo := Int.bmod off 4096
  let hi := (off - lo) / 4096
  if Rv.fits 12 off then [k rs off]
  else if Rv.fits 20 hi then [.lui rt hi, .op .add rt rt rs, k rt lo]
  else li X rt (Sel.ofInt X off) ++ [.op .add rt rt rs, k rt 0]

/-- `rd := op(rs + off)`, through `t4` when the offset does not fit. -/
def withOff (rs : Reg) (off : Int) (k : Reg → Int → Instr) : List Instr := through X t4 rs off k

/-- The load of a value of type `t`, as the raw machine reads it
(`Raw.loadVal`): the width of the type, sign-extended for a signed
integer type. -/
def ldOp (dm : DataModel) : CType → Option LdOp
  | .int .bool => some .lbu
  | .int k =>
    match dm.sizeOf k, dm.isSigned k with
    | 1, true => some .lb
    | 1, false => some .lbu
    | 2, true => some .lh
    | 2, false => some .lhu
    | 4, true => some .lw
    | 4, false => some (if X = 32 then .lw else .lwu)
    | 8, _ => some .ld
    | _, _ => none
  | .pointer .. => some (if X = 32 then .lw else .ld)
  | _ => none

/-- The store of a value of type `t`. -/
def stOp (dm : DataModel) : CType → Option StOp
  | .int k =>
    match dm.sizeOf k with
    | 1 => some .sb
    | 2 => some .sh
    | 4 => some .sw
    | 8 => some .sd
    | _ => none
  | .pointer .. => some (if X = 32 then .sw else .sd)
  | _ => none

/-- The load of a volatile object of type `t` (`Raw.volatileRead`), which is one access: of at most
the size of a register (`Interp.accessEvents`). -/
def vldOp (dm : DataModel) (t : CType) : Option LdOp :=
  (Raw.volKind t).bind fun k => if dm.sizeOf k ≤ dm.sizeofPointer then ldOp X dm (.int k) else none

/-- The store to a volatile object of type `t` (`Raw.volatileWrite`), as `vldOp`. -/
def vstOp (dm : DataModel) (t : CType) : Option StOp :=
  (Raw.volKind t).bind fun k => if dm.sizeOf k ≤ dm.sizeofPointer then stOp X dm (.int k) else none

/-- The word load and store, for the frames. -/
def ldw : LdOp := if X = 32 then .lw else .ld
def stw : StOp := if X = 32 then .sw else .sd

/-- What the translation needs of the program and of start-up: the data
model, the address of each static object and function, and the room for
frames, which is also the distance from the frames to the return
addresses. -/
structure Env where
  dm : DataModel
  glob : Ident → Nat
  fn : Ident → Nat
  room : Nat
  /-- The address at which the program ends (`Platform.halt`). -/
  halt : Nat := 0
  /-- The address of the code of the function at an address (its entry
  node), where its trampoline goes. -/
  entry : Nat → Nat := fun _ => 0
  /-- Whether the code is too long for a `jal` from a call to the called
  function. -/
  farCall : Bool := false

/-- A call of the code at `e`: `jal ra`, or at any distance `auipc ra`,
which puts the address but for its low 12 bits in `ra`, and `jalr ra`
with them (RISC-V Unprivileged ISA, "Unconditional Jumps"). -/
def callTo (far : Bool) (e : Nat) : List Item :=
  if far then
    [fun _ a => .auipc ra (((e : Int) - a - Int.bmod ((e : Int) - a) 4096) / 4096),
     fun _ a => .jalr ra ra (Int.bmod ((e : Int) - (a - 4 : Nat)) 4096)]
  else [fun _ a => .jal ra ((e : Int) - a)]

variable (E : Env)

/-- The instructions of an operation other than a call. -/
def trOp : Op → List Instr
  | .li d n => li X (reg d) n
  | .mv d a | .toInt d a _ | .toPtr d a => mvTo (reg d) (reg a)
  | .alu o d a b => [.op (rop o) (reg d) (reg a) (reg b)]
  | .alui o d a imm => aluImm X o (reg d) (reg a) imm
  | .ext d a s w => extend X (reg d) (reg a) s w
  | .la d x => li X (reg d) (E.glob x)
  | .lfun d f => li X (reg d) (E.fn f)
  | .load d t a off =>
    match ldOp X E.dm t with
    | some o => withOff X (reg a) off fun r i => .load o (reg d) r i
    | none => []
  | .store t a off b =>
    match stOp X E.dm t with
    | some o =>
      if t = .int .bool then
        .op .sltu ra zero (reg b) :: withOff X (reg a) off fun r i => .store o r ra i
      else withOff X (reg a) off fun r i => .store o r (reg b) i
    | none => []
  | .vload d t a =>
    match vldOp X E.dm t with
    | some o => [.load o (reg d) (reg a) 0]
    | none => []
  | .vstore t a b =>
    match vstOp X E.dm t with
    | some o =>
      if t = .int .bool then [.op .sltu t4 zero (reg b), .store o (reg a) t4 0]
      else [.store o (reg a) (reg b) 0]
    | none => []
  | .call .. => []

/-- `sp := sp + n`. -/
def addSp (n : Int) : List Instr := aluImm X .add (reg Stk.sp) (reg Stk.sp) n

/-- The bytes of a `copy` place: its base register and offset. -/
def base : Place → Reg × Int
  | .mem t off => (reg t, off)
  | .buf off => (reg Stk.gp, off)
  | .frame off => (reg Stk.tp, off)
  | .slot _ => (zero, 0)

/-- The widths of the loads and stores of a copy between addresses that
are multiples of `al`, in decreasing order: at most a word. A copy of
bytes is always possible. -/
def copyWidths (al : Nat) : List Nat := [8, 4, 2].filter (fun w => 8 * w ≤ X && al % w == 0) ++ [1]

/-- The parts of the bytes from `j` to `n` of a copy, each with its first
byte and its width: as many of the first width as fit, then of the next.
The widths divide each other, so every part starts at a multiple of its
width. -/
def copyParts : List Nat → Nat → Nat → List (Nat × Nat)
  | [], _, _ => []
  | w :: ws, j, n =>
    (List.range ((n - j) / w)).map (fun k => (j + k * w, w)) ++ copyParts ws (j + (n - j) / w * w) n

/-- The load of `w` bytes, zero-extended where that makes a difference. -/
def ldn (w : Nat) : LdOp :=
  if w = 8 then .ld else if w = 4 then (if X = 32 then .lw else .lwu) else if w = 2 then .lhu
  else .lbu

/-- The store of `w` bytes. -/
def stn (w : Nat) : StOp := if w = 8 then .sd else if w = 4 then .sw else if w = 2 then .sh else .sb

/-- Copy the parts `ps` one after another through `t4`; `ra` holds an
address whose offset does not fit. -/
def copyList (dst src : Place) (ps : List (Nat × Nat)) : List Instr :=
  let (bs, os) := base src
  let (bd, od) := base dst
  ps.flatMap fun (j, w) =>
    through X ra bs (os + (j : Int)) (fun r i => .load (ldn X w) t4 r i) ++
      through X ra bd (od + (j : Int)) (fun r i => .store (stn w) r t4 i)

/-- Copy `n` bytes between addresses that are multiples of `al`. -/
def copyBytes (dst src : Place) (n al : Nat) : List Instr :=
  copyList X dst src (copyParts (copyWidths X al) 0 n)

/-- The value a function returns, in `a0` (`Raw.leaveFun`): converted to
its return type. Without one, `a0` is `0`: that is `main`'s result, and
elsewhere the register holds no value. -/
def retVal (ret : CType) : Option Nat → List Instr
  | some t =>
    match ret with
    | .int .bool => [.op .sltu a0 zero (reg t)]
    | .int k => extend X a0 (reg t) (E.dm.isSigned k) (E.dm.width k)
    | _ => mvTo a0 (reg t)
  | none => [.opimm .addi a0 zero 0]

/-- The offset of the return address from `tp`. -/
def raOff (W : Nat) : Int := (E.room : Int) - W

/-- The instructions of a node of a function returning `ret`, with words of
`W` bytes. `far` says how the function jumps (`goto`) and `ft` which nodes
lie next after this one (`tail`).

A conditional node branches over its one jump: to the second successor
when the first lies next, else to the first, and then to the second
unless that one lies next. -/
def trInstr (W : Nat) (ret : CType) (far : Bool) (ft : Node → Bool) : Stk.Instr → List Item
  | .jump n s => seq far ft (addSp X n) s
  | .alloc n s => seq far ft (addSp X (-(n : Int))) s
  | .op (.call _ _ (.tmp f) _) s => fixed (.jalr ra (reg f) 0) :: tail far ft s
  | .op (.call _ _ (.fn f) _) s => callTo E.farCall (E.entry (E.fn f)) ++ tail far ft s
  | .op (.alui .add d a k) s =>
    if d = Stk.tp then
      if 0 ≤ k then
        seq far ft (aluImm X .add (reg d) (reg a) k ++
          withOff X (reg Stk.tp) (raOff E W) fun r i => .store (stw X) r ra i) s
      else
        seq far ft ((withOff X (reg Stk.tp) (raOff E W) fun r i => .load (ldw X) ra r i) ++
          aluImm X .add (reg d) (reg a) k) s
    else seq far ft (aluImm X .add (reg d) (reg a) k) s
  | .op o s => seq far ft (trOp X E o) s
  | .cond t s1 s2 =>
    if ft s1 then fixed (.branch .bne (reg t) zero (4 + 4 * gotoLen far)) :: goto far s2
    else fixed (.branch .beq (reg t) zero (4 + 4 * gotoLen far)) :: (goto far s1 ++ tail far ft s2)
  | .jumpTable t cases dflt =>
    (cases.flatMap fun (k, s) =>
      (li X t4 k).map fixed ++
        fixed (.branch .bne (reg t) t4 (4 + 4 * gotoLen far)) :: goto far s) ++ goto far dflt
  | .ret n t => (addSp X n ++ retVal X E ret t).map fixed ++ [fixed (.jalr zero ra 0)]
  | .copy dst src n al s => seq far ft (copyBytes X dst src n al) s
  | .ldf d off s => seq far ft (withOff X (reg Stk.tp) off fun r i => .load (ldw X) (reg d) r i) s
  | .stf off a s => seq far ft (withOff X (reg Stk.tp) off fun r i => .store (stw X) r (reg a) i) s
  -- the status is in `a0` already
  | .exit => (li X t4 E.halt).map fixed ++ [fixed (.jalr zero t4 0)]
  | .unreachable => []

/-! ## The check -/

/-- The frame size a function's prologue (its entry node) takes. -/
def frameOf (g : Graph) : Option Int :=
  match g.code[g.entry]? with
  | some (.op (.alui .add d a k) _) => if d = Stk.tp ∧ a = Stk.tp ∧ 0 < k then some k else none
  | _ => none

/-- Whether node `n` releases the frame of size `S`. -/
def isRelease (S : Int) : Stk.Instr → Bool
  | .op (.alui .add d a k) _ => d == Stk.tp && a == Stk.tp && k == -S
  | _ => false

def isRet : Stk.Instr → Bool
  | .ret .. => true
  | _ => false

/-- The successors of an instruction. -/
def succs : Stk.Instr → List Node
  | .jump _ s | .alloc _ s | .op _ s | .copy _ _ _ _ s | .ldf _ _ s | .stf _ _ s => [s]
  | .cond _ s1 s2 => [s1, s2]
  | .jumpTable _ cases dflt => dflt :: cases.map (·.2)
  | .ret .. | .exit | .unreachable => []

/-- The registers an instruction names. -/
def regs : Stk.Instr → List Nat
  | .jump .. | .alloc .. | .exit | .unreachable => []
  | .op o _ => Allocate.Op.uses o ++ o.dest.toList
  | .cond t .. | .jumpTable t .. => [t]
  | .ret _ t => t.toList
  | .copy dst src .. =>
    (match dst with | .mem t _ => [t] | _ => []) ++ (match src with | .mem t _ => [t] | _ => [])
  | .ldf d .. => [d]
  | .stf _ a _ => [a]

/-- Whether `[off, off + n)` lies in the frame of `S` bytes below `tp`. -/
def inFrame (S off : Int) (n : Nat) : Bool := -S ≤ off && off + n ≤ 0

/-- Whether `n` bytes at `p` lie in the first `B` bytes of the buffers,
if `p` is a buffer. -/
def inBuf (B : Nat) (p : Place) (n : Nat) : Bool :=
  match p with
  | .buf off => off + n ≤ B
  | _ => true

/-- A place of a copy that is a buffer or in the frame is at a multiple of 8
from its base, which is a multiple of 16 (`Compile.compileCfg`): the loads
and stores of a copy are of at most 8 bytes. -/
def evenPlace : Place → Bool
  | .buf off => off % 8 == 0
  | .frame off => off % 8 == 0
  | _ => true

/-- Two ranges of `n` bytes at offsets `a` and `b` of one base are equal or
apart. -/
def apart (a b : Int) (n : Nat) : Bool := a == b || a + n ≤ b || b + n ≤ a

/-- The instruction leaves `sp` to `alloc` and the releases: no operation
and no load from the frame writes it. The stack pointer then never drops
below the first page or the platform's floor (`Stk.alloc`), so the
automatic objects stay above them. -/
def keepsSp : Stk.Instr → Bool
  | .op o _ => o.dest != some Stk.sp
  | .ldf d _ _ => d != Stk.sp
  | _ => true

/-- What the translation of an instruction relies on, in a function whose
frame takes `S` bytes, with the buffers' first `B` bytes in use: the
program names no register of the pass and no slot; `tp` changes only at
the entry (the prologue, by `S`) and at the releases (by `-S`), and `gp`
never; frame accesses stay in the frame and buffer accesses in the
buffers, at multiples of their width from `tp` and `gp`; a copy is
between places that are equal or apart, never two objects; loads and
stores are of words; a jump table's values are `X`-bit words; a `ret`
does not return `sp`, which it moves first; and only `alloc` and the
releases write `sp` (`keepsSp`). -/
def instrOk (X : Nat) (dm : DataModel) (B : Nat) (S : Int) (entry : Bool) (i : Stk.Instr) :
    Bool :=
  (regs i).all (fun l => l < 32 && !owned l) && keepsSp i &&
  match i with
  | .op o _ =>
    (match o with
      | .alui .add d a k =>
        if d == Stk.tp then a == Stk.tp && k == (if entry then S else -S) else d != Stk.gp
      | _ => o.dest != some Stk.tp && o.dest != some Stk.gp) &&
    (match o with
      | .load _ t _ _ => (ldOp X dm t).isSome
      | .store t _ _ _ => (stOp X dm t).isSome
      | .vload _ t _ => (vldOp X dm t).isSome
      | .vstore t _ _ => (vstOp X dm t).isSome
      | _ => true)
  | .jumpTable _ cases _ => cases.all fun (k, _) => k < 2 ^ X
  | .ret _ t => t != some Stk.sp
  | .ldf d off _ => d != Stk.tp && d != Stk.gp && inFrame S off (dm.sizeofPointer) &&
    off % dm.sizeofPointer == 0
  | .stf off _ _ => inFrame S off (dm.sizeofPointer) && off % dm.sizeofPointer == 0
  | .copy dst src n _ _ =>
    (match dst, src with
      | .slot _, _ | _, .slot _ | .mem .., .mem .. => false
      | .buf a, .buf b | .frame a, .frame b => apart a b n
      | _, _ => true) &&
    (match dst with | .frame off => inFrame S off n | _ => true) &&
    (match src with | .frame off => inFrame S off n | _ => true) &&
    inBuf B dst n && inBuf B src n && evenPlace dst && evenPlace src
  | _ => true

/-- A function the translation supports, with a frame of at most `F`
bytes, a multiple of 16, as the stack pointer must be (RISC-V ELF psABI,
"Integer Calling Convention"): its entry takes the frame, and the frame is open from there to the
releases, each followed by a `ret`, which nothing else reaches; no node
goes back to the entry. -/
def funOk (X : Nat) (dm : DataModel) (B F : Nat) (g : Graph) : Bool :=
  match frameOf g with
  | none => false
  | some S =>
    (dm.sizeofPointer : Int) ≤ S && S ≤ F && S % 16 == 0 &&
    (List.range g.code.size).all fun n =>
      match g.code[n]? with
      | none => true
      | some i =>
        instrOk X dm B S (n == g.entry) i &&
        (succs i).all fun s =>
          s != g.entry && s < g.code.size &&
          (match g.code[s]? with
            | some j => isRet j == (n != g.entry && isRelease S i)
            | none => false)

/-- Check every function of a program for target `t`, with the buffers'
first `B` bytes in use and frames of at most `frame f` bytes. -/
def check (t : safecc.Target) (prog : Stk.Program) (B : Nat) (frame : Ident → Nat) :
    Except String Unit :=
  match prog.funs.find? fun f => !funOk t.xlen t.dataModel B (frame f.name) f.body with
  | some f => .error s!"emit: {f.name} has a frame or registers the pass does not support"
  | none => .ok ()

/-! ## Layout and linking -/

/-- The order in which a function's nodes are laid: `ord` lists the nodes,
`pos` gives each node's place in the list. -/
structure Order where
  ord : Array Node
  pos : Array Nat

/-- The place of node `n`. -/
def Order.posOf (o : Order) (n : Nat) : Nat := o.pos.getD n 0

/-- Whether node `n` lies at its place. -/
def Order.placed (o : Order) (n : Nat) : Bool := o.ord[o.posOf n]? == some n

/-- Nodes in the order a depth-first walk from the nodes of `work` first
meets them, without the nodes already `seen` and those without code. A
node's first successor follows it at once, unless it was met before. -/
def trace (g : Graph) : Nat → List Node → Array Bool → Array Node → Array Node
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, n :: work, seen, acc =>
    if seen.getD n true then trace g fuel work seen acc
    else
      match g.code.getD n .unreachable with
      | .unreachable => trace g fuel work (seen.setIfInBounds n true) acc
      | i => trace g fuel (succs i ++ work) (seen.setIfInBounds n true) (acc.push n)

/-- The order of a function's nodes: depth first from the entry, so that
a node is followed by its successor where that is still free; then the
nodes the entry does not reach. The walk meets every node with code: each
step takes a node off the work list, which holds every node at the start
and gets a node's successors once. No proof looks into the order
(`fallsTo` and `covers` check what they use), so it does not unfold. -/
@[irreducible] def orderOf (g : Graph) : Order :=
  let n := g.code.size
  let fuel := n + 2 + (g.code.toList.map fun i => (succs i).length).sum
  let ord := trace g fuel (g.entry :: (List.range n).reverse) (Array.replicate n false) #[]
  { ord, pos := ord.zipIdx.foldl (fun p (m, k) => p.setIfInBounds m k) (Array.replicate n 0) }

/-- Whether node `s` lies next after node `n` in the code. -/
def fallsTo (o : Order) (n s : Nat) : Bool := o.placed n && o.posOf s == o.posOf n + 1

/-- The items of each node of a function that jumps as `far` says. -/
def itemsWith (X W : Nat) (E : Env) (f : Stk.FunDef) (far : Bool) : Array (List Item) :=
  let o := orderOf f.body
  f.body.code.mapIdx fun n i => trInstr X E W f.ret far (fallsTo o n) i

/-- Whether a function's code, with one instruction to a jump, may be
longer than a `jal` reaches (1 MiB, the RISC-V Unprivileged
specification, "Unconditional Jumps"). -/
def isFar (X W : Nat) (E : Env) (f : Stk.FunDef) : Bool :=
  decide (2 ^ 20 ≤ 4 * ((itemsWith X W E f false).toList.map List.length).sum)

/-- The items of each node of a function. -/
def items (X W : Nat) (E : Env) (f : Stk.FunDef) : Array (List Item) :=
  itemsWith X W E f (isFar X W E f)

/-- The lengths of the nodes' code, in the order they are laid. -/
def lens (o : Order) (its : Array (List Item)) : List Nat :=
  o.ord.toList.map fun m => (its.getD m []).length

/-- The offset of the `k`th node laid from the function's start. -/
def segOff (o : Order) (its : Array (List Item)) (k : Nat) : Nat := 4 * ((lens o its).take k).sum

/-- The offset of node `n` from the function's start. -/
def nodeOff (o : Order) (its : Array (List Item)) (n : Nat) : Nat := segOff o its (o.posOf n)

/-- Whether every node with code lies at its place in the order. -/
def covers (o : Order) (its : Array (List Item)) : Bool :=
  (List.range its.size).all fun n => (its.getD n []).isEmpty || o.placed n

/-- A function's code from address `b`: its nodes in order. -/
def code (o : Order) (its : Array (List Item)) (b : Nat) : List Instr :=
  let L : Node → Nat := fun n => b + nodeOff o its n
  (List.range o.ord.size).flatMap fun k =>
    ((its.getD (o.ord.getD k 0) []).zipIdx).map fun (it, j) => it L (b + segOff o its k + 4 * j)

/-- The running sums of a list from `acc`: before each element, and at the
end. -/
def sumsFrom : List Nat → Nat → List Nat
  | [], acc => [acc]
  | a :: l, acc => acc :: sumsFrom l (acc + a)

theorem sumsFrom_getD (l : List Nat) (acc n : Nat) :
    (sumsFrom l acc)[n]?.getD (acc + l.sum) = acc + (l.take n).sum := by
  induction l generalizing acc n with
  | nil => cases n <;> simp [sumsFrom]
  | cons a l ih =>
    cases n with
    | zero => simp [sumsFrom]
    | succ m =>
      have := ih (acc + a) m
      simp only [sumsFrom, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons] at this ⊢
      rw [← Nat.add_assoc, this, Nat.add_assoc]

/-- `code` with the offsets of the nodes computed once, for the compiled
compiler: `code` itself takes time quadratic in the number of nodes. -/
def codeFast (o : Order) (its : Array (List Item)) (b : Nat) : List Instr :=
  let ls := lens o its
  let sums := (sumsFrom ls 0).toArray
  let total := ls.sum
  let seg : Nat → Nat := fun k => 4 * sums[k]?.getD total
  let L : Node → Nat := fun n => b + seg (o.posOf n)
  (List.range o.ord.size).flatMap fun k =>
    ((its.getD (o.ord.getD k 0) []).zipIdx).map fun (it, j) => it L (b + seg k + 4 * j)

@[csimp] theorem code_eq_codeFast : @code = @codeFast := by
  funext o its b
  have hS : ∀ k, segOff o its k =
      4 * ((sumsFrom (lens o its) 0).toArray)[k]?.getD (lens o its).sum := by
    intro k
    have := sumsFrom_getD (lens o its) 0 k
    simp only [Nat.zero_add] at this
    simp only [segOff, List.getElem?_toArray, this]
  simp only [code, codeFast, nodeOff, hS]

/-- A trampoline at `p` to code at `c`: `auipc t4` with the upper bits of
the distance, `jalr x0` with the lower. -/
def trampoline (p c : Nat) : List (Nat × Instr) :=
  let d : Int := (c : Int) - p
  let lo := Int.bmod d 4096
  [(p, .auipc t4 ((d - lo) / 4096)), (p + 4, .jalr zero t4 lo)]

/-- Lay out functions from address `b`, the function of allocation `id`
with its trampoline at `base id`: the text, the trampolines, and for each
function its address and that of its entry node. -/
def layout (X W : Nat) (E : Env) (base : Nat → Option Nat) :
    Nat → List (Nat × Stk.FunDef) →
      Except String (List Instr × List (Nat × Instr) × List (Nat × Nat))
  | _, [] => .ok ([], [], [])
  | b, (id, f) :: fs => do
    let its := items X W E f
    let o := orderOf f.body
    let some p := base id | .error s!"emit: no address for {f.name}"
    if !covers o its then .error s!"emit: a node of {f.name} has no place"
    else
      let (text, tr, en) ← layout X W E base (b + 4 * (code o its b).length) fs
      return (code o its b ++ text, trampoline p (b + nodeOff o its f.body.entry) ++ tr,
        (p, b + nodeOff o its f.body.entry) :: en)

/-- Linked code: the trampolines from `CB`, and above them the text from
`TB`, one instruction every 4 bytes. -/
structure Linked where
  TB : Nat
  text : List Instr
  tramps : List (Nat × Instr)
  /-- The address `main` returns to, where the machine stops. -/
  halt : Nat := 0
  /-- Where the code starts, with the trampolines. -/
  CB : Nat := 0
  /-- For each function its address, where its trampoline lies, and the
  address of its entry node, where the trampoline and the calls by its
  name go. -/
  entries : List (Nat × Nat) := []
  /-- Whether these calls take two instructions (`callTo`). -/
  farCall : Bool := false

/-- Where the text starts, above the trampolines of `n` functions, which
lie from `CB`, 16 bytes apart (`Placement.stack`). -/
def textBase (CB n : Nat) : Nat := CB + 16 * n

/-- The instruction at address `a`. -/
def Linked.code (c : Linked) (a : Nat) : Option Instr :=
  if c.TB ≤ a then (if (a - c.TB) % 4 = 0 then c.text[(a - c.TB) / 4]? else none)
  else c.tramps.lookup a

/-- The read-only bytes of linked code: the 4 bytes of each instruction. -/
def Linked.rom (c : Linked) (a : Nat) : Bool := (c.code (a / 4 * 4)).isSome

/-- The machine that runs linked code `c` in context `ctx`: it stops where
`main` returns to (`Linked.halt`), the code is read-only, and the
addresses `vacant` have no memory (by default none). -/
def Linked.cfg (t : safecc.Target) (ctx : Ctx Graph) (c : Linked)
    (vacant : Nat → Bool := fun _ => false) : Rv.Config :=
  { xlen := t.xlen, code := c.code, platform := ctx.platform, halt := c.halt, rom := c.rom, vacant }

/-- The environment of start-up's context `ctx` for target `t`, in a
program whose functions have the entry nodes `entries`. -/
def envWith (t : safecc.Target) (ctx : Ctx Graph) (entries : List (Nat × Nat)) (farCall : Bool) :
    Env :=
  { dm := t.dataModel,
    glob := fun x => ((ctx.globals.lookup x).map (·.addr)).getD 0,
    fn := fun f => ((ctx.funPtrs.lookup f).map (·.addr)).getD 0,
    room := ctx.platform.frameRoom
    halt := ctx.platform.halt
    entry := fun a => (entries.lookup a).getD 0
    farCall }

/-- `envWith` with hash tables, for the compiled compiler: every call and
every use of a global object looks up an address. -/
def envWithFast (t : safecc.Target) (ctx : Ctx Graph) (entries : List (Nat × Nat))
    (farCall : Bool) : Env :=
  let globs := table ctx.globals
  let funs := table ctx.funPtrs
  let ens := table entries
  { dm := t.dataModel,
    glob := fun x => ((globs[x]?).map (·.addr)).getD 0,
    fn := fun f => ((funs[f]?).map (·.addr)).getD 0,
    room := ctx.platform.frameRoom
    halt := ctx.platform.halt
    entry := fun a => (ens[a]?).getD 0
    farCall }

@[csimp] theorem envWith_eq_fast : @envWith = @envWithFast := by
  funext t ctx entries farCall
  simp only [envWith, envWithFast, table_get]

/-- The environment of start-up's context `ctx` for target `t` and the
linked code `c`. -/
abbrev envOf (t : safecc.Target) (ctx : Ctx Graph) (c : Linked) : Env :=
  envWith t ctx c.entries c.farCall

/-- The entry nodes of the functions, and whether the code is too long for
the calls to reach them with one `jal` (1 MiB, the RISC-V Unprivileged
specification, "Unconditional Jumps"). The lengths of the code do not
depend on any address, so a first layout gives them. `linkWith` checks
that the entries are right. -/
def entriesOf (t : safecc.Target) (ctx : Ctx Graph) (base : Nat → Option Nat) (CB : Nat) :
    Except String (List (Nat × Nat) × Bool) := do
  let lay (far : Bool) := layout t.xlen t.dataModel.sizeofPointer (envWith t ctx [] far) base
    (textBase CB ctx.funcs.length) ctx.funcs
  let (text, _, en) ← lay false
  if 4 * text.length < 2 ^ 20 then return (en, false)
  let (_, _, en) ← lay true
  return (en, true)

/-- The machine code of a program, given start-up's context `ctx`, the
base of each function's allocation (`base`), and the base `CB` of the
code: each function's trampoline at its address, from `CB`, and its body,
one after another from the text base above them (`textBase`). Fails if
an instruction cannot be encoded (`Rv.Instr.valid`); if a trampoline is
not between `CB` and the text, is at 0, is not at a multiple of 4 or
shares an address with another;
or if the text leaves the address space or does not start at a multiple
of 4; or if `halt`, the address `main` returns to, is not the platform's
end of the program (`Platform.halt`), where an `exit` goes; or if the
functions' entry nodes are not where `entries` says. -/
def linkWith (t : safecc.Target) (ctx : Ctx Graph) (base : Nat → Option Nat) (CB halt : Nat)
    (entries : List (Nat × Nat)) (farCall : Bool) : Except String Linked :=
  let TB := textBase CB ctx.funcs.length
  match layout t.xlen t.dataModel.sizeofPointer (envWith t ctx entries farCall) base TB ctx.funcs with
  | .error e => .error e
  | .ok (text, tramps, en) =>
    if text.any (fun i => !i.valid t.xlen) || tramps.any (fun (_, i) => !i.valid t.xlen) then
      .error "emit: an immediate does not fit its instruction"
    else if !(tramps.all fun (a, _) => 0 < a && a % 4 == 0 && CB ≤ a && a + 4 < TB) ||
        !(tramps.map (·.1)).Nodup then
      .error "emit: the trampolines overlap or are misaligned"
    else if 2 ^ t.xlen ≤ TB + 4 * text.length || TB % 4 != 0 then
      .error "emit: the text leaves the address space or is not aligned"
    else if halt != ctx.platform.halt then
      .error "emit: main's return address is not the platform's end of the program"
    else if en != entries || !(entries.map (·.1)).Nodup then
      .error "emit: a function is not where its calls go"
    else .ok { TB, text, tramps, halt, CB, entries, farCall }

/-- `linkWith` for the compiled compiler: the addresses go to hash sets. -/
def linkWithFast (t : safecc.Target) (ctx : Ctx Graph) (base : Nat → Option Nat) (CB halt : Nat)
    (entries : List (Nat × Nat)) (farCall : Bool) : Except String Linked :=
  let TB := textBase CB ctx.funcs.length
  match layout t.xlen t.dataModel.sizeofPointer (envWith t ctx entries farCall) base TB ctx.funcs with
  | .error e => .error e
  | .ok (text, tramps, en) =>
    if text.any (fun i => !i.valid t.xlen) || tramps.any (fun (_, i) => !i.valid t.xlen) then
      .error "emit: an immediate does not fit its instruction"
    else if !(tramps.all fun (a, _) => 0 < a && a % 4 == 0 && CB ≤ a && a + 4 < TB) ||
        !distinct (tramps.map (·.1)) then
      .error "emit: the trampolines overlap or are misaligned"
    else if 2 ^ t.xlen ≤ TB + 4 * text.length || TB % 4 != 0 then
      .error "emit: the text leaves the address space or is not aligned"
    else if halt != ctx.platform.halt then
      .error "emit: main's return address is not the platform's end of the program"
    else if en != entries || !distinct (entries.map (·.1)) then
      .error "emit: a function is not where its calls go"
    else .ok { TB, text, tramps, halt, CB, entries, farCall }

@[csimp] theorem linkWith_eq_fast : @linkWith = @linkWithFast := by
  funext t ctx base CB halt entries farCall
  simp only [linkWith, linkWithFast, distinct_eq]

/-- The machine code of a program (`linkWith`), with the functions' entry
nodes as a first layout gives them (`entriesOf`). -/
def link (t : safecc.Target) (ctx : Ctx Graph) (base : Nat → Option Nat) (CB : Nat)
    (halt : Nat := 0) : Except String Linked := do
  let (en, far) ← entriesOf t ctx base CB
  linkWith t ctx base CB halt en far

/-- The linked code as assembly text: the text from `TB`, then each
trampoline at its address. -/
def Linked.listing (c : Linked) : String :=
  "\t.text\n" ++ String.join (c.text.map fun i => s!"\t{i.toAsm}\n") ++
    String.join (c.tramps.map fun (a, i) => s!"\t# at {a}\n\t{i.toAsm}\n")

/-- Each function's 8 bytes from its address, where its trampoline lies,
are between `CB`, where the code starts, and the text. -/
def funsHigh (ctx : Ctx Graph) (CB : Nat) : Bool :=
  ctx.funPtrs.all fun (_, p) =>
    CB ≤ p.addr && p.addr + 8 ≤ textBase CB ctx.funcs.length

/-- `funsHigh` with the end computed once. -/
def funsHighFast (ctx : Ctx Graph) (CB : Nat) : Bool :=
  let e := textBase CB ctx.funcs.length
  ctx.funPtrs.all fun (_, p) => CB ≤ p.addr && p.addr + 8 ≤ e

@[csimp] theorem funsHigh_eq_fast : @funsHigh = @funsHighFast := rfl

/-- Check, start up and link a program the frames pass produced, with the
stack below `top`, the buffers' first `B` bytes in use and the code from
`CB`: start-up's context, memory and pointer to `main`, and the code.
`main` returns to `halt` (by default 0). Fails if a function's trampoline
would not lie at the start of the code (`funsHigh`), if the stack pointer
starts in the first page or below the platform's floor, where no object
lies (`Mem.fits`), or if `halt` is not a multiple of 4 below them: the
proof uses that `main`'s return address lies below all the code. -/
def linkProgram (t : safecc.Target) (prog : Stk.Program) (top B CB : Nat)
    (pf : safecc.C.Platform) (halt : Nat := 0) :
    Except String (Ctx Graph × safecc.C.Mem × safecc.C.Pointer × Linked) := do
  match check t prog B pf.frame with
  | .error e => throw e
  | .ok () => pure ()
  let (ctx, m, mainPtr) ← match safecc.C.startProgram t prog (Stk.stackPlatform pf top) with
    | .ok r => pure r
    | .error e => throw s!"start-up: {repr e}"
  if !funsHigh ctx CB then
    throw "emit: a function's address is not at the start of the code"
  if safecc.C.Placement.sp top m.slots < max 4096 pf.floor then
    throw "emit: the stack starts in the first page or below the platform's memory"
  if halt % 4 != 0 || max 4096 pf.floor ≤ halt then
    throw "emit: main's return address is misaligned or not below the platform's memory"
  let base : Nat → Option Nat := fun id => m.slots[id]?.map (·.base)
  let c ← link t ctx base CB halt
  return (ctx, m, mainPtr, c)

/-- `linkProgram` for the compiled compiler: with start-up as
`safecc.C.startupStack` does it, and the slots in an array. -/
def linkProgramFast (t : safecc.Target) (prog : Stk.Program) (top B CB : Nat)
    (pf : safecc.C.Platform) (halt : Nat := 0) :
    Except String (Ctx Graph × safecc.C.Mem × safecc.C.Pointer × Linked) := do
  match check t prog B pf.frame with
  | .error e => throw e
  | .ok () => pure ()
  let (ctx, m, mainPtr) ← match safecc.C.startProgramStack t prog pf top with
    | .ok r => pure r
    | .error e => throw s!"start-up: {repr e}"
  if !funsHigh ctx CB then
    throw "emit: a function's address is not at the start of the code"
  if safecc.C.Placement.sp top m.slots < max 4096 pf.floor then
    throw "emit: the stack starts in the first page or below the platform's memory"
  if halt % 4 != 0 || max 4096 pf.floor ≤ halt then
    throw "emit: main's return address is misaligned or not below the platform's memory"
  let slots := m.slots.toArray
  let base : Nat → Option Nat := fun id => slots[id]?.map (·.base)
  let c ← link t ctx base CB halt
  return (ctx, m, mainPtr, c)

@[csimp] theorem linkProgram_eq_fast : @linkProgram = @linkProgramFast := by
  funext t prog top B CB pf halt
  simp only [linkProgram, linkProgramFast, Stk.startProgram_eq_stack,
    List.getElem?_toArray]

/-- The machine at start-up: at `pc`, `main`'s address, with the stack
pointer, `gp` and `tp` as on the stack-pointer machine (`Stk.runProgram`),
`main`'s return address in `ra`, the other registers 0, the memory
start-up `m` left with the code `c` loaded, and no events (§5.1.2). -/
def initState (m : safecc.C.Mem) (c : Linked) (top FB pc : Nat) : Rv.State :=
  { pc
    regs := fun r =>
      if r = reg Stk.sp then safecc.C.Placement.sp top m.slots
      else if r = reg Stk.gp then top
      else if r = reg Stk.tp then FB
      else if r = ra then c.halt
      else 0
    mem := Rv.loadCode c.code (Stk.initMem m (safecc.C.Placement.sp top m.slots)).bytes
    events := [] }

/-- The start-up code that calls `main` at `pc`: clear every register, set
the stack pointer, `gp` and `tp`, and call `main` through `ra`. It brings
the machine from any registers to those of `initState`, with the address
after it as `main`'s return address (`EmitProof.start_run`).

The psABI leaves the registers at the entry of a program unspecified but
for `sp`; on hardware their reset values are too (Privileged ISA,
"Reset"). The proof of the code assumes that a register without a value
holds 0, so the start-up code makes it so. -/
def startInstrs (X : Nat) (sp gp tp pc : Nat) : List Instr :=
  (List.range 31).map (fun k => Instr.opimm .addi (reg (k + 1)) zero 0) ++
    li X (reg Stk.sp) sp ++ li X (reg Stk.gp) gp ++ li X (reg Stk.tp) tp ++ li X ra pc ++
    [.jalr ra ra 0]

/-- The start-up code of a linked program with start-up memory `m`, the
objects below `top`, the frames from `FB` and `main` at `pc`. -/
def startOf (t : safecc.Target) (m : safecc.C.Mem) (top FB pc : Nat) : List Instr :=
  startInstrs t.xlen (safecc.C.Placement.sp top m.slots) top FB pc

/-- The machine that runs linked code `c` after the start-up code `is`,
which ends where `main` returns to (`Linked.halt`): the machine of
`Linked.cfg` with the start-up code as more read-only code. -/
def Linked.startCfg (t : safecc.Target) (ctx : Ctx Graph) (c : Linked) (is : List Instr)
    (vacant : Nat → Bool := fun _ => false) : Rv.Config :=
  Rv.withCode (c.cfg t ctx vacant) (c.halt - 4 * is.length) is

/-- The exit code, where `main` returns to: the call of Linux's `exit`
with `main`'s result, which is in `a0`, as its argument (C17 §5.1.2.2.3: a
return from `main` is a call of `exit` with the value returned; Linux's
convention for RISC-V: the system call's number in `a7`, here 93, and
`ecall`). -/
def exitInstrs : List Instr := [.opimm .addi Rv.sysReg 0 Rv.sysExit, .ecall]

/-- The machine of `Linked.startCfg` with the exit code where `main`
returns to (`Linked.halt`), as more read-only code. In an execution
environment with `exit` (`Rv.eflts`) it ends at the exit code's `ecall`. -/
def Linked.exitCfg (t : safecc.Target) (ctx : Ctx Graph) (c : Linked) (is : List Instr)
    (vacant : Nat → Bool := fun _ => false) : Rv.Config :=
  Rv.withCode (c.startCfg t ctx is vacant) c.halt exitInstrs

/-- Run `int main(void)` of a program the frames pass produced, as in
`Stk.runProgram` with the stack below `top`, the buffers' first `B` bytes
in use and the frames from `FB`, as RISC-V code from `TB`, on the machine that fetches
the code from memory (`Rv.flts`), where the addresses `vacant` have no
memory: the exit status and the device trace, or why it did not run. -/
def runProgram (t : safecc.Target) (prog : Stk.Program) (top B FB TB : Nat) (steps : Nat)
    (pf : safecc.C.Platform) (vacant : Nat → Bool := fun _ => false) :
    Except String (Int × List safecc.C.Event) := do
  let (ctx, m, mainPtr, c) ← linkProgram t prog top B TB pf
  match Rv.frun (c.cfg t ctx vacant) steps (initState m c top FB mainPtr.addr) with
  | .ok s => if s.pc = c.halt then return (Rv.exitStatus s, s.events.reverse) else throw "out of fuel"
  | .error e => throw s!"{repr e}"

/-- Link a program as `linkProgram` does, with `main` returning to `halt`,
and give its start-up code, which ends at `halt`. Fails if the start-up
code does not fit below `halt` or has an immediate that does not fit. -/
def linkStart (t : safecc.Target) (prog : Stk.Program) (top B FB TB : Nat)
    (pf : safecc.C.Platform) (halt : Nat) :
    Except String (Ctx Graph × safecc.C.Mem × safecc.C.Pointer × Linked × List Instr) := do
  let (ctx, m, mainPtr, c) ← linkProgram t prog top B TB pf halt
  let is := startOf t m top FB mainPtr.addr
  if halt < 4 * is.length then
    throw "emit: no room for the start-up code below main's return address"
  if is.any (fun i => !i.valid t.xlen) then
    throw "emit: an immediate of the start-up code does not fit its instruction"
  return (ctx, m, mainPtr, c, is)

/-- The machine where a platform starts it: at the start-up code `is`,
with the registers `regs`, the memory of `initState` with the start-up
code loaded as well, and no events. -/
def startState (t : safecc.Target) (ctx : Ctx Graph) (m : safecc.C.Mem) (c : Linked)
    (is : List Instr) (top : Nat) (regs : Reg → Nat) : Rv.State :=
  { pc := c.halt - 4 * is.length
    regs
    mem := Rv.loadCode (c.startCfg t ctx is).code
      (Stk.initMem m (safecc.C.Placement.sp top m.slots)).bytes
    events := [] }

/-- `runProgram` from the start-up code, which ends at `halt`, with the
registers `regs` at the start: the machine runs the start-up code, then
`main`, and stops at `halt`. -/
def runStart (t : safecc.Target) (prog : Stk.Program) (top B FB TB : Nat) (steps : Nat)
    (pf : safecc.C.Platform) (halt : Nat) (vacant : Nat → Bool := fun _ => false)
    (regs : Reg → Nat := fun _ => 0) : Except String (Int × List safecc.C.Event) := do
  let (ctx, m, _, c, is) ← linkStart t prog top B FB TB pf halt
  match Rv.frun (c.startCfg t ctx is vacant) steps (startState t ctx m c is top regs) with
  | .ok s =>
    if s.pc = c.halt then return (Rv.exitStatus s, s.events.reverse) else throw "out of fuel"
  | .error e => throw s!"{repr e}"

end safecc.Compiler.Emit
