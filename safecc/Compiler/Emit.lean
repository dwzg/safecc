-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Frame
import safecc.Rv.Exec
import safecc.Rv.Print

/-!
# Pass 10: emitting RISC-V instructions

The stack-pointer language after pass 9 (`safecc.Compiler.Frame`) becomes
RISC-V code for the machine model `safecc.Rv`
(`docs/planning/04-compiler.md`, "Pass 10").

* **Nodes.** Each node becomes a short sequence of instructions, which
  ends by jumping to its successor. A function's sequences lie one after
  another in the text region; their lengths do not depend on any address,
  so the layout comes first and the jumps are resolved after it.
* **Registers.** Stack-pointer registers are machine registers. `t4`
  (`x29`) is the pass's scratch register, and `ra` (`x1`) the link
  register; the program names neither, nor `x0` (`check`).
* **Return addresses.** The prologue's increment of `tp` by the frame size
  `S` is followed by a store of `ra` in the frame's top word, `-W(tp)`;
  the decrement before a `ret` is preceded by its load. `check` makes sure
  that the frame is open (`tp` at its end) exactly between them, and that
  no frame access reaches the word.
* **Function addresses.** A function's address (its one-byte allocation,
  §6.3.2.1p4) holds a *trampoline*, `auipc t4` and `jalr x0`, to its code:
  a call is `jalr ra, 0(f)`.
* **Linking** (`link`) resolves the addresses of objects and functions from
  start-up, places the code from the text base `TB`, and refuses an
  instruction its immediates do not fit (`Rv.Instr.valid`), such as a
  jump too far. The proof then needs no range argument.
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

/-- Jump to node `s`. -/
def jmp (s : Node) : Item := fun L a => .jal zero ((L s : Int) - a)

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

/-- `d := a o imm`: one instruction when the immediate fits it, else the
immediate in `t4` first. -/
def aluImm (o : AluOp) (d a : Reg) (imm : Int) : List Instr :=
  match iop X o imm with
  | some io => if Rv.fits 12 imm || io = .slli || io = .srli || io = .srai
      then [.opimm io d a imm]
      else li X t4 (Sel.ofInt X imm) ++ [.op (rop o) d a t4]
  | none => li X t4 (Sel.ofInt X imm) ++ [.op (rop o) d a t4]

/-- The low `w` bits of `a`, sign- or zero-extended, in `d`. -/
def extend (d a : Reg) (signed : Bool) (w : Nat) : List Instr :=
  if w = 0 then [.opimm .addi d zero 0]
  else if X ≤ w then [.opimm .addi d a 0]
  else [.opimm .slli d a (X - w : Nat), .opimm (if signed then .srai else .srli) d d (X - w : Nat)]

/-- `rd := op(rs + off)`: one instruction when the offset fits, else the
address in `t4` first. -/
def withOff (rs : Reg) (off : Int) (k : Reg → Int → Instr) : List Instr :=
  if Rv.fits 12 off then [k rs off]
  else li X t4 (Sel.ofInt X off) ++ [.op .add t4 t4 rs, k t4 0]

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

/-- The load of a volatile integer of kind `k` (`Raw.volatileLoad`). -/
def vldOp (dm : DataModel) (k : IntKind) : Option LdOp := ldOp X dm (.int k)

/-- The word load and store, for the frames. -/
def ldw : LdOp := if X = 32 then .lw else .ld
def stw : StOp := if X = 32 then .sw else .sd

/-- What the translation needs of the program and of start-up: the data
model, the address of each static object and function, and each
function's return type. -/
structure Env where
  dm : DataModel
  glob : Ident → Nat
  fn : Ident → Nat

variable (E : Env)

/-- The instructions of an operation other than a call. -/
def trOp : Op → List Instr
  | .li d n => li X (reg d) n
  | .mv d a | .toInt d a | .toPtr d a => [.opimm .addi (reg d) (reg a) 0]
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
    | some o => withOff X (reg a) off fun r i => .store o r (reg b) i
    | none => []
  | .vload d k a =>
    match vldOp X E.dm k with
    | some o => [.load o (reg d) (reg a) 0]
    | none => []
  | .vstore k a b =>
    match stOp X E.dm (.int k) with
    | some o => [.store o (reg a) (reg b) 0]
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

/-- Copy `n` bytes, one at a time through `t4`; `ra` holds an address
whose offset does not fit. -/
def copyBytes (dst src : Place) (n : Nat) : List Instr :=
  (List.range n).flatMap fun (j : Nat) =>
    let i : Int := j
    let (bs, os) := base src
    let (bd, od) := base dst
    (if Rv.fits 12 (os + i) then [.load .lbu t4 bs (os + i)]
      else li X ra (Sel.ofInt X (os + i)) ++ [.op .add ra ra bs, .load .lbu t4 ra 0]) ++
    (if Rv.fits 12 (od + i) then [.store .sb bd t4 (od + i)]
      else li X ra (Sel.ofInt X (od + i)) ++ [.op .add ra ra bd, .store .sb ra t4 0])

/-- The value a function returns, in `a0` (`Raw.leaveFun`): converted to
its return type, or `0` for `main` without one. -/
def retVal (ret : CType) (isMain : Bool) : Option Nat → List Instr
  | some t =>
    match ret with
    | .int .bool => [.op .sltu a0 zero (reg t)]
    | .int k => extend X a0 (reg t) (E.dm.isSigned k) (E.dm.width k)
    | _ => [.opimm .addi a0 (reg t) 0]
  | none => if ret == .void then [] else if isMain then [.opimm .addi a0 zero 0] else []

/-- The instructions of a node of a function returning `ret`, with words of
`W` bytes. -/
def trInstr (W : Nat) (ret : CType) (isMain : Bool) : Stk.Instr → List Item
  | .jump n s => (addSp X n).map fixed ++ [jmp s]
  | .alloc n s => (addSp X (-(n : Int))).map fixed ++ [jmp s]
  | .op (.call _ _ f _) s => [fixed (.jalr ra (reg f) 0), jmp s]
  | .op (.alui .add d a k) s =>
    if d = Stk.tp then
      if 0 ≤ k then
        (aluImm X .add (reg d) (reg a) k).map fixed ++
          [fixed (.store (stw X) (reg Stk.tp) ra (-(W : Int))), jmp s]
      else
        fixed (.load (ldw X) ra (reg Stk.tp) (-(W : Int))) ::
          (aluImm X .add (reg d) (reg a) k).map fixed ++ [jmp s]
    else (aluImm X .add (reg d) (reg a) k).map fixed ++ [jmp s]
  | .op o s => (trOp X E o).map fixed ++ [jmp s]
  | .cond t s1 s2 => [fixed (.branch .beq (reg t) zero 8), jmp s1, jmp s2]
  | .jumpTable t cases dflt =>
    (cases.flatMap fun (k, s) =>
      (li X t4 k).map fixed ++ [fixed (.branch .bne (reg t) t4 8), jmp s]) ++ [jmp dflt]
  | .ret n t => (addSp X n ++ retVal X E ret isMain t).map fixed ++ [fixed (.jalr zero ra 0)]
  | .copy dst src n s => (copyBytes X dst src n).map fixed ++ [jmp s]
  | .ldf d off s => (withOff X (reg Stk.tp) off fun r i => .load (ldw X) (reg d) r i).map fixed ++
      [jmp s]
  | .stf off a s => (withOff X (reg Stk.tp) off fun r i => .store (stw X) r (reg a) i).map fixed ++
      [jmp s]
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
  | .jump _ s | .alloc _ s | .op _ s | .copy _ _ _ s | .ldf _ _ s | .stf _ _ s => [s]
  | .cond _ s1 s2 => [s1, s2]
  | .jumpTable _ cases dflt => dflt :: cases.map (·.2)
  | .ret .. | .unreachable => []

/-- The registers an instruction names. -/
def regs : Stk.Instr → List Nat
  | .jump .. | .alloc .. | .unreachable => []
  | .op o _ => Allocate.Op.uses o ++ o.dest.toList
  | .cond t .. | .jumpTable t .. => [t]
  | .ret _ t => t.toList
  | .copy dst src .. =>
    (match dst with | .mem t _ => [t] | _ => []) ++ (match src with | .mem t _ => [t] | _ => [])
  | .ldf d .. => [d]
  | .stf _ a _ => [a]

/-- Whether `[off, off + n)` lies in the frame below its top word: within
`[-S, -W)` from `tp`. -/
def inFrame (W : Nat) (S off : Int) (n : Nat) : Bool := -S ≤ off && off + n + W ≤ 0

/-- Two ranges of `n` bytes at offsets `a` and `b` of one base are equal or
apart. -/
def apart (a b : Int) (n : Nat) : Bool := a == b || a + n ≤ b || b + n ≤ a

/-- What the translation of an instruction relies on, in a function whose
frame takes `S` bytes: the program names no register of the pass and no
slot; only the prologue and the releases write `tp`; frame accesses stay
below the frame's top word; a copy is between places that are equal or
apart, never two objects; loads and stores are of words. -/
def instrOk (X W : Nat) (dm : DataModel) (S : Int) (i : Stk.Instr) : Bool :=
  (regs i).all (fun l => l < 32 && !owned l) &&
  match i with
  | .op o _ =>
    (match o with
      | .alui .add d a k => d != Stk.tp || (a == Stk.tp && (k == S || k == -S))
      | .load _ t _ _ => (ldOp X dm t).isSome
      | .store t _ _ _ => (stOp X dm t).isSome
      | .vload _ k _ => (vldOp X dm k).isSome
      | .vstore k _ _ => (stOp X dm (.int k)).isSome
      | _ => o.dest != some Stk.tp)
  | .ldf d off _ => d != Stk.tp && inFrame W S off W
  | .stf off _ _ => inFrame W S off W
  | .copy dst src n _ =>
    (match dst, src with
      | .slot _, _ | _, .slot _ | .mem .., .mem .. => false
      | .buf a, .buf b | .frame a, .frame b => apart a b n
      | _, _ => true) &&
    (match dst with | .frame off => inFrame W S off n | _ => true) &&
    (match src with | .frame off => inFrame W S off n | _ => true)
  | _ => true

/-- A function the translation supports: its entry takes the frame, and
the frame is open from there to the releases, each followed by a `ret`,
which nothing else reaches; no node goes back to the entry. -/
def funOk (X W : Nat) (dm : DataModel) (g : Graph) : Bool :=
  match frameOf g with
  | none => false
  | some S =>
    (W : Int) ≤ S &&
    (List.range g.code.size).all fun n =>
      match g.code[n]? with
      | none => true
      | some i =>
        instrOk X W dm S i &&
        (succs i).all fun s =>
          s != g.entry && s < g.code.size &&
          (match g.code[s]? with
            | some j => isRet j == (n != g.entry && isRelease S i)
            | none => false)

/-- Check every function of a program for target `t`. -/
def check (t : safecc.Target) (prog : Stk.Program) : Except String Unit :=
  match prog.funs.find? fun f =>
    !funOk t.xlen t.dataModel.sizeofPointer t.dataModel f.body with
  | some f => .error s!"emit: {f.name} has a frame or registers the pass does not support"
  | none => .ok ()

/-! ## Layout and linking -/

/-- The items of each node of a function. -/
def items (X W : Nat) (E : Env) (f : Stk.FunDef) (isMain : Bool) : Array (List Item) :=
  f.body.code.map (trInstr X E W f.ret isMain)

/-- The offset of each node from the function's start, and the function's
length in bytes. -/
def offsets (its : Array (List Item)) : Array Nat × Nat :=
  its.foldl (fun (acc, a) l => (acc.push a, a + 4 * l.length)) (#[], 0)

/-- A function's code from address `b`, in order. -/
def code (its : Array (List Item)) (b : Nat) : List Instr :=
  let offs := (offsets its).1
  let L : Node → Nat := fun n => b + offs.getD n 0
  (List.range its.size).flatMap fun n =>
    let a := L n
    ((its.getD n []).zipIdx).map fun (it, j) => it L (a + 4 * j)

/-- A trampoline at `p` to code at `c`: `auipc t4` with the upper bits of
the distance, `jalr x0` with the lower. -/
def trampoline (p c : Nat) : List (Nat × Instr) :=
  let d : Int := (c : Int) - p
  let lo := Int.bmod d 4096
  [(p, .auipc t4 ((d - lo) / 4096)), (p + 4, .jalr zero t4 lo)]

/-- Linked code: the text from `TB`, one instruction every 4 bytes, and the
trampolines below it. -/
structure Linked where
  TB : Nat
  text : Array Instr
  tramps : List (Nat × Instr)

/-- The instruction at address `a`. -/
def Linked.code (c : Linked) (a : Nat) : Option Instr :=
  if c.TB ≤ a then (if (a - c.TB) % 4 = 0 then c.text[(a - c.TB) / 4]? else none)
  else c.tramps.lookup a

/-- The machine code of a program, given start-up's context `ctx`, the
base of each function's allocation (`base`), and the text base `TB`: each
function's body, one after another from `TB`, and its trampoline. Fails if
an instruction cannot be encoded (`Rv.Instr.valid`), or a trampoline is not
below the text or shares an address with another. -/
def link (t : safecc.Target) (ctx : Ctx Graph) (base : Nat → Option Nat) (TB : Nat) :
    Except String Linked := do
  let X := t.xlen
  let W := t.dataModel.sizeofPointer
  let E : Env := { dm := t.dataModel,
                   glob := fun x => ((ctx.globals.lookup x).map (·.addr)).getD 0,
                   fn := fun f => ((ctx.funPtrs.lookup f).map (·.addr)).getD 0 }
  let mut text : Array Instr := #[]
  let mut tramps : List (Nat × Instr) := []
  for (id, f) in ctx.funcs do
    let its := items X W E f (f.name == ctx.mainName)
    let some p := base id | throw s!"emit: no address for {f.name}"
    let b := TB + 4 * text.size
    tramps := tramps ++ trampoline p (b + (offsets its).1.getD f.body.entry 0)
    text := text ++ (code its b).toArray
  if text.any (fun i => !i.valid X) || tramps.any (fun (_, i) => !i.valid X) then
    throw "emit: an immediate does not fit its instruction"
  if !(tramps.all fun (a, _) => a + 4 < TB) || !(tramps.map (·.1)).Nodup then
    throw "emit: the trampolines overlap"
  return { TB, text, tramps }

/-- The linked code as assembly text: the text from `TB`, then each
trampoline at its address. -/
def Linked.listing (c : Linked) : String :=
  "\t.text\n" ++ String.join (c.text.toList.map fun i => s!"\t{i.toAsm}\n") ++
    String.join (c.tramps.map fun (a, i) => s!"\t# at {a}\n\t{i.toAsm}\n")

/-- Check, start up and link a program the frames pass produced, with the
stack below `top` and the text from `TB`: start-up's context, memory and
pointer to `main`, and the code. -/
def linkProgram (t : safecc.Target) (prog : Stk.Program) (top TB : Nat) (pf : safecc.C.Platform) :
    Except String (Ctx Graph × safecc.C.Mem × safecc.C.Pointer × Linked) := do
  match check t prog with
  | .error e => throw e
  | .ok () => pure ()
  let (ctx, m, mainPtr) ← match safecc.C.startProgram t prog (Stk.stackPlatform pf top) with
    | .ok r => pure r
    | .error e => throw s!"start-up: {repr e}"
  let base : Nat → Option Nat := fun id => m.slots[id]?.map (·.base)
  let c ← link t ctx base TB
  return (ctx, m, mainPtr, c)

/-- Run `int main(void)` of a program the frames pass produced, as in
`Stk.runProgram` with the stack below `top` and the frames from `FB`, as
RISC-V code from `TB`: the exit status and the device trace, or why it did
not run. -/
def runProgram (t : safecc.Target) (prog : Stk.Program) (top FB TB : Nat) (steps : Nat)
    (pf : safecc.C.Platform) : Except String (Int × List safecc.C.Event) := do
  let (ctx, m, mainPtr, c) ← linkProgram t prog top TB pf
  let M := Stk.initMem m (safecc.C.Placement.sp top m.slots)
  let cfg : Rv.Config := { xlen := t.xlen, code := c.code, platform := ctx.platform, halt := 0 }
  let regs : Reg → Nat := fun r =>
    if r = reg Stk.sp then safecc.C.Placement.sp top m.slots
    else if r = reg Stk.gp then top
    else if r = reg Stk.tp then FB
    else 0
  let s0 : Rv.State := { pc := mainPtr.addr, regs, mem := M.bytes, events := [] }
  match Rv.run cfg steps s0 with
  | .ok s => if s.pc = 0 then return (Rv.exitStatus s, s.events.reverse) else throw "out of fuel"
  | .error e => throw s!"{repr e}"

end safecc.Compiler.Emit
