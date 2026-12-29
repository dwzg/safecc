-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Raw

/-!
# The stack-pointer language

The seventh intermediate language (pass 8 of `docs/planning/04-compiler.md`).
It runs on the memory of the raw machine (`safecc.Compiler.Raw`), with the
same values, registers, stack slots and calling convention. What changes is
how automatic objects get their addresses.

* **A stack pointer.** Register `sp` (`x2`) holds the address of the
  lowest automatic object, as on RISC-V (ELF psABI, "Integer Register
  Convention"). `alloc n` moves it down by `n` bytes, and `jump n s` and
  `ret n t` move it back up by `n`, but never out of the address space:
  the stack pointer is an `XLEN`-bit word. Objects lie at fixed offsets from it,
  so the address of a variable is an addition (`alui add d sp off`).
* **Accesses.** The automatic objects lie between the stack pointer and
  its value at start-up: the memory's range of automatic objects
  (`Mem.canAccess`) follows the stack pointer, so a load or store may
  reach them, the static objects and nothing else (§6.2.4p2).
* **No scopes and no variables.** An activation is its function, its node
  and its stack slots. A function's code allocates its parameters and
  stores its arguments itself.
* **Start-up** is that of the C semantics, with the stack allocation oracle
  (`Placement.stack`): static objects and functions keep the addresses it
  gives them. The machine keeps the slots of these allocations, and only
  of these, to find a function by its address; nothing else allocates.

* **Copies.** `copy dst src n` copies `n` bytes between an object, the
  compiler's buffers and a stack slot holding a struct value: the second
  translation of pass 8 (`safecc.Compiler.Agg`) uses them to keep struct
  values out of registers. The buffers lie at `gp` (`x3`), above every
  object; only a `copy` reaches them.
* **Strict runs.** `strictLts` gets stuck where a register would receive a
  struct value. The output of `Agg` runs that way, which the passes after
  it rely on: there a register is a word.

`la` still names a variable, but only static ones remain: their addresses
are fixed at start-up.
-/

namespace safecc.Compiler.Stk

open safecc.C (callable Ident CType Ctx Fun Prog Platform Placement Stop Fault startProgram)
open Sel (Op)
open Flat (Temp)
open Raw (Val Regs Act Mem stuck)
open Cfg (Node)

/-- The stack pointer `sp` (`x2`). -/
def sp : Nat := 2

/-- The global pointer `gp` (`x3`): the address of the compiler's buffers
for struct values (see `Agg`). -/
def gp : Nat := 3

/-- The thread pointer `tp` (`x4`): the end of the current function's
frame, once pass 9 (`safecc.Compiler.Frame`) has put stack slots there. -/
def tp : Nat := 4

/-- A place a `copy` reads or writes. -/
inductive Place where
  /-- The bytes at the word in location `t` plus `off`: an object the
  program may access (`Raw.access`). -/
  | mem (t : Temp) (off : Int)
  /-- The bytes at `gp` plus `off`: the compiler's buffers. -/
  | buf (off : Nat)
  /-- The struct value in stack slot `l` (a location from 32 on). -/
  | slot (l : Nat)
  /-- The bytes at `tp` plus `off`: the frames. -/
  | frame (off : Int)
  deriving Inhabited

/-- Instructions. -/
inductive Instr where
  /-- Free `n` bytes of the stack and continue at `s`. -/
  | jump (n : Nat) (s : Node)
  | op (o : Op) (s : Node)
  /-- Continue at `s1` if the word in `t` is non-zero, else at `s2`. -/
  | cond (t : Temp) (s1 s2 : Node)
  /-- Continue at the node of the first entry whose word equals the word in
  `t`, else at `dflt`. -/
  | jumpTable (t : Temp) (cases : List (Nat × Node)) (dflt : Node)
  /-- Allocate `n` bytes of the stack (§6.2.4p6); out of memory below the
  first page or the floor of the platform's memory. -/
  | alloc (n : Nat) (s : Node)
  /-- Free `n` bytes of the stack and return the value in `t`. -/
  | ret (n : Nat) (t : Option Temp)
  /-- Copy `n` bytes from `src` to `dst` (assignment of a struct value,
  §6.5.16.1p2) and continue at `s`. An address in an object must be a
  multiple of `al` (`placeAligned`): the emitter (`Emit.copyWidths`) chooses
  the widths of its loads and stores by it. That the compiler's own places,
  the buffers and the frames, are at multiples of 8 is checked by the
  emitter (`Emit.instrOk`). -/
  | copy (dst src : Place) (n al : Nat) (s : Node)
  /-- Load the `XLEN`-bit word at `tp` plus `off` into `d` and continue at
  `s`: a stack slot's word in a frame. -/
  | ldf (d : Temp) (off : Int) (s : Node)
  /-- Store the word in `a` (zero if it holds none) at `tp` plus `off` and
  continue at `s`. -/
  | stf (off : Int) (a : Temp) (s : Node)
  /-- End the program with the status in `a0`: the calls in progress are
  abandoned, as if `main` had returned it (§5.1.2.2.3). -/
  | exit
  | unreachable
  deriving Inhabited

structure Graph where
  code : Array Instr
  entry : Node
  deriving Inhabited

abbrev FunDef := Fun Graph
abbrev Program := Prog Graph

/-- An activation: its function, its node and its stack slots. -/
structure Activation where
  fd : FunDef
  pc : Node
  slots : Regs
  deriving Inhabited

inductive State where
  | run (a : Activation) (regs : Regs) (stk : List Activation)
  | call (fty : CType) (fv : Val) (regs : Regs) (stk : List Activation)
  | ret (regs : Regs) (stk : List Activation)
  deriving Inhabited

/-- Allocate `n` bytes: move the stack pointer, and the low end of the range
of automatic objects, down (§6.2.4p2), unless that leaves the address space
(`Mem.fits`: no object in the first page or below the floor). -/
def alloc (n : Nat) (regs : Regs) : Act Regs :=
  match regs sp with
  | .int p =>
    fun m =>
      if p < n + max 4096 m.floor then .error .outOfMemory
      else .ok (regs.set sp (.int (p - n)), { m with autoLo := p - n })
  | _ => stuck "stk: no stack pointer"

variable (ctx : Ctx Graph)

/-- Free `n` bytes: move the stack pointer, and the low end of the range of
automatic objects, up (§6.2.4p2), unless that leaves the address space,
so that the stack pointer is always an `XLEN`-bit word. -/
def free (n : Nat) (regs : Regs) : Act Regs :=
  match regs sp with
  | .int p =>
    if p + n < 2 ^ Raw.xlen ctx then do
      modify fun m => { m with autoLo := p + n }
      pure (regs.set sp (.int (p + n)))
    else stuck "stk: the stack pointer leaves the address space"
  | _ => stuck "stk: no stack pointer"

/-- The address of `t` plus `off`, as `Raw.Op.eval` computes it for loads
and stores. -/
def memAddr (r : Regs) (t : Temp) (off : Int) : Nat :=
  Sel.ofInt (Raw.xlen ctx) ((r t).bits (Raw.xlen ctx) + off)

/-- The address `tp` plus `off`, in the frames. -/
def frameAddr (r : Regs) (off : Int) : Act Nat :=
  if (r tp).isWord then pure (Sel.ofInt (Raw.xlen ctx) ((r tp).bits (Raw.xlen ctx) + off))
  else stuck "stk: no frame pointer"

/-- The bytes of a word: `XLEN / 8`. -/
def wordBytes : Nat := ctx.dm.sizeofPointer

/-- Whether a place of a `copy` is at a multiple of `al`, where it is in an
object of the program (§6.3.2.3p7). -/
def placeAligned (r : Regs) (al : Nat) : Place → Bool
  | .mem t off => (r t).isWord && memAddr ctx r t off % al == 0
  | _ => true

/-- Read `n` bytes from a place. -/
def readPlace (r : Regs) (p : Place) (n : Nat) : Act (List UInt8) :=
  match p with
  | .mem t off =>
    if (r t).isWord then do
      let a := memAddr ctx r t off
      Raw.access a n
      return (← get).read a n
    else stuck "stk: address is not a word"
  | .buf off =>
    match r gp with
    | .int g => return (← get).read (g + off) n
    | _ => stuck "stk: no buffers"
  | .slot l =>
    match r l with
    | .agg bs => if bs.length = n then pure bs else stuck "stk: struct size"
    | _ => stuck "stk: no struct in the slot"
  | .frame off => do
    let a ← frameAddr ctx r off
    return (← get).read a n

/-- Write bytes to a place, with registers `regs` and slots `slots`. -/
def writePlace (regs slots : Regs) (p : Place) (bs : List UInt8) : Act (Regs × Regs) :=
  match p with
  | .mem t off =>
    if (Raw.view regs slots t).isWord then do
      let a := memAddr ctx (Raw.view regs slots) t off
      Raw.access a bs.length
      modify fun m => m.write a bs
      pure (regs, slots)
    else stuck "stk: address is not a word"
  | .buf off =>
    match regs gp with
    | .int g => do
      modify fun m => m.write (g + off) bs
      pure (regs, slots)
    | _ => stuck "stk: no buffers"
  | .slot l => pure (Raw.write regs slots l (.agg bs))
  | .frame off => do
    let a ← frameAddr ctx (Raw.view regs slots) off
    modify fun m => m.write a bs
    pure (regs, slots)

/-- One transition (`Raw.step`). -/
def step : State → Act State
  | .run a regs stk =>
    let r := Raw.view regs a.slots
    match a.fd.body.code[a.pc]? with
    | none => stuck "stk: no instruction"
    | some i =>
      match i with
      | .jump n s => do
        let regs ← free ctx n regs
        pure (.run { a with pc := s } regs stk)
      | .op (.call _ fty f _) s => do
        let fv ← Raw.callee ctx r f
        pure (.call fty fv regs ({ a with pc := s } :: stk))
      | .op o s => do
        let v ← Raw.Op.eval ctx [] r o
        let w := Raw.setDest regs a.slots o.dest v
        pure (.run { a with pc := s, slots := w.2 } w.1 stk)
      | .cond t s1 s2 =>
        if (r t).isWord then
          pure (.run { a with pc := if (r t).bits (Raw.xlen ctx) != 0 then s1 else s2 } regs stk)
        else stuck "stk: condition is not a word"
      | .jumpTable t cases dflt =>
        if (r t).isWord then
          pure (.run { a with pc := (cases.lookup ((r t).bits (Raw.xlen ctx))).getD dflt }
            regs stk)
        else stuck "stk: condition is not a word"
      | .alloc n s => do
        let regs ← alloc n regs
        pure (.run { a with pc := s } regs stk)
      | .ret n t => do
        let regs ← free ctx n regs
        let v ← Raw.leaveFun ctx a.fd [] (t.map r)
        pure (.ret (regs.set (Abi.argReg 0) v) stk)
      | .copy dst src n al s =>
        if placeAligned ctx r al dst && placeAligned ctx r al src then do
          let bs ← readPlace ctx r src n
          let w ← writePlace ctx regs a.slots dst bs
          pure (.run { a with pc := s, slots := w.2 } w.1 stk)
        else stuck "stk: misaligned copy"
      | .ldf d off s => do
        let ad ← frameAddr ctx r off
        let v := Val.int (safecc.C.Mem.leValue ((← get).read ad (wordBytes ctx)))
        let w := Raw.write regs a.slots d v
        pure (.run { a with pc := s, slots := w.2 } w.1 stk)
      | .stf off x s => do
        let ad ← frameAddr ctx r off
        modify fun m => m.write ad
          (safecc.C.Mem.leBytes (wordBytes ctx) ((r x).bits (Raw.xlen ctx)))
        pure (.run { a with pc := s } regs stk)
      | .exit => pure (.ret regs [])
      | .unreachable => stuck "stk: unreachable"
  | .call fty fv regs stk =>
    -- the called expression is a pointer (§6.5.2.2p1), so a word
    if fv.isWord then do
      let fd ← Raw.lookupFun ctx (fv.bits (Raw.xlen ctx))
      -- §6.5.2.2p9: the called function's type must be compatible with the call's
      if !callable fd.type fty then stuck "stk: call through another function type"
      pure (.run { fd, pc := fd.body.entry, slots := Regs.init } regs stk)
    else stuck "stk: callee is not a word"
  | .ret regs (a :: stk) => pure (.run a regs stk)
  | .ret _ [] => stuck "stk: return from the program"

/-- The machine as a transition system. `main` returns an `int` in `a0`. -/
def lts : LTS where
  S := State × Mem
  step := fun (s, m) => step ctx s m
  final := fun (s, _) =>
    match s with
    | .ret regs [] =>
      match regs (Abi.argReg 0) with
      | .int n => some (ctx.dm.convert .int n)
      | _ => none
    | _ => none
  events := fun (_, m) => m.events.reverse

/-- The register file of a state. -/
def State.regs : State → Regs
  | .run _ r _ | .call _ _ r _ | .ret r _ => r

/-- Whether no register holds a struct value. -/
def noAgg (r : Regs) : Bool :=
  (List.range 32).all fun l => match r l with
    | .agg _ => false
    | _ => true

/-- The machine with struct values kept out of registers: a step that
would leave one in a register gets stuck. The language after pass 8
(`safecc.Compiler.Agg`) runs this way, so the passes after it may treat a
register as a word, as the hardware does. -/
def strictLts : LTS where
  S := State × Mem
  step := fun (s, m) =>
    match step ctx s m with
    | .ok (s', m') =>
      if noAgg s'.regs then .ok (s', m') else .error (.stuck "stk: a struct value in a register")
    | .error f => .error f
  final := (lts ctx).final
  events := (lts ctx).events

def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

/-- Take at most `n` steps; `strict` runs as `strictLts` does. -/
def run (strict : Bool) : Nat → State → Mem → Except Fault (State × Mem)
  | 0, s, m => .ok (s, m)
  | n + 1, s, m =>
    if s.isFinal then .ok (s, m)
    else
      match step ctx s m with
      | .ok (s', m') =>
        if strict && !noAgg s'.regs then .error (.stuck "stk: a struct value in a register")
        else run strict n s' m'
      | .error f => .error f

/-- The memory at start-up: start-up's `m`, with an empty range of automatic
objects at the stack pointer `q`. -/
def initMem (m : safecc.C.Mem) (q : Nat) : Mem := { Raw.ofMem m with autoLo := q, autoHi := q }

/-- The platform `pf` with the stack below `top`, and the functions'
addresses where the code starts (`Platform.code`), as its allocation
oracle. -/
def stackPlatform (pf : Platform) (top : Nat) : Platform :=
  { pf with place := .stack top pf.code }

/-- Start-up on that platform, as the compiled compiler does it. -/
theorem startProgram_eq_stack {B : Type} (t : safecc.Target) (prog : Prog B) (pf : Platform)
    (top : Nat) : startProgram t prog (stackPlatform pf top) =
      safecc.C.startProgramStack t prog pf top :=
  safecc.C.startProgram_stack t prog pf top

/-- Run `int main(void)` for at most `steps` transitions, with the stack
below `top`: its exit status. Start-up places static objects and functions
with the stack oracle; the stack pointer starts below them, and `gp` holds
`top`, above which lie the compiler's buffers. With `frames`, `tp` holds
it: the frames start there (pass 9). With `strict`, the run is that of
`strictLts`. -/
def runProgram (t : safecc.Target) (prog : Program) (top : Nat) (steps : Nat := 10000000)
    (pf : Platform := {}) (strict : Bool := false) (frames : Option Nat := none) :
    Except Stop Int := do
  let (ctx, m, mainPtr) ← startProgram t prog (stackPlatform pf top)
  let regs := (Regs.init.set sp (.int (Placement.sp top m.slots))).set gp (.int top)
  let regs := match frames with
    | some b => regs.set tp (.int b)
    | none => regs
  match run ctx strict steps (.call safecc.C.mainType (.int mainPtr.addr) regs [])
      (initMem m (Placement.sp top m.slots)) with
  | .ok (.ret regs [], _) =>
    match regs (Abi.argReg 0) with
    | .int n => .ok (ctx.dm.convert .int n)
    | _ => .error (.stuck "main did not return an int")
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

end safecc.Compiler.Stk
