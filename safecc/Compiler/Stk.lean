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
  `ret n t` move it back up by `n`. Objects lie at fixed offsets from it,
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

`la` still names a variable, but only static ones remain: their addresses
are fixed at start-up.
-/

namespace safecc.Compiler.Stk

open safecc.C (Ident CType Ctx Fun Prog Platform Placement Stop Fault startProgram)
open Sel (Op)
open Flat (Temp)
open Raw (Val Regs Act Mem stuck)
open Cfg (Node)

/-- The stack pointer `sp` (`x2`). -/
def sp : Nat := 2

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
  first page. -/
  | alloc (n : Nat) (s : Node)
  /-- Free `n` bytes of the stack and return the value in `t`. -/
  | ret (n : Nat) (t : Option Temp)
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

/-- Free `n` bytes: move the stack pointer, and the low end of the range of
automatic objects, up (§6.2.4p2). -/
def free (n : Nat) (regs : Regs) : Act Regs :=
  match regs sp with
  | .int p => do
    modify fun m => { m with autoLo := p + n }
    pure (regs.set sp (.int (p + n)))
  | _ => stuck "stk: no stack pointer"

/-- Allocate `n` bytes: move the stack pointer, and the low end of the range
of automatic objects, down (§6.2.4p2), unless that leaves the address space
(`Mem.fits`: no object in the first page). -/
def alloc (n : Nat) (regs : Regs) : Act Regs :=
  match regs sp with
  | .int p =>
    if p < n + 4096 then throw .outOfMemory
    else do
      modify fun m => { m with autoLo := p - n }
      pure (regs.set sp (.int (p - n)))
  | _ => stuck "stk: no stack pointer"

variable (ctx : Ctx Graph)

/-- One transition (`Raw.step`). -/
def step : State → Act State
  | .run a regs stk =>
    let r := Raw.view regs a.slots
    match a.fd.body.code[a.pc]? with
    | none => stuck "stk: no instruction"
    | some i =>
      match i with
      | .jump n s => do
        let regs ← free n regs
        pure (.run { a with pc := s } regs stk)
      | .op (.call _ fty f _) s =>
        pure (.call fty (r f) regs ({ a with pc := s } :: stk))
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
        let regs ← free n regs
        let v ← Raw.leaveFun ctx a.fd [] (t.map r)
        pure (.ret (regs.set (Abi.argReg 0) v) stk)
      | .unreachable => stuck "stk: unreachable"
  | .call fty fv regs stk => do
    let fd ← Raw.lookupFun ctx (fv.bits (Raw.xlen ctx))
    -- §6.5.2.2p9: the called function's type must be the call's
    if fd.type != fty then stuck "stk: call through another function type"
    pure (.run { fd, pc := fd.body.entry, slots := Regs.init } regs stk)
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

def State.isFinal : State → Bool
  | .ret _ [] => true
  | _ => false

def run : Nat → State → Mem → Except Fault (State × Mem)
  | 0, s, m => .ok (s, m)
  | n + 1, s, m =>
    if s.isFinal then .ok (s, m)
    else
      match step ctx s m with
      | .ok (s', m') => run n s' m'
      | .error f => .error f

/-- The memory at start-up: start-up's `m`, with an empty range of automatic
objects at the stack pointer `q`. -/
def initMem (m : safecc.C.Mem) (q : Nat) : Mem := { Raw.ofMem m with autoLo := q, autoHi := q }

/-- The platform `pf` with the stack below `top` as its allocation oracle. -/
def stackPlatform (pf : Platform) (top : Nat) : Platform := { pf with place := .stack top }

/-- Run `int main(void)` for at most `steps` transitions, with the stack
below `top`: its exit status. Start-up places static objects and functions
with the stack oracle; the stack pointer starts below them. -/
def runProgram (t : safecc.Target) (prog : Program) (top : Nat) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (ctx, m, mainPtr) ← startProgram t prog (stackPlatform pf top)
  let regs := Regs.init.set sp (.int (Placement.sp top m.slots))
  match run ctx steps (.call safecc.C.mainType (.int mainPtr.addr) regs [])
      (initMem m (Placement.sp top m.slots)) with
  | .ok (.ret regs [], _) =>
    match regs (Abi.argReg 0) with
    | .int n => .ok (ctx.dm.convert .int n)
    | _ => .error (.stuck "main did not return an int")
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

end safecc.Compiler.Stk
