-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Sel

/-!
# The location language

The fourth intermediate language (pass 5 of `docs/planning/04-compiler.md`).
Its programs are those of the selection language (`safecc.Compiler.Sel`),
but the temporaries are *locations*: locations 0 to 31 are the RISC-V
integer registers `x0` to `x31`, and location `32 + i` is the stack slot
`i` of the activation, which pass 9 places in the stack frame.

## Calling convention

The semantics is that of the selection language with one difference, the
part of the RISC-V psABI calling convention that register allocation must
respect (RISC-V ELF psABI, "Integer Register Convention"): a call may
destroy the *caller-saved* registers (`ra`, `t0`–`t6`, `a0`–`a7`), so when
a call returns they hold no value in the caller (`clobber`). The
callee-saved registers and the stack slots keep their values across a
call; pass 6 makes that true by saving the callee-saved registers a
function mentions. Arguments and results are still passed as values; pass 6
puts them in `a0`–`a7`.
-/

namespace safecc.Compiler.Loc

open safecc.C (Ctx Act Mem Platform Stop Fault startProgram mainType exitStatus)
open safecc.C.Interp
open Sel (Val Regs Graph State Program)

/-- A location: register `x0`–`x31` (0–31) or a stack slot (32 and up). -/
abbrev Loc := Nat

/-- The location of stack slot `i`. -/
def slot (i : Nat) : Loc := 32 + i

/-- Whether a location is a register. -/
def isReg (l : Loc) : Bool := l < 32

/-- The caller-saved registers of the psABI: `ra` (`x1`), `t0`–`t2`
(`x5`–`x7`), `a0`–`a7` (`x10`–`x17`) and `t3`–`t6` (`x28`–`x31`). -/
def callerSaved (l : Nat) : Bool :=
  l == 1 || (5 ≤ l && l ≤ 7) || (10 ≤ l && l ≤ 17) || (28 ≤ l && l ≤ 31)

/-- The registers the allocator may use, caller-saved ones first. Not
allocated: `zero`, `ra`, `sp`, `gp`, `tp`, `t5` and `t6`, which pass 9 keeps
for stack-slot operands, and `t4`, which pass 10 keeps for large immediates,
far offsets, copies and the jumps at function addresses. -/
def callerRegs : List Loc := [5, 6, 7, 28, 10, 11, 12, 13, 14, 15, 16, 17]

/-- The callee-saved registers the allocator may use: `s0`–`s11`. -/
def calleeRegs : List Loc := [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Whether the allocator may use a location. -/
def allocatable (l : Loc) : Bool := callerRegs.contains l || calleeRegs.contains l || 32 ≤ l

/-- The registers of a caller after a call returns: the caller-saved ones
hold no value. -/
def clobber (r : Regs) : Regs := fun l => if callerSaved l then .undef else r l

/-- One transition: as in the selection language, except that a return
clobbers the caller-saved registers of the caller. -/
def step (ctx : Ctx Graph) : State → Act State
  | .ret v (f :: stk) => pure (.run { f.act with regs := (clobber f.act.regs).set f.d v } stk)
  | s => Sel.step ctx s

/-- The location machine as a transition system. -/
def lts (ctx : Ctx Graph) : LTS where
  S := State × Mem
  step := fun (s, m) => step ctx s m
  final := fun (s, _) =>
    match s with
    | .ret (.int n) [] => some (ctx.dm.convert .int n)
    | _ => none
  events := fun (_, m) => m.events.reverse

def run (ctx : Ctx Graph) : Nat → State → Mem → Except Fault (State × Mem)
  | 0, s, m => .ok (s, m)
  | n + 1, s, m =>
    if s.isFinal then .ok (s, m)
    else
      match step ctx s m with
      | .ok (s', m') => run ctx n s' m'
      | .error f => .error f

/-- Run `int main(void)` for at most `steps` transitions: its exit status. -/
def runProgram (t : safecc.Target) (prog : Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match run ctx steps (.call mainType (.ptr mainPtr) [] []) m with
  | .ok (.ret v [], _) => exitStatus (Sel.toValue ctx.dm (.int .int) v)
  | .ok _ => .error .outOfFuel
  | .error f => .error f.toStop

/-! ## The trace only grows -/

theorem grows_step (ctx : Ctx Graph) (s : State) : Grows (step ctx s) := by
  match s with
  | .ret v (f :: stk) => simp only [step]; exact grows_pure _
  | .run a stk => simp only [step]; exact Sel.grows_step ctx _
  | .call .. => simp only [step]; exact Sel.grows_step ctx _
  | .ret v [] => simp only [step]; exact Sel.grows_step ctx _

theorem lts_eventsGrow (ctx : Ctx Graph) : (lts ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((grows_step ctx s.1).prop h)

end safecc.Compiler.Loc
