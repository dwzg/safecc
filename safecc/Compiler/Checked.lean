-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Cfg
import safecc.Compiler.Source

/-!
# The checked semantics

The semantics the run-time checks implement
(`docs/planning/04-compiler.md`, "Run-time checks"): where an arithmetic
operator is applied to operands on which its behaviour is undefined
(§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), the program ends as if
`main` had returned `trapStatus`. A program in which no such operator is
applied behaves as in the plain semantics.

Each language gets the checked semantics from its plain one with
`LTS.withTraps`: a state traps when its next step applies such an operator.
The step then fails in the plain semantics; which fault it reports does not
matter.
-/

namespace safecc.Compiler

open safecc.C (IntKind DataModel Value Ctx Mem Fault Stop Platform startProgram mainType)

/-- The exit status of a program that a run-time check ends. -/
def trapStatus : Int := 134

/-! ## The C machine -/

/-- Whether passing the value `v` to the frame applies an arithmetic
operator to operands on which its behaviour is undefined: unary minus
(§6.5.3.3p3, §6.5p5), a binary operator whose left operand the frame holds
(§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), or the operator of a
compound assignment, applied to the converted old value (§6.5.16.2p3).
The value is an integer of the kind the operator expects. -/
def frameTraps (dm : DataModel) (v : Value) : safecc.C.Machine.Frame → Bool
  | .unopF .neg k =>
    match v with
    | .int k' x => decide (k' = k) && !(dm.neg k x).isOk
    | _ => false
  | .binop2F op k a =>
    match v with
    | .int kb y => (op.isShift || decide (kb = k)) && !(dm.arith op k a y).isOk
    | _ => false
  | .assignOp3F _ op ck _ _ old =>
    match safecc.C.Interp.opLeft? dm ck old, v with
    | some o, .int kb y => (op.isShift || decide (kb = ck)) && !(dm.arith op ck o y).isOk
    | _, _ => false
  | _ => false

/-- The state a trap of the C machine leads to: `main` has returned
`trapStatus` (§5.1.2.2.3), with the memory, and so the trace, of the
trapping state. -/
def cTrapped (m : Mem) : safecc.C.Machine.State × Mem := (.retRv (.int .int trapStatus) [], m)

/-- The traps of the C machine: where the operand that completes an
arithmetic operator arrives and the operator is undefined on its
operands. -/
def cTrap (ctx : Ctx safecc.C.Stmt) :
    safecc.C.Machine.State × Mem → Fault → Option (safecc.C.Machine.State × Mem)
  | (.retRv v (f :: _), m), _ => if frameTraps ctx.dm v f then some (cTrapped m) else none
  | _, _ => none

/-- The C machine with the checked semantics. -/
def cChecked (ctx : Ctx safecc.C.Stmt) : LTS := (cLTS ctx).withTraps (cTrap ctx)

/-- Run `int main(void)` in the checked semantics, for at most `steps`
transitions of the C machine: the exit status (§5.1.2.2.3), which is
`trapStatus` if a run-time check ended the program. Any other undefined
behaviour is reported as in the plain semantics, and not reaching a final
state in time as `outOfFuel`. -/
def runChecked (t : safecc.Target) (prog : safecc.C.Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop Int := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match (cChecked ctx).run steps (.call mainType (.ptr mainPtr) [] [], m) with
  | .ok s =>
    match (cChecked ctx).final s with
    | some x => .ok x
    | none => .error .outOfFuel
  | .error f => .error f.toStop

/-- As `runChecked`, with the observable events of the run (§5.1.2.3p6),
oldest first. -/
def runCheckedTrace (t : safecc.Target) (prog : safecc.C.Program) (steps : Nat := 10000000)
    (pf : Platform := {}) : Except Stop (Int × List safecc.C.Event) := do
  let (ctx, m, mainPtr) ← startProgram t prog pf
  match (cChecked ctx).run steps (.call mainType (.ptr mainPtr) [] [], m) with
  | .ok s =>
    match (cChecked ctx).final s with
    | some x => .ok (x, (cChecked ctx).events s)
    | none => .error .outOfFuel
  | .error f => .error f.toStop

namespace Flat

/-- Whether the instruction applies an arithmetic operator to operands on
which its behaviour is undefined: unary minus (§6.5.3.3p3, §6.5p5), a
binary operator (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), or the
operator of a compound assignment (§6.5.16.2p3). The operands are integers
of the kinds the instruction expects. -/
def Instr.traps (dm : DataModel) (tmp : Temps) : Instr → Bool
  | .unop _ .neg k a =>
    match tmp a with
    | .int k' x => decide (k' = k) && !(dm.neg k x).isOk
    | _ => false
  | .binop _ op k a b =>
    match tmp a, tmp b with
    | .int ka x, .int kb y =>
      decide (ka = k) && (op.isShift || decide (kb = k)) && !(dm.arith op k x y).isOk
    | _, _ => false
  | .assignOp _ _ op ck _ _ old b =>
    match safecc.C.Interp.opLeft? dm ck (tmp old), tmp b with
    | some o, .int kb y =>
      (op.isShift || decide (kb = ck)) && !(dm.arith op ck o y).isOk
    | _, _ => false
  | _ => false

/-- The state a trap leads to, as `cTrapped`. -/
def trapped (m : Mem) : State × Mem := (.ret (.int .int trapStatus) [], m)

/-- The traps of the flat machine: at an instruction that applies an
arithmetic operator to operands on which it is undefined. -/
def trap (ctx : Ctx Stmt) : State × Mem → Fault → Option (State × Mem)
  | (.code _ (.instr i) tmp _, m), _ => if i.traps ctx.dm tmp then some (trapped m) else none
  | _, _ => none

/-- The flat machine with the checked semantics. -/
def checked (ctx : Ctx Stmt) : LTS := (lts ctx).withTraps (trap ctx)

end Flat

namespace Cfg

/-- The state a trap leads to, as `cTrapped`. -/
def trapped (m : Mem) : State × Mem := (.ret (.int .int trapStatus) [], m)

/-- The traps of the graph machine: at an instruction that applies an
arithmetic operator to operands on which it is undefined. -/
def trap (ctx : Ctx Graph) : State × Mem → Fault → Option (State × Mem)
  | (.run a _, m), _ =>
    match a.fd.body.code[a.pc]? with
    | some (.op i _) => if i.traps ctx.dm a.tmp then some (trapped m) else none
    | _ => none
  | _, _ => none

/-- The graph machine with the checked semantics. -/
def checked (ctx : Ctx Graph) : LTS := (lts ctx).withTraps (trap ctx)

end Cfg

end safecc.Compiler
