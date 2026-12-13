-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Cfg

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

open safecc.C (IntKind DataModel Value Ctx Mem Fault)

/-- The exit status of a program that a run-time check ends. -/
def trapStatus : Int := 134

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
  | .assignOp _ lk op ck _ _ old b =>
    match tmp old, tmp b with
    | .int ko o, .int kb y =>
      decide (ko = lk) && (op.isShift || decide (kb = ck)) &&
        !(dm.arith op ck (dm.convert ck o) y).isOk
    | _, _ => false
  | _ => false

end Flat

namespace Cfg

/-- The state a trap leads to: `main` has returned `trapStatus`
(§5.1.2.2.3), with the memory, and so the trace, of the trapping state. -/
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
