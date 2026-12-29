-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Simplify

/-!
# Pass 4b: what it simplifies, and what it must not

Small graphs, and the instructions the pass makes of them.
-/

open safecc safecc.Compiler safecc.Compiler.Sel

namespace SimplifyTests

private def tr (is : List Instr) (entry : Nat := 0) : Array Instr :=
  (Simplify.trBody 64 Target.rv64.dataModel { code := is.toArray, entry }).code

private def gone : Instr → Bool
  | .jump 0 _ => true
  | _ => false

-- `t1 := t0; t2 := 8; t3 := t1 * t2; return t3`: one shift of `t0`.
private def mul := tr [.op (.mv 1 0) 1, .op (.li 2 8) 2, .op (.alu .mul 3 1 2) 3, .ret (some 3)]
#guard gone mul[0]! && gone mul[1]!
#guard match mul[2]! with | .op (.alui .sll 3 0 3) 3 => true | _ => false

-- `t1 := t0; t0 := 5; return t1`: the copy is needed, `t0` has changed.
private def over := tr [.op (.mv 1 0) 1, .op (.lfun 0 "f") 2, .op (.store (.int .int) 0 0 1) 3, .ret (some 1)]
#guard !gone over[0]!
#guard match over[2]! with | .op (.store _ 0 0 1) 3 => true | _ => false
#guard match over[3]! with | .ret (some 1) => true | _ => false

-- `t1 := t0 + 4; t2 := t1 + 8; load t2 + 1`: one offset from `t0`.
private def off := tr [.op (.alui .add 1 0 4) 1, .op (.alui .add 2 1 8) 2,
  .op (.load 3 (.int .int) 2 1) 3, .ret (some 3)]
#guard gone off[0]! && gone off[1]!
#guard match off[2]! with | .op (.load 3 _ 0 13) 3 => true | _ => false

-- Constants are computed: `6 * 7`.
private def const := tr [.op (.li 0 6) 1, .op (.li 1 7) 2, .op (.alu .mul 2 0 1) 3, .ret (some 2)]
#guard match const[2]! with | .op (.li 2 42) 3 => true | _ => false

-- Sign-extending twice is a copy, which nothing needs then; zero-extending what was sign-extended is not.
private def ext2 := tr [.op (.ext 1 0 true 32) 1, .op (.ext 2 1 true 32) 2, .ret (some 2)]
#guard gone ext2[1]!
#guard match ext2[2]! with | .ret (some 1) => true | _ => false
private def extU := tr [.op (.ext 1 0 true 32) 1, .op (.ext 2 1 false 32) 2, .ret (some 2)]
#guard match extU[1]! with | .op (.ext 2 1 false 32) 2 => true | _ => false

-- A value extended from 8 bits may carry the byte it was read from: the
-- conversion to a number stays.
private def byte := tr [.op (.ext 1 0 false 8) 1, .op (.toInt 2 1 false) 2, .ret (some 2)]
#guard match byte[1]! with | .op (.toInt 2 1 false) 2 => true | _ => false

-- `add` with the constant on the left keeps its operands' places: a pointer
-- keeps its provenance as the first operand only.
private def addC := tr [.op (.li 1 4) 1, .op (.alu .add 2 1 0) 2, .ret (some 2)]
#guard match addC[1]! with | .op (.alu .add 2 1 0) 2 => true | _ => false

-- No fact crosses a node with two predecessors: `t1` is 1 or 2 at node 3.
private def join := tr [.cond 0 1 2, .op (.li 1 1) 3, .op (.li 1 2) 3, .ret (some 1)]
#guard match join[3]! with | .ret (some 1) => true | _ => false
#guard !gone join[1]! && !gone join[2]!

-- A volatile read and a conversion that exposes a pointer stay, used or not.
private def eff := tr [.op (.vload 1 (.int .int) 0) 1, .op (.toInt 2 0 false) 2, .ret none]
#guard !gone eff[0]! && !gone eff[1]!
-- A plain read goes.
#guard gone (tr [.op (.load 1 (.int .int) 0 0) 1, .ret none])[0]!

-- Facts and needed sets that say too much fail their checks.
private def g : Graph := { code := #[.cond 0 1 2, .op (.li 1 1) 3, .op (.li 1 2) 3, .ret (some 1)], entry := 0 }
#guard !Simplify.factsOk 64 Target.rv64.dataModel g #[[], [], [], [(1, .cst 1)]]
#guard !Simplify.factsOk 64 Target.rv64.dataModel g #[[(0, .cst 1)], [], [], []]
#guard !Simplify.needOk g.code #[0, 0, 0, 2]
#guard Simplify.needOk g.code #[1, 0, 0, 2]

end SimplifyTests
