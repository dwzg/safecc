-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Simplify
import safecc.Compiler.Coalesce

/-!
# Passes 4b and 4c: what they simplify, and what they must not

Small graphs, and the instructions the passes make of them.
-/

open safecc safecc.Compiler safecc.Compiler.Sel

namespace SimplifyTests

private def tr (is : List Instr) (entry : Nat := 0) : Array Instr :=
  (Simplify.trBody 64 Target.rv64.dataModel { code := is.toArray, entry }).code

private def gone : Instr → Bool
  | .jump 0 _ => true
  | _ => false

-- `t1 := t5; t2 := 8; t3 := t1 * t2; return t3`: one shift of `t5`.
private def mul := tr [.op (.mv 1 5) 1, .op (.li 2 8) 2, .op (.alu .mul 3 1 2) 3, .ret (some 3)]
#guard gone mul[0]! && gone mul[1]!
#guard match mul[2]! with | .op (.alui .sll 3 5 3) 3 => true | _ => false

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
private def ext2 := tr [.op (.ext 5 0 true 32) 1, .op (.ext 2 5 true 32) 2, .ret (some 2)]
#guard gone ext2[1]!
#guard match ext2[2]! with | .ret (some 5) => true | _ => false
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

-- Two constants give none where their paths join: `t1` is 1 or 2 at node 3.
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

-- `t5 := 0; while (t5 < 100) t5 := (int)(t5 + 1); return (int)t5`: `t5` is
-- extended at every node of the loop, though it is a constant before it.
private def loop := tr [.op (.li 5 0) 1, .op (.alui .slt 0 5 100) 2, .cond 0 3 7, .op (.mv 0 5) 4,
  .op (.ext 0 0 true 32) 5, .op (.alui .add 0 0 1) 6, .op (.ext 5 0 true 32) 1, .op (.ext 0 5 true 32) 8, .ret (some 0)]
#guard gone loop[3]! && gone loop[4]! && !gone loop[6]! && gone loop[7]!
#guard match loop[5]! with | .op (.alui .add 0 5 1) 6 => true | _ => false
#guard match loop[8]! with | .ret (some 5) => true | _ => false

-- A constant that does not fit the width of the value on the other path:
-- `t1` is 2 ^ 40, or extended from 32 bits.
private def wide (n : Nat) := tr [.cond 0 1 2, .op (.li 1 n) 3, .op (.ext 1 2 true 32) 3, .op (.ext 0 1 true 32) 4,
  .ret (some 0)]
#guard !gone (wide (2 ^ 40))[3]!
#guard gone (wide 40)[3]!

-- After `t5 := t0`, `t5` is read in place of `t0`; a copy to itself goes.
private def var := tr [.op (.la 0 "x") 1, .op (.mv 5 0) 2, .op (.mv 5 5) 3, .op (.store (.int .int) 0 0 0) 4,
  .ret (some 5)]
#guard gone var[2]!
#guard match var[3]! with | .op (.store _ 5 0 5) 4 => true | _ => false

/-! ## Pass 4c -/

private def co (is : List Instr) (entry : Nat := 0) : Array Instr :=
  (Coalesce.trBody { code := is.toArray, entry }).code

-- `t0 := &x; t5 := t0; return t5`, with a jump in between.
private def one := co [.op (.la 0 "x") 1, .jump 0 2, .op (.mv 5 0) 3, .ret (some 5)]
#guard match one[0]! with | .op (.la 5 "x") 1 => true | _ => false
#guard gone one[2]!

-- Both paths to the copy write `t0`.
private def two := co [.cond 1 1 2, .op (.li 0 1) 3, .op (.li 0 2) 3, .op (.mv 5 0) 4, .ret (some 5)]
#guard match two[1]!, two[2]! with | .op (.li 5 1) 3, .op (.li 5 2) 3 => true | _, _ => false
#guard gone two[3]!

private def stays (is : List Instr) (n : Nat) : Bool :=
  match (co is)[n]! with
  | .op (.mv ..) _ => true
  | _ => false

-- `t0` is needed after the copy; one path does not write it; what comes
-- before the copy writes another temporary; a function starts with the copy.
#guard stays [.op (.la 0 "x") 1, .op (.mv 5 0) 2, .op (.store (.int .int) 5 0 0) 3, .ret none] 1
#guard stays [.op (.la 0 "x") 1, .cond 1 2 3, .op (.li 0 1) 3, .op (.mv 5 0) 4, .ret (some 5)] 3
#guard stays [.op (.la 0 "x") 1, .op (.la 1 "y") 2, .op (.mv 5 0) 3, .op (.store (.int .int) 5 0 1) 4, .ret none] 2
#guard stays [.op (.mv 5 0) 1, .ret (some 5)] 0

-- The check refuses the same.
private def h : Graph := { code := #[.op (.la 0 "x") 1, .op (.mv 5 0) 2, .ret (some 5)], entry := 0 }
#guard Coalesce.check h (Allocate.liveness h) #[none, some (0, 5), none]
#guard !Coalesce.check h (Allocate.liveness h) #[some (0, 5), some (0, 5), none]
#guard !Coalesce.check h (Allocate.liveness h) #[none, some (1, 5), none]
#guard !Coalesce.check h #[0, 0, 0] #[none, some (0, 5), none]

end SimplifyTests
