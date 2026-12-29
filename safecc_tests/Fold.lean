-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Fold

/-!
# Pass 9b: addresses in loads and stores, and what must stay

Small graphs of the stack-pointer language, and the instructions the pass
makes of them. Registers: `sp` is 2, `t0` 5, `t1` 6, `a0` 10, `s0` 8.
-/

open safecc safecc.Compiler safecc.Compiler.Stk
open safecc.Compiler.Sel (Op)

namespace FoldTests

private def int : C.CType := .int .int

private def fn (is : List Instr) : FunDef :=
  { name := "f", ret := int, params := [], body := { code := is.toArray, entry := 0 } }

/-- The code of the first function of a program. -/
private def tr (is : List Instr) (others : List (List Instr) := []) : Array Instr :=
  match (Fold.trProg { funs := fn is :: others.map fn, globals := [], composites := [] }).funs with
  | f :: _ => f.body.code
  | [] => #[]

private def addr (d : Nat) (c : Int) : Op := .alui .add d 2 c

/-- Whether an instruction is `d := d`. -/
private def gone : Instr → Bool
  | .op (.mv d a) _ => d == a
  | _ => false

-- `t0 := sp + 8; a0 := *(t0 + 4)`: one load.
private def ld := tr [.op (addr 5 8) 1, .op (.load 10 int 5 4) 2, .ret 0 (some 10)]
#guard gone ld[0]!
#guard match ld[1]! with | .op (.load 10 _ 2 12) 2 => true | _ => false

-- A store, a copy of a struct, and an argument.
private def st := tr [.op (addr 5 8) 1, .op (.store int 5 0 10) 2, .ret 0 none]
#guard gone st[0]!
#guard match st[1]! with | .op (.store _ 2 8 10) 2 => true | _ => false
private def cp := tr [.op (addr 5 8) 1, .op (addr 6 32) 2, .copy (.mem 5 0) (.mem 6 4) 16 4 3, .ret 0 none]
#guard gone cp[0]! && gone cp[1]!
#guard match cp[2]! with | .copy (.mem 2 8) (.mem 2 36) 16 4 3 => true | _ => false
private def arg := tr [.op (addr 5 8) 1, .op (.mv 10 5) 2, .ret 0 (some 10)]
#guard gone arg[0]!
#guard match arg[1]! with | .op (.alui .add 10 2 8) 2 => true | _ => false

-- An address that is needed where paths join, too, stays; so does one in a register that a call keeps.
#guard !gone (tr [.op (addr 5 8) 1, .op (.load 10 int 5 0) 2, .cond 10 3 4, .jump 0 4,
  .op (.load 10 int 5 0) 5, .ret 0 (some 10)])[0]!
#guard !gone (tr [.op (addr 8 8) 1, .op (.load 10 int 8 0) 2, .ret 0 (some 10)])[0]!

-- An offset that does not fit 12 bits stays apart, and so does an address after `sp` has moved.
private def far := tr [.op (addr 5 2000) 1, .op (.load 10 int 5 100) 2, .ret 0 (some 10)]
#guard !gone far[0]!
#guard match far[1]! with | .op (.load 10 _ 5 100) 2 => true | _ => false
private def moved := tr [.op (addr 5 8) 1, .alloc 16 2, .op (.load 10 int 5 0) 3, .ret 16 (some 10)]
#guard !gone moved[0]!
#guard match moved[2]! with | .op (.load 10 _ 5 0) 3 => true | _ => false

-- A function that reads `t0` as it was at its entry, or after a call: the
-- whole program stays as it is.
#guard !gone (tr [.op (addr 5 8) 1, .op (.load 10 int 5 0) 2, .ret 0 (some 10)] [[.ret 0 (some 5)]])[0]!
#guard !gone (tr [.op (addr 5 8) 1, .op (.load 10 int 5 0) 2, .ret 0 (some 10)]
  [[.op (.call 10 int (.fn "f") []) 1, .ret 0 (some 5)]])[0]!

end FoldTests
