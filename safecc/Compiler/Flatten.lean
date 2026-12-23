-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Flat

/-!
# Pass 1: Flatten

Translates the core language into the flat language
(`safecc.Compiler.Flat`): each expression becomes code that leaves its
value in a temporary.

## Temporaries

Temporaries are allocated by *depth*, like a stack: an expression
translated at depth `d` leaves its value in temporary `d` and uses only
temporaries numbered `d` and up. Its operands go to `d` (the first) and
`d + 1`, `d + 2`, … (the later ones), so the value of an earlier operand is
never overwritten by a later one. Statement-level expressions use depth 0.
The number of temporaries a function needs is the depth of its deepest
expression; reusing them is left to register allocation.

## Order of evaluation

The code computes operands in the order of the C semantics, which fixes
the order the standard leaves unspecified (§6.5p3): left to right. The
simulation proof (`safecc.Compiler.FlattenProof`) shows that the flat
program behaves as the C program does.
-/

namespace safecc.Compiler.Flatten

open safecc.C (Expr Fun Prog)
open Flat (Code Instr Temp)

/-- Whether the called expression names a function (§6.3.2.1p4). -/
def named : Expr → Bool
  | .funcAddr _ => true
  | _ => false

/-- What a call of the expression `f` calls: the function it names, or the
one its value in temporary `d` points to. -/
def callee (d : Temp) : Expr → Flat.Callee
  | .funcAddr g => .fn g
  | _ => .tmp d

mutual

/-- Code leaving the address of the lvalue `e` in temporary `d`. -/
def trLv (d : Temp) : Expr → Code
  | .var x => .instr (.addrOf d x)
  | .deref e => trRv d e
  | .member e kd tag f => .seq (trLv d e) (.instr (.member d d kd tag f))
  | _ => .skip

/-- Code leaving the value of the rvalue `e` in temporary `d`. -/
def trRv (d : Temp) : Expr → Code
  | .intConst k v => .instr (.const d k v)
  | .nullPtr _ => .instr (.null d)
  | .load t e => .seq (trLv d e) (.instr (.load d t d))
  | .addrOf e | .decay e => trLv d e
  | .funcAddr f => .instr (.funcAddr d f)
  | .unop op k e => .seq (trRv d e) (.instr (.unop d op k d))
  | .lnot e => .seq (trRv d e) (.instr (.lnot d d))
  | .binop op k e1 e2 => .seq (trRv d e1) (.seq (trRv (d + 1) e2) (.instr (.binop d op k d (d + 1))))
  | .cmp op k e1 e2 => .seq (trRv d e1) (.seq (trRv (d + 1) e2) (.instr (.cmp d op k d (d + 1))))
  | .ptrCmp op e1 e2 =>
    .seq (trRv d e1) (.seq (trRv (d + 1) e2) (.instr (.ptrCmp d op d (d + 1))))
  | .ptrAdd elem e1 e2 =>
    .seq (trRv d e1) (.seq (trRv (d + 1) e2) (.instr (.ptrAdd d elem d (d + 1))))
  | .ptrDiff elem e1 e2 =>
    .seq (trRv d e1) (.seq (trRv (d + 1) e2) (.instr (.ptrDiff d elem d (d + 1))))
  | .cast _ dst e => .seq (trRv d e) (.instr (.cast d dst d))
  | .logAnd e1 e2 =>
    .seq (trRv d e1) (.ite d (.seq (trRv d e2) (.instr (.truth d d))) (.instr (.bool d false)))
  | .logOr e1 e2 =>
    .seq (trRv d e1) (.ite d (.instr (.bool d true)) (.seq (trRv d e2) (.instr (.truth d d))))
  | .cond c e1 e2 => .seq (trRv d c) (.ite d (trRv d e1) (trRv d e2))
  | .assign t lhs rhs =>
    .seq (trLv d lhs) (.seq (trRv (d + 1) rhs) (.instr (.store d t d (d + 1))))
  | .assignOp lk op ck post lhs rhs =>
    -- the object is read after the right operand (§6.5.16.2p3)
    .seq (trLv d lhs) (.seq (trRv (d + 2) rhs)
      (.seq (.instr (.loadInt (d + 1) lk d)) (.instr (.assignOp d lk op ck post d (d + 1) (d + 2)))))
  | .ptrAssignAdd elem post lhs n =>
    .seq (trLv d lhs) (.seq (trRv (d + 2) n)
      (.seq (.instr (.loadPtr (d + 1) elem d)) (.instr (.ptrAssignAdd d elem post d (d + 1) (d + 2)))))
  | .vload k e => .seq (trLv d e) (.instr (.vload d k d))
  | .vstore k lhs rhs =>
    .seq (trLv d lhs) (.seq (trRv (d + 1) rhs) (.instr (.vstore d k d (d + 1))))
  | .comma e1 e2 => .seq (trRv d e1) (trRv d e2)
  | .call fty f args =>
    -- a function that is named needs no temporary for its address
    .seq (if named f then .skip else trRv d f) (.seq (trArgs (d + 1) args)
      (.instr (.call d fty (callee d f) (List.range' (d + 1) args.length))))
  | .var _ | .deref _ | .member .. => .skip

/-- Code leaving the values of `es` in temporaries `d`, `d + 1`, …. -/
def trArgs (d : Temp) : List Expr → Code
  | [] => .skip
  | e :: es => .seq (trRv d e) (trArgs (d + 1) es)

end

/-- Translate the condition of a `for` statement. -/
def trCond (c : Option Expr) : Option (Code × Temp) := c.map fun c => (trRv 0 c, 0)

/-- Translate the step of a `for` statement. -/
def trStep (st : Option Expr) : Option Code := st.map (trRv 0)

/-- Translate a statement. -/
def trStmt : safecc.C.Stmt → Flat.Stmt
  | .skip => .skip
  | .expr e => .code (trRv 0 e)
  | .seq s1 s2 => .seq (trStmt s1) (trStmt s2)
  | .ite c s1 s2 => .ite (trRv 0 c) 0 (trStmt s1) (trStmt s2)
  | .while c body => .while (trRv 0 c) 0 (trStmt body)
  | .doWhile body c => .doWhile (trStmt body) (trRv 0 c) 0
  | .for cond step body => .for (trCond cond) (trStep step) (trStmt body)
  | .break => .break
  | .continue => .continue
  | .return e => .return (e.map fun e => (trRv 0 e, 0))
  | .block decls body => .block decls (trStmt body)
  | .labeled l s => .labeled l (trStmt s)
  | .switch k e body => .switch k (trRv 0 e) 0 (trStmt body)
  | .goto l => .goto l
  | .uninit x t => .uninit x t

/-- Translate a function. -/
def trFun (f : Fun safecc.C.Stmt) : Fun Flat.Stmt := { f with body := trStmt f.body }

/-- Translate a program. -/
def trProg (p : Prog safecc.C.Stmt) : Prog Flat.Stmt := { p with funs := p.funs.map trFun }

end safecc.Compiler.Flatten
