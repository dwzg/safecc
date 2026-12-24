-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Stmt
import safecc.Front.Sem.PEff

/-!
# Statements over pointers, structures and side effects

The statements of `safecc.Front.Sem.Stmt` (expression and null
statements, `if`, `while`, `do`, `for` without a declaration, `break`,
`continue` and compound statements) built from the expressions of
`safecc.Front.Sem.PEff`: objects of integer, pointer, array, structure
and union type, with assignments, compound assignments, `++` and `--`
through pointers among their operands. `Exec` is the relation of
`safecc.Front.Sem.Stmt`, with the expressions evaluated by `qval`.

A controlling expression has scalar type (§6.8.4.1p1, §6.8.5p2): an
integer, or a pointer, which "compares unequal to 0" (§6.8.4.1p2,
§6.8.5p4) where it is not a null pointer (§6.3.2.3p3, §6.5.9p6).
-/

namespace safecc.Front.Sem

open safecc.C

variable (dm : DataModel) (σ : PEnv)

/-- The value of a controlling expression, compared with 0, and the
memory after its side effects (§6.8p4). An integer is its own value; a
pointer compares equal to 0 where it is a null pointer (§6.3.2.3p3,
§6.5.9p6), which gives 0 here, and otherwise 1; comparing a pointer to
an object whose lifetime has ended is undefined (§6.2.4p2). A floating
value gives 1 where it compares unequal to 0, as a NaN does (§F.9.3). -/
def pcval (m : Mem) (c : Ast.Expr) : Except Err (Int × Mem) := do
  let (v, m', _) ← qvalN dm σ m c
  match v with
  | .ptr p =>
    match m'.ptrEq p .null with
    | .ok b => pure (if b then 0 else 1, m')
    | .error u => throw (.ub u)
  | .flt k b => do
    let (x, m2) ← runOp dm σ.fst (.test k b) m'
    pure (x.toInt, m2)
  | v => pure (v.toInt, m')

/-- Whether a conditional operator with a value of the fragment converts one
of its operands to the type of the result (§6.5.15p5, p6): the operand has
another type (§6.3.2.1p2, for an lvalue). A conversion uses the value of the
operand (§6.3p1). -/
def condConv (c a b : Ast.Expr) : Bool :=
  match (qty dm σ (.cond c a b)).map Cl.vt with
  | some t => !(decide ((qty dm σ a).map Cl.vt = some t) && decide ((qty dm σ b).map Cl.vt = some t))
  | none => false

/-- The memory after an expression evaluated as a void expression, for its
side effects (§6.8.3p2, §6.3.2.2p1), or how its evaluation fails:
- a cast to `void` evaluates its operand so (§6.5.4p2), and an expression
  in parentheses is evaluated as the expression is (§6.5.1p5);
- the comma operator evaluates both operands so, the left one first, with a
  sequence point between them (§6.5.17p2): the value of the right one, which
  is that of the operator, is discarded too;
- a conditional operator evaluates its first operand and, after a sequence
  point, one of the others (§6.5.15p4), so: the second if the first compares
  unequal to 0, the third if it compares equal (`pcval`). The value of that
  operand is the operator's, and is discarded too, so a function that it
  calls may end without one (§6.9.1p12). But where the operator converts one
  of the two operands to its type (`condConv`), the conversion uses the
  value, and it is evaluated as another expression is;
- another expression as `qdisc` says. -/
def peff (m : Mem) : Ast.Expr → Except Err Mem
  | .cast tn e =>
    if voidName tn then peff m e else (qdisc dm σ m (.cast tn e)).map fun p => p.2.1
  | .paren e => peff m e
  | .comma a b => do
    let m1 ← peff m a
    peff m1 b
  | .cond c a b =>
    if condConv dm σ c a b then (qdisc dm σ m (.cond c a b)).map fun p => p.2.1
    else do
      let (x, m1) ← pcval dm σ m c
      if x != 0 then peff m1 a else peff m1 b
  | e => (qdisc dm σ m e).map fun p => p.2.1

/-- An integer, a floating or a pointer type: the scalar types of the fragment
(§6.2.5p21). -/
def isIntPtr : CType → Bool
  | .int _ | .pointer .. => true
  | .float k => fragFlt k
  | _ => false

/-- Whether an expression of the fragment has scalar type, as a
controlling expression must (§6.8.4.1p1, §6.8.5p2). -/
def pcondOk (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some c => isIntPtr c.vt
  | none => false

/-- Whether an expression has the type `void`: a cast to `void`
(§6.5.4p5), a call of a function that returns `void` (`vcallOk`, §6.5.2.2p5),
the comma operator with such a right operand (§6.5.17p2), the conditional
operator with two such operands (§6.5.15p5), and one of these in parentheses
(§6.5.1p5). -/
def voidE : Ast.Expr → Bool
  | .cast tn _ => voidName tn
  | .call f args => vcallOk dm σ (.call f args)
  | .paren e => voidE e
  | .comma _ b => voidE b
  | .cond _ a b => voidE a && voidE b
  | _ => false

/-- Whether an expression of the fragment may be evaluated for its side
effects (`peff`): an expression of the fragment, or a call of a function
that returns `void` (`discOk`); a cast of such an expression to `void`
(§6.3.2.2p1, §6.5.4p2), or one in parentheses (§6.5.1p5); the comma operator
on two of them (§6.5.17p2); and the conditional operator on a first operand
of scalar type (§6.5.15p2) and two others of type `void` (§6.5.15p3). -/
def peffOk : Ast.Expr → Bool
  | .cast tn e => if voidName tn then peffOk e else discOk dm σ (.cast tn e)
  | .paren e => peffOk e
  | .comma a b => peffOk a && peffOk b
  | .cond c a b =>
    discOk dm σ (.cond c a b) ||
      pcondOk dm σ c && (voidE dm σ a && voidE dm σ b) && (peffOk a && peffOk b)
  | e => discOk dm σ e

mutual
/-- Whether a statement is of the fragment. -/
def pstmtOk : Ast.Stmt → Bool
  | .expr none | .break | .continue => true
  | .expr (some e) => peffOk dm σ e
  | .ifThen c t => pcondOk dm σ c && pstmtOk t
  | .ifElse c t e => pcondOk dm σ c && pstmtOk t && pstmtOk e
  | .while c b | .doWhile b c => pcondOk dm σ c && pstmtOk b
  | .for i c st b =>
    i.all (peffOk dm σ) && c.all (pcondOk dm σ) && st.all (peffOk dm σ) && pstmtOk b
  | .compound items => pitemsOk items
  | _ => false

/-- Whether block items are of the fragment: statements. -/
def pitemsOk : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => pstmtOk s && pitemsOk rest
  | .decl .. :: _ => false
end

end safecc.Front.Sem
