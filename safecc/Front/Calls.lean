-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Conv

/-!
# The safe profile: calls through stored pointers

A pointer to a function that is read from an object may be a null pointer, and a call through one is
undefined (§6.5.2.2p1, §6.3.2.3p3). For the safe profile the pointer is checked first, as where `*` is applied
to a pointer to an object (`Elab.nullGuard`): `(1 / (f != 0), f)(…)` ends the program there. A parameter that
is a pointer to a function is not checked: each call gives it a function (`Safe.Var.fn`). The proof that the check only
fires where the call is undefined is `Guard.Rel.callPtr`.
-/

namespace safecc.Front.Calls

open safecc safecc.C

mutual

/-- The expression with the pointers of its calls checked, but for those that are the values of the
parameters `ps`. -/
def expr (ps : List Ident) : Expr → Expr
  | .deref e => .deref (expr ps e)
  | .member e k t f => .member (expr ps e) k t f
  | .load t e => .load t (expr ps e)
  | .addrOf e => .addrOf (expr ps e)
  | .decay e => .decay (expr ps e)
  | .unop o k e => .unop o k (expr ps e)
  | .lnot e => .lnot (expr ps e)
  | .binop o k a b => .binop o k (expr ps a) (expr ps b)
  | .cmp o k a b => .cmp o k (expr ps a) (expr ps b)
  | .ptrCmp o a b => .ptrCmp o (expr ps a) (expr ps b)
  | .ptrAdd t a b => .ptrAdd t (expr ps a) (expr ps b)
  | .ptrDiff t a b => .ptrDiff t (expr ps a) (expr ps b)
  | .cast s t e => .cast s t (expr ps e)
  | .logAnd a b => .logAnd (expr ps a) (expr ps b)
  | .logOr a b => .logOr (expr ps a) (expr ps b)
  | .cond c a b => .cond (expr ps c) (expr ps a) (expr ps b)
  | .assign t a b => .assign t (expr ps a) (expr ps b)
  | .assignOp l o c p a b => .assignOp l o c p (expr ps a) (expr ps b)
  | .ptrAssignAdd t p a b => .ptrAssignAdd t p (expr ps a) (expr ps b)
  | .vload k e => .vload k (expr ps e)
  | .vstore k a b => .vstore k (expr ps a) (expr ps b)
  | .comma a b => .comma (expr ps a) (expr ps b)
  | .call t f as =>
    let f := expr ps f
    let param := match f with
      | .load _ (.var x) => ps.contains x
      | _ => false
    .call t (if Elab.heldPtr f && !param then Elab.nullGuard (.pointer {} t) f else f) (exprs ps as)
  | e => e
termination_by structural e => e

/-- `expr` for a list. -/
def exprs (ps : List Ident) : List Expr → List Expr
  | [] => []
  | e :: es => expr ps e :: exprs ps es
termination_by structural es => es

end

/-- `expr` for the expressions of a statement. A block that declares an object with the name of a parameter hides
the parameter (§6.2.1p4). -/
def stmt (ps : List Ident) : Stmt → Stmt
  | .expr e => .expr (expr ps e)
  | .seq a b => .seq (stmt ps a) (stmt ps b)
  | .ite c a b => .ite (expr ps c) (stmt ps a) (stmt ps b)
  | .while c a => .while (expr ps c) (stmt ps a)
  | .doWhile a c => .doWhile (stmt ps a) (expr ps c)
  | .for c st a => .for (c.map (expr ps)) (st.map (expr ps)) (stmt ps a)
  | .return e => .return (e.map (expr ps))
  | .block ds a => .block ds (stmt (ps.filter fun x => !ds.any fun d => d.1 == x) a)
  | .labeled l a => .labeled l (stmt ps a)
  | .switch k e a => .switch k (expr ps e) (stmt ps a)
  | s => s

/-- The program with the pointers of its calls checked. -/
def program (p : Program) : Program :=
  { p with funs := p.funs.map fun fd => { fd with body := stmt (fd.params.map (·.1)) fd.body } }

end safecc.Front.Calls
