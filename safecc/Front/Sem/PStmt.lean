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

/-- The operand of the casts to `void` that an expression is, if any
(§6.5.4p2): a cast to `void` evaluates its operand as a void expression,
for its side effects, and discards the value (§6.3.2.2p1). -/
def unvoid : Ast.Expr → Ast.Expr
  | .cast tn e => if voidName tn then unvoid e else .cast tn e
  | e => e

/-- A call evaluated as a void expression (§6.8.3p2, §6.3.2.2p1): its
arguments by `R`, then, after the sequence point before the call
(§6.5.2.2p10), the function as `call` says. The value is discarded, so
a call without one is defined: of a function that returns `void`
(§6.5.2.2p5) or that reaches the `}` that ends it, whose value is not
used (§6.9.1p12). The value here stands for nothing. -/
def qcallD (R : Mem → Except Err (List SV × Mem × BFoot))
    (call : List SV → Mem → Except Err (Option SV × Mem)) (m : Mem) : Except Err (SV × Mem × BFoot) := do
  let (vs, m1, fp) ← R m
  let (v, m2) ← call vs m1
  pure (v.getD (.int 0), m2, fp.settle)

/-- An expression evaluated as a void expression, for its side effects
(§6.8.3p2): a call of a function an identifier denotes discards its
value, if any (`qcallD`, §6.5.2.2p5, §6.9.1p12); another expression is
evaluated as `qval` says. -/
def qdisc (m : Mem) : Ast.Expr → Except Err (SV × Mem × BFoot)
  | .call (.ident f) args =>
    match σ.ids f with
    | some (.fn g _ ps) => qcallD (fun m => qrunArgs dm σ m args ps) (σ.call g) m
    | _ => qval dm σ m (.call (.ident f) args)
  | e => qval dm σ m e

/-- The memory after an expression evaluated as a void expression, for
its side effects (§6.8.3p2), or how its evaluation fails (`qdisc`). A
cast to `void` evaluates its operand so (§6.3.2.2p1, `unvoid`). -/
def peff (m : Mem) (e : Ast.Expr) : Except Err Mem := (qdisc dm σ m (unvoid e)).map fun p => p.2.1

/-- The value of a controlling expression, compared with 0, and the
memory after its side effects (§6.8p4). An integer is its own value; a
pointer compares equal to 0 where it is a null pointer (§6.3.2.3p3,
§6.5.9p6), which gives 0 here, and otherwise 1; comparing a pointer to
an object whose lifetime has ended is undefined (§6.2.4p2). -/
def pcval (m : Mem) (c : Ast.Expr) : Except Err (Int × Mem) := do
  let (v, m', _) ← qval dm σ m c
  match v with
  | .ptr p =>
    match m'.ptrEq p .null with
    | .ok b => pure (if b then 0 else 1, m')
    | .error u => throw (.ub u)
  | v => pure (v.toInt, m')

/-- An integer or a pointer type: the scalar types of the fragment
(§6.2.5p21). -/
def isIntPtr : CType → Bool
  | .int _ | .pointer .. => true
  | _ => false

/-- Whether an expression of the fragment has scalar type, as a
controlling expression must (§6.8.4.1p1, §6.8.5p2). -/
def pcondOk (e : Ast.Expr) : Bool :=
  match qty dm σ e with
  | some c => isIntPtr c.vt
  | none => false

/-- Whether an expression is a call of a function that returns `void`,
which an identifier denotes, with a prototype and arguments that may be
passed to its parameters (`qtyArgs`, §6.5.2.2p1, p2): an expression of
type `void` (§6.5.2.2p5), which may only be evaluated as a void
expression (§6.3.2.2p1). -/
def vcallOk : Ast.Expr → Bool
  | .call (.ident f) args =>
    !reserved f && match σ.ids f with
      | some (.fn _ r ps) => r == .void && qtyArgs dm σ args ps
      | _ => false
  | _ => false

/-- Whether an expression of the fragment may be evaluated for its
side effects: an expression of the fragment, or a call of a function
that returns `void` (`vcallOk`), cast to `void` or not (§6.3.2.2p1,
§6.5.4p2). -/
def peffOk (e : Ast.Expr) : Bool := (qty dm σ (unvoid e)).isSome || vcallOk dm σ (unvoid e)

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
