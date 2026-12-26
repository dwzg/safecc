-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Effect

/-!
# The surface semantics of statements

The third fragment of the surface semantics: statements without
declarations, built from the integer expressions of
`safecc.Front.Sem.Effect`, whose operands may have side effects.
Expression and null statements (§6.8.3), `if` with and without `else`
(§6.8.4.1), `while`, `do` and `for` without a declaration (§6.8.5.1 to
§6.8.5.3), `break` and `continue` (§6.8.6.2, §6.8.6.3), and compound
statements whose block items are statements (§6.8.2).

The semantics is a relation (`Exec`) between a memory, a statement and
how its execution ends: normally, by `break` or by `continue`, with the
memory then; with undefined behaviour; or with unsequenced accesses to
an object, which are undefined behaviour too (§6.5p2). A statement whose
execution does not end, a loop that runs forever, is related to nothing.

Each full expression is followed by a sequence point (§6.8p4), so the
side effects of a controlling expression are complete before the
statement it controls runs, and a full expression's accesses are not
compared with those of another.

`Exec` takes the evaluation of expressions as parameters, so that the
statements over other expressions (`safecc.Front.Sem.PStmt`) share it.
-/

namespace safecc.Front.Sem

open safecc.C

/-- How the execution of a statement of the fragment completes: it
reaches its end, or a `break` or `continue` statement passes control on
(§6.8.6.2p2, §6.8.6.3p2). -/
inductive Out where
  | normal
  | brk
  | cont
  deriving DecidableEq, Repr

/-- How the execution of a statement of the fragment ends: completed,
with the memory then; with an undefined behaviour of the core semantics;
or with unsequenced accesses (§6.5p2). -/
inductive SRes where
  | ok (o : Out) (m : Mem)
  | ub (u : UB)
  | unseq

/-- The end of an execution an expression's failure gives. -/
def ofErr : Err → SRes
  | .ub u => .ub u
  | .unseq => .unseq
  -- the expressions here have no operation that needs storage (`FpStore`)
  | .room => .unseq
  -- nor one that keeps a value in an object of the implementation
  | .clobbered => .unseq

/-- Whether an execution ended without completing. -/
def SRes.failed : SRes → Bool
  | .ok .. => false
  | _ => true

variable (dm : DataModel) (σ : Denv)

/-- Whether an expression is of the fragment. -/
def exprOk (e : Ast.Expr) : Bool := (tyE dm σ e).isSome

/-- The memory after an expression evaluated as a void expression, for
its side effects (§6.8.3p2), or how its evaluation fails. -/
def eff (m : Mem) (e : Ast.Expr) : Except Err Mem := (run dm σ m e).map fun p => p.2.1

/-- The value of a controlling expression and the memory after its side
effects, which the sequence point after the full expression completes
(§6.8p4). -/
def cval (m : Mem) (c : Ast.Expr) : Except Err (Int × Mem) :=
  (run dm σ m c).map fun p => (p.1, p.2.1)

/-- The controlling expression of a `for` statement; an omitted one is
replaced by a nonzero constant (§6.8.5.3p2). -/
def condv (cv : Mem → Ast.Expr → Except Err (Int × Mem)) (m : Mem) :
    Option Ast.Expr → Except Err (Int × Mem)
  | none => .ok (1, m)
  | some c => cv m c

/-- The memory after the third clause of a `for` statement, evaluated as
a void expression after each execution of the body (§6.8.5.3p1); an
omitted one does nothing (§6.8.5.3p2). -/
def stepv (ef : Mem → Ast.Expr → Except Err Mem) (m : Mem) : Option Ast.Expr → Except Err Mem
  | none => .ok m
  | some e => ef m e

mutual
/-- Whether a statement is of the fragment. A controlling expression is
of integer type, which is scalar (§6.8.4.1p1, §6.8.5p2). -/
def stmtOk : Ast.Stmt → Bool
  | .expr none | .break | .continue => true
  | .expr (some e) => exprOk dm σ e
  | .ifThen c t => exprOk dm σ c && stmtOk t
  | .ifElse c t e => exprOk dm σ c && stmtOk t && stmtOk e
  | .while c b | .doWhile b c => exprOk dm σ c && stmtOk b
  | .for i c st b =>
    i.all (exprOk dm σ) && c.all (exprOk dm σ) && st.all (exprOk dm σ) && stmtOk b
  | .compound items => itemsOk items
  | _ => false

def itemsOk : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => stmtOk s && itemsOk rest
  | .decl .. :: _ => false
end

variable (ef : Mem → Ast.Expr → Except Err Mem) (cv : Mem → Ast.Expr → Except Err (Int × Mem))

mutual
/-- The execution of a statement in memory `m` ends with `r`, where an
expression evaluated for its side effects gives the memory `ef` gives,
and a controlling expression the value and the memory `cv` gives (for
this fragment, `eff` and `cval`). A failure of an expression ends it
(`ofErr`), as does a failure of a substatement (`SRes.failed`).
- An expression statement evaluates its expression for its side effects
  (§6.8.3p2).
- `if` executes its first substatement where the controlling expression
  is not 0, and otherwise its `else` substatement if it has one
  (§6.8.4.1p2).
- `while` evaluates its controlling expression before each execution of
  its body, and executes the body as long as it is not 0 (§6.8.5.1p1);
  `break` ends the loop and `continue` the execution of the body
  (§6.8.6.3p2, §6.8.6.2p2).
- `do` evaluates its controlling expression after each execution of its
  body (§6.8.5.2p1).
- `for` evaluates its first clause once, as a void expression, then
  behaves as `while` with its controlling expression (`condv`), and
  evaluates its third clause after each execution of the body that
  does not end in `break` (`stepv`; §6.8.5.3p1); a `continue` in the
  body passes on to the third clause (§6.8.6.2p2).
- A compound statement executes its block items in order (§6.8p3); a
  `break` or `continue` ends it and passes on. -/
inductive Exec : Mem → Ast.Stmt → SRes → Prop
  | null {m} : Exec m (.expr none) (.ok .normal m)
  | expr {m e m'} : ef m e = .ok m' → Exec m (.expr (some e)) (.ok .normal m')
  | exprErr {m e x} : ef m e = .error x → Exec m (.expr (some e)) (ofErr x)
  | ifThenT {m c t x m1 r} : cv m c = .ok (x, m1) → x ≠ 0 → Exec m1 t r →
      Exec m (.ifThen c t) r
  | ifThenF {m c t m1} : cv m c = .ok (0, m1) → Exec m (.ifThen c t) (.ok .normal m1)
  | ifThenErr {m c t x} : cv m c = .error x → Exec m (.ifThen c t) (ofErr x)
  | ifElseT {m c t e x m1 r} : cv m c = .ok (x, m1) → x ≠ 0 → Exec m1 t r →
      Exec m (.ifElse c t e) r
  | ifElseF {m c t e m1 r} : cv m c = .ok (0, m1) → Exec m1 e r →
      Exec m (.ifElse c t e) r
  | ifElseErr {m c t e x} : cv m c = .error x → Exec m (.ifElse c t e) (ofErr x)
  | whileF {m c b m1} : cv m c = .ok (0, m1) → Exec m (.while c b) (.ok .normal m1)
  | whileErr {m c b x} : cv m c = .error x → Exec m (.while c b) (ofErr x)
  | whileBrk {m c b x m1 m'} : cv m c = .ok (x, m1) → x ≠ 0 →
      Exec m1 b (.ok .brk m') → Exec m (.while c b) (.ok .normal m')
  | whileBodyErr {m c b x m1 r} : cv m c = .ok (x, m1) → x ≠ 0 → Exec m1 b r →
      r.failed = true → Exec m (.while c b) r
  | whileNext {m c b x m1 o m' r} : cv m c = .ok (x, m1) → x ≠ 0 →
      Exec m1 b (.ok o m') → o ≠ .brk → Exec m' (.while c b) r → Exec m (.while c b) r
  | doBrk {m b c m'} : Exec m b (.ok .brk m') → Exec m (.doWhile b c) (.ok .normal m')
  | doBodyErr {m b c r} : Exec m b r → r.failed = true → Exec m (.doWhile b c) r
  | doF {m b c o m' m1} : Exec m b (.ok o m') → o ≠ .brk → cv m' c = .ok (0, m1) →
      Exec m (.doWhile b c) (.ok .normal m1)
  | doCondErr {m b c o m' x} : Exec m b (.ok o m') → o ≠ .brk → cv m' c = .error x →
      Exec m (.doWhile b c) (ofErr x)
  | doNext {m b c o m' x m1 r} : Exec m b (.ok o m') → o ≠ .brk → cv m' c = .ok (x, m1) →
      x ≠ 0 → Exec m1 (.doWhile b c) r → Exec m (.doWhile b c) r
  | forInit {m i c st b m1 r} : ef m i = .ok m1 → Exec m1 (.for none c st b) r →
      Exec m (.for (some i) c st b) r
  | forInitErr {m i c st b x} : ef m i = .error x →
      Exec m (.for (some i) c st b) (ofErr x)
  | forF {m c st b m1} : condv cv m c = .ok (0, m1) →
      Exec m (.for none c st b) (.ok .normal m1)
  | forCondErr {m c st b x} : condv cv m c = .error x → Exec m (.for none c st b) (ofErr x)
  | forBrk {m c st b x m1 m'} : condv cv m c = .ok (x, m1) → x ≠ 0 →
      Exec m1 b (.ok .brk m') → Exec m (.for none c st b) (.ok .normal m')
  | forBodyErr {m c st b x m1 r} : condv cv m c = .ok (x, m1) → x ≠ 0 → Exec m1 b r →
      r.failed = true → Exec m (.for none c st b) r
  | forStepErr {m c st b x m1 o m' y} : condv cv m c = .ok (x, m1) → x ≠ 0 →
      Exec m1 b (.ok o m') → o ≠ .brk → stepv ef m' st = .error y →
      Exec m (.for none c st b) (ofErr y)
  | forNext {m c st b x m1 o m' m'' r} : condv cv m c = .ok (x, m1) → x ≠ 0 →
      Exec m1 b (.ok o m') → o ≠ .brk → stepv ef m' st = .ok m'' →
      Exec m'' (.for none c st b) r → Exec m (.for none c st b) r
  | brk {m} : Exec m .break (.ok .brk m)
  | cont {m} : Exec m .continue (.ok .cont m)
  | block {m items r} : ExecItems m items r → Exec m (.compound items) r

/-- The execution of the block items `items` in memory `m` ends with `r`
(§6.8p3). -/
inductive ExecItems : Mem → List Ast.BlockItem → SRes → Prop
  | nil {m} : ExecItems m [] (.ok .normal m)
  | next {m l s rest m' r} : Exec m s (.ok .normal m') → ExecItems m' rest r →
      ExecItems m (.stmt l s :: rest) r
  | stop {m l s rest r} : Exec m s r → (∀ m', r ≠ .ok .normal m') →
      ExecItems m (.stmt l s :: rest) r
end

end safecc.Front.Sem
