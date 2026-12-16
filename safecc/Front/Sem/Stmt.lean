-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Assign

/-!
# The surface semantics of statements

The third fragment of the surface semantics: statements built from the
expressions of the first two fragments (`safecc.Front.Sem.Int`,
`safecc.Front.Sem.Assign`) without declarations. Expression and null
statements (§6.8.3), `if` with and without `else` (§6.8.4.1), `while`
(§6.8.5.1), `break` and `continue` (§6.8.6.2, §6.8.6.3), and compound
statements whose block items are statements (§6.8.2).

The semantics is a relation (`Exec`) between a memory, a statement and
how its execution ends: normally, by `break` or by `continue`, with the
memory then, or with undefined behaviour. A statement whose execution
does not end, a `while` loop that runs forever, is related to nothing.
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
with the memory then, or with undefined behaviour. -/
inductive SRes where
  | ok (o : Out) (m : Mem)
  | ub (u : UB)

variable (dm : DataModel) (σ : Denv)

/-- Whether an expression is of the first two fragments. -/
def exprOk (e : Ast.Expr) : Bool := (ty dm σ e).isSome || (tyA dm σ e).isSome

/-- The memory after an expression evaluated as a void expression, for
its side effect (§6.8.3p2), or the undefined behaviour of its
evaluation. -/
def eff (m : Mem) (e : Ast.Expr) : Except UB Mem :=
  if (tyA dm σ e).isSome then (exec dm σ m e).map Prod.snd else (val dm σ m e).map fun _ => m

mutual
/-- Whether a statement is of the fragment. A controlling expression is
of the first fragment and of integer type, which is scalar (§6.8.4.1p1,
§6.8.5p2). -/
def stmtOk : Ast.Stmt → Bool
  | .expr none | .break | .continue => true
  | .expr (some e) => exprOk dm σ e
  | .ifThen c t => (ty dm σ c).isSome && stmtOk t
  | .ifElse c t e => (ty dm σ c).isSome && stmtOk t && stmtOk e
  | .while c b => (ty dm σ c).isSome && stmtOk b
  | .compound items => itemsOk items
  | _ => false

def itemsOk : List Ast.BlockItem → Bool
  | [] => true
  | .stmt _ s :: rest => stmtOk s && itemsOk rest
  | .decl .. :: _ => false
end

mutual
/-- The execution of a statement of the fragment in memory `m` ends with
`r`.
- An expression statement evaluates its expression for its side effect
  (§6.8.3p2).
- `if` executes its first substatement where the controlling expression
  is not 0, and otherwise its `else` substatement if it has one
  (§6.8.4.1p2).
- `while` evaluates its controlling expression before each execution of
  its body, and executes the body as long as it is not 0 (§6.8.5.1p1);
  `break` ends the loop and `continue` the execution of the body
  (§6.8.6.3p2, §6.8.6.2p2).
- A compound statement executes its block items in order (§6.8p3); a
  `break` or `continue` ends it and passes on. -/
inductive Exec : Mem → Ast.Stmt → SRes → Prop
  | null {m} : Exec m (.expr none) (.ok .normal m)
  | expr {m e m'} : eff dm σ m e = .ok m' → Exec m (.expr (some e)) (.ok .normal m')
  | exprUB {m e u} : eff dm σ m e = .error u → Exec m (.expr (some e)) (.ub u)
  | ifThenT {m c t x r} : val dm σ m c = .ok x → x ≠ 0 → Exec m t r → Exec m (.ifThen c t) r
  | ifThenF {m c t} : val dm σ m c = .ok 0 → Exec m (.ifThen c t) (.ok .normal m)
  | ifThenUB {m c t u} : val dm σ m c = .error u → Exec m (.ifThen c t) (.ub u)
  | ifElseT {m c t e x r} : val dm σ m c = .ok x → x ≠ 0 → Exec m t r → Exec m (.ifElse c t e) r
  | ifElseF {m c t e r} : val dm σ m c = .ok 0 → Exec m e r → Exec m (.ifElse c t e) r
  | ifElseUB {m c t e u} : val dm σ m c = .error u → Exec m (.ifElse c t e) (.ub u)
  | whileF {m c b} : val dm σ m c = .ok 0 → Exec m (.while c b) (.ok .normal m)
  | whileUB {m c b u} : val dm σ m c = .error u → Exec m (.while c b) (.ub u)
  | whileBrk {m c b x m'} : val dm σ m c = .ok x → x ≠ 0 → Exec m b (.ok .brk m') →
      Exec m (.while c b) (.ok .normal m')
  | whileBodyUB {m c b x u} : val dm σ m c = .ok x → x ≠ 0 → Exec m b (.ub u) →
      Exec m (.while c b) (.ub u)
  | whileNext {m c b x o m' r} : val dm σ m c = .ok x → x ≠ 0 → Exec m b (.ok o m') →
      o ≠ .brk → Exec m' (.while c b) r → Exec m (.while c b) r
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
