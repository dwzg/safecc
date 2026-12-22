-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ConstVal
import safecc.Front.Elab.Conv

/-!
# Constants with no object

The elaborator takes an integer constant expression with the value 0 for
a null pointer constant (`Elab.isNullConst`, `Elab.iceExpr`, §6.3.2.3p3,
§6.6p6), and folds an integer cast from an address constant with no
object, as `offsetof` is (`Elab.closedConst`, §6.6p9, §7.19p3). Such a
core expression designates no object and no function and calls nothing,
so that its evaluation does not depend on the objects and functions of
the program (`closed_eval`); then the folding of constants is correct
without the hypotheses on them that `constVal_eval` takes
(`closed_const`): the core evaluates the expression to the constant and
leaves memory as it is.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

/-- The context without objects with static storage duration and without
functions. -/
def bareCtx (ctx : Ctx Stmt) : Ctx Stmt := { ctx with globals := [], funPtrs := [] }

theorem iceExpr_closed : ∀ e : Expr, iceExpr e = true → closedConst e = true
  | .intConst .., _ => rfl
  | .unop _ _ e, h | .lnot e, h => by
    simp only [iceExpr, closedConst] at h ⊢; exact iceExpr_closed e h
  | .cast src dst e, h => by
    cases src <;> cases dst <;> simp only [iceExpr, closedConst, reduceCtorEq] at h ⊢
    exact iceExpr_closed e h
  | .binop _ _ a b, h | .cmp _ _ a b, h | .logAnd a b, h | .logOr a b, h => by
    simp only [iceExpr, closedConst, Bool.and_eq_true] at h ⊢
    exact ⟨iceExpr_closed a h.1, iceExpr_closed b h.2⟩
  | .cond c a b, h => by
    simp only [iceExpr, closedConst, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iceExpr_closed c h.1.1, iceExpr_closed a h.1.2⟩, iceExpr_closed b h.2⟩
  | .nullPtr _, h | .var _, h | .deref _, h | .member .., h | .load .., h | .addrOf _, h
  | .decay _, h | .funcAddr _, h | .ptrCmp .., h | .ptrAdd .., h | .ptrDiff .., h
  | .assign .., h | .assignOp .., h | .ptrAssignAdd .., h | .vload .., h | .vstore .., h
  | .comma .., h | .call .., h => by simp [iceExpr] at h

/-- A core expression that designates no object and no function and calls
nothing evaluates as it does without the objects with static storage
duration, the functions and the local variables. -/
theorem closed_eval (ctx : Ctx Stmt) (env : C.Env) : ∀ (fuel : Nat) (e : Expr),
    closedConst e = true →
      evalRv ctx env fuel e = evalRv (bareCtx ctx) [] fuel e ∧
        evalLv ctx env fuel e = evalLv (bareCtx ctx) [] fuel e
  | 0, _, _ => ⟨by simp [evalRv], by simp [evalLv]⟩
  | n + 1, e, h => by
    have ih := closed_eval ctx env n
    cases e with
    | intConst k v => exact ⟨by simp only [evalRv] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | nullPtr t => exact ⟨by simp only [evalRv] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | deref e =>
      simp only [closedConst] at h
      refine ⟨by simp only [evalRv] <;> rfl, ?_⟩
      simp only [evalLv, (ih e h).1]
    | member e k tag f =>
      simp only [closedConst] at h
      refine ⟨by simp only [evalRv] <;> rfl, ?_⟩
      simp only [evalLv, (ih e h).2] <;> rfl
    | addrOf e | decay e =>
      simp only [closedConst] at h
      exact ⟨by simp only [evalRv, (ih e h).2] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | unop op k e =>
      simp only [closedConst] at h
      exact ⟨by simp only [evalRv, (ih e h).1] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | lnot e =>
      simp only [closedConst] at h
      exact ⟨by simp only [evalRv, (ih e h).1] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | cast src dst e =>
      simp only [closedConst] at h
      exact ⟨by simp only [evalRv, (ih e h).1] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | binop op k a b =>
      simp only [closedConst, Bool.and_eq_true] at h
      exact ⟨by simp only [evalRv, (ih a h.1).1, (ih b h.2).1] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | cmp op k a b =>
      simp only [closedConst, Bool.and_eq_true] at h
      exact ⟨by simp only [evalRv, (ih a h.1).1, (ih b h.2).1] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | ptrAdd elem a b =>
      simp only [closedConst, Bool.and_eq_true] at h
      exact ⟨by simp only [evalRv, (ih a h.1).1, (ih b h.2).1] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | logAnd a b | logOr a b =>
      simp only [closedConst, Bool.and_eq_true] at h
      exact ⟨by simp only [evalRv, (ih a h.1).1, (ih b h.2).1] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | cond c a b =>
      simp only [closedConst, Bool.and_eq_true] at h
      have hab : ∀ x : Bool, evalRv ctx env n (if x then a else b) =
          evalRv (bareCtx ctx) [] n (if x then a else b) := by
        intro x; cases x
        · exact (ih b h.2).1
        · exact (ih a h.1.2).1
      exact ⟨by simp only [evalRv, (ih c h.1.1).1, hab] <;> rfl, by simp only [evalLv] <;> rfl⟩
    | _ => simp [closedConst] at h

/-- **The folding of a constant with no object is correct**: when the core
evaluates a core expression that designates no object and no function
and calls nothing (`closedConst`), which `Elab.constVal` folds to `c`, it
leaves memory as it is and its value is `c` (`CValIs`); a pointer with a
null base has the provenance of an exposed object, if any (`CExp`). -/
theorem closed_const {dm : DataModel} {tenv : TypeEnv} {static : Ident → Bool}
    {ctx : Ctx Stmt} {env : C.Env} (hdm : ctx.dm = dm) (hte : TExt tenv ctx.tenv)
    (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    {fuel : Nat} {e : Expr} {c : CVal} {w : Value} {m m' : Mem}
    (hcl : closedConst e = true) (h : Elab.constVal dm tenv static e = some c)
    (he : evalRv ctx env fuel e m = .ok (w, m')) :
    m' = m ∧ CValIs (bareCtx ctx) c w ∧ CExp m c w := by
  rw [(closed_eval ctx env fuel e hcl).1] at he
  exact (const_ok (ctx := bareCtx ctx) (env := []) hdm hte hsz (fun _ _ => rfl)
    (fun _ _ h => by simp [bareCtx] at h) (.of_none fun _ _ => rfl) fuel).1 e c w m m' h he

end safecc.Front.Sem
