-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Stmt
import safecc.Front.Elab.Stmt

/-!
# Block items without compound literals

The elaborator names the object of the compound literal of a block item
before the item (`Elab.withLit`, `Elab.itemLit`). The fragments of
integer expressions have no compound literal (`tyE_lits`): for their
block items the elaborator does what it did before.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

theorem withLit_false {α : Type} {it : Ast.BlockItem} {p : E α} (h : itemLit it = false) :
    withLit it p = p := by
  simp only [itemLit, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  simp [withLit, h]

theorem target_lits {σ : Denv} {e : Ast.Expr} {r : IntKind × Pointer} (h : target σ e = some r) :
    litsE e = 0 := by
  cases e <;> simp_all [target, litsE]

/-- An integer expression of the fragment has no compound literal. -/
theorem tyE_lits (dm : DataModel) (σ : Denv) :
    ∀ (e : Ast.Expr) {k : IntKind}, tyE dm σ e = some k → litsE e = 0
  | .const _, _, _ | .ident _, _, _ => by simp [litsE]
  | .paren e, _, h => by simp only [tyE] at h; simp [litsE, tyE_lits dm σ e h]
  | .unary op e, _, h => by
    simp only [tyE] at h
    split at h
    · simp [litsE, tyE_lits dm σ e (by assumption)]
    · cases h
  | .binary op a b, _, h | .comma a b, _, h => by
    simp only [tyE] at h
    split at h
    · simp [litsE, tyE_lits dm σ a (by assumption), tyE_lits dm σ b (by assumption)]
    · cases h
  | .cond c a b, _, h => by
    simp only [tyE] at h
    split at h
    · simp [litsE, tyE_lits dm σ c (by assumption), tyE_lits dm σ a (by assumption),
        tyE_lits dm σ b (by assumption)]
    · cases h
  | .assign op l r, _, h => by
    simp only [tyE] at h
    split at h
    · simp [litsE, target_lits (by assumption), tyE_lits dm σ r (by assumption)]
    · cases h
  | .prefix _ l, _, h | .postfix _ l, _, h => by
    simp only [tyE] at h
    split at h
    · simp [litsE, target_lits (by assumption)]
    · cases h
  | .string _, _, h | .generic .., _, h | .index .., _, h | .call .., _, h | .member .., _, h
  | .compound .., _, h | .sizeofE _, _, h | .sizeofT _, _, h | .alignofT _, _, h
  | .cast .., _, h => by simp [tyE] at h

/-- A statement of the fragment of `elab_stmt` is no block item with a
compound literal. -/
theorem stmtOk_itemLit {dm : DataModel} {σ : Denv} {st : Ast.Stmt} (l : Nat)
    (h : stmtOk dm σ st = true) : itemLit (.stmt l st) = false := by
  cases st with
  | expr e =>
    cases e with
    | none => rfl
    | some e =>
      simp only [stmtOk, exprOk, Option.isSome_iff_exists] at h
      obtain ⟨k, hk⟩ := h
      simp [itemLit, itemLit?, tyE_lits dm σ e hk]
  | «return» e => cases e <;> simp [stmtOk] at h
  | _ => rfl

end safecc.Front.Sem
