-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scoping

/-!
# What the rules of scopes determine

`Scoped.unique`: the rules say of a tree at most one thing that holds behind it.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- A `_Static_assert` declaration has one part. -/
theorem plain_declaration {ss : Tree} {ds : List Tree} (h : plain .declaration (ss :: ds) = true) :
    ds = [] := by
  unfold plain at h
  split at h <;> first | (split at h <;> first | (cases h; done) | simp_all) | simp_all

mutual
theorem Scoped.unique {Γ Γ₁ Γ₂ : Names} {t : Tree} (h : Scoped Γ t Γ₁) (h' : Scoped Γ t Γ₂) : Γ₁ = Γ₂ := by
  cases h with
  | leaf => cases h'; rfl
  | typedefName => cases h' with | typedefName => rfl | plain hp => simp [plain] at hp
  | name => cases h' with | name => rfl | plain hp => simp [plain] at hp
  | identifiers _ h =>
    cases h' with | identifiers _ h' => exact ScopedList.unique h h' | plain hp => simp [plain] at hp
  | enumerator h =>
    cases h' with | enumerator h' => rw [ScopedList.unique h h'] | plain hp => simp [plain] at hp
  | declaration ho h1 h2 =>
    cases h' with
    | declaration _ h1' h2' => cases Scoped.unique h1 h1'; exact InitsList.unique h2 h2'
    | plain hp h' =>
      cases plain_declaration hp; cases h2
      cases h' with | cons h1' h2' => cases h2'; exact Scoped.unique h1 h1'
  | members ho h =>
    cases h' with
    | members _ h' => exact ScopedList.unique h h'
    | plain _ h' => exact ScopedList.unique h h'
  | typeName ho h =>
    cases h' with | typeName _ h' => exact ScopedList.unique h h' | plain hp => simp [plain] at hp
  | parameter _ h1 hn _ h2 =>
    cases h' with
    | parameter _ h1' hn' _ h2' =>
      cases Scoped.unique h1 h1'; cases Scoped.unique h2 h2'; rw [hn] at hn'; cases hn'; rfl
    | unnamed _ hn' => rw [hn' _ (by simp)] at hn; cases hn
    | plain hp => simp [plain] at hp
  | unnamed _ hn h =>
    cases h' with
    | unnamed _ _ h' => exact ScopedList.unique h h'
    | parameter _ _ hn' => rw [hn _ (by simp)] at hn'; cases hn'
    | plain hp => simp [plain] at hp
  | parameters => cases h' with | parameters => rfl | plain hp => simp [plain] at hp
  | compound => cases h' with | compound => rfl | plain hp => simp [plain] at hp
  | selection => cases h' with | selection => rfl | plain hp => simp [plain] at hp
  | iteration => cases h' with | iteration => rfl | plain hp => simp [plain] at hp
  | function _ h1 h2 hn _ _ =>
    cases h' with
    | function _ h1' h2' hn' _ _ =>
      cases Scoped.unique h1 h1'; cases Scoped.unique h2 h2'; rw [hn] at hn'; cases hn'; rfl
    | plain hp => simp [plain] at hp
  | plain hp h =>
    cases h' with
    | plain _ h' => exact ScopedList.unique h h'
    | declaration _ h1' h2' =>
      cases plain_declaration hp; cases h2'
      cases h with | cons h1 h2 => cases h2; exact Scoped.unique h1 h1'
    | members _ h' => exact ScopedList.unique h h'
    | _ => simp [plain] at hp
termination_by sizeOf t

theorem ScopedList.unique {Γ Γ₁ Γ₂ : Names} {ts : List Tree} (h : ScopedList Γ ts Γ₁)
    (h' : ScopedList Γ ts Γ₂) : Γ₁ = Γ₂ := by
  cases h with
  | nil => cases h'; rfl
  | cons h1 h2 => cases h' with | cons h1' h2' => cases Scoped.unique h1 h1'; exact ScopedList.unique h2 h2'
termination_by sizeOf ts

theorem Inits.unique {td : Bool} {Γ Γ₁ Γ₂ : Names} {t : Tree} (h : Inits td Γ t Γ₁)
    (h' : Inits td Γ t Γ₂) : Γ₁ = Γ₂ := by
  cases h with
  | leaf => cases h'; rfl
  | list h => cases h' with | list h' => exact InitsList.unique h h'
  | declarator h1 hn h2 =>
    cases h' with
    | declarator h1' hn' h2' =>
      cases Scoped.unique h1 h1'; rw [hn] at hn'; cases hn'; exact ScopedList.unique h2 h2'
termination_by sizeOf t

theorem InitsList.unique {td : Bool} {Γ Γ₁ Γ₂ : Names} {ts : List Tree} (h : InitsList td Γ ts Γ₁)
    (h' : InitsList td Γ ts Γ₂) : Γ₁ = Γ₂ := by
  cases h with
  | nil => cases h'; rfl
  | cons h1 h2 => cases h' with | cons h1' h2' => cases Inits.unique h1 h1'; exact InitsList.unique h2 h2'
termination_by sizeOf ts
end

theorem Parts.unique {Γ Γ₁ Γ₂ : Names} {ts : List Tree} (h : Parts Γ ts Γ₁) (h' : Parts Γ ts Γ₂) :
    Γ₁ = Γ₂ := by
  induction ts generalizing Γ with
  | nil => cases h; cases h'; rfl
  | cons t ts ih =>
    cases h with
    | block hs _ h =>
      cases h' with | block _ _ h' => exact ih h h' | part hs' => rw [hs] at hs'; cases hs'
    | part hs h1 h =>
      cases h' with
      | block hs' => rw [hs] at hs'; cases hs'
      | part _ h1' h' => cases Scoped.unique h1 h1'; exact ih h h'

theorem Params.unique {Γ : Names} {s₁ s₂ : Scope} {t : Tree} (h : Params Γ t s₁) (h' : Params Γ t s₂) :
    s₁ = s₂ := by
  cases h with
  | leaf => cases h'; rfl
  | here hn h =>
    cases h' with
    | here _ h' => rw [h.unique h']
    | none _ hne => exact absurd rfl (hne _ _ _)
    | outer hn' => rw [hn] at hn'; cases hn'
  | none hn hne =>
    cases h' with
    | here => exact absurd rfl (hne _ _ _)
    | none => rfl
    | outer hn' => rw [hn] at hn'; cases hn'
    | paren => cases hn
  | outer hn hp h =>
    cases h' with
    | here hn' | none hn' => rw [hn] at hn'; cases hn'
    | outer _ _ h' => exact Params.unique h h'
    | paren => cases hp
  | paren h =>
    cases h' with
    | none hn => cases hn
    | outer _ hp => cases hp
    | paren h' => exact Params.unique h h'
  | declarator h => cases h' with | declarator h' => exact Params.unique h h'
  | pointer h => cases h' with | pointer h' => exact Params.unique h h'
termination_by sizeOf t

end safecc.Front.Scoping
