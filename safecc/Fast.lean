-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/-!
# Helpers for the compiled compiler

Some functions of the compiler are defined for their proofs and would take
time quadratic in the size of a program. The compiled compiler runs others
in their place, which are proved equal (`@[csimp]`). This module has what
several of them use: hash tables for lists of pairs, and a lemma on loops.
-/

namespace safecc

/-- The table of a list of pairs: for each key, the first value, as
`List.lookup` gives it (`table_get`). -/
def table {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) : Std.HashMap α β :=
  l.foldr (fun e h => h.insert e.1 e.2) ∅

theorem table_get {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (l : List (α × β)) (a : α) : (table l)[a]? = l.lookup a := by
  induction l with
  | nil => simp [table]
  | cons e l ih =>
    obtain ⟨b, v⟩ := e
    simp only [table, List.foldr_cons, List.lookup_cons, Std.HashMap.getElem?_insert] at ih ⊢
    by_cases h : a = b
    · subst h; simp
    · have h1 : (b == a) = false := by simpa using Ne.symm h
      have h2 : (a == b) = false := by simpa using h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Whether the elements of a list are distinct, and not in `s`. -/
def distinctFrom {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [], _ => true
  | a :: l, s => !s.contains a && distinctFrom l (s.insert a)

theorem distinctFrom_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] :
    ∀ (l : List α) (s : Std.HashSet α),
      distinctFrom l s = true ↔ l.Nodup ∧ ∀ a ∈ l, s.contains a = false
  | [], s => by simp [distinctFrom]
  | a :: l, s => by
    simp only [distinctFrom, Bool.and_eq_true, Bool.not_eq_true', distinctFrom_iff l,
      List.nodup_cons, List.mem_cons, Std.HashSet.contains_insert, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun ha => (h3 a ha).1 rfl, h2⟩, fun x hx => ?_⟩
      rcases hx with rfl | hx
      · exact h1
      · exact (h3 x hx).2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3 a (.inl rfl), h2, fun x hx => ⟨fun e => h1 (e ▸ hx), h3 x (.inr hx)⟩⟩

/-- Whether the elements of a list are distinct (`List.Nodup`), with a hash
set. -/
def distinct {α : Type} [BEq α] [Hashable α] (l : List α) : Bool := distinctFrom l ∅

theorem distinct_eq {α : Type} [DecidableEq α] [Hashable α] (l : List α) :
    distinct l = decide l.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [distinct, distinctFrom_iff]

/-- A loop whose state is an image of the state of another one. -/
theorem forIn_image {α σ τ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (ψ : σ → τ)
    {f : α → τ → m (ForInStep τ)} {g : α → σ → m (ForInStep σ)}
    (h : ∀ a s, f a (ψ s) = (do
      match ← g a s with
      | .yield s' => pure (.yield (ψ s'))
      | .done s' => pure (.done (ψ s')))) : ∀ (l : List α) (s : σ),
    forIn l (ψ s) f = (do let s' ← forIn l s g; pure (ψ s'))
  | [], s => by simp
  | a :: l, s => by
    simp only [List.forIn_cons, h, bind_assoc]
    refine bind_congr fun r => ?_
    cases r with
    | yield s' => simp only [pure_bind]; exact forIn_image ψ h l s'
    | done s' => simp

end safecc
