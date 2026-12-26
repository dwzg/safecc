-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Units

/-!
# The parser accepts what has a derivation

`parse_complete`: if the tokens of a translation unit have a derivation that the standard means
(`Scoping.Right`), and the parser refuses no part of it for what it is (`Scoping.taken`), then `parse` succeeds and gives
it. With `parse_sound`, `parse` succeeds if and only if there is such a derivation (`parse_iff`). There
is no other condition: the fuel of the parser is enough, and nothing limits the depth of the program.

**The proof.** `Parse.Reads` and `Parse.Runs` say that a function of the parser reads the tokens of a tree and gives
a syntax tree with this derivation, if the next token cannot go on with it; `Scope/First.lean` has the tables of which
can. Expressions, type names, specifiers, declarators, parameters and initializers contain each other, so they are read
in one induction on the size of the trees (`Parse.good`); the declarations, the statements and the translation unit come
after them.
-/

namespace safecc.Front

open safecc.Front.Ast

namespace Parse

open Scoping

theorem items_length {y : NT} {ts : List Tree} {Γ Γ' : Names} (h : Items y ts Γ Γ') :
    ts.length ≤ (sepYield [] ts).length := by
  induction h with
  | nil => simp
  | @cons t ts _ _ _ h _ ih =>
    rw [sepYield_cons]
    have : 1 ≤ t.yield.length := by
      cases h1 : t.yield with
      | nil => have := h.first []; rw [h1] at this; exact absurd this (none_first _)
      | cons => simp
    simp only [List.map_nil, List.nil_append, List.length_append, List.length_cons]; omega

/-- The parser gives the tree that the standard means, if it takes it. -/
theorem parseRaw_complete {ts : List LTok} {t : Tree} (h : Right (ts.map (·.tok)) t) (ht : taken t = true) :
    ∃ tu, parseRaw ts = .ok tu ∧ TransUnit.tree tu = t := by
  obtain ⟨h1, ⟨Γ, h2⟩, h3⟩ := h
  obtain ⟨a1, a2, a3⟩ := derives_wf h1
  have h4 : Is .translationUnit t initial Γ := ⟨a1, a2, ht, h2⟩
  obtain ⟨i, is, e, h5, h6, -⟩ := h4.items [] (y := .externalDeclaration) (by decide) rfl (by decide) (by decide)
  have h7 : t.yield = sepYield [] (i :: is) := by rw [h6, sepYield_cons]; rfl
  have h8 : At { toks := ts, names := .initial } initial (sepYield [] (i :: is)) := by
    refine ⟨initial_for, by rw [← h7, a3], ?_⟩
    rw [atomicParen_tokens a1 a2 ht] at h3
    rw [← h7]; simpa using h3
  have h9 : (sepYield [] (i :: is)).length = ts.length := by rw [← h7, a3, List.length_map]
  obtain ⟨tu, s, h10, h11⟩ := units_loop (64 + 32 * ts.length) (i :: is) (acc := []) (k := 64 + 32 * ts.length) h5 h8
    (by omega) (by have := items_length h5; omega) (.inr (by simp))
  refine ⟨tu, ?_, ?_⟩
  · show Except.map _ (transUnit _ _ [] _) = _
    rw [h10]; rfl
  · unfold TransUnit.tree
    rw [h11, e]; rfl

end Parse

/-- **The parser accepts what has a derivation.** If `t` is a derivation of the tokens `ts` that the
standard means (`Scoping.Right`; there is no other one, `Scoping.right_unique`), and it has none of the forms that
`Scoping.taken` names, then `parse` succeeds, and its result stands for `t`. -/
theorem parse_complete {ts : List LTok} {t : Tree} (h : Scoping.Right (ts.map (·.tok)) t) (ht : Scoping.taken t = true) :
    ∃ tu, parse ts = .ok tu ∧ TransUnit.tree tu = t := by
  obtain ⟨tu, h1, rfl⟩ := Parse.parseRaw_complete h ht
  refine ⟨tu, ?_, rfl⟩
  obtain ⟨h2, ⟨Γ, h3⟩, h4⟩ := h
  obtain ⟨a1, a2, a3⟩ := Scoping.derives_wf h2
  unfold parse
  rw [h1]
  show (if _ then (if _ then (if _ then _ else _) else _) else _) = _
  rw [ite_eq_left (by simp [Tree.check, a1, a2, a3]), ite_eq_left (Scoping.right_complete a2 h3 h4), ite_eq_left ht]; rfl

/-- **When `parse` succeeds**: if and only if the tokens have a derivation that the standard means, and it has none
of the forms that `Scoping.taken` names. -/
theorem parse_iff {ts : List LTok} : (∃ tu, parse ts = .ok tu) ↔
    ∃ t, Scoping.Right (ts.map (·.tok)) t ∧ Scoping.taken t = true := by
  constructor
  · rintro ⟨tu, h⟩; exact ⟨_, parse_sound h, parse_taken h⟩
  · rintro ⟨t, h, ht⟩; obtain ⟨tu, h1, -⟩ := parse_complete h ht; exact ⟨tu, h1⟩

end safecc.Front
