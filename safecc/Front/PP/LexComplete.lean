-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Lines

/-!
# Phases 1 to 3 reject only what has no meaning

`fileLines_none`: where `fileLines` fails, the specification gives the file no lines
(`safecc.Front.PP.FileIs`). So a file with an unterminated comment or without a
new-line at its end has no meaning, and it is no matter of the lexer. A quote without its
partner is a token here; `Exec` says where it may stand.
-/

namespace safecc.Front.PP

open safecc.Front (Item Lexes trigraphs classify)

theorem blockEnd_complete : ∀ {b r : List Char}, NoClose b → blockEnd (b ++ '*' :: '/' :: r) = some (b, r)
  | [], r, _ => by simp [blockEnd]
  | c :: b, r, h => by
    have h' : NoClose b := fun x y he => h (c :: x) y (by rw [he]; rfl)
    have hc : ¬ (c = '*' ∧ (b ++ '*' :: '/' :: r).head? = some '/') := by
      rintro ⟨rfl, h2⟩
      cases b with
      | nil => simp at h2
      | cons d b =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h2
        subst h2; exact h [] b rfl
    simp only [List.cons_append, blockEnd]
    rw [ite_eq_right hc, blockEnd_complete h']; rfl

theorem takeWhile_line {b x : List Char} (h : '\n' ∉ b) :
    (b ++ x).takeWhile (· != '\n') = b ++ x.takeWhile (· != '\n') := by
  induction b with
  | nil => rfl
  | cons c b ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

theorem go_complete {cs : List Char} {is : List Item} (h : Lexes cs is) : ∀ {n : Nat}, cs.length ≤ n →
    go n cs = .ok is := by
  induction h with
  | nil => intro n _; cases n <;> rfl
  | nl _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n => simp only [go, ↓reduceIte]; rw [ih (by simpa using hn)]; rfl
  | @space c cs is hc _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have : c ≠ '\n' := by rintro rfl; cases hc
      simp only [go, this, ↓reduceIte, hc]; rw [ih (by simpa using hn)]; rfl
  | @block b cs is hb _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [go]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, List.tail_cons,
        blockEnd_complete hb]
      simp only
      rw [ih (by simp only [List.length_cons, List.length_append] at hn; omega)]; rfl
  | @line b cs is hb hx _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [go]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩,
        List.tail_cons]
      have h1 : (b ++ cs).takeWhile (· != '\n') = b := by
        rw [takeWhile_line hb]
        rcases hx with rfl | hx
        · simp
        · cases cs with
          | nil => cases hx
          | cons d cs => simp only [List.head?_cons, Option.some.injEq] at hx; subst hx; simp
      have h2 : (b ++ cs).dropWhile (· != '\n') = cs := by
        have := List.takeWhile_append_dropWhile (p := (· != '\n')) (l := b ++ cs)
        rw [h1] at this; exact List.append_cancel_left this
      rw [h1, h2, ih (by simp only [List.length_cons, List.length_append] at hn; omega)]; rfl
  | @tok k q cs is hs hc h1 h2 hl _ ih =>
    intro n hn
    have hq : q ≠ [] := by
      rintro rfl; rw [show classify [] = none by decide] at hc; cases hc
    obtain ⟨c, r, he⟩ : ∃ c r, q ++ cs = c :: r := by
      cases q with
      | nil => exact absurd rfl hq
      | cons c q => exact ⟨c, q ++ cs, rfl⟩
    have hs' := hs
    rw [he] at hs'
    obtain ⟨h3, h4, h5⟩ := hs'
    cases n with
    | zero => rw [he] at hn; simp at hn
    | succ n =>
      -- the token is the longest prefix
      have hm : tokenLength (q ++ cs) = some q.length := by
        unfold tokenLength
        have hq' : Matches ppTokenRe ((q ++ cs).take q.length) := by
          rw [List.take_left]; exact (classify_spec hc).2
        cases hp : longestPrefix ppTokenRe (q ++ cs) with
        | none => exact absurd hq' (longestPrefix_none hp _ (by simp))
        | some m =>
          obtain ⟨h6, h7, h8⟩ := longestPrefix_some hp
          have : m = q.length := by
            by_cases h9 : q.length < m
            · exact absurd h7 (hl m h9 h6)
            · by_cases h10 : m < q.length
              · exact absurd hq' (h8 _ h10 (by simp))
              · omega
          rw [this]
      have hko : ¬ (k = .other ∧ (c = '\'' ∨ c = '"')) := by
        rintro ⟨rfl, hcq⟩
        obtain ⟨d, rfl⟩ := other_one hc
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        rcases hcq with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
      have hlen : (q ++ cs).length ≤ n + 1 := hn
      rw [he] at hm ⊢
      rw [go]
      rw [ite_eq_right h4, ite_eq_right (by simp [h3]), ite_eq_right (fun h => h5 ⟨h.1, .inl h.2⟩),
        ite_eq_right (fun h => h5 ⟨h.1, .inr h.2⟩), hm]
      simp only
      rw [← he, List.take_left, List.drop_left, hc]
      simp only
      rw [ite_eq_right hko, ih (by
        have : 0 < q.length := List.length_pos_iff.2 hq
        simp only [List.length_append] at hlen; omega)]
      rfl
  | @lone q cs is hq hl _ ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have hc : classify [q] = some .other := by rcases hq with rfl | rfl <;> decide
      have h1 : q ≠ '\n' ∧ isSpace q = false ∧ q ≠ '/' := by rcases hq with rfl | rfl <;> decide
      have hm : tokenLength (q :: cs) = some 1 := by
        unfold tokenLength
        have hq' : Matches ppTokenRe ((q :: cs).take 1) := (classify_spec hc).2
        cases hp : longestPrefix ppTokenRe (q :: cs) with
        | none => exact absurd hq' (longestPrefix_none hp 1 (by simp))
        | some m =>
          obtain ⟨h6, h7, h8⟩ := longestPrefix_some hp
          have : m = 1 := by
            by_cases h9 : 1 < m
            · exact absurd h7 (hl m h9 h6)
            · by_cases h10 : m < 1
              · exact absurd hq' (h8 1 h10 (by simp))
              · omega
          rw [this]
      rw [go]
      rw [ite_eq_right h1.1, ite_eq_right (by simp [h1.2.1]), ite_eq_right (fun h => h1.2.2 h.1),
        ite_eq_right (fun h => h1.2.2 h.1), hm]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, hc]
      rw [ite_eq_left ⟨by trivial, hq⟩, ih (by simpa using hn)]
      rfl

/-- `lex` fails only on a text that has no decomposition into preprocessing tokens. -/
theorem lex_iff {cs : List Char} {is : List Item} : lex cs = .ok is ↔ Lexes cs is :=
  ⟨lex_sound, fun h => go_complete h (Nat.le_refl _)⟩

theorem phases12_complete {src : List Char} (h : EndsWell (trigraphs src)) :
    phases12 src = .ok (splice (trigraphs src)) := by
  unfold phases12
  simp only
  split
  · rename_i h0; rw [h0]; rfl
  · rename_i h0
    rw [ite_eq_right]
    rcases h with h | h | ⟨a, c, h, hc⟩
    · exact absurd h h0
    · rw [h]; decide
    · rw [h]
      rintro (h1 | ⟨-, h1⟩)
      · simp at h1
      · simp at h1; exact hc h1

theorem lines_last {ps : List (Item × Nat)} {ls : List SLine} (h : Lines ps ls) :
    ps = [] ∨ ∃ n, ps.getLast? = some (.nl, n) := by
  induction h with
  | nil => exact .inl rfl
  | @cons its rest n ls _ _ ih =>
    right
    rcases ih with rfl | ⟨m, h⟩
    · exact ⟨n, by simp⟩
    · refine ⟨m, ?_⟩
      cases rest with
      | nil => cases h
      | cons a rest => rw [List.getLast?_append, List.getLast?_cons_cons, h]; rfl

theorem placed_items {cs : List (Char × Nat)} {is : List Item} {ps : List (Item × Nat)} (h : Placed cs is ps) :
    ps.map Prod.fst = is := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Where `fileLines` fails, the file has no lines. -/
theorem fileLines_none {src e : String} (h : fileLines src = .error e) (ls : List SLine) :
    ¬ FileIs src.toList ls := by
  rintro ⟨h1, h2, h3, h4⟩
  rename_i is ps
  rw [(splice2_eq _ 1).1] at h2
  have h5 : is = [] ∨ is.getLast? = some .nl := by
    rw [← placed_items h3]
    rcases lines_last h4 with rfl | ⟨n, h⟩
    · exact .inl rfl
    · right; rw [List.getLast?_map, h]; rfl
  have : fileLines src = .ok (toLines is (lineNos 1 (trigraphs src.toList)) [] [] true) := by
    unfold fileLines
    rw [phases12_complete h1]
    simp only [bind, Except.bind]
    rw [lex_iff.2 h2]
    simp only
    rw [ite_eq_right (fun h => h.2 (h5.resolve_left h.1))]
    rfl
  rw [this] at h; cases h

end safecc.Front.PP
