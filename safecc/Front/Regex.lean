-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
# Regular expressions over characters

The lexical grammar of C (C17 §6.4) is regular for each class of
preprocessing token, so the lexer states each class as a regular expression
(`Re`) with its meaning as an inductive relation (`Matches`), and decides
membership with derivatives (Brzozowski, "Derivatives of Regular
Expressions", JACM 11(4), 1964): the derivative of `r` by `c` matches `w`
exactly when `r` matches `c :: w` (`deriv_iff`).

`longest` finds the longest prefix of a list that `r` matches. It stops
early once the derivative is syntactically empty, which is sound because
`Re.empty` matches nothing; the smart constructors `alt'` and `seq'` keep
dead derivatives syntactically empty, so in practice the search stops at
the end of a token.
-/

namespace safecc.Front

/-- Regular expressions; a character class is a predicate on characters. -/
inductive Re where
  | empty
  | eps
  | chr (p : Char → Bool)
  | alt (r s : Re)
  | seq (r s : Re)
  | star (r : Re)

/-- The words a regular expression matches. -/
inductive Matches : Re → List Char → Prop
  | eps : Matches .eps []
  | chr {p : Char → Bool} {c : Char} : p c = true → Matches (.chr p) [c]
  | altL {r s : Re} {w : List Char} : Matches r w → Matches (.alt r s) w
  | altR {r s : Re} {w : List Char} : Matches s w → Matches (.alt r s) w
  | seq {r s : Re} {u v : List Char} : Matches r u → Matches s v → Matches (.seq r s) (u ++ v)
  | starNil {r : Re} : Matches (.star r) []
  | starCons {r : Re} {u v : List Char} : Matches r u → Matches (.star r) v →
      Matches (.star r) (u ++ v)

namespace Re

/-- One character equal to `c`. -/
def lit (c : Char) : Re := .chr (· == c)

/-- The word `w`. -/
def word : List Char → Re
  | [] => .eps
  | c :: w => .seq (lit c) (word w)

/-- Any of the regular expressions. -/
def any : List Re → Re
  | [] => .empty
  | r :: rs => .alt r (any rs)

/-- One or more. -/
def plus (r : Re) : Re := .seq r (.star r)

/-- Zero or one. -/
def opt (r : Re) : Re := .alt .eps r

/-- Whether the regular expression is syntactically empty. -/
def isEmpty : Re → Bool
  | .empty => true
  | _ => false

/-- Alternation, simplifying the empty language. -/
def alt' : Re → Re → Re
  | .empty, s => s
  | r, .empty => r
  | r, s => .alt r s

/-- Concatenation, simplifying the empty language and the empty word. -/
def seq' : Re → Re → Re
  | .empty, _ => .empty
  | _, .empty => .empty
  | .eps, s => s
  | r, s => .seq r s

/-- Whether the empty word matches. -/
def nullable : Re → Bool
  | .empty => false
  | .eps => true
  | .chr _ => false
  | .alt r s => nullable r || nullable s
  | .seq r s => nullable r && nullable s
  | .star _ => true

/-- The derivative by `c`: what is left to match after `c`. -/
def deriv (c : Char) : Re → Re
  | .empty => .empty
  | .eps => .empty
  | .chr p => if p c then .eps else .empty
  | .alt r s => alt' (deriv c r) (deriv c s)
  | .seq r s =>
    if nullable r then alt' (seq' (deriv c r) s) (deriv c s) else seq' (deriv c r) s
  | .star r => seq' (deriv c r) (.star r)

/-- Whether `r` matches `w`. -/
def accepts (r : Re) : List Char → Bool
  | [] => nullable r
  | c :: w => accepts (deriv c r) w

end Re

open Re

theorem not_empty {w : List Char} : ¬ Matches .empty w := by intro h; cases h

theorem isEmpty_spec {r : Re} (h : r.isEmpty = true) {w : List Char} : ¬ Matches r w := by
  cases r <;> simp [isEmpty] at h; exact not_empty

theorem seq_inv {r s : Re} {w : List Char} (h : Matches (.seq r s) w) :
    ∃ u v, w = u ++ v ∧ Matches r u ∧ Matches s v := by
  generalize hx : Re.seq r s = x at h
  cases h <;> cases hx
  exact ⟨_, _, rfl, ‹_›, ‹_›⟩

theorem alt'_iff (r s : Re) (w : List Char) : Matches (alt' r s) w ↔ Matches (.alt r s) w := by
  unfold alt'
  split
  · exact ⟨.altR, fun h => by cases h with | altL h => exact absurd h not_empty | altR h => exact h⟩
  · exact ⟨.altL, fun h => by cases h with | altL h => exact h | altR h => exact absurd h not_empty⟩
  · exact Iff.rfl

theorem eps_iff {w : List Char} : Matches .eps w ↔ w = [] :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .eps⟩

theorem seq'_iff (r s : Re) (w : List Char) : Matches (seq' r s) w ↔ Matches (.seq r s) w := by
  unfold seq'
  split
  · exact ⟨fun h => absurd h not_empty, fun h => by
      obtain ⟨_, _, _, h, _⟩ := seq_inv h; exact absurd h not_empty⟩
  · exact ⟨fun h => absurd h not_empty, fun h => by
      obtain ⟨_, _, _, _, h⟩ := seq_inv h; exact absurd h not_empty⟩
  · constructor
    · intro h; have := Matches.seq .eps h; simpa using this
    · intro h
      obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h
      cases h1; simpa using h2
  · exact Iff.rfl

theorem nullable_iff (r : Re) : nullable r = true ↔ Matches r [] := by
  induction r with
  | empty => simp [nullable, not_empty]
  | eps => simp [nullable, Matches.eps]
  | chr p => simp only [nullable, Bool.false_eq_true, false_iff]; intro h; cases h
  | alt r s ihr ihs =>
    simp only [nullable, Bool.or_eq_true, ihr, ihs]
    exact ⟨fun h => h.elim .altL .altR, fun h => by
      cases h with | altL h => exact .inl h | altR h => exact .inr h⟩
  | seq r s ihr ihs =>
    simp only [nullable, Bool.and_eq_true, ihr, ihs]
    constructor
    · intro ⟨h1, h2⟩; have := Matches.seq h1 h2; simpa using this
    · intro h
      obtain ⟨u, v, huv, h1, h2⟩ := seq_inv h
      have hu : u = [] := List.append_eq_nil_iff.mp huv.symm |>.1
      have hv : v = [] := List.append_eq_nil_iff.mp huv.symm |>.2
      subst hu hv; exact ⟨h1, h2⟩
  | star r => simp only [nullable, true_iff]; exact .starNil

/-- A word of a star that starts with `c`: a nonempty first piece. -/
theorem star_cons {r : Re} {c : Char} {w : List Char} (h : Matches (.star r) (c :: w)) :
    ∃ u v, w = u ++ v ∧ Matches r (c :: u) ∧ Matches (.star r) v := by
  generalize hx : Re.star r = x at h
  generalize hw : c :: w = cw at h
  induction h generalizing w with
  | starNil => cases hw
  | @starCons r' u v h1 h2 _ ih2 =>
    cases hx
    cases u with
    | nil => exact ih2 rfl (by simpa using hw)
    | cons d u =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨u, v, rfl, h1, h2⟩
  | _ => cases hx

theorem deriv_iff (c : Char) (r : Re) (w : List Char) :
    Matches (deriv c r) w ↔ Matches r (c :: w) := by
  induction r generalizing w with
  | empty => simp only [deriv]; exact ⟨fun h => absurd h not_empty, fun h => absurd h not_empty⟩
  | eps => simp only [deriv]; exact ⟨fun h => absurd h not_empty, fun h => by cases h⟩
  | chr p =>
    simp only [deriv]
    split
    · rw [eps_iff]
      exact ⟨fun h => h ▸ .chr ‹_›, fun h => by cases h; rfl⟩
    · exact ⟨fun h => absurd h not_empty, fun h => by cases h; simp_all⟩
  | alt r s ihr ihs =>
    simp only [deriv, alt'_iff]
    constructor
    · intro h
      cases h with
      | altL h => exact .altL ((ihr w).mp h)
      | altR h => exact .altR ((ihs w).mp h)
    · intro h
      cases h with
      | altL h => exact .altL ((ihr w).mpr h)
      | altR h => exact .altR ((ihs w).mpr h)
  | seq r s ihr ihs =>
    have hseq : Matches (seq' (deriv c r) s) w ↔ ∃ u v, w = u ++ v ∧ Matches r (c :: u) ∧ Matches s v := by
      rw [seq'_iff]
      constructor
      · intro h; obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h; exact ⟨_, _, rfl, (ihr _).mp h1, h2⟩
      · intro ⟨u, v, he, h1, h2⟩; subst he; exact .seq ((ihr u).mpr h1) h2
    have hrev : Matches (.seq r s) (c :: w) ↔
        (∃ u v, w = u ++ v ∧ Matches r (c :: u) ∧ Matches s v) ∨ (Matches r [] ∧ Matches s (c :: w)) := by
      constructor
      · intro h
        obtain ⟨u, v, huv, h1, h2⟩ := seq_inv h
        cases u with
        | nil => simp only [List.nil_append] at huv; subst huv; exact .inr ⟨h1, h2⟩
        | cons d u =>
          simp only [List.cons_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl⟩ := huv
          exact .inl ⟨u, v, rfl, h1, h2⟩
      · intro h
        rcases h with ⟨u, v, rfl, h1, h2⟩ | ⟨h1, h2⟩
        · have := Matches.seq h1 h2; simpa using this
        · have := Matches.seq h1 h2; simpa using this
    simp only [deriv]
    rw [hrev]
    split
    · rename_i hn
      rw [alt'_iff]
      constructor
      · intro h
        cases h with
        | altL h => exact .inl (hseq.mp h)
        | altR h => exact .inr ⟨(nullable_iff r).mp hn, (ihs w).mp h⟩
      · intro h
        rcases h with h | ⟨_, h⟩
        · exact .altL (hseq.mpr h)
        · exact .altR ((ihs w).mpr h)
    · rename_i hn
      rw [hseq]
      constructor
      · exact .inl
      · intro h
        rcases h with h | ⟨h, _⟩
        · exact h
        · exact absurd ((nullable_iff r).mpr h) hn
  | star r ihr =>
    simp only [deriv, seq'_iff]
    constructor
    · intro h
      obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h
      have := Matches.starCons ((ihr _).mp h1) h2; simpa using this
    · intro h
      obtain ⟨u, v, rfl, h1, h2⟩ := star_cons h
      exact .seq ((ihr u).mpr h1) h2

theorem accepts_iff (r : Re) (w : List Char) : r.accepts w = true ↔ Matches r w := by
  induction w generalizing r with
  | nil => exact nullable_iff r
  | cons c w ih => simp only [Re.accepts]; rw [ih, deriv_iff]

/-! ## The longest match -/

/-- The best length so far: `i` if `r` matches the empty word, after `i`
characters matched by its derivatives. -/
def upd (r : Re) (i : Nat) (best : Option Nat) : Option Nat := if r.nullable then some i else best

/-- The length of the longest prefix of `cs` that `r` matches, at least
`best` if given, with `i` characters before `cs` already matched by the
derivative. -/
def longest (r : Re) : List Char → Nat → Option Nat → Option Nat
  | [], i, best => upd r i best
  | c :: cs, i, best =>
    if (deriv c r).isEmpty then upd r i best else longest (deriv c r) cs (i + 1) (upd r i best)

theorem take_succ_iff (r : Re) (c : Char) (cs : List Char) (m : Nat) :
    Matches r ((c :: cs).take (m + 1)) ↔ Matches (deriv c r) (cs.take m) := by
  rw [List.take_succ_cons, deriv_iff]

theorem upd_cases {r : Re} {i : Nat} {best : Option Nat} :
    (r.nullable = true ∧ upd r i best = some i) ∨ (r.nullable = false ∧ upd r i best = best) := by
  unfold upd; cases r.nullable <;> simp

theorem longest_spec (r : Re) (cs : List Char) (i : Nat) (best : Option Nat) (n : Nat)
    (h : longest r cs i best = some n) :
    (best = some n ∧ ∀ m, m ≤ cs.length → ¬ Matches r (cs.take m)) ∨
      (i ≤ n ∧ n ≤ i + cs.length ∧ Matches r (cs.take (n - i)) ∧
        ∀ m, n - i < m → m ≤ cs.length → ¬ Matches r (cs.take m)) := by
  induction cs generalizing r i best with
  | nil =>
    simp only [longest] at h
    rcases upd_cases (r := r) (i := i) (best := best) with ⟨hn, hu⟩ | ⟨hn, hu⟩
    · rw [hu] at h; cases h
      right
      refine ⟨Nat.le_refl _, by simp, ?_, fun m h1 h2 => by simp at h2; omega⟩
      simpa using (nullable_iff r).mp hn
    · rw [hu] at h
      left
      refine ⟨h, fun m _ h' => ?_⟩
      simp only [List.take_nil] at h'
      rw [(nullable_iff r).mpr h'] at hn; cases hn
  | cons c cs ih =>
    simp only [longest] at h
    split at h
    · rename_i he
      have hno : ∀ m, 0 < m → m ≤ (c :: cs).length → ¬ Matches r ((c :: cs).take m) := by
        intro m hm _ h'
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        exact isEmpty_spec he ((take_succ_iff r c cs k).mp h')
      rcases upd_cases (r := r) (i := i) (best := best) with ⟨hn, hu⟩ | ⟨hn, hu⟩
      · rw [hu] at h; cases h
        right
        refine ⟨Nat.le_refl _, by simp, by simpa using (nullable_iff r).mp hn, ?_⟩
        intro m h1 h2; exact hno m (by omega) h2
      · rw [hu] at h
        left
        refine ⟨h, fun m hm h' => ?_⟩
        cases m with
        | zero => rw [(nullable_iff r).mpr (by simpa using h')] at hn; cases hn
        | succ m => exact hno (m + 1) (by omega) hm h'
    · rcases ih _ _ _ h with ⟨hb, hno⟩ | ⟨h1, h2, h3, h4⟩
      · rcases upd_cases (r := r) (i := i) (best := best) with ⟨hn, hu⟩ | ⟨hn, hu⟩
        · rw [hu] at hb; cases hb
          right
          refine ⟨Nat.le_refl _, by simp, by simpa using (nullable_iff r).mp hn, ?_⟩
          intro m h1 h2
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          exact fun h' => hno k (by simp at h2; omega) ((take_succ_iff r c cs k).mp h')
        · rw [hu] at hb
          left
          refine ⟨hb, fun m hm h' => ?_⟩
          cases m with
          | zero => rw [(nullable_iff r).mpr (by simpa using h')] at hn; cases hn
          | succ k => exact hno k (by simp at hm; omega) ((take_succ_iff r c cs k).mp h')
      · right
        refine ⟨by omega, by simp; omega, ?_, ?_⟩
        · have := (take_succ_iff r c cs (n - (i + 1))).mpr h3
          rwa [show n - (i + 1) + 1 = n - i by omega] at this
        · intro m h5 h6
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          exact fun h' => h4 k (by omega) (by simp at h6; omega) ((take_succ_iff r c cs k).mp h')

theorem longest_isSome (r : Re) (cs : List Char) (i k : Nat) :
    (longest r cs i (some k)).isSome := by
  induction cs generalizing r i k with
  | nil => simp only [longest]; rcases upd_cases (r := r) (i := i) (best := some k) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  | cons c cs ih =>
    simp only [longest]
    rcases upd_cases (r := r) (i := i) (best := some k) with ⟨_, h⟩ | ⟨_, h⟩ <;>
      (rw [h]; split <;> first | rfl | exact ih _ _ _)

theorem longest_none (r : Re) (cs : List Char) (i : Nat) (h : longest r cs i none = none) :
    ∀ m, m ≤ cs.length → ¬ Matches r (cs.take m) := by
  induction cs generalizing r i with
  | nil =>
    simp only [longest] at h
    intro m _ h'
    rcases upd_cases (r := r) (i := i) (best := none) with ⟨_, hu⟩ | ⟨hn, _⟩
    · rw [hu] at h; cases h
    · rw [(nullable_iff r).mpr (by simpa using h')] at hn; cases hn
  | cons c cs ih =>
    simp only [longest] at h
    rcases upd_cases (r := r) (i := i) (best := none) with ⟨_, hu⟩ | ⟨hn, hu⟩
    · rw [hu] at h
      split at h
      · cases h
      · have := longest_isSome (deriv c r) cs (i + 1) i; rw [h] at this; cases this
    · rw [hu] at h
      intro m hm h'
      cases m with
      | zero => rw [(nullable_iff r).mpr (by simpa using h')] at hn; cases hn
      | succ k =>
        rw [take_succ_iff] at h'
        split at h
        · rename_i he; exact isEmpty_spec he h'
        · exact ih _ _ h k (by simp at hm; omega) h'

/-- The longest prefix of `cs` that `r` matches: its length, if any. -/
def longestPrefix (r : Re) (cs : List Char) : Option Nat := longest r cs 0 none

/-- `longestPrefix` finds the longest prefix that matches. -/
theorem longestPrefix_some {r : Re} {cs : List Char} {n : Nat} (h : longestPrefix r cs = some n) :
    n ≤ cs.length ∧ Matches r (cs.take n) ∧ ∀ m, n < m → m ≤ cs.length → ¬ Matches r (cs.take m) := by
  rcases longest_spec r cs 0 none n h with ⟨h1, _⟩ | ⟨_, h2, h3, h4⟩
  · cases h1
  · simp only [Nat.sub_zero, Nat.zero_add] at h2 h3 h4
    exact ⟨h2, h3, h4⟩

theorem longestPrefix_none {r : Re} {cs : List Char} (h : longestPrefix r cs = none) :
    ∀ m, m ≤ cs.length → ¬ Matches r (cs.take m) :=
  longest_none r cs 0 h

/-! ## Regular expressions of the same words -/

theorem accepts_congr {r s : Re} (h : ∀ w, Matches r w ↔ Matches s w) (w : List Char) : r.accepts w = s.accepts w :=
  Bool.eq_iff_iff.mpr ((accepts_iff r w).trans ((h w).trans (accepts_iff s w).symm))

theorem longestPrefix_congr {r s : Re} (h : ∀ w, Matches r w ↔ Matches s w) (cs : List Char) :
    longestPrefix r cs = longestPrefix s cs := by
  cases hr : longestPrefix r cs with
  | none =>
    cases hs : longestPrefix s cs with
    | none => rfl
    | some m =>
      obtain ⟨h1, h2, -⟩ := longestPrefix_some hs
      exact absurd ((h _).mpr h2) (longestPrefix_none hr m h1)
  | some n =>
    obtain ⟨h1, h2, h3⟩ := longestPrefix_some hr
    cases hs : longestPrefix s cs with
    | none => exact absurd ((h _).mp h2) (longestPrefix_none hs n h1)
    | some m =>
      obtain ⟨h4, h5, h6⟩ := longestPrefix_some hs
      by_cases h7 : n < m
      · exact absurd ((h _).mpr h5) (h3 m h7 h4)
      · by_cases h8 : m < n
        · exact absurd ((h _).mp h2) (h6 n h8 h1)
        · rw [show n = m by omega]

theorem seq_congr {r r' s s' : Re} (hr : ∀ w, Matches r w ↔ Matches r' w) (hs : ∀ w, Matches s w ↔ Matches s' w)
    (w : List Char) : Matches (.seq r s) w ↔ Matches (.seq r' s') w := by
  constructor
  · intro h; obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h; exact .seq ((hr u).mp h1) ((hs v).mp h2)
  · intro h; obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv h; exact .seq ((hr u).mpr h1) ((hs v).mpr h2)

theorem star_append {r : Re} {u v : List Char} (h1 : Matches (.star r) u) (h2 : Matches (.star r) v) :
    Matches (.star r) (u ++ v) := by
  generalize hx : Re.star r = x at h1
  induction h1 with
  | starNil => cases hx; exact h2
  | starCons ha _ _ ih => cases hx; rw [List.append_assoc]; exact .starCons ha (ih rfl)
  | _ => cases hx

/-- A text of one or more words of `r` is one of one or more words of `s`, if each word of `r` is. -/
theorem star_mono {r s : Re} (h : ∀ w, Matches r w → Matches (.star s) w) {w : List Char} (hw : Matches (.star r) w) :
    Matches (.star s) w := by
  generalize hx : Re.star r = x at hw
  induction hw with
  | starNil => exact .starNil
  | starCons ha _ _ ih => cases hx; exact star_append (h _ ha) (ih rfl)
  | _ => cases hx

theorem plus_mono {r s : Re} (h : ∀ w, Matches r w → Matches (.plus s) w) {w : List Char} (hw : Matches (.plus r) w) :
    Matches (.plus s) w := by
  have h' : ∀ w, Matches r w → Matches (.star s) w := fun w hw => by
    obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv (h w hw); exact .starCons h1 h2
  obtain ⟨u, v, rfl, h1, h2⟩ := seq_inv hw
  obtain ⟨u1, u2, rfl, h3, h4⟩ := seq_inv (h u h1)
  rw [List.append_assoc]
  exact .seq h3 (star_append h4 (star_mono h' h2))

end safecc.Front
