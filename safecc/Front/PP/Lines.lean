-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.LineSpec
import safecc.Front.PP.Unique
import safecc.Front.PP.Sound

/-!
# The preprocessor's lines are those of the source file

`fileLines_sound`: the lines that the preprocessor makes of a file are those of
the specification (`safecc.Front.PP.FileIs`), with the numbers of the tokens and
of the lines. `fileIs_unique`: the specification gives a file its lines in one
way; so the rules of phase 3 (`Lexes`) decompose a text in one way.
-/

namespace safecc.Front.PP

open safecc.Front (Item Lexes trigraphs splice classify)

/-! ## Numbers -/

theorem splice2_cons (c : Char) (n : Nat) (r : List Char) (h : ¬ ∃ r', c = '\\' ∧ r = '\n' :: r') :
    splice2 (number n (c :: r)) = (c, n) :: splice2 (number (if c = '\n' then n + 1 else n) r) := by
  cases r with
  | nil => simp [number, splice2]
  | cons d r =>
    simp only [number, splice2]
    rw [ite_eq_right fun h' => h ⟨r, h'.1, by rw [h'.2]⟩]

theorem splice2_pair (n : Nat) (r : List Char) :
    splice2 (number n ('\\' :: '\n' :: r)) = splice2 (number (n + 1) r) := by
  simp only [number, splice2]
  simp only [and_self, ↓reduceIte, Char.reduceEq]

theorem splice2_eq : ∀ (cs : List Char) (n : Nat),
    (splice2 (number n cs)).map Prod.fst = splice cs ∧ (splice2 (number n cs)).map Prod.snd = lineNos n cs
  | [], n => ⟨rfl, rfl⟩
  | c :: r, n => by
    by_cases h : ∃ r', c = '\\' ∧ r = '\n' :: r'
    · obtain ⟨r', rfl, rfl⟩ := h
      rw [splice2_pair]
      obtain ⟨h1, h2⟩ := splice2_eq r' (n + 1)
      exact ⟨by rw [h1, splice], by rw [h2, lineNos]⟩
    · rw [splice2_cons c n r h]
      obtain ⟨h1, h2⟩ := splice2_eq r (if c = '\n' then n + 1 else n)
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, h1, splice]
        intro cs' h1 h2; exact h ⟨_, h1, h2⟩
      · rw [List.map_cons, h2, lineNos]
        intro cs' h1 h2; exact h ⟨_, h1, h2⟩

/-! ## Lines -/

/-- A line of the preprocessor is one of the specification. The first token of a line
has the new-line before it as white space, which is not a part of the line. -/
def SameLine (s : SLine) (l : Line) : Prop :=
  s.items.map Prod.fst = l.items ∧ s.next = l.next ∧ s.text = text (noSpace l.toks) ∧
    ∀ t ts, l.toks = t :: ts → t.sp = true

theorem squeeze_ws (r : Text) : squeeze (.ws :: r) = [] ∨ ∃ r', squeeze (.ws :: r) = .ws :: r' := by
  simp only [squeeze]
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

theorem squeeze_ws_ws (r : Text) : squeeze (.ws :: .ws :: r) = squeeze (.ws :: r) := by
  rw [show squeeze (.ws :: .ws :: r) = (match squeeze (.ws :: r) with
    | [] => [] | .ws :: r' => .ws :: r' | e :: r' => .ws :: e :: r') from rfl]
  rcases squeeze_ws r with h | ⟨r', h⟩ <;> rw [h]

/-- The text of some tokens is any text that reads as them, with white space
counted once. -/
theorem squeeze_flag : ∀ {T : Text} {w e : Bool} {ts : List Tok}, flag w T = (ts.map ft, e) →
    squeeze (if w then .ws :: T else T) = text ts
  | [], w, e, ts, h => by
    simp only [flag, Prod.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at h
    rw [h.1]; cases w <;> rfl
  | .ws :: r, w, e, ts, h => by
    have ih := squeeze_flag (T := r) (w := true) h
    simp only [↓reduceIte] at ih
    cases w with
    | false => exact ih
    | true => simp only [↓reduceIte]; rw [squeeze_ws_ws, ih]
  | .tok t :: r, w, e, ts, h => by
    cases ts with
    | nil => cases h
    | cons u ts =>
      simp only [flag, List.map_cons, ft, Prod.mk.injEq, List.cons.injEq, FElt.tok.injEq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
      have ih := squeeze_flag (T := r) (w := false) (Prod.ext h1 h2)
      simp only [Bool.false_eq_true, ↓reduceIte] at ih
      cases hs : u.sp <;> simp [squeeze, ih, text, hs]
  | .stop m :: r, w, e, ts, h => by cases ts <;> simp [flag, ft] at h
  | .pm :: r, w, e, ts, h => by cases ts <;> simp [flag, ft] at h
  | .paste :: r, w, e, ts, h => by cases ts <;> simp [flag, ft] at h

theorem noLead_text (ts : List Tok) : noLead (text ts) = text (noSpace ts) := by
  cases ts with
  | nil => rfl
  | cons t ts => cases h : t.sp <;> simp [text, noSpace, noLead, h, Tok.pp]

theorem noLead_squeeze_ws (T : Text) : noLead (squeeze (.ws :: T)) = noLead (squeeze T) := by
  simp only [squeeze]
  split
  · rename_i h; rw [h]
  · rename_i h; rw [h]
  · rename_i h1 h2; rw [h2]
    simp only [noLead]
    split
    · rename_i h; cases h; exact (h1 rfl).elim
    · rfl

/-- What tokens and white space the items stand for. -/
def itemsText (P : List (Item × Nat)) : Text := P.filterMap fun
  | (.tok k s, n) => some (.tok { kind := k, s := String.ofList s, line := n })
  | (.ws _, _) => some .ws
  | (.nl, _) => none

theorem same_text {P : List (Item × Nat)} {n : Nat} {ts : List Tok} {e : Bool}
    (h : flag true (itemsText P) = (ts.map ft, e)) :
    SLine.text { items := P, next := n } = text (noSpace ts) := by
  have := squeeze_flag h
  simp only [↓reduceIte] at this
  rw [← noLead_text, ← this, noLead_squeeze_ws]; rfl

theorem itemsText_append (a b : List (Item × Nat)) : itemsText (a ++ b) = itemsText a ++ itemsText b := by
  simp [itemsText]

theorem lexes_nonempty {cs : List Char} {is : List Item} (h : Lexes cs is) : ∀ i ∈ is, i.spelling ≠ [] := by
  induction h with
  | nil => intro i h; cases h
  | nl _ ih => intro i h; rcases List.mem_cons.1 h with rfl | h; · simp [Item.spelling]
               · exact ih i h
  | space _ _ ih => intro i h; rcases List.mem_cons.1 h with rfl | h; · simp [Item.spelling]
                    · exact ih i h
  | block _ _ ih => intro i h; rcases List.mem_cons.1 h with rfl | h; · simp [Item.spelling]
                    · exact ih i h
  | line _ _ _ ih => intro i h; rcases List.mem_cons.1 h with rfl | h; · simp [Item.spelling]
                     · exact ih i h
  | tok _ hc _ _ _ _ ih =>
    intro i h
    rcases List.mem_cons.1 h with rfl | h
    · intro h
      simp only [Item.spelling] at h
      rw [h, show classify [] = none by decide] at hc; cases hc
    · exact ih i h
  | lone _ _ _ ih =>
    intro i h
    rcases List.mem_cons.1 h with rfl | h
    · simp [Item.spelling]
    · exact ih i h

theorem split_items {it : Item} {N : List (Char × Nat)} {rest : List Char} (hs : it.spelling ≠ [])
    (h : N.map Prod.fst = it.spelling ++ rest) : ∃ c n a N', N = (c, n) :: a ++ N' ∧
      it.spelling = c :: a.map Prod.fst ∧ N'.map Prod.fst = rest ∧
      (N.map Prod.snd).headD 0 = n ∧ (N.map Prod.snd).drop it.spelling.length = N'.map Prod.snd := by
  obtain ⟨A, N', rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
  cases A with
  | nil => exact absurd h1.symm hs
  | cons x a =>
    obtain ⟨c, n⟩ := x
    refine ⟨c, n, a, N', rfl, h1.symm, h2, rfl, ?_⟩
    rw [← h1, List.map_append, List.length_map]
    rw [show ((c, n) :: a).length = (((c, n) :: a).map Prod.snd).length by simp, List.drop_left]

theorem toLines_sound : ∀ (is : List Item) (N : List (Char × Nat)) (toks : List Tok) (its : List Item)
    (ws : Bool) (P : List (Item × Nat)), N.map Prod.fst = is.flatMap Item.spelling →
    (∀ i ∈ is, i.spelling ≠ []) → (is.getLast? = some .nl ∨ is = [] ∧ its = []) →
    P.map Prod.fst = its.reverse → (∀ i ∈ P, i.1 ≠ .nl) →
    flag true (itemsText P) = (toks.reverse.map ft, ws) →
    ∃ ps sls, Placed N is ps ∧ Lines (P ++ ps) sls ∧ All2 SameLine sls (toLines is (N.map Prod.snd) toks its ws)
  | [], N, toks, its, ws, P, hN, _, hl, hP, _, _ => by
    have : its = [] := by
      rcases hl with h | h
      · cases h
      · exact h.2
    subst this
    simp only [List.flatMap_nil, List.map_eq_nil_iff, List.reverse_nil] at hN hP
    subst hN; subst hP
    exact ⟨[], [], .nil, .nil, .nil⟩
  | it :: rest, N, toks, its, ws, P, hN, hne, hl, hP, hnl, hf => by
    have hs := hne it (List.mem_cons_self ..)
    obtain ⟨c, n, a, N', rfl, h1, h2, h3, h4⟩ := split_items hs (by simpa using hN)
    have hne' : ∀ i ∈ rest, i.spelling ≠ [] := fun i hi => hne i (List.mem_cons_of_mem _ hi)
    have last : ∀ {x : Item}, (it :: rest).getLast? = some .nl → rest ≠ [] → rest.getLast? = some .nl := by
      intro _ h h'
      cases rest with
      | nil => exact absurd rfl h'
      | cons b rest => simpa [List.getLast?_cons_cons] using h
    have hl' : (it :: rest).getLast? = some .nl := by
      rcases hl with h | h
      · exact h
      · cases h.1
    cases it with
    | nl =>
      obtain ⟨ps, sls, h5, h6, h7⟩ := toLines_sound rest N' [] [] true [] h2 hne' (by
        by_cases hr : rest = []
        · exact .inr ⟨hr, rfl⟩
        · exact .inl (last (x := .nl) hl' hr)) rfl (by simp) rfl
      refine ⟨(.nl, n) :: ps, { items := P, next := n + 1 } :: sls, .cons h1 h5, .cons hnl h6, ?_⟩
      rw [toLines, h3, h4]
      exact .cons ⟨hP, rfl, same_text hf, fun t ts ht => by
        rw [show toks.reverse = t :: ts from ht] at hf
        obtain ⟨k, R, -, h, -⟩ := flag_tok hf
        simpa using h⟩ h7
    | ws s =>
      have hr : rest ≠ [] := by rintro rfl; simp at hl'
      obtain ⟨ps, sls, h5, h6, h7⟩ := toLines_sound rest N' toks (.ws s :: its) true (P ++ [(.ws s, n)]) h2 hne'
        (.inl (last (x := .nl) hl' hr)) (by simp [hP]) (by
          intro i hi
          rcases List.mem_append.1 hi with hi | hi
          · exact hnl i hi
          · rw [List.mem_singleton.1 hi]; simp) (by
          rw [itemsText_append, flag_append, hf]; simp [itemsText, flag])
      refine ⟨(.ws s, n) :: ps, sls, .cons h1 h5, by simpa using h6, ?_⟩
      rw [toLines, h4]; exact h7
    | tok k s =>
      have hr : rest ≠ [] := by rintro rfl; simp at hl'
      obtain ⟨ps, sls, h5, h6, h7⟩ := toLines_sound rest N'
        ({ kind := k, s := String.ofList s, sp := ws, bol := toks.isEmpty, line := n } :: toks) (.tok k s :: its)
        false (P ++ [(.tok k s, n)]) h2 hne'
        (.inl (last (x := .nl) hl' hr)) (by simp [hP]) (by
          intro i hi
          rcases List.mem_append.1 hi with hi | hi
          · exact hnl i hi
          · rw [List.mem_singleton.1 hi]; simp) (by
          rw [itemsText_append, flag_append, hf]
          simp [itemsText, flag, ft, Tok.pp])
      refine ⟨(.tok k s, n) :: ps, sls, .cons h1 h5, by simpa using h6, ?_⟩
      rw [toLines, h4, h3]; exact h7

theorem endsWell_of {cs : List Char}
    (h : ¬ (cs.getLast? ≠ some '\n' ∨ (cs.length ≥ 2 ∧ cs[cs.length - 2]? = some '\\'))) : EndsWell cs := by
  simp only [ne_eq, not_or, Decidable.not_not, not_and] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.1 h1
  rcases snoc_cases a with rfl | ⟨a, c, rfl⟩
  · exact .inr (.inl rfl)
  · refine .inr (.inr ⟨a, c, by simp, fun hc => h2 (by simp) ?_⟩)
    simp [hc]

/-- **The preprocessor's lines are those of the source file** (C17 §5.1.1.2p1(1) to
(3), §6.10.4p2). -/
theorem fileLines_sound {src : String} {ls : List Line} (h : fileLines src = .ok ls) :
    ∃ sls, FileIs src.toList sls ∧ All2 SameLine sls ls := by
  unfold fileLines at h
  obtain ⟨cs, h1, h⟩ := except_bind_ok h
  obtain ⟨is, h2, h⟩ := except_bind_ok h
  split at h
  · cases h
  rename_i hl
  cases h
  have hw : EndsWell (trigraphs src.toList) ∧ cs = splice (trigraphs src.toList) := by
    unfold phases12 at h1
    simp only at h1
    split at h1
    · rename_i h0; cases h1; exact ⟨.inl h0, by rw [h0]; rfl⟩
    · split at h1
      · cases h1
      · rename_i h0; cases h1; exact ⟨endsWell_of h0, rfl⟩
  obtain ⟨hw, rfl⟩ := hw
  obtain ⟨h3, h4⟩ := splice2_eq (trigraphs src.toList) 1
  have h5 := lex_sound h2
  obtain ⟨ps, sls, h6, h7, h8⟩ := toLines_sound is (splice2 (number 1 (trigraphs src.toList))) [] [] true []
    (by rw [h3, h5.spelling]) (lexes_nonempty h5) (by
      by_cases h0 : is = []
      · exact .inr ⟨h0, rfl⟩
      · exact .inl (by
          simp only [ne_eq, not_and, Decidable.not_not] at hl; exact hl h0)) rfl (by simp) rfl
  rw [h4] at h8
  exact ⟨sls, .mk hw (by rw [h3]; exact h5) h6 h7, h8⟩

/-! ## Uniqueness -/

theorem noClose_unique {b b' x x' : List Char} (h : NoClose b) (h' : NoClose b')
    (he : b ++ '*' :: '/' :: x = b' ++ '*' :: '/' :: x') : b = b' ∧ x = x' := by
  -- the one text begins with the other, and `*/` stands behind both
  have key : ∀ {b b' x x' z : List Char}, NoClose b' → b' = b ++ z →
      '*' :: '/' :: x = z ++ '*' :: '/' :: x' → z = [] := by
    intro b b' x x' z h h1 h2
    cases z with
    | nil => rfl
    | cons c z =>
      exfalso
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      cases z with
      | nil => simp at h2
      | cons d z =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact h b z h1
  rcases List.append_eq_append_iff.1 he with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · cases key h' h1 h2
    exact ⟨by simpa using h1.symm, by simpa using h2⟩
  · cases key h h1 h2
    exact ⟨by simpa using h1, by simpa using h2.symm⟩

theorem line_unique {b b' x x' : List Char} (h : '\n' ∉ b) (h' : '\n' ∉ b') (hx : x = [] ∨ x.head? = some '\n')
    (hx' : x' = [] ∨ x'.head? = some '\n') (he : b ++ x = b' ++ x') : b = b' ∧ x = x' := by
  have key : ∀ {b b' x x' z : List Char}, '\n' ∉ b' → (x = [] ∨ x.head? = some '\n') → b' = b ++ z →
      x = z ++ x' → z = [] := by
    intro b b' x x' z h hx h1 h2
    cases z with
    | nil => rfl
    | cons c z =>
      exfalso
      subst h2
      rcases hx with hx | hx
      · cases hx
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx
        exact h (by rw [h1, hx]; simp)
  rcases List.append_eq_append_iff.1 he with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · cases key h' hx h1 h2
    exact ⟨by simpa using h1.symm, by simpa using h2⟩
  · cases key h hx' h1 h2
    exact ⟨by simpa using h1, by simpa using h2.symm⟩

theorem token_unique {q q' x x' : List Char} {k k' : Kind} (h1 : classify q = some k)
    (h2 : classify q' = some k') (h3 : Longest (q ++ x) q.length) (h4 : Longest (q' ++ x') q'.length)
    (he : q ++ x = q' ++ x') : q = q' ∧ x = x' := by
  have key : ∀ {q q' x x' : List Char} {k' : Kind}, classify q' = some k' → Longest (q ++ x) q.length →
      q ++ x = q' ++ x' → q'.length ≤ q.length := by
    intro q q' x x' k' h2 h3 he
    by_cases hl : q.length < q'.length
    · have := h3 q'.length hl (by rw [he]; simp)
      rw [he, List.take_left] at this
      exact absurd (classify_spec h2).2 this
    · omega
  exact List.append_inj he (Nat.le_antisymm (key h1 h4 he.symm) (key h2 h3 he))

/-- Phase 3 decomposes a text in one way (§6.4p4, §6.4.9). -/
theorem lexes_unique {cs : List Char} {is : List Item} (h : Lexes cs is) : ∀ {is' : List Item},
    Lexes cs is' → is = is' := by
  have st : ∀ {q x : List Char} {c : Char} {r : List Char}, StartsTok (q ++ x) → q ++ x = c :: r →
      isSpace c = false ∧ c ≠ '\n' ∧ ∀ d r', r = d :: r' → c = '/' → d ≠ '*' ∧ d ≠ '/' := by
    intro q x c r h he
    rw [he] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun d r' hr hc => ⟨fun hd => h3 ⟨hc, .inl ?_⟩, fun hd => h3 ⟨hc, .inr ?_⟩⟩⟩ <;>
      · rw [hr, hd]; rfl
  -- a quote without its partner, where a token begins
  have lone_tok : ∀ {q : Char} {p x x' : List Char} {k : Kind}, (q = '\'' ∨ q = '"') → Longest (q :: x) 1 →
      classify p = some k → p ≠ ['\''] → p ≠ ['"'] → p ++ x' = q :: x → False := by
    intro q p x x' k hq hl hc h1 h2 he
    have hp : p.length ≤ 1 := by
      by_cases h : 1 < p.length
      · have := hl p.length h (by rw [← he]; simp)
        rw [← he, List.take_left] at this
        exact absurd (classify_spec hc).2 this
      · omega
    cases p with
    | nil => rw [show classify [] = none by decide] at hc; cases hc
    | cons d p =>
      have : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hp)
      subst this
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      rw [he.1] at h1 h2
      rcases hq with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
  induction h with
  | nil =>
    intro is' h
    generalize hT : ([] : List Char) = T at h
    cases h with
    | nil => rfl
    | tok h _ _ _ _ => rw [← hT] at h; cases h
    | _ => cases hT
  | @nl cs is _ ih =>
    intro is' h
    generalize hT : '\n' :: cs = T at h
    cases h with
    | nl h => cases hT; rw [ih h]
    | space h => cases hT; cases h
    | tok h _ _ _ _ => exact absurd rfl (st h hT.symm).2.1
    | lone hq => cases hT; exact absurd hq (by decide)
    | _ => cases hT
  | @space c cs is hc _ ih =>
    intro is' h
    generalize hT : c :: cs = T at h
    cases h with
    | nil => cases hT
    | nl => cases hT; cases hc
    | space _ h => cases hT; rw [ih h]
    | block => cases hT; cases hc
    | line => cases hT; cases hc
    | tok h _ _ _ _ => rw [(st h hT.symm).1] at hc; cases hc
    | lone hq => cases hT; rcases hq with rfl | rfl <;> exact absurd hc (by decide)
  | @block b cs is hb _ ih =>
    intro is' h
    generalize hT : '/' :: '*' :: (b ++ '*' :: '/' :: cs) = T at h
    cases h with
    | block hb' h =>
      simp only [List.cons.injEq, true_and] at hT
      obtain ⟨rfl, rfl⟩ := noClose_unique hb hb' hT
      rw [ih h]
    | space h => cases hT; cases h
    | tok h _ _ _ _ => exact absurd rfl ((st h hT.symm).2.2 _ _ rfl rfl).1
    | lone hq => cases hT; exact absurd hq (by decide)
    | _ => cases hT
  | @line b cs is hb hx _ ih =>
    intro is' h
    generalize hT : '/' :: '/' :: (b ++ cs) = T at h
    cases h with
    | line hb' hx' h =>
      simp only [List.cons.injEq, true_and] at hT
      obtain ⟨rfl, rfl⟩ := line_unique hb hb' hx hx' hT
      rw [ih h]
    | space h => cases hT; cases h
    | tok h _ _ _ _ => exact absurd rfl ((st h hT.symm).2.2 _ _ rfl rfl).2
    | lone hq => cases hT; exact absurd hq (by decide)
    | _ => cases hT
  | @tok k q cs is hs hc h1 h2 hl _ ih =>
    intro is' h
    generalize hT : q ++ cs = T at h
    cases h with
    | nil => rw [hT] at hs; cases hs
    | nl => exact absurd rfl (st hs hT).2.1
    | space h => rw [(st hs hT).1] at h; cases h
    | block => exact absurd rfl ((st hs hT).2.2 _ _ rfl rfl).1
    | line => exact absurd rfl ((st hs hT).2.2 _ _ rfl rfl).2
    | tok _ hc' _ _ hl' h =>
      obtain ⟨rfl, rfl⟩ := token_unique hc hc' hl hl' hT
      rw [hc] at hc'; cases hc'; rw [ih h]
    | lone hq hl' _ => exact (lone_tok hq hl' hc h1 h2 hT).elim
  | @lone q cs is hq hl _ ih =>
    intro is' h
    generalize hT : q :: cs = T at h
    cases h with
    | nil => cases hT
    | nl => cases hT; exact absurd hq (by decide)
    | space h => cases hT; rcases hq with rfl | rfl <;> exact absurd h (by decide)
    | block => cases hT; exact absurd hq (by decide)
    | line => cases hT; exact absurd hq (by decide)
    | tok _ hc h1 h2 _ _ => exact (lone_tok hq hl hc h1 h2 hT.symm).elim
    | lone _ _ h => cases hT; rw [ih h]

theorem placed_unique {cs : List (Char × Nat)} {is : List Item} {ps : List (Item × Nat)} (h : Placed cs is ps) :
    ∀ {ps' : List (Item × Nat)}, Placed cs is ps' → ps = ps' := by
  induction h with
  | nil => intro _ h; cases h; rfl
  | @cons c n a cs i is ps hi _ ih =>
    intro ps' h
    generalize hT : (c, n) :: a ++ cs = T at h
    cases h with
    | cons hi' h =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨hc, hT⟩ := hT
      cases hc
      rw [hi] at hi'
      have hl := congrArg List.length hi'
      simp only [List.length_cons, List.length_map, Nat.add_right_cancel_iff] at hl
      obtain ⟨-, rfl⟩ := List.append_inj hT hl
      rw [ih h]

theorem lines_unique {ps : List (Item × Nat)} {ls : List SLine} (h : Lines ps ls) : ∀ {ls' : List SLine},
    Lines ps ls' → ls = ls' := by
  induction h with
  | nil =>
    intro ls' h
    generalize hT : ([] : List (Item × Nat)) = T at h
    cases h with
    | nil => rfl
    | cons => simp at hT
  | @cons its rest n ls hi _ ih =>
    intro ls' h
    generalize hT : its ++ (.nl, n) :: rest = T at h
    cases h with
    | nil => simp at hT
    | @cons its' rest' n' _ hi' h =>
      have key : ∀ {a b z : List (Item × Nat)} {m m' : Nat} {x y : List (Item × Nat)}, (∀ i ∈ b, i.1 ≠ .nl) →
          b = a ++ z → (Item.nl, m) :: x = z ++ (.nl, m') :: y → z = [] := by
        intro a b z m m' x y h h1 h2
        cases z with
        | nil => rfl
        | cons c z =>
          simp only [List.cons_append, List.cons.injEq] at h2
          exact absurd (by rw [← h2.1]) (h c (by rw [h1]; simp))
      rcases List.append_eq_append_iff.1 hT with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
      · cases key hi' h1 h2
        simp only [List.append_nil] at h1; subst h1
        cases h2; rw [ih h]
      · cases key hi h1 h2
        simp only [List.append_nil] at h1; subst h1
        cases h2; rw [ih h]

/-- **A file has its lines in one way.** -/
theorem fileIs_unique {src : List Char} {ls ls' : List SLine} (h : FileIs src ls) (h' : FileIs src ls') :
    ls = ls' := by
  cases h with
  | mk _ h1 h2 h3 =>
    cases h' with
    | mk _ h1' h2' h3' =>
      cases lexes_unique h1 h1'
      cases placed_unique h2 h2'
      exact lines_unique h3 h3'

end safecc.Front.PP
