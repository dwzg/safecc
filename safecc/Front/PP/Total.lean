-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Sound

/-!
# The preprocessor replaces every text that has a replacement

The other direction of `safecc.Front.PP.expandAll_sound`: if the specification has a result for a text
(`Repl`, C17 §6.10.3), then `expandAll` gives one, or it says that its steps are used up (`stepLimit`).
-/

namespace safecc.Front.PP

/-- There is a result, or the steps were used up. -/
def Fine {α : Type} (x : Except String α) : Prop := (∃ a, x = .ok a) ∨ x = .error stepLimit

theorem Fine.ok {α : Type} (a : α) : Fine (.ok a : Except String α) := .inl ⟨a, rfl⟩

theorem Fine.bind {α β : Type} {x : Except String α} {f : α → Except String β} (h : Fine x)
    (hf : ∀ a, x = .ok a → Fine (f a)) : Fine (x >>= f) := by
  rcases h with ⟨a, h⟩ | h
  · rw [h]; exact hf a h
  · rw [h]; exact .inr rfl

/-! ## The arguments of an invocation -/

theorem collect_total : ∀ {ts : List Front.Elt} {d : Nat} {cur : List Front.Elt} {args : List (List Front.Elt)}
    {commas : List Tok} {w e : Bool} {i : Text} {r : PTok} {U : Text}, flag w (i ++ .tok r :: U) = (ts.map fe, e) →
    r.Is ")" → depth true d i = some 0 → ∃ res, collectArgs ts d cur args commas = .ok res
  | ts, d, cur, args, commas, w, e, i, r, U, hT, hr, hd => by
    cases i with
    | nil =>
      simp only [depth, Option.some.injEq] at hd
      subst hd
      simp only [List.nil_append, flag] at hT
      cases ts with
      | nil => cases hT
      | cons x ts =>
        cases x with
        | stop m => cases hT
        | tok t =>
          simp only [List.map_cons, fe, ft, Prod.mk.injEq, List.cons.injEq, FElt.tok.injEq] at hT
          have : t.isPunct ")" = true := (isPunct_iff t _).2 (hT.1.1.1 ▸ hr)
          exact ⟨_, by rw [collectArgs, ite_eq_left ⟨this, rfl⟩]⟩
    | cons x i =>
      cases x with
      | ws =>
        simp only [depth] at hd
        simp only [List.cons_append, flag] at hT
        exact collect_total hT hr hd
      | stop m =>
        simp only [depth] at hd
        simp only [List.cons_append, flag] at hT
        cases ts with
        | nil => cases hT
        | cons x ts =>
          cases x with
          | tok t => cases hT
          | stop m' =>
            simp only [List.map_cons, fe, Prod.mk.injEq, List.cons.injEq] at hT
            rw [collectArgs]
            exact collect_total (w := w) (e := e) (Prod.ext hT.1.2 hT.2) hr hd
      | pm => simp [depth] at hd
      | paste => simp [depth] at hd
      | tok u =>
        simp only [List.cons_append, flag] at hT
        cases ts with
        | nil => cases hT
        | cons x ts =>
          cases x with
          | stop m => cases hT
          | tok t =>
            simp only [List.map_cons, fe, ft, Prod.mk.injEq, List.cons.injEq, FElt.tok.injEq] at hT
            obtain ⟨⟨⟨rfl, -⟩, h1⟩, h2⟩ := hT
            have hT' : flag false (i ++ .tok r :: U) = (ts.map fe, e) := (Prod.ext h1 h2 : flag false (i ++ .tok r :: U) = (ts.map fe, e))
            have go : ∀ {d : Nat} {cur args commas}, depth true d i = some 0 →
                ∃ res, collectArgs ts d cur args commas = .ok res := fun hd => collect_total hT' hr hd
            simp only [depth, ← isPunct_iff] at hd
            rw [collectArgs]
            by_cases ho : t.isPunct "(" = true
            · have hc : t.isPunct ")" = false := by
                simp only [Tok.isPunct, Bool.and_eq_true, beq_iff_eq] at ho ⊢; simp [ho.2]
              have hm : t.isPunct "," = false := by
                simp only [Tok.isPunct, Bool.and_eq_true, beq_iff_eq] at ho ⊢; simp [ho.2]
              rw [ite_eq_left ho] at hd
              rw [ite_eq_right (by simp [hc]), ite_eq_right (by simp [hm]), ite_eq_left ho]
              exact go hd
            · rw [ite_eq_right ho] at hd
              by_cases hc : t.isPunct ")" = true
              · have hm : t.isPunct "," = false := by
                  simp only [Tok.isPunct, Bool.and_eq_true, beq_iff_eq] at hc ⊢; simp [hc.2]
                rw [ite_eq_left hc] at hd
                cases d with
                | zero => cases hd
                | succ d =>
                  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right ho, ite_eq_left hc]
                  exact go hd
              · rw [ite_eq_right hc, ite_eq_right (by simp)] at hd
                rw [ite_eq_right (by simp [hc])]
                split
                · exact go hd
                · first | exact go hd | (rw [ite_eq_right ho, ite_eq_right hc]; exact go hd)
termination_by _ _ _ _ _ _ _ i => i.length

/-- Pieces that cannot be split further are not fewer. -/
theorem joined_length : ∀ {as : List Text} {v i : Text} {P : List Text}, Joined (as ++ [v]) i → Joined P i →
    (∀ a ∈ as, depth false 0 a = some 0) → (∀ a ∈ P, depth false 0 a = some 0) → as.length + 1 ≤ P.length
  | [], _, _, P, _, h', _, _ => by cases h' <;> simp
  | a :: as, v, i, P, h, h', h1, h2 => by
    obtain ⟨c, ts, hc, rfl, h3⟩ := joined_cons h (by simp)
    have hP : P ≠ [] := by rintro rfl; cases h'
    obtain ⟨a', P, rfl⟩ : ∃ a' P', P = a' :: P' := by cases P with | nil => exact absurd rfl hP | cons a P => exact ⟨a, P, rfl⟩
    by_cases hP' : P = []
    · subst hP'
      exfalso
      have h4 : a ++ .tok c :: ts = a' := by
        generalize hi : a ++ .tok c :: ts = i at h'
        cases h' with
        | one => rfl
        | cons _ h => cases h
      have := h2 _ (List.mem_singleton.2 rfl)
      rw [← h4, depth_stuck (h1 a (by simp)) (.inr ⟨hc, rfl⟩)] at this; cases this
    · obtain ⟨c', ts', hc', h4, h5⟩ := joined_cons h' hP'
      obtain ⟨-, -, rfl⟩ := depth_split h4 (h1 a (by simp)) (h2 a' (by simp)) (.inr ⟨hc, rfl⟩) (.inr ⟨hc', rfl⟩)
      have := joined_length h3 h5 (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx]))
      simp only [List.length_cons] at this ⊢; omega

theorem toks_blank {a : List Front.Elt} {w e : Bool} {T : Text} (h : flag w T = (a.map fe, e)) (hb : Blank T) :
    Front.Elt.toks a = [] := by
  have h1 : ∀ f ∈ (flag w T).1, ∃ m, f = .stop m := by
    clear h
    induction T generalizing w with
    | nil => intro f hf; cases hf
    | cons x T ih =>
      have hb' : Blank T := fun e he => hb e (List.mem_cons_of_mem _ he)
      cases x with
      | ws => exact ih hb'
      | stop m =>
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨m, rfl⟩
        · exact ih hb' f hf
      | _ => exact absurd (hb _ (List.mem_cons_self ..)) (by simp [Elt.isBlank])
  rw [h] at h1
  unfold Front.Elt.toks
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  obtain ⟨m, hm⟩ := h1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  cases x with
  | tok t => cases hm
  | stop m => rfl

theorem Coll.lengths {w : Bool} {P : List Text} {i : Text} {as : List (List Front.Elt)} {cs : List Tok}
    (h : Coll w P i as cs) : P.length = as.length := by
  induction h with
  | one => rfl
  | cons _ _ _ ih => simp [ih]

/-- What is no more than white space has no comma. -/
theorem joined_blank {P : List Text} {i : Text} (h : Joined P i) (hb : Blank i) : P = [i] := by
  cases h with
  | one => rfl
  | cons hc h =>
    rename_i a as c ts
    have := hb (.tok c) (by simp); cases this

/-- The arguments of an invocation that has some are matched with the parameters. -/
theorem match_total {name : String} {ps : List String} {va : Bool} {all : List (List Front.Elt)} {cs : List Tok}
    {w : Bool} {P : List Text} {i : Text} {Ts : List Text} (ha : Args ps va i Ts) (hc : Coll w P i all cs)
    (hP : ∀ q ∈ P, depth false 0 q = some 0) : ∃ args, matchArgs name ps va all cs = .ok args := by
  have hj := hc.joined
  have hl := hc.lengths
  unfold matchArgs
  cases ha with
  | none hb =>
    have hPi := joined_blank hj hb
    cases hc with
    | one h =>
      have := toks_blank h hb
      simp [this]
    | cons _ _ h =>
      simp only [List.cons.injEq] at hPi
      rw [hPi.2] at h; cases h
  | some h0 h1 h2 h3 =>
    have := joined_unique h1 hj h2 (fun a ha => balanced_of_depth (hP a ha))
    subst this
    have h4 : ps.length ≠ 0 := by simpa using h0
    simp only [Bool.not_false, ↓reduceIte]
    rw [ite_eq_right h4, ite_eq_left (by omega)]; exact ⟨_, rfl⟩
  | variadic h1 h2 h3 h4 =>
    have := joined_length h1 hj (fun a ha => depth_of_balanced (h2 a ha)) hP
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left (by omega)]; exact ⟨_, rfl⟩

/-! ## `#` and `##` -/

theorem stringize_total {T : Text} {a : List Front.Elt} (hT : Reads T a) {s : List Char} (h1 : Spells (bare (trim T)) s)
    (h2 : classify ('"' :: s ++ ['"']) = some .stringLit) : ∃ st, stringize (Front.Elt.toks a) = .ok st := by
  have h3 : s = quoteToks false (Front.Elt.toks a) := by
    refine spells_unique h1 ?_
    have hf := flag_raw hT
    cases ht : Front.Elt.toks a with
    | nil =>
      rw [ht] at hf
      obtain ⟨k, hk, hk2⟩ := flag_nil hf
      have : k = 0 := by simpa using hk2
      subst this; rw [hk]; exact .nil
    | cons t ts =>
      rw [ht] at hf
      have := spells_flag (l := { t with sp := false } :: ts) (T := bare (trim T)) (by rw [hf]; rfl)
      simpa [quoteToks, quoteTok] using this
  subst h3
  unfold stringize
  simp only [h2]
  exact ⟨_, rfl⟩

theorem glue_total {a b : Tok} {z : Elt} (h : Pasted (.tok a.pp) (.tok b.pp) z) : ∃ c, glue a b = .ok c := by
  cases h with
  | tok h1 h2 h3 =>
    unfold glue
    simp only
    have hu : ¬ (hasUcn (a.s.toList ++ b.s.toList) && !(hasUcn a.s.toList || hasUcn b.s.toList)) = true := by
      intro hu
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hu
      rcases h2 ((hasUcn_iff _).1 hu.1) with h | h
      · have := (hasUcn_iff _).2 h; rw [show a.pp.s = a.s from rfl, hu.2.1] at this; cases this
      · have := (hasUcn_iff _).2 h; rw [show b.pp.s = b.s from rfl, hu.2.2] at this; cases this
    rw [ite_eq_right hu, ite_eq_right (show ¬ a.s ++ b.s = "__VA_ARGS__" from h3)]
    rw [show classify (a.s.toList ++ b.s.toList) = _ from h1]
    exact ⟨_, rfl⟩

/-- Up to the next `##` nothing is done. -/
theorem pasteAll_skip {e : Bool} : ∀ {a els acc : List El}, (∀ x ∈ a, x ≠ .paste) →
    pasteAll e (a ++ els) acc = pasteAll e els (a.reverse ++ acc)
  | [], _, _, _ => rfl
  | x :: a, els, acc, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := pasteAll_skip (e := e) (a := a) (els := els) (acc := x :: acc) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.cons_append, pasteAll]
    · rw [ih]; simp
    all_goals (intros; exact absurd (by assumption) hx)

theorem first_paste {α : Type} {p : α} : ∀ {a a' b b' : List α}, a ++ p :: b = a' ++ p :: b' → p ∉ a → p ∉ a' →
    a = a' ∧ b = b'
  | [], [], _, _, h, _, _ => by simpa using h
  | [], x :: a', _, _, h, _, h2 => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; simp [h.1] at h2
  | x :: a, [], _, _, h, h1, _ => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; simp [h.1] at h1
  | x :: a, y :: a', _, _, h, h1, h2 => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h3, h4⟩ := first_paste h.2 (fun hx => h1 (List.mem_cons_of_mem _ hx)) (fun hx => h2 (List.mem_cons_of_mem _ hx))
    exact ⟨by rw [h.1, h3], h4⟩

theorem flag_spaces {b : Text} (hb : Blank b) (hs : ∀ m, .stop m ∉ b) (w : Bool) (T : Text) :
    ∃ v, flag w (b ++ T) = flag v T := by
  induction b generalizing w with
  | nil => exact ⟨w, rfl⟩
  | cons x b ih =>
    have := ih (fun e he => hb e (List.mem_cons_of_mem _ he)) (fun m hm => hs m (List.mem_cons_of_mem _ hm))
    cases x with
    | ws => exact this true
    | stop m => exact absurd (List.mem_cons_self ..) (hs m)
    | _ => exact absurd (hb _ (List.mem_cons_self ..)) (by simp [Elt.isBlank])

theorem fl_paste {x : El} (h : fl x = .paste) : x = .paste := by cases x <;> first | rfl | cases h

theorem not_mem_fl {l : List El} (h : ∀ x ∈ l, x ≠ .paste) : FElt.paste ∉ l.map fl := by
  intro hm
  obtain ⟨x, hx, h1⟩ := List.mem_map.1 hm
  exact h x hx (fl_paste h1)

theorem paste_total {S O : Text} (h : Pastes .safecc S O) : ∀ {els acc : List El} {e : Bool},
    flag false S = ((acc.reverse ++ els).map fl, e) → (∀ x ∈ acc, x ≠ .paste) → (∀ m, .stop m ∉ S) →
    ∃ r, pasteAll e els acc = .ok r := by
  induction h with
  | @done S h =>
    intro els acc e hS ha _
    have he : ∀ x ∈ els, x ≠ .paste := by
      rintro x hx rfl
      refine h (mem_flag_paste (w := false).1 ?_)
      rw [hS]; exact List.mem_map.2 ⟨_, List.mem_append_right _ hx, rfl⟩
    have := pasteAll_skip (e := e) (els := []) (acc := acc) he
    rw [List.append_nil] at this
    rw [this, pasteAll]; exact ⟨_, rfl⟩
  | @step l r b b' O x y z hb hb' hP hc _ ih =>
    intro els acc e hS ha hs
    have hl : Elt.paste ∉ l := List.count_eq_zero.1 hc
    obtain ⟨v, hv⟩ : ∃ v, v = (flag false l).2 := ⟨_, rfl⟩
    have hbs : ∀ m, .stop m ∉ b := fun m hm => hs m (by simp [hm])
    have hbs' : ∀ m, .stop m ∉ b' := fun m hm => hs m (by simp [hm])
    -- the list with flags, at the first `##`
    have key : ∀ (fx fz : FElt) (F : Bool → FElt), fx ≠ .paste → (∀ T, flag v (x :: T) = (fx :: (flag false T).1, (flag false T).2)) →
        (∀ T, flag v (z :: T) = (fz :: (flag false T).1, (flag false T).2)) →
        (∀ w T, flag w (y :: T) = (F w :: (flag false T).1, (flag false T).2)) →
        (∀ x0 y0 w, fl x0 = fx → fl y0 = F w → ∃ z0, fl z0 = fz ∧ z0 ≠ .paste ∧ ∀ els acc r,
          pasteAll e els (z0 :: acc) = .ok r → pasteAll e (.paste :: y0 :: els) (x0 :: acc) = .ok r) →
        ∃ r, pasteAll e els acc = .ok r := by
      intro fx fz F hfx h1 h2 h3 h4
      obtain ⟨w, hw⟩ := flag_spaces hb hbs false (.paste :: b' ++ y :: r)
      obtain ⟨w', hw'⟩ := flag_spaces hb' hbs' false (y :: r)
      have hS1 : flag false (l ++ x :: b ++ .paste :: b' ++ y :: r) =
          ((flag false l).1 ++ [fx] ++ .paste :: F w' :: (flag false r).1, (flag false r).2) := by
        have e1 : l ++ x :: b ++ .paste :: b' ++ y :: r = l ++ x :: (b ++ (.paste :: b' ++ y :: r)) := by simp
        have e2 : flag w (.paste :: b' ++ y :: r) =
            (.paste :: (flag false (b' ++ y :: r)).1, (flag false (b' ++ y :: r)).2) := rfl
        rw [e1, flag_append, ← hv, h1, hw, e2, hw', h3]; simp
      rw [hS1] at hS
      simp only [Prod.mk.injEq] at hS
      obtain ⟨hS, he⟩ := hS
      -- the first `##` of `els`
      have hmem : El.paste ∈ els := by
        have : FElt.paste ∈ (acc.reverse ++ els).map fl := by rw [← hS]; simp
        obtain ⟨u, hu, hu'⟩ := List.mem_map.1 this
        cases fl_paste hu'
        rcases List.mem_append.1 hu with hu | hu
        · exact absurd rfl (ha _ (List.mem_reverse.1 hu))
        · exact hu
      obtain ⟨a, els1, rfl, hna⟩ : ∃ a c, els = a ++ .paste :: c ∧ ∀ x ∈ a, x ≠ El.paste := by
        clear hS ha
        induction els with
        | nil => cases hmem
        | cons u els ihe =>
          by_cases hu : u = .paste
          · exact ⟨[], els, by rw [hu]; rfl, by simp⟩
          · obtain ⟨a, c, rfl, h5⟩ := ihe ((List.mem_cons.1 hmem).resolve_left fun h => hu h.symm)
            exact ⟨u :: a, c, rfl, fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hu
              · exact h5 x hx⟩
      have hna' : ∀ x ∈ acc.reverse ++ a, x ≠ El.paste := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact ha x (List.mem_reverse.1 hx)
        · exact hna x hx
      rw [← List.append_assoc, List.map_append, List.map_cons] at hS
      obtain ⟨h5, h6⟩ := first_paste hS (by
        rw [List.mem_append]
        rintro (h | h)
        · exact hl (mem_flag_paste.1 h)
        · exact hfx (List.mem_singleton.1 h).symm) (not_mem_fl hna')
      obtain ⟨q, x1, h7, h8, h9⟩ := List.map_eq_append_iff.1 h5.symm
      obtain ⟨x0, rfl, h10⟩ : ∃ x0, x1 = [x0] ∧ fl x0 = fx := by
        cases x1 with
        | nil => cases h9
        | cons x0 x1 => cases x1 with
          | nil => exact ⟨x0, rfl, by simpa using h9⟩
          | cons => simp at h9
      cases els1 with
      | nil => cases h6
      | cons y0 els2 =>
        simp only [List.map_cons, List.cons.injEq] at h6
        obtain ⟨z0, h11, h12, h13⟩ := h4 x0 y0 w' h10 h6.1.symm
        have hrev : a.reverse ++ acc = x0 :: q.reverse := by
          have := congrArg List.reverse h7
          simpa using this
        rw [pasteAll_skip hna, hrev]
        have hq : ∀ x ∈ q, x ≠ El.paste := fun x hx => hna' x (by rw [h7]; simp [hx])
        obtain ⟨res, hres⟩ := ih (els := els2) (acc := z0 :: q.reverse) (e := e) (by
            rw [flag_append, ← hv, h2, h6.2, he]
            simp [h8, h11]) (fun u hu => by
            rcases List.mem_cons.1 hu with rfl | hu
            · exact h12
            · exact hq u (List.mem_reverse.1 hu)) (fun m hm => by
            rcases List.mem_append.1 hm with hm | hm
            · exact hs m (by simp [hm])
            · rcases List.mem_cons.1 hm with hm | hm
              · subst hm; cases hP
              · exact hs m (by simp [hm]))
        exact ⟨res, h13 _ _ _ hres⟩
    have tokOf : ∀ {x0 : El} {t : PTok} {w : Bool}, fl x0 = .tok t w → ∃ u, x0 = .tok u ∧ u.pp = t ∧ u.sp = w := by
      intro x0 t w h
      cases x0 with
      | tok u => simp only [fl, ft, FElt.tok.injEq] at h; exact ⟨u, rfl, h.1, h.2⟩
      | _ => cases h
    have pmOf : ∀ {x0 : El} {w : Bool}, fl x0 = .pm w → x0 = .pm w := by
      intro x0 w h
      cases x0 with
      | pm u => simp only [fl, FElt.pm.injEq] at h; rw [h]
      | _ => cases h
    cases hP with
    | both =>
      refine key (.pm v) (.pm v) .pm (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_
      intro x0 y0 w h1 h2
      cases pmOf h1; cases pmOf h2
      exact ⟨.pm v, rfl, by simp, fun _ _ _ h => by rw [pasteAll]; exact h; all_goals simp⟩
    | @left t =>
      refine key (.tok t v) (.tok t v) .pm (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_
      intro x0 y0 w h1 h2
      cases pmOf h2
      obtain ⟨u, rfl, h3, h4⟩ := tokOf h1
      exact ⟨.tok u, h1, by simp, fun _ _ _ h => by rw [pasteAll]; exact h; all_goals simp⟩
    | @right t =>
      refine key (.pm v) (.tok t v) (.tok t) (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_
      intro x0 y0 w h1 h2
      cases pmOf h1
      obtain ⟨u, rfl, h3, h4⟩ := tokOf h2
      exact ⟨.tok { u with sp := v }, by rw [← h3]; rfl, by simp, fun _ _ _ h => by rw [pasteAll]; exact h⟩
    | @tok t u k h1 h2 h3 =>
      refine key (.tok t v) _ (.tok u) (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_
      intro x0 y0 w h4 h5
      obtain ⟨t, rfl, rfl, rfl⟩ := tokOf h4
      obtain ⟨u, rfl, rfl, rfl⟩ := tokOf h5
      obtain ⟨c, hc⟩ := glue_total (.tok h1 h2 h3)
      obtain ⟨h6, h7⟩ := glue_sound hc
      refine ⟨.tok c, ?_, by simp, fun _ _ _ h => by rw [pasteAll, hc]; exact h⟩
      have := pasted_unique h6 (.tok h1 h2 h3)
      simp only [Elt.tok.injEq] at this
      simp [fl, ft, this, h7]

/-! ## The substitution of the arguments -/

theorem text_blank {rest : List Tok} {b post : Text} {p : PTok} (h : text rest = b ++ .tok p :: post) (hb : Blank b) :
    ∃ a r, rest = a :: r ∧ a.pp = p ∧ text r = post ∧ b = if a.sp then [.ws] else [] := by
  cases rest with
  | nil => simp [text] at h
  | cons a r =>
    have hw : Blank (if a.sp then [.ws] else []) := fun e he => by
      split at he
      · rw [List.mem_singleton.1 he]; rfl
      · cases he
    simp only [text] at h
    obtain ⟨h1, h2, h3⟩ := blank_split h hw hb rfl rfl
    simp only [Elt.tok.injEq] at h2
    exact ⟨a, r, rfl, h2, h3, h1.symm⟩

section Subst

variable {χ : Choices} {Γ : Ctx} {fn : Bool} {ps : List String} {args : List (Text × List String)}
  {raw : List (List Tok)} {exp : List (List Tok × Bool)}

theorem Subst.of_sp {sp : Bool} {pre post O : Text}
    (h : Subst χ Γ fn ps args pre ((if sp then [.ws] else []) ++ post) O) :
    ∃ pre' O', (AfterPaste pre' ↔ AfterPaste pre) ∧ Subst χ Γ fn ps args pre' post O' := by
  cases sp with
  | false => exact ⟨pre, O, Iff.rfl, h⟩
  | true =>
    simp only [↓reduceIte, List.cons_append, List.nil_append] at h
    generalize hT : Elt.ws :: post = T at h
    cases h with
    | ws h => cases hT; exact ⟨_, _, afterPaste_ws pre, h⟩
    | hash => simp at hT
    | _ => cases hT

/-- `substitute` has a result where the specification has one; and the arguments that it needs replaced
have replacements. -/
theorem substitute_total
    (hraw : ∀ i T A, args[i]? = some (T, A) → ∃ a, Reads T a ∧ raw.getD i [] = Front.Elt.toks a) :
    ∀ {body : List Tok} {pp : Bool} {pre O : Text}, Subst χ Γ fn ps args pre (text body) O →
      (pp = true ↔ AfterPaste pre) →
      (∃ r, substitute ps fn raw exp body (if pp then .paste else .other) = .ok r) ∧
      (fn = true → ∀ x ∈ plainParams ps body (if pp then .paste else .other), ∃ i T A O,
        ps.idxOf? x = some i ∧ args[i]? = some (T, A) ∧ Repl χ Γ A (trim T) O)
  | [], pp, pre, O, _, _ => by cases pp <;> simp [substitute, plainParams]
  | t :: rest, pp, pre, O, h, hpp => by
    simp only [text] at h
    obtain ⟨pre, O, hpre, h⟩ := h.of_sp
    replace hpp := hpp.trans hpre.symm
    clear hpre
    have mapOk : ∀ {α β : Type} {x : Except String α} {f : α → β}, (∃ r, x = .ok r) → ∃ r, x.map f = .ok r := by
      rintro _ _ _ f ⟨r, rfl⟩; exact ⟨f r, rfl⟩
    have hnext : ∀ {pre : Text}, ¬ t.pp.IsPaste → (false = true ↔ AfterPaste (pre ++ [.tok t.pp])) := fun hnp => by
      rw [afterPaste_tok]; exact iff_of_false (by simp) hnp
    rw [substitute_cons, plainParams_cons]
    rcases subst_tok_inv h with ⟨h1, h2, b, p, post', i, arg, A, s, o', h3, h4, h5, h6, h7, -, h8, h9, h10, -⟩ |
      ⟨h1, o', h2, -⟩ | ⟨h1, i, arg, A, h2, h3, h4⟩ | ⟨h1, h2, h3, o', h4, -⟩
    · -- `#`
      obtain ⟨a, r, rfl, rfl, rfl, rfl⟩ := text_blank h3 h4
      have hh := (isHash_iff t).2 h2
      have hi : paramIdx ps a = some i := by
        unfold paramIdx; rw [ite_eq_left (show a.kind = .ident from h5)]; exact h6
      obtain ⟨a', hR, he⟩ := hraw i arg A h7
      obtain ⟨st, hst⟩ := stringize_total hR h8 h9
      have hap : (false = true ↔ AfterPaste (pre ++ .tok t.pp :: (if a.sp then [.ws] else []) ++ [.tok a.pp])) := by
        rw [show pre ++ .tok t.pp :: (if a.sp then [.ws] else []) ++ [.tok a.pp] =
          (pre ++ .tok t.pp :: (if a.sp then [.ws] else [])) ++ [.tok a.pp] by simp, afterPaste_tok]
        exact iff_of_false (by simp) (ident_not_paste h5)
      obtain ⟨h11, h12⟩ := substitute_total hraw (pp := false) h10 hap
      rw [ite_eq_left ⟨h1, hh⟩, ite_eq_left hh, substitute, plainParams]
      simp only [hi, he, hst]
      exact ⟨mapOk h11, h12⟩
    · -- `##`
      have hp := (isHashHash_iff t).2 h1
      have hh : ¬ t.isHash = true := fun h => hash_not_paste ((isHash_iff t).1 h) h1
      obtain ⟨h11, h12⟩ := substitute_total hraw (pp := true) h2 (by
        rw [afterPaste_tok]; exact iff_of_true rfl h1)
      rw [ite_eq_right fun h => hh h.2, ite_eq_left hp, ite_eq_right hh, ite_eq_left hp]
      exact ⟨mapOk h11, h12⟩
    · -- a parameter
      have hnp : ¬ t.pp.IsPaste := ident_not_paste h1
      have hp : ¬ t.isHashHash = true := fun h => hnp ((isHashHash_iff t).1 h)
      have hh : ¬ t.isHash = true := fun h => hash_not_ident ((isHash_iff t).1 h) h1
      have hi : paramIdx ps t = some i := by
        unfold paramIdx; rw [ite_eq_left (show t.kind = .ident from h1)]; exact h2
      have hrest : ∃ pre' o', Subst χ Γ fn ps args (pre' ++ [.tok t.pp]) (text rest) o' := by
        rcases h4 with ⟨-, o', h4, -⟩ | ⟨-, _, o', -, h4, -⟩ <;> exact ⟨_, _, h4⟩
      obtain ⟨pre', o', h5⟩ := hrest
      obtain ⟨h11, h12⟩ := substitute_total hraw (pp := false) h5 (hnext hnp)
      rw [ite_eq_right fun h => hh h.2, ite_eq_right hp, ite_eq_right hh, ite_eq_right hp]
      simp only [hi]
      refine ⟨mapOk h11, fun hfn x hx => ?_⟩
      split at hx
      · rename_i hn
        rcases List.mem_cons.1 hx with rfl | hx
        · rcases h4 with ⟨h4 | h4, -⟩ | ⟨-, a', _, h4, -⟩
          · have := hpp.2 h4; simp [this] at hn
          · have := (beforePaste_text rest).1 h4; simp [this] at hn
          · exact ⟨i, arg, A, a', h2, h3, h4⟩
        · exact h12 hfn x hx
      · exact h12 hfn x hx
    · -- another token
      have hp : ¬ t.isHashHash = true := fun h => h3 ((isHashHash_iff t).1 h)
      have hi : paramIdx ps t = none := by
        unfold paramIdx
        split
        · rename_i hk; exact h1 hk
        · rfl
      obtain ⟨h11, h12⟩ := substitute_total hraw (pp := false) h4 (hnext h3)
      refine ⟨?_, fun hfn => ?_⟩
      · rw [ite_eq_right fun h => h2 h.1 ((isHash_iff t).1 h.2), ite_eq_right hp]
        simp only [hi]
        exact mapOk h11
      · rw [ite_eq_right fun h => h2 hfn ((isHash_iff t).1 h), ite_eq_right hp, ite_eq_right (by simp [hi])]
        exact h12 hfn

/-- The substitution of the arguments has one result. -/
theorem subst_unique {pre post o o' : Text} (h : Subst χ Γ fn ps args pre post o)
    (h' : Subst χ Γ fn ps args pre post o') : o = o' := by
  revert o'
  refine Subst.rec (χ := χ) (Γ := Γ) (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun fn ps args pre post o _ => ∀ {o'}, Subst χ Γ fn ps args pre post o' → o = o')
    ?nil ?ws ?stop ?keep ?line ?file ?self ?alone ?obj ?call ?snil ?sws ?hash ?paste ?operand ?param ?other h
  case snil =>
    intro fn ps args pre o' h
    generalize hT : ([] : Text) = T at h
    cases h with
    | nil => rfl
    | hash => simp at hT
    | _ => cases hT
  case sws =>
    intro fn ps args pre post o _ ih o' h
    generalize hT : Elt.ws :: post = T at h
    cases h with
    | ws h => cases hT; rw [ih h]
    | hash => simp at hT
    | _ => cases hT
  case hash =>
    intro fn ps args pre b post o arg t p i A s h1 h2 h3 h4 h5 h6 _ h8 _ _ ih o' h
    simp only [List.cons_append] at h
    rcases subst_tok_inv h with ⟨-, -, b', p', post', i', arg', A', s', o2, h9, hb', -, h10, h11, -, h12, -, h', rfl⟩ |
      ⟨h9, -⟩ | ⟨h9, -⟩ | ⟨-, h9, -⟩
    · obtain ⟨rfl, hp, rfl⟩ := blank_split h9 h3 hb' rfl rfl
      cases hp
      cases h5.symm.trans h10
      cases h6.symm.trans h11
      cases spells_unique h8 h12
      rw [ih h']
    · exact absurd h9 (hash_not_paste h2)
    · exact absurd h9 (hash_not_ident h2)
    · exact absurd h2 (h9 h1)
  case paste =>
    intro fn ps args pre post o t h1 _ ih o' h
    rcases subst_tok_inv h with ⟨-, h9, -⟩ | ⟨-, o2, h', rfl⟩ | ⟨h9, -⟩ | ⟨-, -, h9, -⟩
    · exact absurd h1 (hash_not_paste h9)
    · rw [ih h']
    · exact absurd h9 (paste_not_ident h1)
    · exact absurd h1 h9
  case operand =>
    intro fn ps args pre post o arg p i A h1 h2 h3 h4 _ ih o' h
    rcases subst_tok_inv h with ⟨-, h9, -⟩ | ⟨h9, -⟩ |
      ⟨-, i', arg', A', h5, h6, ⟨-, o2, h', rfl⟩ | ⟨h9, -⟩⟩ | ⟨h9, -⟩
    · exact absurd h1 (hash_not_ident h9)
    · exact absurd h1 (paste_not_ident h9)
    · cases h2.symm.trans h5
      cases h3.symm.trans h6
      rw [ih h']
    · exact absurd h4 h9
    · rw [h9 h1] at h2; cases h2
  case param =>
    intro fn ps args pre post o arg a p i A h1 h2 h3 h4 h5 hr0 _ _ ih o' h
    rcases subst_tok_inv h with ⟨-, h9, -⟩ | ⟨h9, -⟩ |
      ⟨-, i', arg', A', h6, h7, ⟨h9, -⟩ | ⟨-, a', o2, hr, h', rfl⟩⟩ | ⟨h9, -⟩
    · exact absurd h1 (hash_not_ident h9)
    · exact absurd h1 (paste_not_ident h9)
    · exact absurd h9 (not_or.2 ⟨h4, h5⟩)
    · cases h2.symm.trans h6
      cases h3.symm.trans h7
      rw [repl_unique hr0 hr, ih h']
    · rw [h9 h1] at h2; cases h2
  case other =>
    intro fn ps args pre post o t h1 h2 h3 _ ih o' h
    rcases subst_tok_inv h with ⟨h8, h9, -⟩ | ⟨h9, -⟩ | ⟨h8, i', arg', A', h6, -⟩ | ⟨-, -, -, o2, h', rfl⟩
    · exact absurd h9 (h2 h8)
    · exact absurd h9 h3
    · rw [h1 h8] at h6; cases h6
    · rw [ih h']
  all_goals intros; trivial

end Subst

/-! ## The replacement -/

/-- No macro of `env` has two parameters of one name (§6.10.3p6). -/
def ParamsOk (env : Env) : Prop :=
  ∀ s m, env.macros.lookup s = some m → ∀ ps, m.params = some ps → (params ps m.variadic).Nodup

/-- `expand` with `n` steps has a result where the specification has one. -/
def ExpandFine (env : Env) (n : Nat) : Prop :=
  ∀ {act : List String} {ts : List Front.Elt} {w e : Bool} {out : Array Tok} {A : List String} {T O : Text},
    flag false T = ((carry w (ts.map fe)).1, (carry w (ts.map fe)).2 || e) → act = stops T ++ A →
    Repl .safecc (ctx env) A T O → Fine (expand env n act ts w e out)

/-- `expandArgs` with `n` steps has a result if the arguments that are needed have one. -/
def ArgsFine (env : Env) (n : Nat) : Prop :=
  ∀ {act : List String} {L : List (List Front.Elt × Bool)} {A : List String} {Ts : List Text},
    All2 Reads Ts (L.map Prod.fst) → act = stops Ts.flatten ++ A →
    (∀ {i : Nat} {T : Text} {A' : List String} {a : List Front.Elt},
      (around A Ts)[i]? = some (T, A') → L[i]? = some (a, true) → ∃ O, Repl .safecc (ctx env) A' (trim T) O) →
    Fine (expandArgs env n act L)

theorem argsFine_step {env : Env} {n : Nat} (h1 : ExpandFine env n) (h2 : ArgsFine env n) :
    ArgsFine env (n + 1) := by
  intro act L A Ts hTs hact hL
  cases L with
  | nil => rw [expandArgs]; exact .ok _; simp
  | cons x L =>
    obtain ⟨b, needed⟩ := x
    cases hTs with
    | cons hb hTs =>
      rename_i T0 Ts
      simp only [List.flatten_cons, stops_append, List.append_assoc] at hact
      have h3 : Fine (expandArgs env n (act.drop (Elt.stops b)) L) :=
        h2 hTs (A := A) (by rw [hact, ← stops_reads hb, List.drop_left]) fun {i T A' a} hi ha =>
          hL (i := i + 1) (T := T) (A' := A') (a := a) (by simpa [around] using hi) (by simpa using ha)
      rw [expandArgs]
      split
      · rename_i hn
        obtain ⟨O, hO⟩ := hL (i := 0) (T := T0) (A' := stops Ts.flatten ++ A) (a := b) (by simp [around]) (by simp [hn])
        exact (h1 (T := trim T0) (A := stops Ts.flatten ++ A) (by rw [carry_false, flag_trim hb]; rfl)
          (by rw [stops_trim]; exact hact) hO).bind fun x _ => h3.bind fun xs _ => .ok _
      · exact (Fine.ok _).bind fun x _ => h3.bind fun xs _ => .ok _

theorem stops_body {r : Text} {body : List Tok} {b : Bool} (h : flag false r = (body.map ft, b)) : stops r = [] := by
  rw [← fstops_flag false r, h]
  clear h
  induction body with
  | nil => rfl
  | cons a as ih => simp [fstops, ft]

theorem expandFine_step {env : Env} {n : Nat} (hps : ParamsOk env) (h1 : ExpandFine env n) (h2 : ArgsFine env n) :
    ExpandFine env (n + 1) := by
  intro act ts w e out A T O hT hact hO
  cases ts with
  | nil => rw [expand]; exact .ok _; simp
  | cons x rest =>
    cases x with
    | stop m =>
      rw [expand]
      simp only [List.map_cons, fe, carry] at hT
      obtain ⟨k, R, rfl, hR⟩ := flag_stop hT
      obtain ⟨O', -, hO⟩ := of_repl_blanks hO
      exact h1 (A := A) (T := blanks k ++ R) (by rw [flag_blanks]; exact hR) (by
        rw [hact]; simp only [stops_append, stops_blanks, List.nil_append]; rfl)
        (repl_blanks (k := k) (repl_stop_inv hO))
    | tok t =>
      simp only [List.map_cons, fe, ft, carry, Bool.false_or] at hT
      obtain ⟨k, R, rfl, hs, hR⟩ := flag_tok hT
      simp only [Bool.false_or] at hs
      obtain ⟨O', -, hO⟩ := of_repl_blanks hO
      have hact' : act = stops R ++ A := by rw [hact, stops_append, stops_blanks]; rfl
      have put : ∀ {out o}, Repl .safecc (ctx env) A R o → Fine (expand env n act rest false e out) :=
        fun h => h1 (A := A) (T := R) (by rw [carry_false]; simpa using hR) hact' h
      have put' : (∀ d, Names (ctx env) t.pp d → t.s ∈ act) → ∀ {out}, Fine (expand env n act rest false e out) := by
        intro hd out
        rcases repl_tok_inv hO with ⟨-, -, _, h, -⟩ | ⟨-, -, -, _, h, -⟩ | ⟨-, -, -, _, h, -⟩ |
          ⟨d, h3, ⟨-, _, h, -⟩ | ⟨h4, -⟩⟩
        · exact put h
        · exact put h
        · exact put h
        · exact put h
        · exact absurd (hact' ▸ hd d h3) h4
      rw [expand]
      simp only
      split
      · rename_i hk
        exact put' fun d hd => by
          rcases hk with hk | hk
          · exact absurd hd.1 hk
          · have := hd.2.1; rw [show t.pp.fixed = t.fixed from rfl, hk] at this; cases this
      rename_i hk
      simp only [ne_eq, not_or, Decidable.not_not, Bool.not_eq_true] at hk
      obtain ⟨hk, hf⟩ := hk
      split
      · rename_i hs; exact put' fun d hd => absurd hs hd.2.2.1
      rename_i hl
      split
      · rename_i hs; exact put' fun d hd => absurd hs hd.2.2.2.1
      rename_i hfl
      split
      · rename_i hm
        exact put' fun d hd => by have := hd.2.2.2.2; simp [ctx, Tok.pp, hm] at this
      rename_i m hm
      have hN : ∀ d, m.def = d → Names (ctx env) t.pp d := fun d hd =>
        ⟨hk, hf, hl, hfl, by simp [ctx, Tok.pp, hm, hd]⟩
      split
      · rename_i ha; exact put' fun _ _ => ha
      rename_i ha
      -- the name is replaced, or it stands alone
      obtain ⟨d, hd, hO⟩ : ∃ d, Names (ctx env) t.pp d ∧ _ := by
        rcases repl_tok_inv hO with ⟨h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨d, h3, ⟨h4, -⟩ | ⟨-, h5⟩⟩
        · exact absurd (hN _ rfl) (h3 _)
        · exact absurd h3 hl
        · exact absurd h3 hfl
        · exact absurd (hact' ▸ h4) ha
        · exact ⟨d, h3, h5⟩
      cases names_inj (hN _ rfl) hd
      split
      · -- an object-like macro
        rename_i hp
        have hdef : m.def = .obj (text m.body) := by simp [Macro.def, hp]
        rcases hO with ⟨_, _, _, h, -⟩ | ⟨body', E, r, h, hsub, hpas, hO⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩
        · rw [hdef] at h; cases h
        · rw [hdef] at h; cases h
          obtain ⟨⟨s1, hs1⟩, -⟩ := substitute_total (raw := []) (exp := []) (by simp) (pp := false) hsub
            (by simp [AfterPaste])
          refine Fine.bind (.inl ⟨_, hs1⟩) fun a ha' => ?_
          obtain ⟨els, b⟩ := a
          obtain ⟨E', hE1, hE2⟩ := substitute_sound (Γ := ctx env) (args := []) (plain := plainParams [] m.body .other)
            rfl (by simp) (by simp) (pp := false) ha' (.inr rfl) (fun _ h => h)
          cases subst_unique hsub (hE2 [] (by simp [AfterPaste]))
          refine Fine.bind (.inl (paste_total hpas (by simpa using hE1) (by simp) (no_stop_subst hE1))) fun a hb' => ?_
          obtain ⟨body, b'⟩ := a
          obtain ⟨r', hr1, hr2⟩ := paste_sound hb' (S := E) (by simpa using hE1) (by simp) (no_stop_subst hE1)
          cases pastes_unique hpas hr1
          exact h1 (A := A) (T := blanks k ++ (onLine t.line r ++ .stop t.s :: R)) (resume_flag hr2 hR hs) (by
            rw [hact', stops_append, stops_blanks, stops_append, stops_onLine, stops_body hr2]; rfl)
            (repl_blanks (k := k) hO)
        · rw [hdef] at h; cases h
      · -- a function-like macro
        rename_i ps hp
        have hdef : m.def = .fn ps m.variadic (text m.body) := by simp [Macro.def, hp]
        rcases hO with ⟨_, _, _, h, h3, o, hO, -⟩ | ⟨_, _, _, h, -⟩ |
          ⟨ps', va', body', bl', l', i', rp', after', E, r, Ts', h, hR', hbl', hl', hrp', hargs, hsub, hpas, hcall⟩
        · -- the name alone
          split
          · rename_i rest' j hpar
            obtain ⟨bl, lp, U, rfl, hbl, hlp, -, -⟩ := paren_sound hpar hR
            exact absurd (before_call hbl hlp) h3
          · exact put hO
        · rw [hdef] at h; cases h
        · rw [hdef] at h; cases h
          split
          case h_2 hpar =>
            exact absurd (hR' ▸ by simpa using before_call hbl' hl') (paren_none hpar hR)
          rename_i rest' j hpar
          obtain ⟨bl, lp, U, rfl, hbl, hlp, hU, hj⟩ := paren_sound hpar hR
          have hn : ∀ {t : PTok}, (Elt.tok t).isBlank = false := rfl
          obtain ⟨rfl, hl2, rfl⟩ := blank_split (by simpa using hR') hbl hbl' hn hn
          cases hl2
          refine Fine.bind (.inl (collect_total hU hrp' (args_depth hargs))) fun a hcol => ?_
          obtain ⟨all, commas, after⟩ := a
          obtain ⟨p, P, i, rp, V, a, as, cs, h8, hrp, hV, hcoll, hpd, hPd, hall, hcs⟩ := collect_sound hcol hU
          simp only [List.reverse_nil, List.nil_append] at hall hcs
          subst hall; subst hcs
          have hPd' : ∀ q ∈ p :: P, depth false 0 q = some 0 := fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hpd
            · exact hPd q hq
          obtain ⟨rfl, rfl, rfl⟩ := depth_split h8 (args_depth hargs) (hcoll.joined.depth hPd') (.inl hrp') (.inl hrp)
          refine Fine.bind (.inl (match_total hargs hcoll hPd')) fun args hmat => ?_
          obtain ⟨Ts, hTs1, hTs2⟩ := match_sound hmat hcoll hPd'
          cases args_unique hargs hTs1
          have hact2 : act = stops bl ++ (stops i' ++ (stops after' ++ A)) := by
            rw [hact']
            simp only [stops_append]
            rw [show ∀ t X, stops (.tok t :: X) = stops X from fun _ _ => rfl, stops_append,
              show ∀ t X, stops (.tok t :: X) = stops X from fun _ _ => rfl]
            simp
          have hd1 : act.drop j = stops i' ++ (stops after' ++ A) := by rw [hact2, ← hj, List.drop_left]
          have hd2 : (act.drop j).drop ((a :: as).map Elt.stops).sum = stops after' ++ A := by
            rw [hd1, ← hcoll.stops, List.drop_left]
          have hlen := hTs1.length
          have hstTs : Ts' = [] ∨ stops i' ++ (stops after' ++ A) = stops Ts'.flatten ++ (stops after' ++ A) := by
            rcases hTs1.stops with h | h
            · exact .inl h
            · exact .inr (by rw [h])
          rw [params_eq]
          have hraw : ∀ i T A', (around (stops after' ++ A) Ts')[i]? = some (T, A') →
              ∃ a, Reads T a ∧ (args.map Elt.toks).getD i [] = Elt.toks a := fun i T A' hi => by
            obtain ⟨a, h3, h4⟩ := hTs2.get (around_get hi)
            exact ⟨a, h4, by simp [h3]⟩
          obtain ⟨-, hneed⟩ := substitute_total (exp := []) hraw (pp := false) hsub (by simp [AfterPaste])
          replace hneed := hneed rfl
          have hzip : (args.zip ((params ps m.variadic).map
              fun x => decide (x ∈ plainParams (params ps m.variadic) m.body .other))).map Prod.fst = args :=
            List.map_fst_zip (by simp [← hTs2.length, hlen])
          have hexpF : Fine (expandArgs env n (act.drop j) (args.zip ((params ps m.variadic).map
              fun x => decide (x ∈ plainParams (params ps m.variadic) m.body .other)))) := by
            rw [hd1]
            rcases hstTs with h | h
            · subst h
              have : args = [] := by cases hTs2; rfl
              subst this
              refine h2 (Ts := []) (A := stops i' ++ (stops after' ++ A)) (by simpa using All2.nil) rfl ?_
              intro i T A' a hi; simp [around] at hi
            · refine h2 (Ts := Ts') (A := stops after' ++ A) (by rw [hzip]; exact hTs2) h ?_
              intro i T A' a hi ha'
              rw [List.getElem?_zip_eq_some] at ha'
              obtain ⟨-, h9⟩ := ha'
              rw [List.getElem?_map, Option.map_eq_some_iff] at h9
              obtain ⟨q, h9, h10⟩ := h9
              obtain ⟨i2, T2, A2, O2, h11, h12, h13⟩ := hneed q (by simpa using h10)
              have : i2 = i := by
                obtain ⟨h14, h15, -⟩ := List.idxOf?_eq_some_iff.1 h11
                obtain ⟨h16, h17⟩ := List.getElem?_eq_some_iff.1 h9
                exact (List.Nodup.getElem_inj (hps _ _ hm _ hp)).1 ((by simpa using h15 : _ = q).trans h17.symm)
              subst this
              cases hi.symm.trans h12
              exact ⟨O2, h13⟩
          refine hexpF.bind fun exp hexp => ?_
          obtain ⟨hsf, -⟩ := substitute_total (exp := exp) hraw (pp := false) hsub (by simp [AfterPaste])
          refine Fine.bind (.inl hsf) fun a ha' => ?_
          obtain ⟨els, b⟩ := a
          rw [hd1] at hexp
          have hargsOk : ArgsOk env n := (expandOk env n).2
          obtain ⟨E', hE1, hE2⟩ := substitute_sound (Γ := ctx env) (args := around (stops after' ++ A) Ts')
            (plain := plainParams (params ps m.variadic) m.body .other)
            (by rw [around_length, hlen]) hraw (fun i T A' q hi hq hqp => by
              obtain ⟨a, h3, h4⟩ := hTs2.get (around_get hi)
              have hne : Ts' ≠ [] := by rintro rfl; simp [around] at hi
              obtain ⟨hq1, hq2, -⟩ := List.idxOf?_eq_some_iff.1 hq
              refine hargsOk hexp (A := stops after' ++ A) (Ts := Ts') ?_ (hstTs.resolve_left hne) hi (a := a) ?_
              · rw [hzip]; exact hTs2
              · rw [List.getElem?_zip_eq_some]
                refine ⟨h3, ?_⟩
                rw [List.getElem?_map, List.getElem?_eq_getElem hq1]
                have hq2 : (params ps m.variadic)[i] = q := by simpa using hq2
                simp [hq2, hqp])
            (pp := false) ha' (.inl rfl) (fun _ h => h)
          cases subst_unique hsub (hE2 [] (by simp [AfterPaste]))
          refine Fine.bind (.inl (paste_total hpas (by simpa using hE1) (by simp) (no_stop_subst hE1))) fun a hb' => ?_
          obtain ⟨body, b'⟩ := a
          obtain ⟨r', hr1, hr2⟩ := paste_sound hb' (S := E) (by simpa using hE1) (by simp) (no_stop_subst hE1)
          cases pastes_unique hpas hr1
          rw [List.filter_eq_nil_iff.2 (by simp [Choices.safecc])] at hcall
          have hO' : Repl .safecc (ctx env) A (onLine t.line r ++ .stop t.s :: after') O' := by
            simp only [List.map_nil, List.append_assoc, List.cons_append, List.nil_append] at hcall
            exact hcall
          rw [hd2]
          exact h1 (A := A) (T := blanks k ++ (onLine t.line r ++ .stop t.s :: after')) (resume_flag hr2 hV hs) (by
            rw [stops_append, stops_blanks, stops_append, stops_onLine, stops_body hr2]; rfl)
            (repl_blanks (k := k) hO')

theorem expandFine {env : Env} (hps : ParamsOk env) : ∀ n, ExpandFine env n ∧ ArgsFine env n
  | 0 => ⟨fun _ _ _ => by rw [expand]; exact .inr rfl, fun _ _ _ => by rw [expandArgs]; exact .inr rfl⟩
  | n + 1 => ⟨expandFine_step hps (expandFine hps n).1 (expandFine hps n).2,
      argsFine_step (expandFine hps n).1 (expandFine hps n).2⟩

/-- **The preprocessor replaces macros where the standard has a result**: if the specification has one for
the text `ts`, then `expandAll` gives it, or its `n` steps were used up. -/
theorem expandAll_total {env : Env} {n : Nat} {ts : List Tok} {O : Text} (hps : ParamsOk env)
    (h : Repl .safecc (ctx env) [] (text ts) O) : Fine (expandAll env n ts) := by
  unfold expandAll
  refine Fine.bind ((expandFine hps n).1 (A := []) (T := text ts)
    (by rw [carry_false, flag_text]; simp [Function.comp_def, fe]) ?_ h) fun a _ => .ok _
  have : stops (text ts) = [] := stops_body (flag_text ts)
  rw [this]; rfl

end safecc.Front.PP
