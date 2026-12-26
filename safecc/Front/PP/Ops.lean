-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Args

/-!
# `#` and `##`

`stringize` and `pasteAll` do what the specification says of the operators `#`
and `##` (`safecc.Front.PP.Spells`, `safecc.Front.PP.Pastes`), and `Elt.strip`
gives the argument without the white space around it (`safecc.Front.PP.trim`).
-/

namespace safecc.Front.PP

/-! ## Arguments without the white space around them -/

theorem flag_allBlank {T : Text} (h : T.all Elt.isBlank = true) (w : Bool) :
    (flag w T).1 = (flag false T).1 := by
  induction T generalizing w with
  | nil => rfl
  | cons a r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases a with
    | ws => rfl
    | stop m => simp only [flag, ih h.2 w]
    | tok => simp [Elt.isBlank] at h
    | pm => simp [Elt.isBlank] at h
    | paste => simp [Elt.isBlank] at h

theorem flag_dropTrail (w : Bool) (T : Text) :
    flag w (dropTrail T) = ((flag w T).1, w && T.all Elt.isBlank) := by
  induction T generalizing w with
  | nil => simp [dropTrail, flag]
  | cons a r ih =>
    cases a with
    | ws =>
      simp only [dropTrail]
      by_cases hr : r.all Elt.isBlank = true
      · rw [ite_eq_left hr, ih]
        simp only [flag, hr, List.all_cons, Bool.and_true]
        rw [flag_allBlank hr w, flag_allBlank hr true]
        simp [Elt.isBlank]
      · rw [ite_eq_right hr]
        simp only [flag, ih, hr, List.all_cons, Bool.and_false]
    | tok t => simp [dropTrail, flag, ih, Elt.isBlank]
    | stop m => simp [dropTrail, flag, ih, Elt.isBlank]
    | pm => simp [dropTrail, flag, ih, Elt.isBlank]
    | paste => simp [dropTrail, flag, ih, Elt.isBlank]

theorem allBlank_strip {a : List Front.Elt} {w s : Bool} {T : Text} (h : flag w T = (a.map fe, s)) :
    ∃ s', flag false (dropLead T) = ((Elt.strip a).map fe, s') := by
  induction T generalizing w a with
  | nil =>
    simp only [flag, Prod.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨false, rfl⟩
  | cons x r ih =>
    cases x with
    | ws => exact ih h
    | tok t =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      cases a with
      | nil => cases h1
      | cons e a =>
        cases e with
        | stop m => cases h1
        | tok u =>
          simp only [List.map_cons, List.cons.injEq, fe, ft, FElt.tok.injEq] at h1
          obtain ⟨⟨rfl, rfl⟩, h3⟩ := h1
          exact ⟨(flag false r).2, by simp only [dropLead, flag, Elt.strip, List.map_cons, h3]; rfl⟩
    | stop m =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      cases a with
      | nil => cases h1
      | cons e a =>
        cases e with
        | tok t => cases h1
        | stop m' =>
          simp only [List.map_cons, List.cons.injEq, fe, FElt.stop.injEq] at h1
          obtain ⟨rfl, h3⟩ := h1
          obtain ⟨s', ih⟩ := ih (Prod.ext h3 h2)
          exact ⟨s', by simp only [dropLead, flag, Elt.strip, List.map_cons, ih, fe]⟩
    | pm =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      cases a with
      | nil => cases h1
      | cons e a => cases e <;> simp [fe, ft] at h1
    | paste =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      cases a with
      | nil => cases h1
      | cons e a => cases e <;> simp [fe, ft] at h1

/-- `Elt.strip` is `trim`. -/
theorem flag_trim {T : Text} {a : List Front.Elt} (h : Reads T a) :
    flag false (trim T) = ((Elt.strip a).map fe, false) := by
  obtain ⟨w, s, h⟩ := h
  obtain ⟨s', h1⟩ := allBlank_strip h
  unfold trim
  rw [flag_dropTrail, h1]; simp

theorem stops_dropLead (T : Text) : stops (dropLead T) = stops T := by
  induction T with
  | nil => rfl
  | cons x r ih => cases x <;> simp_all [dropLead, stops]

theorem stops_dropTrail (T : Text) : stops (dropTrail T) = stops T := by
  induction T with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | ws => simp only [dropTrail]; split <;> simp_all [stops]
    | _ => simp_all [dropTrail, stops]

theorem stops_trim (T : Text) : stops (trim T) = stops T := by
  unfold trim; rw [stops_dropTrail, stops_dropLead]

/-- A text of the preprocessor without marks. -/
def nostop (f : FElt) : Bool := match f with | .stop _ => false | _ => true

theorem flag_bare (w : Bool) (T : Text) : flag w (bare T) = ((flag w T).1.filter nostop, (flag w T).2) := by
  induction T generalizing w with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | stop m =>
      show flag w (bare r) = _
      rw [ih]; simp only [flag]; rw [List.filter_cons_of_neg (by simp [nostop])]
    | ws => exact ih true
    | tok t =>
      show flag w (.tok t :: bare r) = _
      simp only [flag, ih]; rw [List.filter_cons_of_pos rfl]
    | pm =>
      show flag w (.pm :: bare r) = _
      simp only [flag, ih]; rw [List.filter_cons_of_pos rfl]
    | paste =>
      show flag w (.paste :: bare r) = _
      simp only [flag, ih]; rw [List.filter_cons_of_pos rfl]

theorem strip_toks (a : List Front.Elt) : ((Elt.strip a).map fe).filter nostop =
    (match Front.Elt.toks a with | [] => [] | t :: ts => .tok t.pp false :: ts.map ft) := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    cases e with
    | stop m => simpa [Elt.strip, Front.Elt.toks, fe, nostop] using ih
    | tok t =>
      simp only [Elt.strip, List.map_cons, fe, Front.Elt.toks, List.filterMap_cons]
      rw [List.filter_cons_of_pos rfl]
      congr 1
      clear ih
      induction a with
      | nil => rfl
      | cons e a ih =>
        cases e with
        | stop m =>
          rw [List.map_cons, List.filter_cons_of_neg (by simp [fe, nostop])]; simpa using ih
        | tok u =>
          rw [List.map_cons, List.filter_cons_of_pos rfl, ih]; rfl

/-- The tokens of an argument, as `#` and `##` take them. -/
theorem flag_raw {T : Text} {a : List Front.Elt} (h : Reads T a) : flag false (bare (trim T)) =
    (match Front.Elt.toks a with | [] => [] | t :: ts => .tok t.pp false :: ts.map ft, false) := by
  rw [flag_bare, flag_trim h]
  simp only [strip_toks]

/-! ## `#` -/

theorem spells_blanks {k : Nat} {ts : Text} {s : List Char} (h : Spells ts s) (hw : ts.head? ≠ some .ws) :
    Spells (blanks k ++ ts) ((if 0 < k then [' '] else []) ++ s) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    cases k with
    | zero => simpa using Spells.ws hw h
    | succ k =>
      refine Spells.more ?_
      have : Spells (blanks (k + 1) ++ ts) ([' '] ++ s) := by simpa using ih
      exact this

theorem quoted_pp (t : Tok) : quoted t.pp = quoteTok t := rfl

theorem spells_flag : ∀ {l : List Tok} {T : Text}, flag false T = (l.map ft, false) →
    Spells T (quoteToks true l)
  | [], T, h => by
    obtain ⟨k, rfl, hk⟩ := flag_nil h
    have : k = 0 := by simpa using hk
    subst this; exact .nil
  | t :: l, T, h => by
    obtain ⟨k, R, rfl, hs, hR⟩ := flag_tok h
    have := spells_blanks (k := k) (Spells.tok (t := t.pp) (spells_flag hR)) (by simp)
    have e : (if 0 < k then [' '] else []) = (if t.sp then [' '] else []) := by simp [hs]
    rw [e, quoted_pp] at this
    simpa only [quoteToks, Bool.true_and, List.append_assoc] using this

theorem stringize_sound {T : Text} {a : List Front.Elt} {st : Tok} (hT : Reads T a)
    (h : stringize (Front.Elt.toks a) = .ok st) : ∃ s, Spells (bare (trim T)) s ∧
      classify ('"' :: s ++ ['"']) = some .stringLit ∧
      st = { kind := .stringLit, s := String.ofList ('"' :: s ++ ['"']) } := by
  have hf := flag_raw hT
  refine ⟨quoteToks false (Front.Elt.toks a), ?_, ?_⟩
  · cases ht : Front.Elt.toks a with
    | nil => rw [ht] at hf; exact spells_flag (l := []) hf
    | cons t ts =>
      rw [ht] at hf
      have := spells_flag (l := { t with sp := false } :: ts) hf
      simpa [quoteToks, quoteTok] using this
  · unfold stringize at h
    simp only at h
    split at h
    · rename_i hc; cases h; exact ⟨hc, rfl⟩
    · cases h

/-! ## `##` -/

theorem mem_flag_paste {w : Bool} {T : Text} : .paste ∈ (flag w T).1 ↔ .paste ∈ T := by
  induction T generalizing w with
  | nil => simp [flag]
  | cons a r ih => cases a <;> simp [flag, ih]

theorem before_carry (b : Bool) (ts : List Tok) :
    ((before b ts).1.map ft, (before b ts).2) = carry b (ts.map ft) := by
  cases ts <;> simp [before, carry, ft, Tok.pp]

theorem unplace_sound : ∀ {S : Text} {l : List El} {w e : Bool}, flag w S = (l.map fl, e) →
    .paste ∉ S → (∀ m, .stop m ∉ S) →
    flag w (S.filter (· ≠ .pm)) = ((unplace e l).1.map ft, (unplace e l).2)
  | [], l, w, e, h, _, _ => by
    simp only [flag, Prod.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | .ws :: r, l, w, e, h, hp, hs => by
    have := unplace_sound (S := r) (w := true) h (fun hx => hp (List.mem_cons_of_mem _ hx))
      fun m hx => hs m (List.mem_cons_of_mem _ hx)
    simpa [flag] using this
  | .tok t :: r, l, w, e, h, hp, hs => by
    simp only [flag, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases l with
    | nil => cases h1
    | cons x l =>
      cases x with
      | tok u =>
        simp only [List.map_cons, List.cons.injEq, fl, ft, FElt.tok.injEq] at h1
        obtain ⟨⟨rfl, rfl⟩, h3⟩ := h1
        have := unplace_sound (S := r) (w := false) (Prod.ext h3 h2)
          (fun hx => hp (List.mem_cons_of_mem _ hx)) fun m hx => hs m (List.mem_cons_of_mem _ hx)
        simp only [ne_eq, decide_not, List.filter_cons, reduceCtorEq, decide_false, Bool.not_false,
          ↓reduceIte, flag, unplace, List.map_cons] at this ⊢
        rw [this]; rfl
      | pm => cases h1
      | paste => cases h1
  | .pm :: r, l, w, e, h, hp, hs => by
    simp only [flag, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases l with
    | nil => cases h1
    | cons x l =>
      cases x with
      | tok u => cases h1
      | pm sp =>
        simp only [List.map_cons, List.cons.injEq, fl, FElt.pm.injEq] at h1
        obtain ⟨rfl, h3⟩ := h1
        have := unplace_sound (S := r) (w := false) (Prod.ext h3 h2)
          (fun hx => hp (List.mem_cons_of_mem _ hx)) fun m hx => hs m (List.mem_cons_of_mem _ hx)
        simp only [ne_eq, decide_not, List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, unplace] at this ⊢
        rw [flag_carry, this]
        have hb := before_carry w (unplace e l).1
        simp only [Prod.ext_iff] at hb
        rw [← hb.1, ← hb.2, Bool.or_comm]
      | paste => cases h1
  | .paste :: r, l, w, e, h, hp, hs => absurd (List.mem_cons_self ..) hp
  | .stop m :: r, l, w, e, h, hp, hs => absurd (List.mem_cons_self ..) (hs m)

theorem hasUcn_iff (s : List Char) : hasUcn s = true ↔ HasUcn s := by
  constructor
  · intro h
    induction s with
    | nil => cases h
    | cons c r ih =>
      unfold hasUcn at h
      split at h
      · rename_i c' r' heq
        cases heq
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h
        · exact ⟨[], c', r', rfl, h⟩
        · obtain ⟨a, x, b, e, hx⟩ := ih h
          exact ⟨'\\' :: a, x, b, by rw [e]; rfl, hx⟩
      · rename_i heq
        cases heq
        obtain ⟨a, x, b, e, hx⟩ := ih h
        exact ⟨c :: a, x, b, by rw [e]; rfl, hx⟩
      · cases h
  · rintro ⟨a, c, b, rfl, hc⟩
    induction a with
    | nil => rcases hc with rfl | rfl <;> simp [hasUcn]
    | cons x a ih =>
      cases a with
      | nil =>
        by_cases hx : x = '\\'
        · subst hx; simp only [List.cons_append, List.nil_append] at ih ⊢; simp [hasUcn, ih]
        · simp only [List.cons_append, List.nil_append] at ih ⊢
          unfold hasUcn
          split
          · rename_i heq; cases heq; exact absurd rfl hx
          · rename_i heq; cases heq; exact ih
          · rename_i heq; cases heq
      | cons y a =>
        simp only [List.cons_append] at ih ⊢
        by_cases hx : x = '\\'
        · subst hx; unfold hasUcn; simp [ih]
        · unfold hasUcn
          split
          · rename_i heq; cases heq; exact absurd rfl hx
          · rename_i heq; cases heq; exact ih
          · rename_i heq; cases heq

theorem glue_sound {a b c : Tok} (h : glue a b = .ok c) :
    Pasted (.tok a.pp) (.tok b.pp) (.tok c.pp) ∧ c.sp = a.sp := by
  unfold glue at h
  simp only at h
  split at h
  · cases h
  rename_i hu
  split at h
  · cases h
  rename_i hv
  split at h
  · rename_i k hk
    cases h
    refine ⟨.tok hk (fun hx => ?_) hv, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, not_and] at hu
    have h1 := hu ((hasUcn_iff _).2 hx)
    by_cases h2 : hasUcn a.s.toList = true
    · exact .inl ((hasUcn_iff _).1 h2)
    · exact .inr ((hasUcn_iff b.s.toList).1 (by simpa using h1 (by simpa using h2)))
  · cases h

theorem flag_front {w : Bool} {S : Text} {x : El} {y : List FElt} {e : Bool}
    (h : flag w S = (fl x :: y, e)) (hx : x ≠ .paste) :
    ∃ k X R, S = blanks k ++ X :: R ∧ flag false R = (y, e) ∧ X ≠ .paste ∧
      ((∃ t, x = .tok t ∧ X = .tok t.pp ∧ t.sp = (w || decide (0 < k))) ∨
        (∃ sp, x = .pm sp ∧ X = .pm ∧ sp = (w || decide (0 < k)))) := by
  cases x with
  | tok t =>
    obtain ⟨k, R, rfl, h1, h2⟩ := flag_tok h
    exact ⟨k, _, R, rfl, h2, by simp, .inl ⟨t, rfl, rfl, h1⟩⟩
  | pm sp =>
    obtain ⟨k, R, rfl, h1, h2⟩ := flag_pm h
    exact ⟨k, _, R, rfl, h2, by simp, .inr ⟨sp, rfl, rfl, h1⟩⟩
  | paste => exact absurd rfl hx

theorem blank_blanks (k : Nat) : Blank (blanks k) := by
  intro e he; rw [List.eq_of_mem_replicate he]; rfl

/-- `pasteAll` performs the `##` operators from the left. -/
theorem paste_sound : ∀ {els acc : List El} {e b : Bool} {out : List Tok},
    pasteAll e els acc = .ok (out, b) → ∀ {S : Text}, flag false S = ((acc.reverse ++ els).map fl, e) →
    (∀ x ∈ acc, x ≠ .paste) → (∀ m, .stop m ∉ S) →
    ∃ O, Pastes .safecc S O ∧ flag false O = (out.map ft, b)
  | [], acc, e, b, out, h, S, hS, ha, hs => by
    simp only [pasteAll, Except.ok.injEq] at h
    rw [List.append_nil] at hS
    have hp : .paste ∉ S := fun hx => by
      have := mem_flag_paste (w := false).2 hx
      rw [hS] at this
      obtain ⟨x, hx1, hx2⟩ := List.mem_map.1 this
      cases x with
      | paste => exact ha _ (List.mem_reverse.1 hx1) rfl
      | tok => cases hx2
      | pm => cases hx2
    refine ⟨_, .done hp, ?_⟩
    rw [unplace_sound hS hp hs, h]
  | .tok t :: els, acc, e, b, out, h, S, hS, ha, hs => by
    rw [pasteAll] at h
    · exact paste_sound h (by simpa using hS) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact ha x hx) hs
    all_goals simp
  | .pm sp :: els, acc, e, b, out, h, S, hS, ha, hs => by
    rw [pasteAll] at h
    · exact paste_sound h (by simpa using hS) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact ha x hx) hs
    all_goals simp
  | .paste :: x :: els, l :: acc, e, b, out, h, S, hS, ha, hs => by
    have hl := ha l (List.mem_cons_self ..)
    have ha' : ∀ y ∈ acc, y ≠ .paste := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    have hS' : flag false S = (acc.reverse.map fl ++ (fl l :: .paste :: fl x :: els.map fl), e) := by
      rw [hS]; simp [fl]
    obtain ⟨L, S2, v, rfl, hL, hS2⟩ := flag_split hS'
    obtain ⟨k, X, R1, rfl, hR1, hXp, hX⟩ := flag_front hS2 hl
    obtain ⟨k2, R2, rfl, hR2⟩ := flag_paste hR1
    have hLp : L.count .paste = 0 := List.count_eq_zero.2 fun hx => by
      have := mem_flag_paste (w := false).2 hx
      rw [hL] at this
      obtain ⟨y, hy1, hy2⟩ := List.mem_map.1 this
      cases y with
      | paste => exact ha' _ (List.mem_reverse.1 hy1) rfl
      | tok => cases hy2
      | pm => cases hy2
    have hcount : (L ++ blanks k).count .paste = 0 := by
      rw [List.count_append, hLp, List.count_replicate]; simp
    -- the step, given what the two operands make
    have step : ∀ (hx : x ≠ .paste) (z : El) (Z : Elt),
        (∀ X' : Elt, (∃ t, x = .tok t ∧ X' = .tok t.pp) ∨ (∃ sp, x = .pm sp ∧ X' = .pm) → Pasted X X' Z) →
        (∀ m, Z ≠ .stop m) → z ≠ .paste → flag (v || decide (0 < k)) [Z] = ([fl z], false) →
        pasteAll e els (z :: acc) = .ok (out, b) →
        ∃ O, Pastes .safecc (L ++ (blanks k ++ X :: (blanks k2 ++ .paste :: R2))) O ∧
          flag false O = (out.map ft, b) := by
      intro hx z Z hP hZ hz hfz h
      obtain ⟨k3, X', R3, rfl, hR3, hXp', hX'⟩ := flag_front hR2 hx
      obtain ⟨O, h1, h2⟩ := paste_sound h (S := (L ++ blanks k) ++ Z :: R3) (by
          rw [List.append_assoc, flag_append, hL, flag_blanks, show Z :: R3 = [Z] ++ R3 from rfl, flag_append,
            hfz, hR3]
          simp) (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hz
          · exact ha' y hy) (fun m hm => by
          rcases List.mem_append.1 hm with hm | hm
          · exact hs m (by
              rcases List.mem_append.1 hm with hm | hm
              · exact List.mem_append_left _ hm
              · exact absurd (List.eq_of_mem_replicate hm) (by simp))
          · rcases List.mem_cons.1 hm with hm | hm
            · exact hZ m hm.symm
            · exact hs m (by simp [hm]))
      refine ⟨O, ?_, h2⟩
      have := Pastes.step (χ := .safecc) (l := L ++ blanks k) (b := blanks k2) (b' := blanks k3) (r := R3)
        (blank_blanks _) (blank_blanks _) (hP X' (by
          rcases hX' with ⟨t, h1, h2, -⟩ | ⟨sp, h1, h2, -⟩
          · exact .inl ⟨t, h1, h2⟩
          · exact .inr ⟨sp, h1, h2⟩)) hcount h1
      simpa using this
    rcases hX with ⟨t, rfl, rfl, hsp⟩ | ⟨sp, rfl, rfl, hsp⟩
    · cases x with
      | tok u =>
        rw [pasteAll] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        rename_i c hc
        obtain ⟨hP, hcs⟩ := glue_sound hc
        refine step (by simp) (.tok c) (.tok c.pp) (fun X' h => ?_) (by simp) (by simp)
          (by simp [flag, fl, ft, hcs, hsp]) h
        rcases h with ⟨t', h1, rfl⟩ | ⟨sp, h1, -⟩
        · cases h1; exact hP
        · cases h1
      | pm sp' =>
        rw [pasteAll] at h
        · refine step (by simp) (.tok t) (.tok t.pp) (fun X' h => ?_) (by simp) (by simp)
            (by simp [flag, fl, ft, hsp]) h
          rcases h with ⟨t', h1, -⟩ | ⟨sp, h1, rfl⟩
          · cases h1
          · exact .left
        all_goals simp
      | paste => simp [pasteAll] at h
    · cases x with
      | tok u =>
        rw [pasteAll] at h
        refine step (by simp) (.tok { u with sp }) (.tok u.pp) (fun X' h => ?_) (by simp) (by simp)
          (by simp [flag, fl, ft, hsp, Tok.pp]) h
        rcases h with ⟨t', h1, rfl⟩ | ⟨sp, h1, -⟩
        · cases h1; exact .right
        · cases h1
      | pm sp' =>
        rw [pasteAll] at h
        · refine step (by simp) (.pm sp) .pm (fun X' h => ?_) (by simp) (by simp)
            (by simp [flag, fl, hsp]) h
          rcases h with ⟨t', h1, -⟩ | ⟨sp, h1, rfl⟩
          · cases h1
          · exact .both
        all_goals simp
      | paste => simp [pasteAll] at h
  | .paste :: [], acc, e, b, out, h, S, hS, ha, hs => by cases acc <;> simp [pasteAll] at h
  | .paste :: x :: els, [], e, b, out, h, S, hS, ha, hs => by simp [pasteAll] at h

end safecc.Front.PP
