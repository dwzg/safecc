-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Flag

/-!
# The arguments of an invocation

`collectArgs` and `matchArgs` split the text after the `(` of an invocation as
the specification says (`safecc.Front.PP.Args`).
-/

namespace safecc.Front.PP

theorem isPunct_iff (t : Tok) (p : String) : t.isPunct p = true ↔ t.pp.Is p := by
  simp [Tok.isPunct, PTok.Is, Tok.pp]

/-! ## Balanced parentheses, by counting -/

/-- The depth of parentheses after a text that starts at depth `d`, if it never
falls below 0. `c` is whether commas may occur at depth 0. -/
def depth (c : Bool) : Nat → Text → Option Nat
  | d, [] => some d
  | d, .tok t :: ts =>
    if t.Is "(" then depth c (d + 1) ts
    else if t.Is ")" then (match d with | 0 => none | d + 1 => depth c d ts)
    else if t.Is "," ∧ d = 0 ∧ c = false then none
    else depth c d ts
  | d, .ws :: ts => depth c d ts
  | d, .stop _ :: ts => depth c d ts
  | _, .pm :: _ => none
  | _, .paste :: _ => none

theorem depth_append (c : Bool) : ∀ (a b : Text) (d : Nat),
    depth c d (a ++ b) = (depth c d a).bind fun d' => depth c d' b
  | [], b, d => rfl
  | .tok t :: a, b, d => by
    simp only [List.cons_append, depth]
    split
    · exact depth_append c a b _
    split
    · cases d with
      | zero => rfl
      | succ d => exact depth_append c a b _
    split
    · rfl
    · exact depth_append c a b _
  | .ws :: a, b, d => depth_append c a b d
  | .stop _ :: a, b, d => depth_append c a b d
  | .pm :: _, _, _ => rfl
  | .paste :: _, _, _ => rfl

/-- What does not occur at depth 0 does not matter, and more commas may. -/
theorem depth_mono {a : Text} : ∀ {d d' : Nat}, depth false d a = some d' → depth true d a = some d' := by
  induction a with
  | nil => intro d d' h; exact h
  | cons e a ih =>
    intro d d' h
    cases e with
    | tok t =>
      simp only [depth] at h ⊢
      split at h
      · rename_i h1; rw [ite_eq_left h1]; exact ih h
      rename_i h1; rw [ite_eq_right h1]
      split at h
      · rename_i h2; rw [ite_eq_left h2]
        cases d with
        | zero => cases h
        | succ d => exact ih h
      rename_i h2; rw [ite_eq_right h2]
      split at h
      · cases h
      · simp only [Bool.true_eq_false, and_false, ↓reduceIte]; exact ih h
    | ws => exact ih h
    | stop => exact ih h
    | pm => cases h
    | paste => cases h

/-- Deeper parentheses do not matter to a text that closes its own. -/
theorem depth_add {a : Text} : ∀ {c : Bool} {d d' : Nat} (k : Nat), depth c d a = some d' →
    depth c (d + k) a = some (d' + k) := by
  induction a with
  | nil => intro c d d' k h; cases h; rfl
  | cons e a ih =>
    intro c d d' k h
    cases e with
    | tok t =>
      simp only [depth] at h ⊢
      split at h
      · rename_i h1; rw [ite_eq_left h1, show d + k + 1 = d + 1 + k by omega]; exact ih k h
      rename_i h1; rw [ite_eq_right h1]
      split at h
      · rename_i h2; rw [ite_eq_left h2]
        cases d with
        | zero => cases h
        | succ d => rw [show d + 1 + k = (d + k) + 1 by omega]; exact ih k h
      rename_i h2; rw [ite_eq_right h2]
      split at h
      · cases h
      · rename_i h3
        rw [ite_eq_right fun h4 => h3 ⟨h4.1, by omega, h4.2.2⟩]
        exact ih k h
    | ws => exact ih k h
    | stop => exact ih k h
    | pm => cases h
    | paste => cases h

/-- Where a text first closes a parenthesis that it did not open. -/
theorem depth_close {c : Bool} : ∀ {a : Text} {d : Nat}, depth c (d + 1) a = some 0 →
    ∃ u r v, a = u ++ .tok r :: v ∧ r.Is ")" ∧ depth true 0 u = some 0 ∧ depth c d v = some 0
  | [], d, h => by simp [depth] at h
  | .tok t :: a, d, h => by
    simp only [depth] at h
    split at h
    · rename_i h1
      obtain ⟨u, r, v, he, hr, hu, hv⟩ := depth_close h
      have hl := congrArg List.length he
      simp only [List.length_append, List.length_cons] at hl
      obtain ⟨u', r', v', he', hr', hu', hv'⟩ := depth_close hv
      refine ⟨.tok t :: u ++ .tok r :: u', r', v', by rw [he, he']; simp, hr', ?_, hv'⟩
      simp only [List.cons_append, depth, h1, ↓reduceIte]
      rw [depth_append, depth_add 1 hu]
      simp only [Option.bind_some, depth]
      rw [ite_eq_right fun h => by simpa [hr.2] using h.2, ite_eq_left hr]
      exact hu'
    rename_i h1
    split at h
    · rename_i h2
      exact ⟨[], t, a, rfl, h2, rfl, h⟩
    rename_i h2
    split at h
    · cases h
    · obtain ⟨u, r, v, rfl, hr, hu, hv⟩ := depth_close h
      refine ⟨.tok t :: u, r, v, rfl, hr, ?_, hv⟩
      simp only [depth, h1, h2, ↓reduceIte, Bool.true_eq_false, and_false]
      exact hu
  | .ws :: a, d, h => by
    obtain ⟨u, r, v, rfl, hr, hu, hv⟩ := depth_close (a := a) (d := d) h
    exact ⟨.ws :: u, r, v, rfl, hr, hu, hv⟩
  | .stop m :: a, d, h => by
    obtain ⟨u, r, v, rfl, hr, hu, hv⟩ := depth_close (a := a) (d := d) h
    exact ⟨.stop m :: u, r, v, rfl, hr, hu, hv⟩
  | .pm :: _, _, h => by cases h
  | .paste :: _, _, h => by cases h
termination_by a => a.length
decreasing_by all_goals (simp_wf; try simp only [List.length_append, List.length_cons] at *; try omega)

theorem balanced_of_depth {c : Bool} : ∀ {a : Text}, depth c 0 a = some 0 → Balanced c a
  | [], _ => .nil
  | .tok t :: a, h => by
    simp only [depth] at h
    split at h
    · rename_i h1
      obtain ⟨u, r, v, he, hr, hu, hv⟩ := depth_close h
      have hl := congrArg List.length he
      simp only [List.length_append, List.length_cons] at hl
      exact he ▸ .paren h1 hr (balanced_of_depth hu) (balanced_of_depth hv)
    rename_i h1
    split at h
    · cases h
    rename_i h2
    split at h
    · cases h
    · rename_i h3
      refine .tok h1 h2 (fun h4 => ?_) (balanced_of_depth h)
      cases c with
      | true => rfl
      | false => exact absurd ⟨h4, by simp, rfl⟩ h3
  | .ws :: a, h => .blank rfl (balanced_of_depth (a := a) h)
  | .stop _ :: a, h => .blank rfl (balanced_of_depth (a := a) h)
  | .pm :: _, h => by cases h
  | .paste :: _, h => by cases h
termination_by a => a.length
decreasing_by all_goals (simp_wf; try simp only [List.length_append, List.length_cons] at *; try omega)

theorem depth_of_balanced {c : Bool} {a : Text} (h : Balanced c a) : depth c 0 a = some 0 := by
  induction h with
  | nil => rfl
  | @blank c e ts he _ ih => cases e <;> first | exact ih | cases he
  | @tok c t ts h1 h2 h3 _ ih =>
    simp only [depth]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right fun h => by simpa [h3 h.1] using h.2.2]
    exact ih
  | @paren c l r ts us hl hr h1 h2 ih1 ih2 =>
    simp only [List.cons_append, depth]
    rw [ite_eq_left hl, depth_append]
    have key : ∀ {a : Text} {d d' : Nat}, depth true d a = some d' → depth c (d + 1) a = some (d' + 1) := by
      intro a
      induction a with
      | nil => intro d d' h; cases h; rfl
      | cons e a ih =>
        intro d d' h
        cases e with
        | tok t =>
          simp only [depth] at h ⊢
          split at h
          · rename_i h1; rw [ite_eq_left h1]; exact ih h
          rename_i h1; rw [ite_eq_right h1]
          split at h
          · rename_i h2; rw [ite_eq_left h2]
            cases d with
            | zero => cases h
            | succ d => exact ih h
          rename_i h2; rw [ite_eq_right h2]
          simp only [Bool.true_eq_false, and_false, ↓reduceIte] at h
          rw [ite_eq_right fun h4 => by omega]
          exact ih h
        | ws => exact ih h
        | stop => exact ih h
        | pm => cases h
        | paste => cases h
    rw [key ih1]
    simp only [Option.bind_some, depth]
    rw [ite_eq_right fun h => by simpa [hr.2] using h.2, ite_eq_left hr]
    exact ih2

/-! ## The arguments -/

/-- The pieces `P` of the text `inner`, with commas between them, are the
arguments `as` that the preprocessor found, with the commas `cs`. -/
inductive Coll : Bool → List Text → Text → List (List Front.Elt) → List Tok → Prop
  | one {w s : Bool} {p : Text} {a : List Front.Elt} : flag w p = (a.map fe, s) → Coll w [p] p [a] []
  | cons {w : Bool} {p i : Text} {P : List Text} {a : List Front.Elt} {as : List (List Front.Elt)}
      {c : Tok} {cs : List Tok} : flag w p = (a.map fe, c.sp) → c.pp.Is "," → Coll false P i as cs →
      Coll w (p :: P) (p ++ .tok c.pp :: i) (a :: as) (c :: cs)

theorem Coll.joined {w : Bool} {P : List Text} {i : Text} {as : List (List Front.Elt)} {cs : List Tok}
    (h : Coll w P i as cs) : Joined P i := by
  induction h with
  | one _ => exact .one
  | cons _ hc _ ih => exact .cons hc ih

theorem fe_tok_ne {t : Tok} {ts : List Front.Elt} : (Front.Elt.tok t :: ts).map fe = ft t :: ts.map fe := rfl

theorem depth_blanks (c : Bool) (d k : Nat) (q : Text) : depth c d (blanks k ++ q) = depth c d q := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- More text at the beginning of the first argument. -/
theorem Coll.pre {w w' : Bool} {p i X : Text} {P : List Text} {a b : List Front.Elt}
    {as : List (List Front.Elt)} {cs : List Tok} (h : Coll w' (p :: P) i (a :: as) cs)
    (hX : flag w X = (b.map fe, w')) : Coll w ((X ++ p) :: P) (X ++ i) ((b ++ a) :: as) cs := by
  cases h with
  | one h1 => exact .one (s := _) (by rw [flag_append, hX]; simp only [h1, List.map_append]; rfl)
  | cons h1 hc h2 =>
    rw [← List.append_assoc]
    exact .cons (by rw [flag_append, hX]; simp only [h1, List.map_append]) hc h2

/-- What `collectArgs` finds: the text up to the `)` that closes the invocation,
in pieces with balanced parentheses and no comma outside them. -/
theorem collect_sound : ∀ {ts : List Front.Elt} {d : Nat} {cur : List Front.Elt}
    {args all : List (List Front.Elt)} {commas cs : List Tok} {after : List Front.Elt},
    collectArgs ts d cur args commas = .ok (all, cs, after) → ∀ {w e : Bool} {T : Text},
    flag w T = (ts.map fe, e) →
    ∃ p P i r U a as cs', T = i ++ .tok r :: U ∧ r.Is ")" ∧ flag false U = (after.map fe, e) ∧
      Coll w (p :: P) i (a :: as) cs' ∧ depth false d p = some 0 ∧ (∀ q ∈ P, depth false 0 q = some 0) ∧
      all = args.reverse ++ (cur.reverse ++ a) :: as ∧ cs = commas.reverse ++ cs'
  | [], _, _, _, _, _, _, _, h, _, _, _, _ => by simp [collectArgs] at h
  | .stop m :: ts, d, cur, args, all, commas, cs, after, h, w, e, T, hT => by
    rw [collectArgs] at h
    obtain ⟨k, R, rfl, hR⟩ := flag_stop hT
    obtain ⟨p, P, i, r, U, a, as, cs', rfl, hr, hU, hc, hp, hP, ha, hcs⟩ := collect_sound h hR
    refine ⟨(blanks k ++ [.stop m]) ++ p, P, (blanks k ++ [.stop m]) ++ i, r, U, .stop m :: a, as, cs',
      by simp, hr, hU, hc.pre (b := [.stop m]) (by rw [flag_blanks]; simp [flag, fe]), ?_, hP, ?_, hcs⟩
    · rw [List.append_assoc, depth_blanks]; exact hp
    · rw [ha]; simp
  | .tok t :: ts, d, cur, args, all, commas, cs, after, h, w, e, T, hT => by
    obtain ⟨k, R, rfl, hsp, hR⟩ := flag_tok hT
    have hX : flag w (blanks k ++ [.tok t.pp]) = ([Front.Elt.tok t].map fe, false) := by
      rw [flag_blanks]; simp [flag, fe, ft, hsp]
    rw [collectArgs] at h
    split at h
    · rename_i h1
      obtain ⟨h1, rfl⟩ := h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨blanks k, [], blanks k, t.pp, R, [], [], [], rfl, (isPunct_iff _ _).1 h1, hR,
        .one (s := (w || decide (0 < k))) (by
          have := flag_blanks w k []; rw [List.append_nil] at this; rw [this]; rfl),
        by have := depth_blanks false 0 k []; rw [List.append_nil] at this; rw [this]; rfl,
        by simp, by simp, by simp⟩
    rename_i h1
    split at h
    · rename_i h2
      obtain ⟨h2, rfl⟩ := h2
      obtain ⟨p, P, i, r, U, a, as, cs', rfl, hr, hU, hc, hp, hP, ha, hcs⟩ := collect_sound h hR
      refine ⟨blanks k, p :: P, blanks k ++ .tok t.pp :: i, r, U, [], a :: as, t :: cs', by simp, hr, hU,
        .cons (by
          have := flag_blanks w k []; rw [List.append_nil] at this; rw [this, hsp]; rfl)
          ((isPunct_iff _ _).1 h2) hc,
        by have := depth_blanks false 0 k []; rw [List.append_nil] at this; rw [this]; rfl, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hp
        · exact hP q hq
      · rw [ha]; simp
      · rw [hcs]; simp
    rename_i h2
    split at h
    · rename_i h3
      obtain ⟨p, P, i, r, U, a, as, cs', rfl, hr, hU, hc, hp, hP, ha, hcs⟩ := collect_sound h hR
      refine ⟨(blanks k ++ [.tok t.pp]) ++ p, P, (blanks k ++ [.tok t.pp]) ++ i, r, U, .tok t :: a, as,
        cs', by simp, hr, hU, hc.pre (b := [.tok t]) hX, ?_, hP, ?_, hcs⟩
      · rw [List.append_assoc, depth_blanks]
        simp only [List.cons_append, List.nil_append, depth]
        rw [ite_eq_left ((isPunct_iff _ _).1 h3)]; exact hp
      · rw [ha]; simp
    rename_i h3
    split at h
    · rename_i h4
      obtain ⟨p, P, i, r, U, a, as, cs', rfl, hr, hU, hc, hp, hP, ha, hcs⟩ := collect_sound h hR
      refine ⟨(blanks k ++ [.tok t.pp]) ++ p, P, (blanks k ++ [.tok t.pp]) ++ i, r, U, .tok t :: a, as,
        cs', by simp, hr, hU, hc.pre (b := [.tok t]) hX, ?_, hP, ?_, hcs⟩
      · rw [List.append_assoc, depth_blanks]
        simp only [List.cons_append, List.nil_append, depth]
        rw [ite_eq_right fun h => h3 ((isPunct_iff _ _).2 h), ite_eq_left ((isPunct_iff _ _).1 h4)]
        cases d with
        | zero => exact absurd ⟨h4, rfl⟩ h1
        | succ d => exact hp
      · rw [ha]; simp
    · rename_i h4
      obtain ⟨p, P, i, r, U, a, as, cs', rfl, hr, hU, hc, hp, hP, ha, hcs⟩ := collect_sound h hR
      refine ⟨(blanks k ++ [.tok t.pp]) ++ p, P, (blanks k ++ [.tok t.pp]) ++ i, r, U, .tok t :: a, as,
        cs', by simp, hr, hU, hc.pre (b := [.tok t]) hX, ?_, hP, ?_, hcs⟩
      · rw [List.append_assoc, depth_blanks]
        simp only [List.cons_append, List.nil_append, depth]
        rw [ite_eq_right fun h => h3 ((isPunct_iff _ _).2 h), ite_eq_right fun h => h4 ((isPunct_iff _ _).2 h),
          ite_eq_right fun h => h2 ⟨(isPunct_iff _ _).2 h.1, h.2.1⟩]
        exact hp
      · rw [ha]; simp

/-! ## The arguments for the parameters -/

/-- The text reads as the preprocessor's text. -/
def Reads (T : Text) (a : List Front.Elt) : Prop := ∃ w s, flag w T = (a.map fe, s)

/-- Two lists agree element by element. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem All2.length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs) :
    as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem All2.append {α β : Type} {R : α → β → Prop} {as as' : List α} {bs bs' : List β}
    (h : All2 R as bs) (h' : All2 R as' bs') : All2 R (as ++ as') (bs ++ bs') := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem Coll.reads {w : Bool} {P : List Text} {i : Text} {as : List (List Front.Elt)} {cs : List Tok}
    (h : Coll w P i as cs) : All2 Reads P as := by
  induction h with
  | one h => exact .cons ⟨_, _, h⟩ .nil
  | cons h _ _ ih => exact .cons ⟨_, _, h⟩ ih

/-- The arguments for `...`, with the commas between them. -/
def merge (as : List (List Front.Elt)) (cs : List Tok) : List Front.Elt :=
  (as.zip (cs.map some ++ [none])).flatMap fun (a, c) =>
    a ++ (match c with | some c => [Front.Elt.tok c] | none => [])

theorem Coll.merged {w : Bool} {P : List Text} {i : Text} {as : List (List Front.Elt)} {cs : List Tok}
    (h : Coll w P i as cs) : ∃ s, flag w i = ((merge as cs).map fe, s) := by
  induction h with
  | @one w s p a h => exact ⟨s, by rw [h]; simp [merge]⟩
  | @cons w p i P a as c cs h _ _ ih =>
    obtain ⟨s, ih⟩ := ih
    refine ⟨s, ?_⟩
    rw [flag_append, h]
    simp only [flag, ih]
    simp [merge, fe, ft]

theorem comma_depth {c : PTok} (hc : c.Is ",") (ts : Text) : depth true 0 (.tok c :: ts) = depth true 0 ts := by
  simp only [depth]
  rw [ite_eq_right fun h => by simpa [hc.2] using h.2, ite_eq_right fun h => by simpa [hc.2] using h.2]
  simp

theorem Joined.depth {P : List Text} {i : Text} (h : Joined P i) (hP : ∀ q ∈ P, depth false 0 q = some 0) :
    PP.depth true 0 i = some 0 := by
  induction h with
  | one => exact depth_mono (hP _ (List.mem_singleton_self _))
  | cons hc _ ih =>
    rw [depth_append, depth_mono (hP _ (List.mem_cons_self ..))]
    simp only [Option.bind_some, comma_depth hc]
    exact ih fun q hq => hP q (List.mem_cons_of_mem _ hq)

/-- The arguments after the first `n` are merged. -/
theorem Coll.split : ∀ {n : Nat} {w : Bool} {P : List Text} {i : Text} {as : List (List Front.Elt)}
    {cs : List Tok}, Coll w P i as cs → n < as.length → (∀ q ∈ P, PP.depth false 0 q = some 0) →
    ∃ v, Joined (P.take n ++ [v]) i ∧ Reads v (merge (as.drop n) (cs.drop n)) ∧ PP.depth true 0 v = some 0
  | 0, w, P, i, as, cs, h, _, hP => by
    obtain ⟨s, h1⟩ := h.merged
    exact ⟨i, .one, ⟨w, s, h1⟩, h.joined.depth hP⟩
  | n + 1, _, _, _, _, _, .one _, hn, _ => by simp at hn
  | n + 1, _, _, _, _, _, .cons _ hc h, hn, hP => by
    obtain ⟨v, h1, h2, h3⟩ := h.split (n := n) (by simpa using hn) fun q hq => hP q (List.mem_cons_of_mem _ hq)
    exact ⟨v, .cons hc h1, h2, h3⟩

theorem blank_of_flag {w e : Bool} {T : Text} {x : List FElt} (h : flag w T = (x, e))
    (hx : ∀ f ∈ x, ∃ m, f = .stop m) : Blank T := by
  induction T generalizing w x with
  | nil => intro e he; cases he
  | cons a r ih =>
    intro b hb
    cases a with
    | ws =>
      rcases List.mem_cons.1 hb with rfl | hb
      · rfl
      · exact ih h hx b hb
    | stop m =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rcases List.mem_cons.1 hb with rfl | hb
      · rfl
      · exact ih (Prod.ext rfl h2) (fun f hf => hx f (List.mem_cons_of_mem _ hf)) b hb
    | tok t =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨m, hm⟩ := hx _ (List.mem_cons_self ..)
      cases hm
    | pm =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨m, hm⟩ := hx _ (List.mem_cons_self ..)
      cases hm
    | paste =>
      simp only [flag, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨m, hm⟩ := hx _ (List.mem_cons_self ..)
      cases hm

theorem toks_nil {a : List Front.Elt} (h : Front.Elt.toks a = []) : ∀ f ∈ a.map fe, ∃ m, f = .stop m := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hf
  cases e with
  | stop m => exact ⟨m, rfl⟩
  | tok t =>
    exfalso
    have : t ∈ Front.Elt.toks a := List.mem_filterMap.2 ⟨_, he, rfl⟩
    rw [h] at this; cases this

/-- `matchArgs` gives the arguments of the specification. -/
theorem match_sound {name : String} {ps : List String} {va : Bool} {all args : List (List Front.Elt)}
    {cs : List Tok} {w : Bool} {P : List Text} {i : Text} (h : matchArgs name ps va all cs = .ok args)
    (hc : Coll w P i all cs) (hP : ∀ q ∈ P, depth false 0 q = some 0) :
    ∃ Ts, Args ps va i Ts ∧ All2 Reads Ts args := by
  unfold matchArgs at h
  cases va with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at h
    split at h
    · rename_i hn
      have hps : ps = [] := List.eq_nil_of_length_eq_zero hn
      subst hps
      split at h
      · rename_i a
        split at h
        · rename_i ha
          cases h
          cases hc with
          | one hf => exact ⟨[], .none (blank_of_flag hf (toks_nil (List.isEmpty_iff.1 ha))), .nil⟩
          | cons _ _ h => cases h
        · cases h
      · cases h
    · rename_i hn
      split at h
      · rename_i hl
        cases h
        exact ⟨P, .some (fun h => hn (by rw [h]; rfl)) hc.joined (fun a ha => balanced_of_depth (hP a ha))
          (hc.reads.length.trans hl), hc.reads⟩
      · cases h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hl
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨v, h1, h2, h3⟩ := hc.split hl hP
      refine ⟨P.take ps.length ++ [v], .variadic h1 (fun a ha => balanced_of_depth (hP a (List.mem_of_mem_take ha)))
        (balanced_of_depth h3) ?_, ?_⟩
      · rw [List.length_take, hc.reads.length]; omega
      · refine All2.append ?_ (.cons h2 .nil)
        clear h1 h2 h3 hl
        generalize ps.length = n
        have := hc.reads
        clear hc hP
        induction this generalizing n with
        | nil => simp; exact .nil
        | cons h _ ih =>
          cases n with
          | zero => exact .nil
          | succ n => exact .cons h (ih n)
    · cases h

/-! ## The ends of replacements in the arguments -/

theorem stops_reads {T : Text} {a : List Front.Elt} (h : Reads T a) : (stops T).length = Front.Elt.stops a := by
  obtain ⟨w, s, h⟩ := h
  rw [← fstops_flag w T, h]
  exact fstops_length a

theorem Joined.stops {P : List Text} {i : Text} (h : Joined P i) : PP.stops i = PP.stops P.flatten := by
  induction h with
  | one => simp
  | cons _ _ ih =>
    simp only [List.flatten_cons, stops_append, ← ih]
    rfl

theorem Coll.stops {w : Bool} {P : List Text} {i : Text} {as : List (List Front.Elt)} {cs : List Tok}
    (h : Coll w P i as cs) : (PP.stops i).length = (as.map Front.Elt.stops).sum := by
  rw [h.joined.stops]
  have := h.reads
  clear h
  induction this with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.flatten_cons, stops_append, List.length_append, List.map_cons, List.sum_cons, ih,
      stops_reads h]

theorem Args.stops {ps : List String} {va : Bool} {i : Text} {Ts : List Text} (h : Args ps va i Ts) :
    Ts = [] ∨ PP.stops i = PP.stops Ts.flatten := by
  cases h with
  | none _ => exact .inl rfl
  | some _ h => exact .inr h.stops
  | variadic h => exact .inr h.stops

theorem Args.length {ps : List String} {va : Bool} {i : Text} {Ts : List Text} (h : Args ps va i Ts) :
    Ts.length = (params ps va).length := by
  cases h with
  | none _ => rfl
  | some _ _ _ h => simpa [params] using h
  | variadic _ _ _ h => simp [params, h]

end safecc.Front.PP
