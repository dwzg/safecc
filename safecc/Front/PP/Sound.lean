-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Unique

/-!
# The preprocessor replaces macros as the standard says

`expandAll_sound`: what `safecc.Front.expandAll` gives is a complete macro
replacement by the specification (`safecc.Front.PP.Repl`, C17 §6.10.3), for the
choices of safecc, and the only one (`safecc.Front.PP.repl_unique`).
-/

namespace safecc.Front.PP

/-! ## The definitions -/

/-- A definition of the preprocessor, for the specification. -/
def _root_.safecc.Front.Macro.def (m : Macro) : Def :=
  match m.params with
  | none => .obj (text m.body)
  | some ps => .fn ps m.variadic (text m.body)

/-- What replacement depends on, for the specification. -/
def ctx (env : Env) : Ctx where
  macros n := (env.macros.lookup n).map Macro.def
  file := (strTok env.file).s
  number l := toString ((l : Int) + env.lineDelta)

/-! ## Substitution -/

theorem elBefore (b : Bool) (l : List El) (e : Bool) :
    ((El.before b (l, e)).1.map fl, (El.before b (l, e)).2) =
      ((carry b (l.map fl)).1, (carry b (l.map fl)).2 || e) := by
  cases l with
  | nil => simp [El.before, carry, Bool.or_comm]
  | cons x l => cases x <;> simp [El.before, carry, fl, ft, Tok.pp]

theorem snoc_cases {α : Type} (b : List α) : b = [] ∨ ∃ b' x, b = b' ++ [x] := by
  rcases List.eq_nil_or_concat b with h | ⟨b', x, h⟩
  · exact .inl h
  · exact .inr ⟨b', x, by simpa using h⟩

theorem afterPaste_ws (pre : Text) : AfterPaste (pre ++ [.ws]) ↔ AfterPaste pre := by
  constructor
  · rintro ⟨r, t, b, h, hb, ht⟩
    rcases snoc_cases b with rfl | ⟨b', x, rfl⟩
    · have := (List.append_inj' h rfl).2; simp at this
    · have h' : pre ++ [.ws] = (r ++ .tok t :: b') ++ [x] := by simpa using h
      obtain ⟨h1, -⟩ := List.append_inj' h' rfl
      exact ⟨r, t, b', h1, fun e he => hb e (by simp [he]), ht⟩
  · rintro ⟨r, t, b, rfl, hb, ht⟩
    refine ⟨r, t, b ++ [.ws], by simp, fun e he => ?_, ht⟩
    rcases List.mem_append.1 he with he | he
    · exact hb e he
    · rw [List.mem_singleton.1 he]; rfl

theorem afterPaste_tok (pre : Text) (t : PTok) : AfterPaste (pre ++ [.tok t]) ↔ t.IsPaste := by
  constructor
  · rintro ⟨r, u, b, h, hb, hu⟩
    rcases snoc_cases b with rfl | ⟨b', x, rfl⟩
    · have := (List.append_inj' h rfl).2
      simp only [List.cons.injEq, Elt.tok.injEq, and_true] at this
      exact this ▸ hu
    · have h' : pre ++ [.tok t] = (r ++ .tok u :: b') ++ [x] := by simpa using h
      obtain ⟨-, h1⟩ := List.append_inj' h' rfl
      have := hb x (by simp)
      rw [← List.singleton_inj.1 h1] at this
      cases this
  · intro h
    exact ⟨pre, t, [], rfl, (fun _ h => by cases h), h⟩

theorem isHashHash_iff (t : Tok) : t.isHashHash = true ↔ t.pp.IsPaste := by
  simp [Tok.isHashHash, PTok.IsPaste, isPunct_iff]

theorem isHash_iff (t : Tok) : t.isHash = true ↔ t.pp.IsHash := by
  simp [Tok.isHash, PTok.IsHash, isPunct_iff]

theorem beforePaste_text (l : List Tok) :
    BeforePaste (text l) ↔ nextPaste l = true := by
  cases l with
  | nil =>
    simp only [text, nextPaste, Bool.false_eq_true, iff_false]
    rintro ⟨b, t, r, h, -⟩; simp at h
  | cons n l =>
    simp only [nextPaste, isHashHash_iff]
    constructor
    · rintro ⟨b, t, r, h, hb, ht⟩
      cases hs : n.sp with
      | false =>
        simp only [text, hs, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
        cases b with
        | nil => simp only [List.nil_append, List.cons.injEq, Elt.tok.injEq] at h; exact h.1 ▸ ht
        | cons x b =>
          simp only [List.cons_append, List.cons.injEq] at h
          have := hb x (List.mem_cons_self ..); rw [← h.1] at this; cases this
      | true =>
        simp only [text, hs, ↓reduceIte, List.cons_append, List.nil_append] at h
        cases b with
        | nil => simp at h
        | cons x b =>
          simp only [List.cons_append, List.cons.injEq] at h
          cases b with
          | nil => simp only [List.nil_append, List.cons.injEq, Elt.tok.injEq] at h; exact h.2.1 ▸ ht
          | cons y b =>
            simp only [List.cons_append, List.cons.injEq] at h
            have := hb y (by simp); rw [← h.2.1] at this; cases this
    · intro h
      refine ⟨if n.sp then [.ws] else [], n.pp, text l, rfl, fun e he => ?_, h⟩
      split at he
      · rw [List.mem_singleton.1 he]; rfl
      · cases he

theorem ident_not_paste {t : Tok} (h : t.kind = .ident) : ¬ t.pp.IsPaste := by
  rintro (h' | h') <;> · have := h'.1; rw [show t.pp.kind = t.kind from rfl, h] at this; cases this

/-- The step of `substitute` at a token that no `#` precedes. -/
theorem substitute_cons (ps : List String) (fn : Bool) (raw : List (List Tok))
    (exp : List (List Tok × Bool)) (t : Tok) (rest : List Tok) (b : Bool) :
    substitute ps fn raw exp (t :: rest) (if b then .paste else .other) =
      if fn ∧ t.isHash then substitute ps fn raw exp rest (.hash t.sp)
      else if t.isHashHash then
        (substitute ps fn raw exp rest .paste).map fun r => (.paste :: r.1, r.2)
      else
        match paramIdx ps t with
        | none => (substitute ps fn raw exp rest .other).map fun r => (.tok t :: r.1, r.2)
        | some i =>
          (substitute ps fn raw exp rest .other).map fun r =>
            if b || nextPaste rest then (operand t.sp (raw.getD i []) ++ r.1, r.2)
            else
              let arg := exp.getD i ([], false)
              let r := El.before arg.2 r
              El.before t.sp (arg.1.map El.tok ++ r.1, r.2) := by
  cases b with
  | true =>
    rw [ite_eq_left rfl, substitute]
    · split
      · rfl
      · split
        · rfl
        · cases paramIdx ps t <;> rfl
    all_goals simp
  | false =>
    rw [ite_eq_right (by simp), substitute]
    · split
      · rfl
      · split
        · rfl
        · cases paramIdx ps t <;> rfl
    all_goals simp

theorem plainParams_cons (ps : List String) (t : Tok) (rest : List Tok) (b : Bool) :
    plainParams ps (t :: rest) (if b then .paste else .other) =
      if t.isHash then plainParams ps rest (.hash t.sp)
      else if t.isHashHash then plainParams ps rest .paste
      else if (paramIdx ps t).isSome ∧ !(b || nextPaste rest) then t.s :: plainParams ps rest .other
      else plainParams ps rest .other := by
  cases b with
  | true =>
    rw [ite_eq_left rfl, plainParams]
    all_goals simp
  | false =>
    rw [ite_eq_right (by simp), plainParams]
    all_goals simp

section Subst

variable {Γ : Ctx} {fn : Bool} {ps : List String} {args : List (Text × List String)}
  {raw : List (List Tok)} {exp : List (List Tok × Bool)} {plain : List String}

/-- White space before the first token of the rest of a replacement list. -/
theorem Subst.sp {post O : Text} {els : List El} {b sp pp : Bool}
    (hf : flag sp O = (els.map fl, b))
    (h : ∀ pre, (pp = true ↔ AfterPaste pre) → Subst .safecc Γ fn ps args pre post O) :
    ∃ O', flag false O' = (els.map fl, b) ∧ ∀ pre, (pp = true ↔ AfterPaste pre) →
      Subst .safecc Γ fn ps args pre ((if sp then [.ws] else []) ++ post) O' := by
  cases sp with
  | false => exact ⟨O, hf, h⟩
  | true => exact ⟨.ws :: O, hf, fun pre hp => .ws (h _ (hp.trans (afterPaste_ws pre).symm))⟩

theorem flag_operand {T : Text} {a : List Front.Elt} (h : Reads T a) (sp : Bool) :
    flag sp (if bare (trim T) = [] then [.pm] else bare (trim T)) =
      ((operand sp (Front.Elt.toks a)).map fl, false) := by
  have hf := flag_raw h
  cases ht : Front.Elt.toks a with
  | nil =>
    rw [ht] at hf
    obtain ⟨k, hk, hk2⟩ := flag_nil hf
    have : k = 0 := by simpa using hk2
    subst this
    rw [ite_eq_left (by rw [hk]; rfl)]
    simp [flag, operand, fl]
  | cons t ts =>
    rw [ht] at hf
    rw [ite_eq_right (by intro h0; rw [h0] at hf; simp [flag] at hf), flag_carry, hf]
    simp [carry, operand, fl, ft, Tok.pp, Function.comp_def]

/-- `substitute` is the substitution of the specification. -/
theorem substitute_sound (hlen : args.length = ps.length)
    (hraw : ∀ i T A, args[i]? = some (T, A) → ∃ a, Reads T a ∧ raw.getD i [] = Front.Elt.toks a)
    (hexp : ∀ i T A p, args[i]? = some (T, A) → ps.idxOf? p = some i → p ∈ plain →
      ∃ O, Repl .safecc Γ A (trim T) O ∧
        flag false O = ((exp.getD i ([], false)).1.map ft, (exp.getD i ([], false)).2)) :
    ∀ {body : List Tok} {pp b : Bool} {els : List El},
      substitute ps fn raw exp body (if pp then .paste else .other) = .ok (els, b) →
      (fn = true ∨ ps = []) →
      (∀ x ∈ plainParams ps body (if pp then .paste else .other), x ∈ plain) →
      ∃ O, flag false O = (els.map fl, b) ∧ ∀ pre : Text, (pp = true ↔ AfterPaste pre) →
        Subst .safecc Γ fn ps args pre (text body) O
  | [], pp, b, els, h, _, _ => by
    cases pp <;>
    · simp only [substitute, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun _ _ => .nil⟩
  | t :: rest, pp, b, els, h, hfn, hpl => by
    have hidx : ∀ {u : Tok} {i : Nat}, paramIdx ps u = some i →
        u.kind = .ident ∧ ps.idxOf? u.s = some i ∧ ∃ T A, args[i]? = some (T, A) := by
      intro u i hi
      unfold paramIdx at hi
      split at hi
      · rename_i hu
        have : i < args.length := by
          rw [hlen]; exact (List.idxOf?_eq_some_iff.1 hi).1
        exact ⟨hu, hi, args[i].1, args[i].2, by rw [List.getElem?_eq_getElem this]⟩
      · cases hi
    rw [substitute_cons] at h
    rw [plainParams_cons] at hpl
    simp only [text]
    split at h
    · -- `#`
      rename_i hh
      obtain ⟨hfn', hh⟩ := hh
      rw [ite_eq_left hh] at hpl
      cases rest with
      | nil => simp [substitute] at h
      | cons a rest' =>
        rw [substitute] at h
        rw [plainParams] at hpl
        split at h
        · cases h
        rename_i i hi
        split at h
        · cases h
        rename_i st hst
        obtain ⟨r, hr, h⟩ := map_ok h
        cases h
        obtain ⟨ha, hi, T, A, hT⟩ := hidx hi
        obtain ⟨a', hR, he⟩ := hraw i T A hT
        rw [he] at hst
        obtain ⟨s, hs1, hs2, rfl⟩ := stringize_sound hR hst
        obtain ⟨O, h1, h2⟩ := substitute_sound hlen hraw hexp (pp := false) hr hfn hpl
        refine Subst.sp (O := .tok { kind := .stringLit, s := String.ofList ('"' :: s ++ ['"']) } :: O)
          (by simp only [flag, h1]; rfl) fun pre hpre => ?_
        have hb : Blank (if a.sp then [.ws] else []) := fun e he => by
          split at he
          · rw [List.mem_singleton.1 he]; rfl
          · cases he
        have := Subst.hash (χ := .safecc) (Γ := Γ) (args := args) (pre := pre) (post := text rest')
          hfn' ((isHash_iff t).1 hh) hb (show a.pp.kind = .ident from ha) hi hT (fun _ => rfl) hs1 hs2
          (h2 _ (by
            rw [show pre ++ .tok t.pp :: (if a.sp then [.ws] else []) ++ [.tok a.pp] =
              (pre ++ .tok t.pp :: (if a.sp then [.ws] else [])) ++ [.tok a.pp] by simp, afterPaste_tok]
            exact iff_of_false (by simp) (ident_not_paste ha)))
        simpa [text] using this
    rename_i hh
    split at h
    · -- `##`
      rename_i hp
      rw [ite_eq_right (fun h => by
        have h1 := (isHash_iff t).1 h; have h2 := (isHashHash_iff t).1 hp
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          · have := h1.2.symm.trans h2.2; revert this; decide), ite_eq_left hp] at hpl
      obtain ⟨r, hr, h⟩ := map_ok h
      cases h
      obtain ⟨O, h1, h2⟩ := substitute_sound hlen hraw hexp (pp := true) hr hfn hpl
      refine Subst.sp (O := .paste :: O) (by simp only [flag, h1]; rfl) fun pre hpre => ?_
      exact .paste ((isHashHash_iff t).1 hp) (h2 _ (by
        rw [afterPaste_tok]; exact iff_of_true rfl ((isHashHash_iff t).1 hp)))
    rename_i hp
    have hnp : ¬ t.pp.IsPaste := fun h => hp ((isHashHash_iff t).2 h)
    have hnext : ∀ pre : Text, (false = true ↔ AfterPaste (pre ++ [.tok t.pp])) := fun pre => by
      rw [afterPaste_tok]; exact iff_of_false (by simp) hnp
    split at h
    · -- another token
      rename_i hi
      have hpl' : ∀ x ∈ plainParams ps rest .other, x ∈ plain := by
        intro x hx
        apply hpl
        by_cases hh2 : t.isHash = true
        · -- an object-like macro has no parameters
          have hps : ps = [] := hfn.resolve_left fun h => hh ⟨h, hh2⟩
          exfalso
          clear hpl h hexp hraw hlen hidx hi hnext
          subst hps
          have : ∀ (l : List Tok) (p : Prev), plainParams [] l p = [] := by
            intro l
            induction l with
            | nil => intro p; rfl
            | cons a l ih =>
              intro p
              cases p with
              | hash sp => rw [plainParams]; exact ih _
              | other =>
                have := plainParams_cons [] a l false
                simp only [Bool.false_eq_true, ↓reduceIte] at this
                rw [this]; simp [ih, paramIdx]
              | paste =>
                have := plainParams_cons [] a l true
                simp only [↓reduceIte] at this
                rw [this]; simp [ih, paramIdx]
          rw [this] at hx; cases hx
        · rw [ite_eq_right hh2, ite_eq_right hp, ite_eq_right (by simp [hi])]; exact hx
      obtain ⟨r, hr, h⟩ := map_ok h
      cases h
      obtain ⟨O, h1, h2⟩ := substitute_sound hlen hraw hexp (pp := false) hr hfn hpl'
      refine Subst.sp (O := .tok t.pp :: O) (by simp only [flag, h1]; rfl) fun pre hpre => ?_
      refine .other (fun hk => ?_) (fun hf h => hh ⟨hf, (isHash_iff t).2 h⟩) hnp (h2 _ (hnext pre))
      unfold paramIdx at hi
      rw [ite_eq_left (show t.kind = .ident from hk)] at hi
      exact hi
    · -- a parameter
      rename_i i hi
      obtain ⟨hk, hi', T, A, hT⟩ := hidx hi
      have hnh : t.isHash = false := by
        cases h : t.isHash with
        | false => rfl
        | true =>
          rcases (isHash_iff t).1 h with h | h <;>
            · have := h.1; rw [show t.pp.kind = t.kind from rfl, hk] at this; cases this
      rw [hnh] at hpl
      simp only [Bool.false_eq_true, ↓reduceIte, hp, hi, Option.isSome_some, true_and] at hpl
      obtain ⟨r, hr, h⟩ := map_ok h
      split at h
      · -- next to `##`
        rename_i hn
        cases h
        rw [ite_eq_right (by simp [hn])] at hpl
        obtain ⟨O, h1, h2⟩ := substitute_sound hlen hraw hexp (pp := false) hr hfn hpl
        obtain ⟨a, hR, he⟩ := hraw i T A hT
        refine Subst.sp (O := (if bare (trim T) = [] then [.pm] else bare (trim T)) ++ O)
          (by rw [flag_append, flag_operand hR, h1, he]; simp) fun pre hpre => ?_
        refine .operand hk hi' hT ?_ (h2 _ (hnext pre))
        rcases Bool.or_eq_true _ _ ▸ hn with h | h
        · exact .inl (hpre.1 h)
        · exact .inr ((beforePaste_text rest).2 h)
      · -- alone
        rename_i hn
        rw [ite_eq_left (by simpa using hn)] at hpl
        obtain ⟨O, h1, h2⟩ := substitute_sound hlen hraw hexp (pp := false) hr hfn
          fun x hx => hpl x (List.mem_cons_of_mem _ hx)
        obtain ⟨O1, h3, h4⟩ := hexp i T A t.s hT hi' (hpl _ (List.mem_cons_self ..))
        simp only [Bool.or_eq_true, not_or] at hn
        simp only at h
        generalize exp.getD i ([], false) = arg at h h4
        obtain ⟨arg, e⟩ := arg
        simp only at h h4
        have e1 := elBefore e r.1 r.2
        have e2 := elBefore t.sp (arg.map El.tok ++ (El.before e r).1) (El.before e r).2
        rw [show (r.1, r.2) = r from rfl] at e1
        rw [← h] at e2
        have hO : flag false (O1 ++ O) = ((arg.map El.tok ++ (El.before e r).1).map fl, (El.before e r).2) := by
          rw [flag_append, h4, flag_carry, h1]
          simp only [Prod.ext_iff] at e1
          rw [List.map_append, e1.1, e1.2]
          simp [Function.comp_def, fl]
        refine Subst.sp (O := O1 ++ O) (by rw [flag_carry, hO]; exact e2.symm) fun pre hpre => ?_
        exact .param hk hi' hT (fun h => hn.1 (hpre.2 h)) (fun h => hn.2 ((beforePaste_text rest).1 h)) h3
          (h2 _ (hnext pre))

end Subst

/-! ## The text with a replacement in it -/

theorem before_flag (b : Bool) (ts : List Front.Elt) :
    ((Elt.before b ts).1.map fe, (Elt.before b ts).2) = carry b (ts.map fe) := by
  induction ts with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | tok t => rfl
    | stop m =>
      simp only [Prod.ext_iff] at ih
      simp only [Elt.before, List.map_cons, fe, carry, ← ih.1, ← ih.2]

theorem flag_onLine (n : Nat) (w : Bool) (T : Text) : flag w (onLine n T) =
    ((flag w T).1.map fun | .tok t sp => .tok { t with line := n } sp | f => f, (flag w T).2) := by
  induction T generalizing w with
  | nil => rfl
  | cons a r ih =>
    have hc : ∀ e, onLine n (e :: r) = (match e with | .tok t => .tok { t with line := n } | e => e) ::
      onLine n r := fun _ => rfl
    cases a <;> simp only [hc, flag, ih, List.map_cons]

theorem stops_onLine (n : Nat) (T : Text) : stops (onLine n T) = stops T := by
  induction T with
  | nil => rfl
  | cons a r ih => cases a <;> simp_all [onLine, stops]

/-- `resume` puts the replacement into the text. -/
theorem resume_flag {t : Tok} {body : List Tok} {b w e : Bool} {rest : List Front.Elt} {r R : Text}
    {k : Nat} (hr : flag false r = (body.map ft, b)) (hR : flag false R = (rest.map fe, e))
    (hk : (t.sp || w) = decide (0 < k)) :
    flag false (blanks k ++ (onLine t.line r ++ .stop t.s :: R)) =
      ((carry (w || (resume t body b rest).2.1) ((resume t body b rest).1.map fe)).1,
        (carry (w || (resume t body b rest).2.1) ((resume t body b rest).1.map fe)).2 ||
          (e || (resume t body b rest).2.2)) := by
  have h1 : flag false (onLine t.line r ++ .stop t.s :: R) =
      ((body.map fun x => ft { x with line := t.line }) ++ .stop t.s :: (carry b (rest.map fe)).1,
        (carry b (rest.map fe)).2 || e) := by
    rw [flag_append, flag_onLine, hr]
    simp only [flag]
    rw [flag_carry, hR]
    simp [Function.comp_def, ft, Tok.pp]
  rw [flag_blanks, Bool.false_or, ← hk, flag_carry, h1]
  cases body with
  | nil =>
    simp only [resume, List.map_nil, List.nil_append, List.map_cons, fe, carry, Bool.or_false]
    obtain ⟨h2, h3⟩ := carry_carry b (t.sp || w) (rest.map fe)
    have h4 : (w || (t.sp || b)) = (b || (t.sp || w)) := by cases w <;> cases t.sp <;> cases b <;> rfl
    rw [h2, h4, ← h3]
    simp [Bool.or_assoc]
  | cons a as =>
    have h5 := before_flag b rest
    simp only [Prod.ext_iff] at h5
    simp only [resume, List.map_cons, List.cons_append, List.map_append, fe, ft, carry, ← h5.1, ← h5.2]
    simp [Tok.pp, Function.comp_def, fe, ft, Bool.or_comm, Bool.or_left_comm]

theorem repl_blanks {χ : Choices} {Γ : Ctx} {A : List String} {T O : Text} {k : Nat}
    (h : Repl χ Γ A T O) : Repl χ Γ A (blanks k ++ T) (blanks k ++ O) := by
  induction k with
  | zero => exact h
  | succ k ih => exact .ws ih

theorem of_repl_blanks {χ : Choices} {Γ : Ctx} {A : List String} {T O : Text} {k : Nat}
    (h : Repl χ Γ A (blanks k ++ T) O) : ∃ O', O = blanks k ++ O' ∧ Repl χ Γ A T O' := by
  induction k generalizing O with
  | zero => exact ⟨O, rfl, h⟩
  | succ k ih =>
    rw [show blanks (k + 1) ++ T = .ws :: (blanks k ++ T) from rfl] at h
    generalize hT : Elt.ws :: (blanks k ++ T) = T' at h
    cases h with
    | ws h =>
      cases hT
      obtain ⟨O', rfl, h'⟩ := ih h
      exact ⟨O', rfl, h'⟩
    | call => simp at hT
    | _ => cases hT

/-- The `(` of an invocation. -/
theorem paren_sound {ts r : List Front.Elt} {n : Nat} (h : Elt.paren ts = some (r, n)) :
    ∀ {w e : Bool} {T : Text}, flag w T = (ts.map fe, e) → ∃ b l U, T = b ++ .tok l :: U ∧ Blank b ∧
      l.Is "(" ∧ flag false U = (r.map fe, e) ∧ (stops b).length = n := by
  induction ts generalizing r n with
  | nil => cases h
  | cons a ts ih =>
    intro w e T hT
    cases a with
    | tok t =>
      simp only [Elt.paren] at h
      split at h
      · rename_i hp
        cases h
        obtain ⟨k, R, rfl, -, hR⟩ := flag_tok hT
        exact ⟨blanks k, _, R, rfl, blank_blanks k, (isPunct_iff _ _).1 hp, hR, by rw [stops_blanks]; rfl⟩
      · cases h
    | stop m =>
      simp only [Elt.paren, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨r', n'⟩, h1, rfl, rfl⟩ := h
      obtain ⟨k, R, rfl, hR⟩ := flag_stop hT
      obtain ⟨b, l, U, rfl, hb, hl, hU, hn⟩ := ih h1 hR
      refine ⟨blanks k ++ .stop m :: b, l, U, by simp, fun x hx => ?_, hl, hU, ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · exact blank_blanks k x hx
        · rcases List.mem_cons.1 hx with rfl | hx
          · rfl
          · exact hb x hx
      · rw [stops_append, stops_blanks]
        show (m :: stops b).length = n' + 1
        rw [List.length_cons, hn]

theorem flag_blank_tok {w : Bool} {b U : Text} {l : PTok} (hb : Blank b) :
    ∃ x sp y e, flag w (b ++ .tok l :: U) = (x ++ .tok l sp :: y, e) ∧ ∀ f ∈ x, ∃ m, f = .stop m := by
  induction b generalizing w with
  | nil => exact ⟨[], _, _, _, rfl, by simp⟩
  | cons a b ih =>
    have hb' : Blank b := fun e he => hb e (List.mem_cons_of_mem _ he)
    have ha := hb a (List.mem_cons_self ..)
    cases a with
    | ws => exact ih hb'
    | stop m =>
      obtain ⟨x, sp, y, e, h1, h2⟩ := ih (w := w) hb'
      refine ⟨.stop m :: x, sp, y, e, by simp only [List.cons_append, flag, h1], fun f hf => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ⟨m, rfl⟩
      · exact h2 f hf
    | _ => cases ha

theorem paren_none {ts : List Front.Elt} (h : Elt.paren ts = none) {w e : Bool} {T : Text}
    (hT : flag w T = (ts.map fe, e)) : ¬ BeforeParen T := by
  rintro ⟨b, l, U, rfl, hb, hl⟩
  obtain ⟨x, sp, y, e', h1, h2⟩ := flag_blank_tok (w := w) (U := U) (l := l) hb
  rw [hT] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h1, -⟩ := h1
  clear hT hb
  induction x generalizing ts with
  | nil =>
    cases ts with
    | nil => cases h1
    | cons a ts =>
      cases a with
      | stop m => cases h1
      | tok t =>
        simp only [List.map_cons, fe, ft, List.nil_append, List.cons.injEq, FElt.tok.injEq] at h1
        simp only [Elt.paren] at h
        rw [ite_eq_left ((isPunct_iff t "(").2 (h1.1.1 ▸ hl))] at h
        cases h
  | cons f x ih =>
    obtain ⟨m, rfl⟩ := h2 _ (List.mem_cons_self ..)
    cases ts with
    | nil => cases h1
    | cons a ts =>
      cases a with
      | tok t => cases h1
      | stop m' =>
        simp only [Elt.paren, Option.map_eq_none_iff] at h
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at h1
        exact ih h (fun f hf => h2 f (List.mem_cons_of_mem _ hf)) h1.2

/-! ## The arguments, replaced -/

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem All2.get {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs) :
    ∀ {i : Nat} {a : α}, as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b := by
  induction h with
  | nil => intro i a h; simp at h
  | cons h1 _ ih =>
    intro i a h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, h1⟩
    | succ i => exact ih h

theorem around_length (A : List String) (Ts : List Text) : (around A Ts).length = Ts.length := by
  induction Ts with
  | nil => rfl
  | cons a Ts ih => simp [around, ih]

theorem around_get {A : List String} : ∀ {Ts : List Text} {i : Nat} {T : Text} {A' : List String},
    (around A Ts)[i]? = some (T, A') → Ts[i]? = some T
  | [], _, _, _, h => by simp [around] at h
  | a :: Ts, 0, T, A', h => by
    simp only [around, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.1]
  | a :: Ts, i + 1, T, A', h => by
    simp only [around, List.getElem?_cons_succ] at h ⊢
    exact around_get h

/-- What `expand` does with `n` steps. -/
def ExpandOk (env : Env) (n : Nat) : Prop :=
  ∀ {act : List String} {ts : List Front.Elt} {w e w' : Bool} {out out' : Array Tok},
    expand env n act ts w e out = .ok (out', w') → ∀ {A : List String} {T : Text},
    flag false T = ((carry w (ts.map fe)).1, (carry w (ts.map fe)).2 || e) → act = stops T ++ A →
    ∃ O l, out'.toList = out.toList ++ l ∧ Repl .safecc (ctx env) A T O ∧ flag false O = (l.map ft, w')

/-- What `expandArgs` does with `n` steps. -/
def ArgsOk (env : Env) (n : Nat) : Prop :=
  ∀ {act : List String} {L : List (List Front.Elt × Bool)} {xs : List (List Tok × Bool)},
    expandArgs env n act L = .ok xs → ∀ {A : List String} {Ts : List Text},
    All2 Reads Ts (L.map Prod.fst) → act = stops Ts.flatten ++ A →
    ∀ {i : Nat} {T : Text} {A' : List String} {a : List Front.Elt},
      (around A Ts)[i]? = some (T, A') → L[i]? = some (a, true) →
      ∃ O, Repl .safecc (ctx env) A' (trim T) O ∧
        flag false O = ((xs.getD i ([], false)).1.map ft, (xs.getD i ([], false)).2)

theorem argsOk_step {env : Env} {n : Nat} (h1 : ExpandOk env n) (h2 : ArgsOk env n) :
    ArgsOk env (n + 1) := by
  intro act L xs h A Ts hTs hact i T A' a hi hL
  cases L with
  | nil => simp at hL
  | cons x L =>
    obtain ⟨b, needed⟩ := x
    cases hTs with
    | cons hb hTs =>
      rename_i T0 Ts
      rw [expandArgs] at h
      obtain ⟨v, hv, h⟩ : ∃ v, (needed = true → expand env n act (Elt.strip b) false false #[] = .ok v) ∧
          (expandArgs env n (act.drop (Elt.stops b)) L >>= fun xs => pure ((v.1.toList, v.2) :: xs)) =
            .ok xs := by
        split at h
        · obtain ⟨v, hv, h⟩ := except_bind_ok h
          exact ⟨v, fun _ => hv, h⟩
        · rename_i hn
          exact ⟨(#[], false), fun hn' => absurd hn' hn, h⟩
      obtain ⟨xs', hxs, h⟩ := except_bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [List.flatten_cons, stops_append, List.append_assoc] at hact
      cases i with
      | zero =>
        simp only [around, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi hL
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨rfl, rfl⟩ := hL
        obtain ⟨O, l, h3, h4, h5⟩ := h1 (T := trim T0) (A := stops Ts.flatten ++ A) (hv rfl)
          (by rw [carry_false, flag_trim hb]; rfl) (by rw [stops_trim]; exact hact)
        exact ⟨O, h4, by rw [h5]; simp [h3]⟩
      | succ i =>
        simp only [around, List.getElem?_cons_succ] at hi hL
        exact h2 hxs hTs (A := A) (by
          rw [hact, ← stops_reads hb, List.drop_left]) hi hL

theorem params_eq (ps : List String) (va : Bool) :
    ps ++ (if va then ["__VA_ARGS__"] else []) = params ps va := by
  cases va <;> simp [params]

theorem no_stop_subst {T : Text} {els : List El} {b : Bool} (h : flag false T = (els.map fl, b)) (m : String) :
    .stop m ∉ T := by
  intro hm
  have h1 : m ∈ stops T := List.mem_filterMap.2 ⟨_, hm, rfl⟩
  rw [← fstops_flag false T, h] at h1
  obtain ⟨f, hf, he⟩ := List.mem_filterMap.1 h1
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hf
  cases x <;> cases he

/-- A token that stays, or is replaced by another. -/
theorem put_ok {env : Env} {n : Nat} (ih : ExpandOk env n) {act A : List String} {rest : List Front.Elt}
    {t t' : Tok} {w e w' : Bool} {out out' : Array Tok} {T : Text} (hsp : t'.sp = t.sp)
    (h : expand env n act rest false e (out.push { t' with sp := t'.sp || w }) = .ok (out', w'))
    (hT : flag false T = ((carry w ((Front.Elt.tok t :: rest).map fe)).1,
      (carry w ((Front.Elt.tok t :: rest).map fe)).2 || e))
    (hact : act = stops T ++ A)
    (hstep : ∀ {R O : Text}, act = stops R ++ A → flag false R = (rest.map fe, e) →
      Repl .safecc (ctx env) A R O → Repl .safecc (ctx env) A (.tok t.pp :: R) (.tok t'.pp :: O)) :
    ∃ O l, out'.toList = out.toList ++ l ∧ Repl .safecc (ctx env) A T O ∧ flag false O = (l.map ft, w') := by
  simp only [List.map_cons, fe, ft, carry, Bool.false_or] at hT
  obtain ⟨k, R, rfl, hs, hR⟩ := flag_tok hT
  have hact' : act = stops R ++ A := by rw [hact, stops_append, stops_blanks]; rfl
  obtain ⟨O, l, h1, h2, h3⟩ := ih h (A := A) (T := R) (by rw [carry_false]; simpa [fe] using hR) hact'
  refine ⟨blanks k ++ .tok t'.pp :: O, { t' with sp := t'.sp || w } :: l, by simp [h1],
    repl_blanks (hstep hact' hR h2), ?_⟩
  rw [flag_blanks, ← hs]
  simp [flag, h3, ft, Tok.pp, hsp]

theorem expandOk_step {env : Env} {n : Nat} (h1 : ExpandOk env n) (h2 : ArgsOk env n) :
    ExpandOk env (n + 1) := by
  intro act ts w e w' out out' h A T hT hact
  cases ts with
  | nil =>
    simp only [expand, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨k, rfl, hk⟩ := flag_nil hT
    refine ⟨blanks k, [], by simp, by simpa using repl_blanks (k := k) Repl.nil, ?_⟩
    have := flag_blanks false k []
    rw [List.append_nil] at this
    rw [this, flag, ← hk]; rfl
  | cons x rest =>
    cases x with
    | stop m =>
      rw [expand] at h
      simp only [List.map_cons, fe, carry] at hT
      obtain ⟨k, R, rfl, hR⟩ := flag_stop hT
      obtain ⟨O, l, h3, h4, h5⟩ := h1 h (A := A) (T := blanks k ++ R) (by rw [flag_blanks]; exact hR) (by
        rw [hact]; simp only [stops_append, stops_blanks, List.nil_append]; rfl)
      obtain ⟨O', rfl, h6⟩ := of_repl_blanks h4
      exact ⟨_, l, h3, repl_blanks (.stop h6), h5⟩
    | tok t =>
      rw [expand] at h
      simp only at h
      split at h
      · -- no name, or one that is no longer available
        rename_i hk
        refine put_ok h1 (t' := t) rfl h hT hact fun _ _ h => .keep (fun d hd => ?_) (fun h3 h4 => ?_) h
        · rcases hk with hk | hk
          · exact hk hd.1
          · have := hd.2.1; rw [show t.pp.fixed = t.fixed from rfl, hk] at this; cases this
        · rcases hk with hk | hk
          · exact absurd h3 hk
          · rw [show t.pp.fixed = t.fixed from rfl, hk] at h4; cases h4
      rename_i hk
      simp only [ne_eq, not_or, Decidable.not_not, Bool.not_eq_true] at hk
      obtain ⟨hk, hf⟩ := hk
      split at h
      · rename_i hs
        exact put_ok h1 (t := t) (t' := { t with kind := .ppNumber, s := toString (t.line + env.lineDelta) }) rfl h
          hT hact fun _ _ h => .line hk hf hs h
      rename_i hl
      split at h
      · rename_i hs
        exact put_ok h1 (t := t) (t' := { t with kind := .stringLit, s := (strTok env.file).s }) rfl h
          hT hact fun _ _ h => .file hk hf hs h
      rename_i hfl
      split at h
      · -- no macro
        rename_i hm
        refine put_ok h1 (t' := t) rfl h hT hact fun _ _ h => .keep (fun d hd => ?_) (fun _ _ => ⟨hl, hfl⟩) h
        have := hd.2.2.2.2
        simp [ctx, Tok.pp, hm] at this
      rename_i m hm
      have hN : ∀ d, m.def = d → Names (ctx env) t.pp d := fun d hd =>
        ⟨hk, hf, hl, hfl, by simp [ctx, Tok.pp, hm, hd]⟩
      split at h
      · -- being replaced
        rename_i ha
        exact put_ok h1 (t := t) (t' := { t with fixed := true }) rfl h hT hact fun h3 _ h =>
          .self (hN _ rfl) (h3 ▸ ha) h
      rename_i ha
      split at h
      · -- an object-like macro
        rename_i hp
        obtain ⟨⟨els, b⟩, hsub, h⟩ := except_bind_ok h
        obtain ⟨⟨body, b'⟩, hpas, h⟩ := except_bind_ok h
        simp only [List.map_cons, fe, ft, carry, Bool.false_or] at hT
        obtain ⟨k, R, rfl, hs, hR⟩ := flag_tok hT
        simp only [Bool.false_or] at hs
        have hact' : act = stops R ++ A := by rw [hact, stops_append, stops_blanks]; rfl
        obtain ⟨E, hE1, hE2⟩ := substitute_sound (Γ := ctx env) (args := []) (plain := plainParams [] m.body .other)
          rfl (by simp) (by simp) (pp := false) hsub (.inr rfl) (fun _ h => h)
        obtain ⟨r, hr1, hr2⟩ := paste_sound hpas (S := E) (by simpa using hE1) (by simp)
          (no_stop_subst hE1)
        obtain ⟨O, l, h3, h4, h5⟩ := h1 h (A := A) (T := blanks k ++ (onLine t.line r ++ .stop t.s :: R))
          (resume_flag hr2 hR hs) (by
            have : stops r = [] := by
              rw [← fstops_flag false r, hr2]
              clear hr2 hpas h
              induction body with
              | nil => rfl
              | cons a as ih => simp [fstops, ft]
            rw [hact', stops_append, stops_blanks, stops_append, stops_onLine, this]
            rfl)
        obtain ⟨O', rfl, h6⟩ := of_repl_blanks h4
        refine ⟨_, l, h3, repl_blanks ?_, h5⟩
        exact .obj (hN _ (by simp [Macro.def, hp])) (by rw [← hact']; exact ha)
          (hE2 [] (by simp [AfterPaste])) hr1 h6
      · -- a function-like macro
        rename_i ps hp
        split at h
        · -- an invocation
          rename_i rest' j hpar
          obtain ⟨⟨all, commas, after⟩, hcol, h⟩ := except_bind_ok h
          obtain ⟨args, hmat, h⟩ := except_bind_ok h
          obtain ⟨exp, hexp, h⟩ := except_bind_ok h
          obtain ⟨⟨els, b⟩, hsub, h⟩ := except_bind_ok h
          obtain ⟨⟨body, b'⟩, hpas, h⟩ := except_bind_ok h
          simp only at h hsub hexp hmat hpas
          simp only [List.map_cons, fe, ft, carry, Bool.false_or] at hT
          obtain ⟨k, R, rfl, hs, hR⟩ := flag_tok hT
          simp only [Bool.false_or] at hs
          obtain ⟨bl, lp, U, rfl, hbl, hlp, hU, hj⟩ := paren_sound hpar hR
          obtain ⟨p, P, i, rp, V, a, as, cs, rfl, hrp, hV, hcoll, hpd, hPd, hall, hcs⟩ := collect_sound hcol hU
          simp only [List.reverse_nil, List.nil_append] at hall hcs
          subst hall; subst hcs
          obtain ⟨Ts, hTs1, hTs2⟩ := match_sound hmat hcoll (fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hpd
            · exact hPd q hq)
          have hact' : act = stops bl ++ (stops i ++ (stops V ++ A)) := by
            rw [hact]
            simp only [stops_append, stops_blanks, List.nil_append]
            rw [show ∀ t X, stops (.tok t :: X) = stops X from fun _ _ => rfl, stops_append,
              show ∀ t X, stops (.tok t :: X) = stops X from fun _ _ => rfl, stops_append,
              show ∀ t X, stops (.tok t :: X) = stops X from fun _ _ => rfl]
            simp
          have hd1 : act.drop j = stops i ++ (stops V ++ A) := by rw [hact', ← hj, List.drop_left]
          have hd2 : (act.drop j).drop ((a :: as).map Elt.stops).sum = stops V ++ A := by
            rw [hd1, ← hcoll.stops, List.drop_left]
          have hlen := hTs1.length
          rw [params_eq] at hsub hexp
          rw [hd1] at hexp
          have hstTs : Ts = [] ∨ stops i ++ (stops V ++ A) = stops Ts.flatten ++ (stops V ++ A) := by
            rcases hTs1.stops with h | h
            · exact .inl h
            · exact .inr (by rw [h])
          obtain ⟨E, hE1, hE2⟩ := substitute_sound (Γ := ctx env) (args := around (stops V ++ A) Ts)
            (plain := plainParams (params ps m.variadic) m.body .other)
            (by rw [around_length, hlen]) (fun i T A' hi => by
              obtain ⟨a, h3, h4⟩ := hTs2.get (around_get hi)
              exact ⟨a, h4, by simp [h3]⟩) (fun i T A' q hi hq hqp => by
              obtain ⟨a, h3, h4⟩ := hTs2.get (around_get hi)
              have hne : Ts ≠ [] := by rintro rfl; simp [around] at hi
              obtain ⟨hq1, hq2, -⟩ := List.idxOf?_eq_some_iff.1 hq
              refine h2 hexp (A := stops V ++ A) (Ts := Ts) ?_ (hstTs.resolve_left hne) hi (a := a) ?_
              · rw [List.map_fst_zip (by simp [← hTs2.length, hlen])]; exact hTs2
              · rw [List.getElem?_zip_eq_some]
                refine ⟨h3, ?_⟩
                rw [List.getElem?_map, List.getElem?_eq_getElem hq1]
                have hq2 : (params ps m.variadic)[i] = q := by simpa using hq2
                simp [hq2, hqp])
            (pp := false) hsub (.inl rfl) (fun _ h => h)
          obtain ⟨r, hr1, hr2⟩ := paste_sound hpas (S := E) (by simpa using hE1) (by simp)
            (no_stop_subst hE1)
          rw [hd2] at h
          obtain ⟨O, l, h3, h4, h5⟩ := h1 h (A := A) (T := blanks k ++ (onLine t.line r ++ .stop t.s :: V))
            (resume_flag hr2 hV hs) (by
              have : stops r = [] := by
                rw [← fstops_flag false r, hr2]
                clear hr2 hpas h
                induction body with
                | nil => rfl
                | cons a as ih => simp [fstops, ft]
              rw [stops_append, stops_blanks, stops_append, stops_onLine, this]
              rfl)
          obtain ⟨O', rfl, h6⟩ := of_repl_blanks h4
          refine ⟨_, l, h3, repl_blanks ?_, h5⟩
          have := Repl.call (χ := .safecc) (Γ := ctx env) (A := A) (t := t.pp) (l := lp) (r := rp) (ps := ps)
            (va := m.variadic) (body := text m.body) (b := bl) (inner := i) (after := V) (els := E) (res := r)
            (out := O') (args := Ts) (hN _ (by simp [Macro.def, hp])) (by
              have : stops (bl ++ .tok lp :: i ++ .tok rp :: V) ++ A = act := by
                rw [hact']
                simp only [stops_append]
                rw [show ∀ t X, stops (.tok t :: X) = stops X from fun _ _ => rfl,
                  show ∀ t X, stops (.tok t :: X) = stops X from fun _ _ => rfl]
                simp
              rw [this]; exact ha) hbl hlp hrp hTs1 (hE2 [] (by simp [AfterPaste])) hr1 (by
              rw [List.filter_eq_nil_iff.2 (by simp [Choices.safecc])]
              simp only [List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
              exact h6)
          simpa using this
        · -- the name alone
          rename_i hpar
          exact put_ok h1 (t' := t) rfl h hT hact fun h3 h4 h =>
            .alone (hN _ (by simp [Macro.def, hp]; exact ⟨rfl, rfl, rfl⟩)) (h3 ▸ ha) (paren_none hpar h4) h

theorem expandOk (env : Env) : ∀ n, ExpandOk env n ∧ ArgsOk env n
  | 0 => ⟨fun h => by simp [expand] at h, fun h => by simp [expandArgs] at h⟩
  | n + 1 => ⟨expandOk_step (expandOk env n).1 (expandOk env n).2,
      argsOk_step (expandOk env n).1 (expandOk env n).2⟩

/-- **The preprocessor replaces macros as the standard says.** What
`expandAll` gives for the tokens `ts` is the text `ts` completely macro-replaced
by §6.10.3 (`O`), up to how much white space stands at a place; and with the
choices of safecc the specification allows no other result. The macros and the
presumed file name are those of `env`.

Nothing is said about a text that `expandAll` rejects: for that the
specification may have a result, or none, which is undefined behaviour or a
violated constraint. -/
theorem expandAll_sound {env : Env} {n : Nat} {ts out : List Tok} (h : expandAll env n ts = .ok out) :
    ∃ O e, Repl .safecc (ctx env) [] (text ts) O ∧ flag false O = (out.map ft, e) ∧
      ∀ O', Repl .safecc (ctx env) [] (text ts) O' → O' = O := by
  unfold expandAll at h
  obtain ⟨⟨out', w⟩, h1, h⟩ := except_bind_ok h
  cases h
  have hs : stops (text ts) = [] := by
    rw [← fstops_flag false, flag_text]
    clear h1
    induction ts with
    | nil => rfl
    | cons a as ih => simp [fstops, ft]
  obtain ⟨O, l, h2, h3, h4⟩ := (expandOk env n).1 h1 (A := []) (T := text ts)
    (by rw [carry_false, flag_text]; simp [Function.comp_def, fe]) (by rw [hs]; rfl)
  exact ⟨O, w, h3, by rw [h4, h2]; simp, fun O' h5 => repl_unique h5 h3⟩

end safecc.Front.PP
