-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Group
import safecc.Front.PP.If
import safecc.Front.PP.LexComplete

/-!
# The directives, one by one

What the preprocessor reads of `#define`, `#include`, `#line` and of pragmas is what
the specification says (`safecc.Front.PP.Defines`, `IncludeName`, `LineArgs`,
`Pragmas`).
-/

namespace safecc.Front.PP

open safecc.Front (Item Lexes hashesOk noSpace)

/-! ## Texts of tokens -/

theorem text_append (a b : List Tok) : text (a ++ b) = text a ++ text b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [text, ih]

theorem text_map_line (ts : List Tok) (n : Nat) : text (ts.map ({ · with line := n })) = onLine n (text ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : t.sp <;> simp [text, ih, h, onLine, Tok.pp]

theorem toksOf_text (ts : List Tok) : toksOf (text ts) = ts.map Tok.pp := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : t.sp <;> simp_all [text, toksOf]

theorem text_split : ∀ {ts : List Tok} {a r : Text} {h : PTok}, text ts = a ++ .tok h :: r →
    ∃ ts1 t ts2, ts = ts1 ++ t :: ts2 ∧ h = t.pp ∧ r = text ts2 ∧ a = text ts1 ++ if t.sp then [.ws] else []
  | [], a, r, h, he => by simp [text] at he
  | t :: ts, a, r, h, he => by
    simp only [text] at he
    -- the token is the first one or behind it
    have key : ∀ {a : Text}, .tok t.pp :: text ts = a ++ .tok h :: r → (a = [] ∧ h = t.pp ∧ r = text ts) ∨
        ∃ a', a = .tok t.pp :: a' ∧ text ts = a' ++ .tok h :: r := by
      intro a he
      cases a with
      | nil => simp only [List.nil_append, List.cons.injEq, Elt.tok.injEq] at he
               exact .inl ⟨rfl, he.1.symm, he.2.symm⟩
      | cons x a => simp only [List.cons_append, List.cons.injEq] at he
                    exact .inr ⟨a, by rw [← he.1], he.2⟩
    have fin : ∀ {a : Text}, .tok t.pp :: text ts = a ++ .tok h :: r → ∃ ts1 t' ts2, t :: ts = ts1 ++ t' :: ts2 ∧
        h = t'.pp ∧ r = text ts2 ∧ (if t.sp then [Elt.ws] else []) ++ a = text ts1 ++ if t'.sp then [.ws] else [] := by
      intro a he
      rcases key he with ⟨rfl, rfl, rfl⟩ | ⟨a', rfl, he2⟩
      · exact ⟨[], t, ts, rfl, rfl, rfl, by simp [text]⟩
      · obtain ⟨ts1, t', ts2, rfl, h1, h2, rfl⟩ := text_split he2
        exact ⟨t :: ts1, t', ts2, rfl, h1, h2, by simp [text]⟩
    cases hs : t.sp with
    | false =>
      rw [hs] at he
      obtain ⟨ts1, t', ts2, h1, h2, h3, h4⟩ := fin (a := a) (by simpa using he)
      exact ⟨ts1, t', ts2, h1, h2, h3, by simpa [hs] using h4⟩
    | true =>
      rw [hs] at he
      cases a with
      | nil => simp at he
      | cons x a =>
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        obtain ⟨ts1, t', ts2, h1, h2, h3, h4⟩ := fin he
        exact ⟨ts1, t', ts2, h1, h2, h3, by simpa [hs] using h4⟩

theorem mem_text {ts : List Tok} {t : PTok} : .tok t ∈ text ts ↔ ∃ u ∈ ts, u.pp = t := by
  induction ts with
  | nil => simp [text]
  | cons a ts ih => cases h : a.sp <;> simp [text, ih, h, eq_comm]

theorem isVa_iff (t : Tok) : t.isIdent "__VA_ARGS__" = true ↔ t.pp.kind = .ident ∧ t.pp.s = "__VA_ARGS__" := by
  simp [Tok.isIdent, Tok.pp]

theorem noVa_text {ts : List Tok} : ts.any (·.isIdent "__VA_ARGS__") = false ↔ NoVa (text ts) := by
  rw [List.any_eq_false]
  constructor
  · intro h t ht
    obtain ⟨u, hu, rfl⟩ := mem_text.1 ht
    exact fun h' => h u hu ((isVa_iff u).2 h')
  · intro h u hu h'
    exact h u.pp (mem_text.2 ⟨u, hu, rfl⟩) ((isVa_iff u).1 h')

/-! ## `#define` -/

theorem hashOk_sound {ps : List String} : ∀ {ts : List Tok}, hashesOk ps ts = true → ∀ {ts1 ts2 : List Tok} {h : Tok},
    ts = ts1 ++ h :: ts2 → h.isHash = true → ∃ x r, ts2 = x :: r ∧ x.kind = .ident ∧ x.s ∈ ps
  | [], _, ts1, ts2, h, he, _ => by simp at he
  | [t], hk, ts1, ts2, h, he, hh => by
    cases ts1 with
    | nil => cases he; simp [hashesOk, hh] at hk
    | cons a ts1 => simp at he
  | t :: x :: r, hk, ts1, ts2, h, he, hh => by
    simp only [hashesOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
      List.contains_iff_mem] at hk
    cases ts1 with
    | nil =>
      cases he
      rcases hk.1 with h1 | h1
      · rw [hh] at h1; cases h1
      · exact ⟨x, r, rfl, h1.1, h1.2⟩
    | cons a ts1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact hashOk_sound hk.2 he.2 hh

theorem params_sound : ∀ {ts : List Tok} {acc ps : List String} {va : Bool} {rest : List Tok},
    parseDefine.params ts acc = .ok (ps, va, rest) → ∃ inner r ps', ts = inner ++ r :: rest ∧ r.pp.Is ")" ∧
      ParamList (inner.map Tok.pp) ps' va ∧ ps = acc.reverse ++ ps' ∧ (acc ≠ [] → inner ≠ []) ∧
      ps'.Nodup ∧ ∀ x ∈ ps', x ≠ "__VA_ARGS__" ∧ x ∉ acc
  | [], _, _, _, _, h => by simp [parseDefine.params] at h
  | t :: ts, acc, ps, va, rest, h => by
    unfold parseDefine.params at h
    split at h
    · rename_i h1
      cases h
      have : acc = [] := List.isEmpty_iff.1 h1.2
      subst this
      exact ⟨[], t, [], rfl, (isPunct_iff _ _).1 h1.1, .none, rfl, by simp, by simp, by simp⟩
    split at h
    · rename_i h1
      split at h
      · rename_i c ts'
        split at h
        · rename_i h2
          cases h
          exact ⟨[t], c, [], rfl, (isPunct_iff _ _).1 h2, .dots ((isPunct_iff _ _).1 h1), by simp, by simp, by simp,
            by simp⟩
        · cases h
      · cases h
    split at h
    · rename_i h1
      obtain ⟨hk, hv, ha⟩ := h1
      split at h
      · rename_i c ts'
        split at h
        · rename_i h2
          cases h
          exact ⟨[t], c, [t.s], rfl, (isPunct_iff _ _).1 h2, .last hk, by simp, by simp, by simp,
            by simp [hv, ha]⟩
        · split at h
          · rename_i h2
            obtain ⟨inner, r, ps', rfl, h3, h4, rfl, h5, h6, h7⟩ := params_sound h
            refine ⟨t :: c :: inner, r, t.s :: ps', rfl, h3,
              .more hk ((isPunct_iff _ _).1 h2) (by simpa using h5 (by simp)) h4, by simp, by simp, ?_, ?_⟩
            · refine List.nodup_cons.2 ⟨fun hm => ?_, h6⟩
              exact (h7 _ hm).2 (List.mem_cons_self ..)
            · intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · exact ⟨hv, ha⟩
              · exact ⟨(h7 x hx).1, fun h => (h7 x hx).2 (List.mem_cons_of_mem _ h)⟩
          · cases h
      · cases h
    · cases h

/-- The constraints on a replacement list, checked on its tokens. -/
theorem bodyOk_sound {va : Bool} {b : List Tok}
    (h1 : (b.head?.any (·.isHashHash) || b.getLast?.any (·.isHashHash)) = false)
    (h2 : va = false → b.any (·.isIdent "__VA_ARGS__") = false) : BodyOk va (text b) := by
  simp only [Bool.or_eq_false_iff] at h1
  refine ⟨fun t r he hp => ?_, fun t r he hp => ?_, fun h => noVa_text.1 (h2 h)⟩
  · obtain ⟨ts1, u, ts2, rfl, rfl, -, h4⟩ := text_split (a := []) he
    have : ts1 = [] := by
      cases ts1 with
      | nil => rfl
      | cons a ts1 => cases hs : a.sp <;> simp [text, hs] at h4
    subst this
    simp only [List.nil_append, List.head?_cons, Option.any_some] at h1
    rw [(isHashHash_iff u).2 hp] at h1; cases h1.1
  · obtain ⟨ts1, u, ts2, rfl, rfl, h3, -⟩ := text_split he
    have : ts2 = [] := by
      cases ts2 with
      | nil => rfl
      | cons a ts2 => cases hs : a.sp <;> simp [text, hs] at h3
    subst this
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.any_some] at h1
    rw [(isHashHash_iff u).2 hp] at h1; cases h1.2

/-- A replacement list with the lines of its tokens left out has the properties that it has with them. -/
theorem body_lines {b : List Tok} : noSpace (b.map ({ · with line := 0 })) = (noSpace b).map ({ · with line := 0 }) := by
  cases b <;> rfl

theorem body_text (b : List Tok) : text (noSpace (b.map ({ · with line := 0 }))) = onLine 0 (noLead (text b)) := by
  rw [body_lines, text_map_line, noLead_text]

theorem any_lines (b : List Tok) (f : Tok → Bool) (hf : ∀ t : Tok, f { t with line := 0 } = f t) :
    (b.map ({ · with line := 0 } : Tok → Tok)).any f = b.any f := by
  induction b with
  | nil => rfl
  | cons t b ih => simp [hf, ih]

theorem hashes_lines {ps : List String} : ∀ {b : List Tok},
    hashesOk ps (b.map ({ · with line := 0 })) = hashesOk ps b
  | [] => rfl
  | [_] => rfl
  | t :: x :: r => by
    have := hashes_lines (ps := ps) (b := x :: r)
    simp only [List.map_cons, hashesOk] at this ⊢
    rw [this]; rfl

theorem edges_lines (b : List Tok) :
    ((b.map ({ · with line := 0 } : Tok → Tok)).head?.any (·.isHashHash) ||
      (b.map ({ · with line := 0 } : Tok → Tok)).getLast?.any (·.isHashHash)) =
    (b.head?.any (·.isHashHash) || b.getLast?.any (·.isHashHash)) := by
  rw [List.head?_map, List.getLast?_map]
  congr 1
  · cases b.head? <;> rfl
  · cases b.getLast? <;> rfl

theorem hashOk_text {ps : List String} {b : List Tok} (h : hashesOk ps b = true) : HashOk ps (text b) := by
  intro a t r he ht
  obtain ⟨ts1, u, ts2, rfl, rfl, rfl, -⟩ := text_split he
  obtain ⟨x, r, rfl, h1, h2⟩ := hashOk_sound h rfl ((isHash_iff u).2 ht)
  refine ⟨Tok.pp { x with sp := false }, text r, ?_, h1, h2⟩
  rw [noLead_text]
  simp [noSpace, text]

/-- `parseDefine` reads what the directive defines (§6.10.3). -/
theorem parseDefine_sound {a : List Tok} {n : String} {m : Macro} (h : parseDefine (noSpace a) = .ok (n, m)) :
    Defines (text (noSpace a)) n m.def ∧ n ≠ "__VA_ARGS__" := by
  cases a with
  | nil => cases h
  | cons x rest =>
    simp only [noSpace, text, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h ⊢
    unfold parseDefine at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    rename_i hk
    simp only [ne_eq, Decidable.not_not] at hk
    split at h
    · cases h
    rename_i hn
    simp only [not_or] at hn
    split at h
    · rename_i lp r
      split at h
      · -- function-like
        rename_i hl
        obtain ⟨hl, hsp⟩ := hl
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hsp
        split at h
        · cases h
        rename_i v hv
        obtain ⟨ps, va, rest⟩ := v
        simp only [params_eq] at h
        split at h
        · cases h
        rename_i h1
        split at h
        · cases h
        rename_i h2
        split at h
        · cases h
        rename_i h3
        cases h
        obtain ⟨inner, rp, ps', rfl, h4, h5, rfl, -, h6, h7⟩ := params_sound hv
        refine ⟨?_, hn.2⟩
        rw [body_lines] at h1 h2 h3
        rw [hashes_lines] at h1
        rw [edges_lines] at h2
        rw [any_lines _ _ (fun _ => rfl)] at h3
        have hb : BodyOk va (noLead (text rest)) := by
          rw [noLead_text]
          exact bodyOk_sound (by simpa using h2) (fun hva => by simpa [hva] using h3)
        have hh : HashOk (params ps va) (noLead (text rest)) := by
          rw [noLead_text]; exact hashOk_text (by simpa using h1)
        have := Defines.fn (n := x.pp) (l := lp.pp) (r := rp.pp)
          (inner := text inner ++ if rp.sp then [.ws] else []) (body := text rest) (ps := ps) (va := va)
          hk ((isPunct_iff _ _).1 hl) h4 (by
            have : toksOf (text inner ++ if rp.sp then [.ws] else []) = inner.map Tok.pp := by
              rw [← toksOf_text]; cases rp.sp <;> simp [toksOf]
            rw [this]; exact h5) h6 (fun hm => (h7 _ hm).1 rfl) hb hh
        rw [← body_text] at this
        simpa [text, text_append, hsp, Macro.def, Tok.pp] using this
      · -- object-like
        rename_i hl
        split at h
        · cases h
        rename_i hsp
        split at h
        · cases h
        rename_i h2
        split at h
        · cases h
        rename_i h3
        cases h
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at hsp
        refine ⟨?_, hn.2⟩
        rw [body_lines] at h2 h3
        rw [edges_lines] at h2
        rw [any_lines _ _ (fun _ => rfl)] at h3
        have hb : BodyOk false (text (noSpace (lp :: r))) :=
          bodyOk_sound (by simpa using h2) (fun _ => by simpa using h3)
        have := Defines.obj (n := x.pp) hk (by simp [noSpace, text]) hb
        rw [show text (noSpace (lp :: r)) = noLead (text (lp :: r)) from (noLead_text _).symm, ← body_text] at this
        rw [noLead_text] at this
        simpa [text, hsp, noSpace, Macro.def, Tok.pp] using this
    · cases h
      exact ⟨.empty hk, hn.2⟩

/-! ## `#include` -/

theorem noComment_iff : ∀ {h : List Char}, noComment h = true ↔ NoComment h
  | [] => ⟨fun _ a b => by constructor <;> (intro h; simp at h), fun _ => rfl⟩
  | [c] => by
    refine ⟨fun _ a b => ?_, fun _ => by unfold noComment; split <;> simp_all [noComment]⟩
    constructor <;>
    · intro h
      have := congrArg List.length h
      simp at this
      omega
  | c :: d :: r => by
    have ih := @noComment_iff (d :: r)
    have shift : NoComment (c :: d :: r) ↔ ¬ (c = '/' ∧ (d = '/' ∨ d = '*')) ∧ NoComment (d :: r) := by
      constructor
      · intro h
        refine ⟨?_, fun a b => ⟨fun he => (h (c :: a) b).1 (by rw [he]; rfl), fun he => (h (c :: a) b).2 (by rw [he]; rfl)⟩⟩
        rintro ⟨rfl, rfl | rfl⟩
        · exact (h [] r).1 rfl
        · exact (h [] r).2 rfl
      · rintro ⟨h1, h2⟩ a b
        cases a with
        | nil =>
          constructor <;>
          · intro he
            simp only [List.nil_append, List.cons.injEq] at he
            exact h1 ⟨he.1, by simp [he.2.1]⟩
        | cons x a =>
          constructor <;>
          · intro he
            simp only [List.cons_append, List.cons.injEq] at he
            first | exact (h2 a b).1 he.2 | exact (h2 a b).2 he.2
    rw [shift, ← ih]
    by_cases hc : c = '/'
    · subst hc
      rw [noComment]
      simp [and_assoc]
    · rw [noComment]
      · simp [hc]
      · intro _ _ h; exact absurd h hc

theorem nameOk_iff {angle : Bool} {h : List Char} : nameOk angle h = true ↔ NameOk angle h := by
  unfold nameOk NameOk
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff,
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.and_eq_false_iff, noComment_iff, ne_eq, and_assoc]
  cases angle <;> simp

theorem allSpace_iff {a : List Char} {is : List Item} (h : lex a = .ok is) :
    is.all Item.isWs = true ↔ AllSpace a := by
  constructor
  · intro hw; exact ⟨is, lex_sound h, List.all_eq_true.1 hw⟩
  · rintro ⟨is', h1, h2⟩
    cases lexes_unique (lex_sound h) h1
    exact List.all_eq_true.2 h2

theorem takeWhile_prefix {c : Char} {m a : List Char} (h : c ∉ m) :
    (m ++ c :: a).takeWhile (· != c) = m := by
  induction m with
  | nil => simp
  | cons x m ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

/-- The delimiters of a header name. -/
def opening (angle : Bool) : Char := if angle then '<' else '"'

def closing (angle : Bool) : Char := if angle then '>' else '"'

theorem closing_notin {angle : Bool} {m : List Char} (h : NameOk angle m) : closing angle ∉ m := by
  cases angle with
  | true => exact h.2.2.2.2.2.1 rfl
  | false => exact h.2.2.2.2.1

/-- What `headerName` finds after the opening delimiter. -/
def afterOpening (angle : Bool) (r : List Char) : Except String (Option (Bool × String)) :=
  match r.drop (r.takeWhile (· != closing angle)).length with
  | c :: a =>
    if c = closing angle then
      if nameOk angle (r.takeWhile (· != closing angle)) then
        match lex a with
        | .error _ => .ok none
        | .ok is => .ok (if is.all Item.isWs then some (angle, String.ofList (r.takeWhile (· != closing angle))) else none)
      else .error "preprocess: a header name is empty or has ', \\, \", // or /* in it (undefined, C17 6.4.7p3)"
    else .ok none
  | [] => .ok none

theorem headerName_eq (cs : List Char) : headerName cs = match cs with
    | '<' :: r => afterOpening true r
    | '"' :: r => afterOpening false r
    | _ => .ok none := rfl

theorem afterOpening_some {angle : Bool} {r : List Char} {x : Bool × String}
    (h : afterOpening angle r = .ok (some x)) : x.1 = angle ∧ HasName (opening angle :: r) angle x.2.toList := by
  unfold afterOpening at h
  split at h
  · rename_i c a hd
    split at h
    · rename_i hc
      split at h
      · rename_i hn
        split at h
        · cases h
        · rename_i is hl
          split at h
          · rename_i hw
            cases h
            refine ⟨rfl, a, ?_, by simpa using nameOk_iff.1 hn, (allSpace_iff hl).1 hw⟩
            have := List.takeWhile_append_dropWhile (p := (· != closing angle)) (l := r)
            have h1 : r = r.takeWhile (· != closing angle) ++ r.drop (r.takeWhile (· != closing angle)).length := by
              conv => lhs; rw [← List.take_append_drop (r.takeWhile (· != closing angle)).length r]
              congr 1
              exact (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm
            rw [hd, hc] at h1
            simp only [String.toList_ofList]
            conv => lhs; rw [h1]
            cases angle <;> rfl
          · cases h
      · cases h
    · cases h
  · cases h

theorem afterOpening_none {angle : Bool} {r m a : List Char} (h : afterOpening angle r = .ok none)
    (he : r = m ++ closing angle :: a) (hn : closing angle ∉ m) (hs : AllSpace a ∨ ¬ NameOk angle m) : False := by
  subst he
  unfold afterOpening at h
  rw [takeWhile_prefix hn, List.drop_left] at h
  simp only [↓reduceIte] at h
  split at h
  · rename_i ho
    replace hs := hs.resolve_right fun h => h (nameOk_iff.1 ho)
    obtain ⟨is, h1, h2⟩ := hs
    rw [lex_iff.2 h1] at h
    simp only at h
    rw [ite_eq_left (List.all_eq_true.2 h2)] at h
    cases h
  · cases h

theorem hasName_form {cs : List Char} {angle : Bool} {m : List Char} (h : HasName cs angle m) : HasForm cs := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨angle, m, a, h1, closing_notin h2, .inl h3⟩

theorem headerName_some {cs : List Char} {angle : Bool} {name : String}
    (h : headerName cs = .ok (some (angle, name))) : HasName cs angle name.toList := by
  rw [headerName_eq] at h
  split at h
  · obtain ⟨rfl, h⟩ := afterOpening_some h; exact h
  · obtain ⟨rfl, h⟩ := afterOpening_some h; exact h
  · cases h

theorem headerName_none {cs : List Char} (h : headerName cs = .ok none) : ¬ HasForm cs := by
  rintro ⟨angle, m, a, rfl, h1, h2⟩
  rw [headerName_eq] at h
  cases angle <;> exact afterOpening_none h rfl h1 h2

theorem spelling_text (ts : List Tok) : spelling (text ts) = spellToks ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : t.sp <;> simp_all [text, spelling, spellToks, Tok.pp]

theorem afterName_eq {s : SLine} {l : Line} (h : SameLine s l) :
    s.afterName.flatMap Item.spelling = l.afterName := by
  unfold SLine.afterName Line.afterName; rw [afterHash_eq h]

theorem includeName_sound {env : Env} {s : SLine} {l : Line} (h : SameLine s l) {args : List Tok} {angle : Bool}
    {name : String} {n : Nat} (hn : includeName env n l args = .ok (angle, name)) :
    IncludeName .safecc (ctx env) s (text args) angle name.toList := by
  unfold includeName at hn
  split at hn
  · cases hn
  · rename_i r hr
    cases hn
    exact .direct (by rw [afterName_eq h]; exact headerName_some hr)
  · rename_i hr
    split at hn
    · cases hn
    · rename_i ts hts
      split at hn
      · cases hn
      · rename_i r hr2
        cases hn
        obtain ⟨O, e, h1, h2, -⟩ := expandAll_sound hts
        refine .computed (o := O) (by rw [afterName_eq h]; exact headerName_none hr) h1 ?_
        have := squeeze_flag h2
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [this, noLead_text, spelling_text]
        exact headerName_some hr2
      · cases hn

theorem includeName_unique {χ : Choices} {Γ : Ctx} {s : SLine} {args : Text} {b b' : Bool} {n n' : List Char}
    (h : IncludeName χ Γ s args b n) (h' : IncludeName χ Γ s args b' n') : b = b' ∧ n = n' := by
  have key : ∀ {cs : List Char} {b b' : Bool} {n n' : List Char}, HasName cs b n → HasName cs b' n' →
      b = b' ∧ n = n' := by
    rintro cs b b' n n' ⟨a, rfl, h1, -⟩ ⟨a', he, h2, -⟩
    have hb : b = b' := by
      cases b <;> cases b' <;> simp at he ⊢
    subst hb
    refine ⟨rfl, ?_⟩
    have he : n ++ closing b :: a = n' ++ closing b :: a' := by cases b <;> simpa [closing] using he
    have := congrArg (List.takeWhile (· != closing b)) he
    rwa [takeWhile_prefix (closing_notin h1), takeWhile_prefix (closing_notin h2)] at this
  cases h with
  | direct h1 =>
    cases h' with
    | direct h2 => exact key h1 h2
    | computed h2 => exact absurd (hasName_form h1) h2
  | computed h1 h2 h3 =>
    cases h' with
    | direct h4 => exact absurd (hasName_form h4) h1
    | computed _ h4 h5 => cases repl_unique h2 h4; exact key h3 h5

theorem found_sound {t : Target} {files : String → Option String} {st : St} {pst : State} (hp : pst.path = st.path)
    {angle : Bool} {name path src : String} {c : Option String}
    (hc : angle = false → c = files (dirOf st.path ++ name)) (h : found t st angle name c = .ok (path, src)) :
    Found t files pst angle name path src := by
  unfold found at h
  have hd : ∀ {c' : Option String}, c' = none → (match c', builtinHeader t name with
      | some src, _ => .ok (dirOf st.path ++ name, src)
      | none, some src => .ok ("<" ++ name ++ ">", src)
      | none, none => .error s!"preprocess: cannot find header {name} (C17 6.10.2p1)" :
      Except String (String × String)) = .ok (path, src) →
      path = "<" ++ name ++ ">" ∧ builtinHeader t name = some src := by
    rintro _ rfl h
    cases hb : builtinHeader t name with
    | none => rw [hb] at h; cases h
    | some s => rw [hb] at h; cases h; exact ⟨rfl, rfl⟩
  cases angle with
  | true =>
    obtain ⟨rfl, h1⟩ := hd rfl h
    exact .header (by simp) h1
  | false =>
    have hc := hc rfl
    cases c with
    | none =>
      obtain ⟨rfl, h1⟩ := hd rfl h
      exact .header (fun _ => by rw [hp]; exact hc.symm) h1
    | some s => cases h; rw [← hp] at hc ⊢; exact .file hc.symm

theorem found_unique {t : Target} {files : String → Option String} {st : State} {angle : Bool}
    {name p p' s s' : String} (h : Found t files st angle name p s) (h' : Found t files st angle name p' s') :
    p = p' ∧ s = s' := by
  cases h with
  | file h1 =>
    cases h' with
    | file h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    | header h2 => rw [h2 rfl] at h1; cases h1
  | header h1 h2 =>
    cases h' with
    | file h3 => rw [h1 rfl] at h3; cases h3
    | header _ h3 => rw [h2] at h3; cases h3; exact ⟨rfl, rfl⟩

/-! ## `#line` -/

theorem lineArgs_sound {ts : List Tok} {n : Nat} {f : Option String} (h : lineArgs ts = .ok (n, f)) :
    LineArgs (ts.map Tok.pp) n f := by
  unfold lineArgs at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i num rest
    split at h
    · rename_i n' hn
      split at h
      · cases h
      rename_i hr
      split at h
      · cases h
        exact .number hn (by omega) (by omega)
      · rename_i g
        split at h
        · rename_i hk
          split at h
          · cases h
          rename_i v hv
          split at h
          · rename_i hp
            cases h
            obtain ⟨pre, us⟩ := v
            simp only at hp; subst hp
            exact .name hn (by omega) (by omega) hk hv
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem lineArgs_unique {ts : List PTok} {n n' : Nat} {f f' : Option String} (h : LineArgs ts n f)
    (h' : LineArgs ts n' f') : n = n' ∧ f = f' := by
  cases h with
  | number h1 => cases h' with | number h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
  | name h1 _ _ _ h3 =>
    cases h' with
    | name h2 _ _ _ h4 => rw [h1] at h2; cases h2; rw [h3] at h4; cases h4; exact ⟨rfl, rfl⟩

/-! ## Pragmas -/

theorem unquote_eq : ∀ cs : List Char, Front.unquote cs = unquote cs
  | [] => rfl
  | [c] => by unfold Front.unquote unquote; split <;> simp_all [Front.unquote, unquote]
  | c :: d :: r => by
    have h1 := unquote_eq r
    have h2 := unquote_eq (d :: r)
    unfold Front.unquote unquote
    split <;> simp_all

theorem destringize_eq (s : List Char) : Front.destringize s = destringize s := unquote_eq _

theorem itemToks_eq (is : List Item) : Front.itemToks is = itemToks is := by
  unfold Front.itemToks itemToks
  congr 1

theorem pragmaOk_sound {ts : List (Kind × String)} (h : pragmaOk ts = true) : PragmaOk ts := by
  intro hs
  cases ts with
  | nil => cases hs
  | cons x r =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    unfold pragmaOk at h
    simp only at h
    split at h
    · rename_i a b
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      exact ⟨a, b, rfl, h.1, h.2⟩
    · cases h

theorem dropPragmas_sound : ∀ {ts : List Tok} {out out' : Array Tok}, dropPragmas ts out = .ok out' →
    ∃ o, Pragmas (ts.map Tok.pp) o ∧ out'.toList.map Tok.pp = out.toList.map Tok.pp ++ o
  | [], out, out', h => by
    simp only [dropPragmas, Except.ok.injEq] at h
    subst h; exact ⟨[], .nil, by simp⟩
  | t :: rest, out, out', h => by
    unfold dropPragmas at h
    split at h
    · rename_i ht
      simp only [Tok.isIdent, Bool.and_eq_true, beq_iff_eq] at ht
      split at h
      · rename_i l s r rest'
        split at h
        · rename_i hc
          split at h
          · rename_i is hl
            split at h
            · cases h
            rename_i hln
            split at h
            · cases h
            rename_i hva
            split at h
            · rename_i hp
              obtain ⟨o, h1, h2⟩ := dropPragmas_sound h
              refine ⟨o, .op (is := is) ht.1 ht.2 ((isPunct_iff _ _).1 hc.1) hc.2.1 ((isPunct_iff _ _).1 hc.2.2) ?_ ?_ ?_ ?_ h1, h2⟩
              · rw [← destringize_eq]; exact lex_sound hl
              · simpa using hln
              · rw [← itemToks_eq]; simpa using hva
              · rw [← itemToks_eq]; exact pragmaOk_sound hp
            · cases h
          · cases h
        · cases h
      · cases h
    · rename_i ht
      obtain ⟨o, h1, h2⟩ := dropPragmas_sound h
      refine ⟨t.pp :: o, .keep (fun hk => ht ?_) h1, by simpa using h2⟩
      simpa [Tok.isIdent, Tok.pp] using hk

theorem pragmas_unique {ts o : List PTok} (h : Pragmas ts o) : ∀ {o' : List PTok}, Pragmas ts o' → o = o' := by
  induction h with
  | nil => intro o' h; cases h; rfl
  | keep h1 _ ih =>
    intro o' h
    cases h with
    | keep _ h => rw [ih h]
    | op h2 h3 => exact absurd ⟨h2, h3⟩ h1
  | op h1 h2 _ _ _ _ _ _ _ _ ih =>
    intro o' h
    cases h with
    | keep h3 _ => exact absurd ⟨h1, h2⟩ h3
    | op _ _ _ _ _ _ _ _ _ h => exact ih h

end safecc.Front.PP
