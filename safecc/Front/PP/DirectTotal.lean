-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.IfTotal
import safecc.Front.PP.ExecUnique

/-!
# The directives, one by one: what has a meaning is read

The other direction of `safecc.Front.PP.Direct`: where the specification has a definition, a header name, a line
number or pragmas, the preprocessor finds them.
-/

namespace safecc.Front.PP

open safecc.Front (Item Lexes hashesOk noSpace builtinHeader)

/-! ## Lines -/

theorem proper_total {s : SLine} {l : Line} (h : SameLine s l) (hp : s.Proper) (n : String) : l.proper n = .ok () := by
  unfold Line.proper
  rw [(noLone_iff h).2 hp.1, (spaceOk_iff h).2 hp.2]; rfl

theorem check_total {s : SLine} {l : Line} (h : SameLine s l) (hp : s.Proper) {a : List Tok} (hv : NoVa (text a))
    (n : String) : l.check n a = .ok () := by
  unfold Line.check
  rw [proper_total h hp, noVa_text.2 hv]; rfl

/-! ## `#define` -/

theorem bodyOk_total {va : Bool} {b : List Tok} (h : BodyOk va (text (noSpace b))) :
    ((noSpace b).head?.any (·.isHashHash) || (noSpace b).getLast?.any (·.isHashHash)) = false ∧
      (va = false → (noSpace b).any (·.isIdent "__VA_ARGS__") = false) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun hv => noVa_text.2 (h3 hv)⟩
  rw [Bool.or_eq_false_iff]
  constructor
  · cases b with
    | nil => rfl
    | cons t b =>
      simp only [noSpace, List.head?_cons, Option.any_some]
      rw [Bool.eq_false_iff]
      intro h
      exact h1 _ (text b) (by simp [noSpace, text]) ((isHashHash_iff _).1 h)
  · cases h4 : (noSpace b).getLast? with
    | none => rfl
    | some t =>
      obtain ⟨r, h5⟩ := List.getLast?_eq_some_iff.1 h4
      simp only [Option.any_some]
      rw [Bool.eq_false_iff]
      intro h
      exact h2 t.pp (text r ++ if t.sp then [.ws] else []) (by rw [h5, text_append]; simp [text]) ((isHashHash_iff _).1 h)

theorem hashOk_total {ps : List String} : ∀ {b : List Tok}, HashOk ps (text b) → hashesOk ps b = true
  | [], _ => rfl
  | [t], h => by
    unfold hashesOk
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro ht
    obtain ⟨x, r, h1, -⟩ := h (if t.sp then [.ws] else []) t.pp [] (by simp [text]) ((isHash_iff t).1 ht)
    cases h1
  | t :: x :: r, h => by
    have ih := hashOk_total (ps := ps) (b := x :: r) fun a u q he hu =>
      h ((if t.sp then [.ws] else []) ++ .tok t.pp :: a) u q (by rw [text, he]; simp) hu
    simp only [hashesOk, ih, Bool.and_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_true,
      beq_iff_eq, List.contains_iff_mem]
    cases ht : t.isHash with
    | false => exact .inl rfl
    | true =>
      obtain ⟨y, q, h1, h2, h3⟩ := h (if t.sp then [.ws] else []) t.pp (text (x :: r)) (by simp [text]) ((isHash_iff t).1 ht)
      rw [noLead_text] at h1
      simp only [noSpace, text, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons.injEq, Elt.tok.injEq] at h1
      rw [← h1.1] at h2 h3
      exact .inr ⟨h2, h3⟩

theorem params_total : ∀ {inner : List Tok} {ps : List String} {va : Bool} {acc : List String} {r : Tok} {rest : List Tok},
    ParamList (inner.map Tok.pp) ps va → r.pp.Is ")" → ps.Nodup → (∀ x ∈ ps, x ≠ "__VA_ARGS__" ∧ x ∉ acc) →
    (acc ≠ [] → inner ≠ []) → parseDefine.params (inner ++ r :: rest) acc = .ok (acc.reverse ++ ps, va, rest)
  | [], ps, va, acc, r, rest, h, hr, _, _, ha => by
    have : acc = [] := Decidable.byContradiction fun h => ha h rfl
    subst this
    cases h
    unfold parseDefine.params
    exact ite_eq_left ⟨(isPunct_iff _ _).2 hr, rfl⟩
  | t :: ts, ps, va, acc, r, rest, h, hr, hn, hv, _ => by
    have np : ∀ {u : Tok} {q q' : String}, u.pp.Is q → q ≠ q' → ¬ u.isPunct q' = true := fun h1 h2 h3 =>
      h2 (h1.2.symm.trans ((isPunct_iff _ _).1 h3).2)
    have ni : ∀ {u : Tok} {q : String}, u.pp.kind = .ident → ¬ u.isPunct q = true := fun h1 h3 => by
      have := ((isPunct_iff _ _).1 h3).1; rw [h1] at this; cases this
    simp only [List.map_cons] at h
    generalize hT : t.pp :: ts.map Tok.pp = T at h
    rw [List.cons_append]
    unfold parseDefine.params
    cases h with
    | none => cases hT
    | dots hd =>
      simp only [List.cons.injEq, List.map_eq_nil_iff] at hT
      obtain ⟨rfl, rfl⟩ := hT
      rw [ite_eq_right fun h => np hd (by decide) h.1, ite_eq_left ((isPunct_iff _ _).2 hd)]
      simp only [List.nil_append, List.append_nil]
      rw [ite_eq_left ((isPunct_iff _ _).2 hr)]
    | last hk =>
      simp only [List.cons.injEq, List.map_eq_nil_iff] at hT
      obtain ⟨rfl, rfl⟩ := hT
      have h1 := hv t.pp.s (List.mem_singleton_self _)
      rw [ite_eq_right fun h => ni hk h.1, ite_eq_right (ni hk), ite_eq_left ⟨hk, h1.1, h1.2⟩]
      simp only [List.nil_append]
      rw [ite_eq_left ((isPunct_iff _ _).2 hr)]
      simp [Tok.pp]
    | @more x c ts' ps' _ hk hc hne h =>
      cases ts with
      | nil => cases hT
      | cons c' ts =>
        simp only [List.map_cons, List.cons.injEq] at hT
        obtain ⟨rfl, rfl, rfl⟩ := hT
        have h1 := hv t.pp.s (List.mem_cons_self ..)
        rw [ite_eq_right fun h => ni hk h.1, ite_eq_right (ni hk), ite_eq_left ⟨hk, h1.1, h1.2⟩]
        simp only [List.cons_append]
        rw [ite_eq_right (np hc (by decide)), ite_eq_left ((isPunct_iff _ _).2 hc)]
        obtain ⟨h2, h3⟩ := List.nodup_cons.1 hn
        rw [params_total h hr h3 (fun x hx => ⟨(hv x (List.mem_cons_of_mem _ hx)).1, fun hm => by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact h2 hx
          · exact (hv x (List.mem_cons_of_mem _ hx)).2 hm⟩) (fun _ h => hne (by rw [h]; rfl))]
        simp [Tok.pp]

/-- What a `#define` defines, `parseDefine` reads (§6.10.3). -/
theorem parseDefine_total {a : List Tok} {n : String} {d : Def} (h : Defines (text (noSpace a)) n d)
    (h1 : n ≠ "defined") (h2 : n ≠ "__VA_ARGS__") : ∃ m, parseDefine (noSpace a) = .ok (n, m) := by
  cases a with
  | nil => simp only [noSpace, text] at h; generalize hT : ([] : Text) = T at h; cases h <;> simp at hT
  | cons x rest =>
    simp only [noSpace, text, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h ⊢
    -- the checks of the replacement list
    have chk : ∀ {va : Bool} {b : List Tok}, BodyOk va (noLead (text b)) →
        ((noSpace (b.map ({ · with line := 0 }))).head?.any (·.isHashHash) ||
          (noSpace (b.map ({ · with line := 0 }))).getLast?.any (·.isHashHash)) = false ∧
        (va = false → (noSpace (b.map ({ · with line := 0 }))).any (·.isIdent "__VA_ARGS__") = false) := by
      intro va b hb
      rw [noLead_text] at hb
      obtain ⟨h1, h2⟩ := bodyOk_total hb
      rw [body_lines, edges_lines, any_lines _ _ (fun _ => rfl)]
      exact ⟨h1, h2⟩
    generalize hT : Elt.tok (Tok.pp { x with sp := false }) :: text rest = T at h
    unfold parseDefine
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    cases h with
    | empty hk =>
      simp only [List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      cases rest with
      | cons y r => simp [text] at hT
      | nil =>
        rw [ite_eq_right (show ¬ x.kind ≠ .ident from fun h => h hk),
          ite_eq_right (show ¬ (x.s = "defined" ∨ x.s = "__VA_ARGS__") from not_or.2 ⟨h1, h2⟩)]
        exact ⟨_, rfl⟩
    | @obj _ body hk hb hbo =>
      simp only [List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      cases rest with
      | nil => cases hT
      | cons lp r =>
        have hsp : lp.sp = true := by cases h : lp.sp with | true => rfl | false => simp [text, h] at hT
        have hT' : noLead (text (lp :: r)) = body := by rw [hT]; rfl
        obtain ⟨c1, c2⟩ := chk (b := lp :: r) (va := false) (by rw [hT']; exact hbo)
        rw [ite_eq_right (show ¬ x.kind ≠ .ident from fun h => h hk),
          ite_eq_right (show ¬ (x.s = "defined" ∨ x.s = "__VA_ARGS__") from not_or.2 ⟨h1, h2⟩)]
        simp only [hsp, Bool.not_true, Bool.false_eq_true, and_false, ↓reduceIte, c1, c2 rfl]
        exact ⟨_, rfl⟩
    | @fn n l r inner body ps va hk hl hr hps hnd hva hbo hho =>
      simp only [List.cons_append, List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨lp, r0, rfl, hsp, rfl, hT2⟩ := text_tok hT
      obtain ⟨ts1, t, ts2, rfl, rfl, rfl, rfl⟩ := text_split hT2
      have hin : toksOf (text ts1 ++ if t.sp then [.ws] else []) = ts1.map Tok.pp := by
        rw [← toksOf_text]; cases t.sp <;> simp [toksOf]
      rw [hin] at hps
      have hpt := params_total (rest := ts2) (acc := []) hps hr hnd (fun x hx => ⟨fun h => hva (h ▸ hx), by simp⟩) (by simp)
      obtain ⟨c1, c2⟩ := chk (b := ts2) (va := va) hbo
      have c3 : hashesOk (params ps va) (noSpace (ts2.map ({ · with line := 0 }))) = true := by
        rw [body_lines, hashes_lines]; rw [noLead_text] at hho; exact hashOk_total hho
      rw [ite_eq_right (show ¬ x.kind ≠ .ident from fun h => h hk),
          ite_eq_right (show ¬ (x.s = "defined" ∨ x.s = "__VA_ARGS__") from not_or.2 ⟨h1, h2⟩)]
      simp only [(isPunct_iff _ _).2 hl, hsp, Bool.not_false, and_self, ↓reduceIte, hpt, List.reverse_nil, List.nil_append,
        params_eq, c1, c3, Bool.not_true, Bool.false_eq_true]
      rw [ite_eq_right (by intro h; cases va <;> simp_all)]
      exact ⟨_, rfl⟩

/-! ## `#include` -/

theorem headerName_total {cs : List Char} {angle : Bool} {m : List Char} (h : HasName cs angle m) :
    headerName cs = .ok (some (angle, String.ofList m)) := by
  obtain ⟨a, rfl, h1, is, h2, h3⟩ := h
  have key : afterOpening angle (m ++ closing angle :: a) = .ok (some (angle, String.ofList m)) := by
    unfold afterOpening
    rw [takeWhile_prefix (closing_notin h1), List.drop_left]
    simp only [↓reduceIte, nameOk_iff.2 h1, lex_iff.2 h2]
    rw [ite_eq_left (List.all_eq_true.2 h3)]
  rw [headerName_eq]
  cases angle <;> exact key

theorem headerName_noForm {cs : List Char} (h : ¬ HasForm cs) : headerName cs = .ok none := by
  have key : ∀ {angle : Bool} {r : List Char}, ¬ HasForm (opening angle :: r) → afterOpening angle r = .ok none := by
    intro angle r h
    cases h1 : afterOpening angle r with
    | ok x =>
      cases x with
      | none => rfl
      | some x =>
        obtain ⟨h2, h3⟩ := afterOpening_some h1
        exact absurd (hasName_form h3) h
    | error e =>
      exfalso
      unfold afterOpening at h1
      split at h1
      · rename_i c a hd
        split at h1
        · rename_i hc
          split at h1
          · split at h1 <;> cases h1
          · rename_i hn
            refine h ⟨angle, r.takeWhile (· != closing angle), a, ?_, ?_, .inr fun h => hn (nameOk_iff.2 h)⟩
            · have h2 : r = r.takeWhile (· != closing angle) ++ r.drop (r.takeWhile (· != closing angle)).length := by
                conv => lhs; rw [← List.take_append_drop (r.takeWhile (· != closing angle)).length r]
                congr 1
                exact (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm
              rw [hd, hc] at h2
              conv => lhs; rw [h2]
              cases angle <;> rfl
            · intro hm
              have := List.all_eq_true.1 (List.all_takeWhile (l := r) (p := (· != closing angle))) _ hm
              simp [closing] at this
        · cases h1
      · cases h1
  rw [headerName_eq]
  split
  · exact key (angle := true) h
  · exact key (angle := false) h
  · rfl

theorem includeName_total {env : Env} {s : SLine} {l : Line} (h : SameLine s l) (hps : ParamsOk env) {args : List Tok}
    {angle : Bool} {name : List Char} (hn : IncludeName .safecc (ctx env) s (text args) angle name)
    {n : Nat} : Fine (includeName env n l args) := by
  unfold includeName
  cases hn with
  | direct h1 => rw [afterName_eq h] at h1; rw [headerName_total h1]; exact .ok _
  | computed h1 h2 h3 =>
    rw [afterName_eq h] at h1
    rw [headerName_noForm h1]
    simp only
    rcases expandAll_total (n := n) hps h2 with ⟨ts, h4⟩ | h4
    · rw [h4]
      obtain ⟨O, e, h5, h6, -⟩ := expandAll_sound h4
      cases repl_unique h2 h5
      have := squeeze_flag h6
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [this, noLead_text, spelling_text] at h3
      simp only [headerName_total h3]; exact .ok _
    · rw [h4]; exact .inr rfl

theorem found_total {t : Target} {files : String → Option String} {st : St} {pst : State} (hp : pst.path = st.path)
    {angle : Bool} {name path src : String} {c : Option String}
    (hc : angle = false → c = files (dirOf st.path ++ name)) (h : Found t files pst angle name path src) :
    found t st angle name c = .ok (path, src) := by
  unfold found
  cases h with
  | file h => rw [hp] at h ⊢; rw [hc rfl, h]; rfl
  | header h1 h2 =>
    have : (if angle then none else c) = none := by
      cases angle with
      | true => rfl
      | false => rw [hc rfl, ← hp, h1 rfl]; rfl
    rw [this, h2]

/-! ## `#line` and pragmas -/

theorem lineArgs_total {ts : List Tok} {n : Nat} {f : Option String} (h : LineArgs (ts.map Tok.pp) n f) :
    lineArgs ts = .ok (n, f) := by
  generalize hT : ts.map Tok.pp = T at h
  unfold lineArgs
  cases h with
  | number h1 h2 h3 =>
    match ts, hT with
    | [d], hT =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hT
      subst hT
      simp only [show digitsVal 10 d.s.toList = some n from h1]
      rw [ite_eq_right (by omega)]; rfl
  | @name d f n us h1 h2 h3 h4 h5 =>
    match ts, hT with
    | [d, f], hT =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hT
      obtain ⟨rfl, rfl⟩ := hT
      simp only [show digitsVal 10 d.s.toList = some n from h1]
      rw [ite_eq_right (by omega)]
      show (if f.kind = .stringLit then _ else _) = _
      rw [ite_eq_left (show f.kind = .stringLit from h4), show stringUnits f.s.toList = _ from h5]
      rfl

theorem pragmaOk_total {ts : List (Kind × String)} (h : PragmaOk ts) : pragmaOk ts = true := by
  by_cases hs : ts.head? = some (.ident, "STDC")
  · obtain ⟨a, b, rfl, h1, h2⟩ := h hs
    simp only [pragmaOk, Bool.and_eq_true, List.contains_iff_mem]; exact ⟨h1, h2⟩
  · unfold pragmaOk
    split
    · exact absurd rfl hs
    · rfl

theorem dropPragmas_total {T o : List PTok} (h : Pragmas T o) : ∀ {ts : List Tok} {out : Array Tok}, ts.map Tok.pp = T →
    ∃ out', dropPragmas ts out = .ok out' := by
  induction h with
  | nil => intro ts out hT; cases List.map_eq_nil_iff.1 hT; exact ⟨out, by rw [dropPragmas]⟩
  | keep h1 _ ih =>
    intro ts out hT
    obtain ⟨t, ts1, rfl, rfl, hT1⟩ := List.map_eq_cons_iff.1 hT
    unfold dropPragmas
    rw [ite_eq_right (fun h => h1 (by simpa [Tok.isIdent, Tok.pp] using h))]
    exact ih hT1
  | op h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    intro ts out hT
    obtain ⟨t, ts1, rfl, rfl, hT1⟩ := List.map_eq_cons_iff.1 hT
    obtain ⟨l, ts2, rfl, rfl, hT2⟩ := List.map_eq_cons_iff.1 hT1
    obtain ⟨s, ts3, rfl, rfl, hT3⟩ := List.map_eq_cons_iff.1 hT2
    obtain ⟨r, ts4, rfl, rfl, hT4⟩ := List.map_eq_cons_iff.1 hT3
    unfold dropPragmas
    rw [ite_eq_left (by simpa [Tok.isIdent, Tok.pp] using ⟨h1, h2⟩)]
    simp only
    rw [ite_eq_left ⟨(isPunct_iff _ _).2 h3, h4, (isPunct_iff _ _).2 h5⟩, destringize_eq,
      show lex (destringize s.s.toList) = _ from lex_iff.2 h6]
    simp only
    rw [ite_eq_right (by simpa using h7), itemToks_eq, ite_eq_right (by simpa using h8), ite_eq_left (pragmaOk_total h9)]
    exact ih hT4

end safecc.Front.PP
