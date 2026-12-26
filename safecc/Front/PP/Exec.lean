-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Direct

/-!
# The preprocessor does with a file what the standard says

`preprocessAsk_sound`: the tokens that `preprocess` gives are those of the
specification (`safecc.Front.PP.Phase4`, C17 §6.10). `exec` has the form of `Exec`: it calls itself
for the group of an if-section and for an included file, and the proof is an
induction on its fuel.
-/

namespace safecc.Front.PP

open safecc.Front (Item Lexes exec include_ section_ flush control found skipGroup skipRest Ask)

/-! ## Files that are asked for -/

section Ask

variable {α β : Type} (files : String → Option String)

theorem ans_bind : ∀ (x : Ask α) (f : α → Ask β), (x.bind f).ans files = x.ans files >>= fun a => (f a).ans files
  | .done _, _ => rfl
  | .fail _, _ => rfl
  | .need p k, f => ans_bind (k (files p)) f

/-- The result of `x`, and then that of `f`: how `exec` goes on behind an if-section or a file. -/
theorem ans_then (x : Ask α) (f : α → Ask β) : (match x with
      | .done a => f a
      | .fail e => .fail e
      | .need p k => .need p fun c => (k c).bind f : Ask β).ans files =
    x.ans files >>= fun a => (f a).ans files := by
  cases x with
  | done a => rfl
  | fail e => rfl
  | need p k => exact ans_bind files (k (files p)) f

/-- Reading the files gives the result for any function that has the texts that were read. -/
theorem go_ans : ∀ (a : Ask α) (known : List (String × Option String)),
    (∀ p c, known.lookup p = some c → files p = c) →
    (a.go (m := Id) (fun p => files p) known : Id (Except String α)) = a.ans files
  | .done _, _, _ => rfl
  | .fail _, _, _ => rfl
  | .need p k, known, h => by
    unfold Ask.go Ask.ans
    split
    · rename_i c hc
      rw [h p c hc]; exact go_ans (k c) known h
    · exact go_ans (k (files p)) ((p, files p) :: known) (by
        intro q c hq
        simp only [List.lookup_cons] at hq
        split at hq
        · rename_i he; cases hq; rw [eq_of_beq he]
        · exact h q c hq)

end Ask

/-! ## The state -/

/-- The state of the preprocessor, for the specification. -/
def _root_.safecc.Front.St.spec (st : St) : State where
  macros n := (st.env.macros.lookup n).map Macro.def
  path := st.path
  file := st.env.file
  delta := st.env.lineDelta

theorem spec_ctx (st : St) : st.spec.ctx = ctx st.env := rfl

theorem spec_define (st : St) (n : String) (m : Macro) :
    St.spec { st with env := { st.env with macros := (n, m) :: st.env.macros } } = st.spec.set n (some m.def) := by
  unfold St.spec State.set
  congr 1
  funext x
  simp only [List.lookup_cons]
  by_cases h : x = n
  · subst h; simp
  · rw [ite_eq_right h, show (x == n) = false by simpa using h]

theorem lookup_filter (ms : List (String × Macro)) (n x : String) :
    (ms.filter (·.1 != n)).lookup x = if x = n then none else ms.lookup x := by
  induction ms with
  | nil => simp
  | cons a ms ih =>
    obtain ⟨k, m⟩ := a
    by_cases hk : k = n
    · subst hk
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih, List.lookup_cons]
      by_cases hx : x = k
      · simp [hx]
      · rw [show (x == k) = false by simpa using hx]
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, hk, not_false_eq_true, ↓reduceIte, List.lookup_cons, ih]
      by_cases hx : x = k
      · subst hx; simp [hk]
      · rw [show (x == k) = false by simpa using hx]

theorem spec_undef (st : St) (n : String) :
    St.spec { st with env := { st.env with macros := st.env.macros.filter (·.1 != n) } } = st.spec.set n none := by
  unfold St.spec State.set
  congr 1
  funext x
  simp only [lookup_filter]
  split <;> rfl

/-! ## Text lines -/

theorem toksOf_flag : ∀ {O : Text} {w e : Bool} {ts : List Tok}, flag w O = (ts.map ft, e) →
    toksOf O = ts.map Tok.pp
  | [], w, e, ts, h => by
    simp only [flag, Prod.mk.injEq, List.nil_eq, List.map_eq_nil_iff] at h
    rw [h.1]; rfl
  | .ws :: r, w, e, ts, h => toksOf_flag (O := r) h
  | .tok t :: r, w, e, ts, h => by
    cases ts with
    | nil => cases h
    | cons u ts =>
      simp only [flag, List.map_cons, ft, Prod.mk.injEq, List.cons.injEq, FElt.tok.injEq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
      exact congrArg (u.pp :: ·) (toksOf_flag (O := r) (Prod.ext h1 h2))
  | .stop m :: r, w, e, ts, h => by cases ts <;> simp [flag, ft] at h
  | .pm :: r, w, e, ts, h => by cases ts <;> simp [flag, ft] at h
  | .paste :: r, w, e, ts, h => by cases ts <;> simp [flag, ft] at h

/-- Text lines whose tokens are `pend`. -/
def Pending (ts : List SLine) (pend : Array Tok) : Prop :=
  (∀ l ∈ ts, l.kind = .text ∧ l.NoLone ∧ NoVa l.text) ∧ joined ts = text pend.toList

theorem pending_nil : Pending [] #[] := ⟨by simp, rfl⟩

theorem joined_append (a b : List SLine) : joined (a ++ b) = joined a ++ joined b := by simp [joined]

theorem Pending.snoc {ts : List SLine} {pend : Array Tok} (h : Pending ts pend) {s : SLine} {l : Line}
    (hs : SameLine s l) (hk : l.kind = .text) (hq : l.noLone = true) (hv : l.toks.any (·.isIdent "__VA_ARGS__") = false) :
    Pending (ts ++ [s]) (pend ++ l.toks.toArray) := by
  obtain ⟨h1, h2⟩ := h
  have hs' := hs
  obtain ⟨-, -, h3, h4⟩ := hs'
  have hv' : NoVa s.text := by
    rw [h3]; refine noVa_text.1 ?_
    cases h5 : l.toks with
    | nil => rfl
    | cons t r => rw [h5] at hv; simpa [noSpace, Tok.isIdent] using hv
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h1 x hx
    · rw [List.mem_singleton.1 hx]
      exact ⟨by rw [kind_eq hs, hk], (noLone_iff hs).1 hq, hv'⟩
  · rw [joined_append, h2]
    simp only [Array.toList_append, text_append]
    congr 1
    simp only [joined, List.flatMap_cons, List.flatMap_nil, List.append_nil, h3]
    cases h5 : l.toks with
    | nil => rfl
    | cons t r => simp [noSpace, text, h4 t r h5, Tok.pp]

variable {t : Target} {files : String → Option String}

/-- The text lines read last give their tokens, whatever follows them that is no text line. -/
theorem flush_sound {st : St} {pend out out' : Array Tok} {ts : List SLine} {n : Nat} (h : flush st n pend out = .ok out')
    (hp : Pending ts pend) : ∃ o, out'.toList.map Tok.pp = out.toList.map Tok.pp ++ o ∧
      ∀ {rest : List SLine} {st' : State} {o' : List PTok}, (∀ l, rest.head? = some l → l.kind ≠ .text) →
        Exec .safecc t files st.spec rest st' o' → Exec .safecc t files st.spec (ts ++ rest) st' (o ++ o') := by
  obtain ⟨h1, h2⟩ := hp
  -- the tokens and their replacement
  have key : ∃ O o, Repl .safecc st.spec.ctx [] (joined ts) O ∧ Pragmas (toksOf O) o ∧
      out'.toList.map Tok.pp = out.toList.map Tok.pp ++ o := by
    unfold flush at h
    split at h
    · rename_i he
      cases h
      have : pend = #[] := by simpa using he
      subst this
      exact ⟨[], [], by rw [h2]; exact .nil, .nil, by simp⟩
    · split at h
      · cases h
      · rename_i us hu
        obtain ⟨O, e, h3, h4, -⟩ := expandAll_sound hu
        obtain ⟨o, h5, h6⟩ := dropPragmas_sound h
        exact ⟨O, o, by rw [h2]; exact h3, by rw [toksOf_flag h4]; exact h5, h6⟩
  obtain ⟨O, o, h3, h4, h5⟩ := key
  by_cases ht : ts = []
  · subst ht
    have : o = [] := by
      have h0 : O = [] := by
        generalize hj : joined [] = J at h3
        cases h3 with
        | nil => rfl
        | call => simp [joined] at hj
        | _ => cases hj
      subst h0; cases h4; rfl
    subst this
    exact ⟨[], h5, fun _ h => h⟩
  · exact ⟨o, h5, fun hr h => .text ht h1 hr h3 h4 h⟩

/-! ## Directives without tokens -/

theorem check_ok {s : SLine} {l : Line} (hs : SameLine s l) {n : String} {a : List Tok} (h : l.check n a = .ok ()) :
    s.Proper ∧ NoVa (text a) := by
  unfold Line.check at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      exact ⟨proper_ok hs h1, noVa_text.1 (by simpa using h2)⟩

theorem kind_noSpace {l : Line} {n : String} {a : List Tok} (h : l.kind = .named n a) : ∃ b, a = noSpace b := by
  unfold Line.kind at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
    · cases h
  · cases h

theorem noSpace_one {a : List Tok} {x : Tok} (h : noSpace a = [x]) : text (noSpace a) = [.tok x.pp] := by
  cases a with
  | nil => cases h
  | cons y r => cases h; rfl

theorem control_sound {st st1 : St} {s : SLine} {l : Line} (hs : SameLine s l) {n : Nat} (h : control st n l = .ok st1)
    {ls : List SLine} {st' : State} {o : List PTok} (he : Exec .safecc t files st1.spec ls st' o) :
    Exec .safecc t files st.spec (s :: ls) st' o := by
  unfold control at h
  split at h
  · -- `#`
    rename_i hk
    obtain ⟨_, hw, rfl⟩ := map_ok h
    exact .null (by rw [kind_eq hs, hk]) (proper_ok hs hw) he
  · -- `#pragma`
    rename_i a hk
    split at h
    · cases h
    rename_i hw
    split at h
    · rename_i hp; cases h
      obtain ⟨hw1, hw2⟩ := check_ok hs hw
      refine .pragma (kind_named hs hk) hw1 hw2 ?_ he
      have := pragmaOk_sound hp
      rwa [toksOf_text, classed, List.map_map]
    · cases h
  · -- `#define`
    rename_i a hk
    split at h
    · cases h
    rename_i hw
    split at h
    · cases h
    rename_i nm mac hd
    obtain ⟨b, rfl⟩ := kind_noSpace hk
    obtain ⟨h1, h2⟩ := parseDefine_sound hd
    split at h
    · cases h
    rename_i hr
    have ok : (st.spec.macros nm = none ∨ st.spec.macros nm = some mac.def) →
        Exec .safecc t files (st.spec.set nm (some mac.def)) ls st' o →
        Exec .safecc t files st.spec (s :: ls) st' o := fun h3 h4 =>
      .define (kind_named hs hk) (proper_ok hs hw) h1 hr h2 h3 h4
    split at h
    · rename_i old ho
      split at h
      · rename_i heq; cases h; subst heq
        have hm : st.spec.macros nm = some old.def := by simp [St.spec, ho]
        refine ok (.inr hm) ?_
        have : st.spec.set nm (some old.def) = st.spec := by
          unfold State.set
          have : (fun m => if m = nm then some old.def else st.spec.macros m) = st.spec.macros := by
            funext m; split
            · rename_i h; rw [h, hm]
            · rfl
          rw [this]
        rwa [this]
      · cases h
    · rename_i hn; cases h
      rw [spec_define] at he
      exact ok (.inl (by simp [St.spec, hn])) he
  · -- `#undef`
    rename_i a hk
    split at h
    · cases h
    rename_i hc
    obtain ⟨hw, hv⟩ := check_ok hs hc
    obtain ⟨b, rfl⟩ := kind_noSpace hk
    split at h
    · rename_i x hx
      split at h
      · cases h
      rename_i hi
      split at h
      · cases h
      rename_i hr
      cases h
      rw [spec_undef] at he
      have hk' := kind_named hs hk
      rw [noSpace_one hx] at hk' hv
      exact .undef hk' hw (Decidable.not_not.1 hi) hr
        (fun h => hv x.pp (List.mem_singleton_self _) ⟨Decidable.not_not.1 hi, h⟩) he
    · cases h
  · -- `#line`
    rename_i a hk
    split at h
    · cases h
    rename_i hc
    obtain ⟨hw, hv⟩ := check_ok hs hc
    split at h
    · cases h
    rename_i ts hts
    split at h
    · cases h
    rename_i n f hl
    cases h
    obtain ⟨O, e, h1, h2, -⟩ := expandAll_sound hts
    have := Exec.line (χ := .safecc) (t := t) (files := files) (st := st.spec) (kind_named hs hk) hw hv
      h1 (by rw [toksOf_flag h2]; exact lineArgs_sound hl) (ls := ls) (st' := st') (out := o) (by
        rw [hs.2.1]; exact he)
    exact this
  · cases h
  · cases h
  · cases h

theorem holds_sound {st : St} {s : SLine} {l : Line} (hs : SameLine s l) {b : Bool}
    {k : Nat} (h : l.holds t.dataModel st.env k = .ok b) (ho : ∃ n a, l.kind = .named n a ∧ (n = "if" ∨ n = "ifdef" ∨ n = "ifndef")) :
    Cond .safecc t.dataModel st.spec.ctx s b := by
  obtain ⟨n, a, hk, hn⟩ := ho
  unfold Line.holds at h
  rw [hk] at h
  simp only at h
  split at h
  · cases h
  rename_i hc
  obtain ⟨hw, hv⟩ := check_ok hs hc
  have hk' := kind_named hs hk
  split at h
  · rename_i h1; subst h1
    exact .expr hk' hw hv (condValue_sound h).1
  · rename_i h1
    obtain ⟨c, rfl⟩ := kind_noSpace hk
    split at h
    · rename_i x hx
      rw [noSpace_one hx] at hk' hv
      split at h
      · rename_i hi
        have hva : x.pp.s ≠ "__VA_ARGS__" := fun h => hv x.pp (List.mem_singleton_self _) ⟨hi, h⟩
        have hd : st.spec.ctx.defined x.pp.s = st.env.defined x.s := defined_eq st.env x.s
        cases h
        rcases hn with rfl | rfl | rfl
        · exact absurd rfl h1
        · have := Cond.ifdef (χ := .safecc) (dm := t.dataModel) (Γ := st.spec.ctx) hk' hw hi hva
          rw [hd] at this; simpa using this
        · have := Cond.ifndef (χ := .safecc) (dm := t.dataModel) (Γ := st.spec.ctx) hk' hw hi hva
          rw [hd] at this; simpa using this
      · cases h
    · cases h

/-! ## Groups, sections and files -/

theorem Tail.weaken {s : Bool} {tl : List SLine} (h : Tail s tl) : Tail false tl := by
  have bare : ∀ {e : SLine} {n : String} {b : Bool}, e.Bare n b → e.Bare n false := by
    rintro e n b ⟨a, h, -⟩; exact ⟨a, h, by simp⟩
  -- on the length of the rest of the section
  have main : ∀ (n : Nat) {s : Bool} {tl : List SLine}, tl.length < n → Tail s tl → Tail false tl := by
    intro n
    induction n with
    | zero => intro _ _ h; omega
    | succ n ih =>
      intro s tl hn h
      cases h with
      | endif h => exact .endif (bare h)
      | elseGroup h1 h2 h3 => exact .elseGroup (bare h1) h2 (bare h3)
      | elifGroup h1 h2 h3 =>
        exact .elifGroup h1 h2 (ih (by simp only [List.length_append, List.length_cons] at hn; omega) h3)
  exact main _ (Nat.lt_succ_self _) h

theorem all2_nil {α β : Type} {R : α → β → Prop} {as : List α} (h : All2 R as []) : as = [] := by
  cases h; rfl

/-- What `exec` does with `n` steps: `ts` are the text lines read last. -/
def ExecOk (t : Target) (files : String → Option String) (n : Nat) : Prop :=
  ∀ {di dc : Nat} {lines : List Line} {st : St} {pend out : Array Tok} {r : Result},
    (exec t n di dc lines st pend out).ans files = .ok r → ∀ {sls ts : List SLine}, All2 SameLine sls lines →
    Pending ts pend → ∃ g srest o, sls = g ++ srest ∧ All2 SameLine srest r.rest ∧ Group g ∧ Ends srest ∧
      Exec .safecc t files st.spec (ts ++ g) r.st.spec o ∧
      r.out.toList.map Tok.pp = out.toList.map Tok.pp ++ o

/-- What `include_` does with `n` steps. -/
def IncludeOk (t : Target) (files : String → Option String) (n : Nat) : Prop :=
  ∀ {di dc : Nat} {st : St} {angle : Bool} {name : String} {c : Option String} {out : Array Tok} {r : Result},
    (include_ t n di dc st angle name c out).ans files = .ok r →
    (angle = false → c = files (dirOf st.path ++ name)) → ∃ path src inner o,
      Found t files st.spec angle name path src ∧ FileIs src.toList inner ∧
      Exec .safecc t files { st.spec with path, file := path, delta := 0 } inner r.st.spec o ∧
      r.out.toList.map Tok.pp = out.toList.map Tok.pp ++ o

/-- What `section_` does with `n` steps: `sls` are the lines behind one whose condition holds, or does
not. -/
def SectionOk (t : Target) (files : String → Option String) (n : Nat) : Prop :=
  ∀ {di dc : Nat} {b : Bool} {ls : List Line} {st : St} {out : Array Tok} {r : Result},
    (section_ t n di dc (if b then .inl ls else .inr ls) st out).ans files = .ok r → ∀ {sls : List SLine},
    All2 SameLine sls ls → ∃ g tl srest o, sls = g ++ (tl ++ srest) ∧ All2 SameLine srest r.rest ∧ Group g ∧
      Tail false tl ∧ r.out.toList.map Tok.pp = out.toList.map Tok.pp ++ o ∧
      (if b then Tail true tl ∧ Exec .safecc t files st.spec g r.st.spec o
        else Section .safecc t files st.spec tl r.st.spec o)

theorem ex_bind' {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

/-- A processed group and the rest of its section, which is skipped. -/
theorem skip_sound {n : Nat} (ih : ExecOk t files n) {di dc : Nat} {ls : List Line} {st : St} {out : Array Tok}
    {seen : Bool} {r : Result}
    (h : ((exec t n di dc ls st #[] out).bind (Result.skip seen)).ans files = .ok r) {sls : List SLine}
    (hs : All2 SameLine sls ls) : ∃ g tl srest o, sls = g ++ (tl ++ srest) ∧ All2 SameLine srest r.rest ∧
      Group g ∧ TailS true seen tl ∧ r.out.toList.map Tok.pp = out.toList.map Tok.pp ++ o ∧
      Exec .safecc t files st.spec g r.st.spec o := by
  rw [ans_bind] at h
  obtain ⟨r1, h1, h2⟩ := ex_bind'.1 h
  obtain ⟨g, srest, o, rfl, h3, h4, he, h5, h6⟩ := ih h1 hs pending_nil
  unfold Result.skip at h2
  split at h2
  · cases h2
  · rename_i rest hr
    cases h2
    obtain ⟨g2, srest2, rfl, h7, ⟨g3, tl, rfl, h8, h9⟩⟩ := skipRest_sound hr h3
    -- the processed group goes up to the `#elif`, `#else` or `#endif`
    have ht : Ends (tl ++ srest2) := by
      cases seen with
      | false => exact tail_ends h9
      | true =>
        obtain ⟨e, rfl, a, hk, -⟩ := h9
        exact .inr ⟨e, srest2, rfl, closes_of hk (.inr (.inr rfl))⟩
    have := (group_unique .nil h8 he ht (by simp)).1
    subst this
    exact ⟨g, tl, srest2, o, by simp, h7, h4, h9, h6, h5⟩

theorem section_step {n : Nat} (ih1 : ExecOk t files n) (ih2 : SectionOk t files n) :
    SectionOk t files (n + 1) := by
  intro di dc b ls st out r h sls hs
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    unfold section_ at h
    split at h
    · cases h
    obtain ⟨g, tl, srest, o, h1, h2, h3, h4, h5, h6⟩ := skip_sound ih1 h hs
    exact ⟨g, tl, srest, o, h1, h2, h3, Tail.weaken h4, h5, by simpa using ⟨h4, h6⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    unfold section_ at h
    split at h
    · cases h
    · -- the file ends
      simp [unterminated, Ask.ans] at h
    · rename_i l ls' hsk
      obtain ⟨g0, srest, rfl, h1, h2, h3⟩ := skipGroup_sound hsk hs (by simp)
      cases h1 with
      | @cons s _ sls _ hl hls =>
      have hcl : s.Closes := by
        rcases h3 with h3 | ⟨c, r, h3, hc⟩
        · cases h3
        · cases h3; exact hc
      split at h
      · -- `#elif`
        rename_i a hk
        split at h
        · cases h
        rename_i hck
        obtain ⟨hw, hv⟩ := check_ok hl hck
        split at h
        · cases h
        rename_i b hb
        have hc := (condValue_sound hb).1
        obtain ⟨g, tl, srest, o, rfl, h4, h5, h6, h7, h8⟩ := ih2 h hls
        refine ⟨g0, s :: g ++ tl, srest, o, by simp, h4, h2, .elifGroup (kind_named hl hk) h5 h6, h7, ?_⟩
        cases b with
        | true =>
          simp only [↓reduceIte] at h8
          exact .elifTrue (kind_named hl hk) hw hv hc h5 h8.1 h8.2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h8
          exact .elifFalse (kind_named hl hk) hw hv hc h5 h8
      · -- `#else`
        rename_i a hk
        split at h
        · cases h
        rename_i hb
        split at h
        · cases h
        obtain ⟨g, tl, srest, o, rfl, h4, h5, ⟨e, rfl, h6⟩, h7, h8⟩ := skip_sound ih1 h hls
        have hbr := bare_sound hl hk hb true
        exact ⟨g0, s :: g ++ [e], srest, o, by simp, h4, h2, Tail.weaken (.elseGroup hbr h5 h6), h7,
          .elseGroup hbr h5 h6 h8⟩
      · -- `#endif`
        rename_i hne1 hne2
        split at h
        · cases h
        rename_i hb
        cases h
        obtain ⟨m, hk, -⟩ := bare_ok hb
        have hm : m = "endif" := by
          obtain ⟨m', a', h4, h5⟩ := hcl
          rw [kind_named hl hk] at h4; cases h4
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
          rcases h5 with rfl | rfl | rfl
          · exact absurd hk (hne1 _)
          · exact absurd hk (hne2 _)
          · rfl
        subst hm
        have hbr := bare_sound hl hk hb true
        exact ⟨g0, [s], sls, [], by simp, hls, h2, Tail.weaken (.endif hbr), by simp, .endif hbr⟩

theorem include_step {n : Nat} (ih : ExecOk t files n) : IncludeOk t files (n + 1) := by
  intro di dc st angle name c out r h hc
  unfold include_ at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i path src hf
  split at h
  · cases h
  rename_i lines hl
  obtain ⟨inner, h1, h2⟩ := fileLines_sound hl
  rw [ans_bind] at h
  obtain ⟨r1, h3, h4⟩ := ex_bind'.1 h
  obtain ⟨g, srest, o, rfl, h5, -, -, h6, h7⟩ := ih h3 h2 pending_nil
  unfold Result.atEnd at h4
  split at h4
  · rename_i hr
    cases h4
    rw [hr] at h5
    cases all2_nil h5
    exact ⟨path, src, g, o, found_sound rfl hc hf, by simpa using h1, h6, h7⟩
  · cases h4

theorem exec_step {n : Nat} (ih : ExecOk t files n) (ihI : IncludeOk t files n) (ihS : SectionOk t files n) :
    ExecOk t files (n + 1) := by
  intro di dc lines st pend out r h sls ts hs hp
  unfold exec at h
  split at h
  · -- the end of the file
    cases all2_nil hs
    split at h
    · cases h
    rename_i out' hf
    cases h
    obtain ⟨o, h1, h2⟩ := flush_sound (t := t) (files := files) hf hp
    exact ⟨[], [], o, rfl, .nil, .nil, .inl rfl, by simpa using h2 (by simp) .nil, h1⟩
  · rename_i l ls
    cases hs with
    | @cons s _ sls _ hl hls =>
    -- a directive that is no part of an if-section, and what follows it
    have one : ∀ {out' : Array Tok} {st1 : St} {o0 : List PTok}, s.kind ≠ .text → ¬ s.Opens → ¬ s.Closes →
        flush st n pend out = .ok out' → (∀ {ls : List SLine} {st' : State} {o : List PTok},
          Exec .safecc t files st1.spec ls st' o → Exec .safecc t files st.spec (s :: ls) st' (o0 ++ o)) →
        ∀ {out1 : Array Tok}, out1.toList.map Tok.pp = out'.toList.map Tok.pp ++ o0 →
        (exec t n di dc ls st1 #[] out1).ans files = .ok r →
        ∃ g srest o, s :: sls = g ++ srest ∧ All2 SameLine srest r.rest ∧ Group g ∧ Ends srest ∧
          Exec .safecc t files st.spec (ts ++ g) r.st.spec o ∧
          r.out.toList.map Tok.pp = out.toList.map Tok.pp ++ o := by
      intro out' st1 o0 hk hno hnc hf hstep out1 ho h
      obtain ⟨g, srest, o, rfl, h1, h2, h3, h4, h5⟩ := ih h hls pending_nil
      obtain ⟨o', h6, h7⟩ := flush_sound (t := t) (files := files) hf hp
      refine ⟨s :: g, srest, o' ++ (o0 ++ o), rfl, h1, .line hno hnc h2, h3, h7 ?_ (hstep h4), ?_⟩
      · rintro _ h; cases h; exact hk
      · rw [h5, ho, h6]; simp
    split at h
    · -- a text line
      rename_i hk
      split at h
      · cases h
      rename_i hq
      split at h
      · cases h
      rename_i hv
      obtain ⟨g, srest, o, rfl, h1, h2, h3, h4, h5⟩ := ih h hls (hp.snoc hl hk (by simpa using hq) (by simpa using hv))
      have hkt : s.kind = .text := by rw [kind_eq hl, hk]
      refine ⟨s :: g, srest, o, rfl, h1, .line ?_ ?_ h2, h3, by simpa using h4, h5⟩
      · rintro ⟨_, _, h, -⟩; rw [hkt] at h; cases h
      · rintro ⟨_, _, h, -⟩; rw [hkt] at h; cases h
    · -- `#include`
      rename_i a hk
      have hkn := kind_named hl hk
      have hno : ¬ s.Opens := by
        rintro ⟨_, _, h, hm⟩; rw [hkn] at h; cases h; exact absurd hm (by decide)
      have hnc : ¬ s.Closes := by
        rintro ⟨_, _, h, hm⟩; rw [hkn] at h; cases h; exact absurd hm (by decide)
      split at h
      · cases h
      · cases h
      · cases h
      rename_i out' angle name hf hck hin
      obtain ⟨hw, hv⟩ := check_ok hl hck
      -- the file, and the lines behind the directive
      have go : ∀ {c : Option String}, (angle = false → c = files (dirOf st.path ++ name)) →
          ((include_ t n di dc st angle name c out').ans files >>= fun r1 =>
            (exec t n di dc ls (r1.back st) #[] r1.out).ans files) = .ok r →
          ∃ g srest o, s :: sls = g ++ srest ∧ All2 SameLine srest r.rest ∧ Group g ∧ Ends srest ∧
            Exec .safecc t files st.spec (ts ++ g) r.st.spec o ∧
            r.out.toList.map Tok.pp = out.toList.map Tok.pp ++ o := by
        intro c hc h
        obtain ⟨r1, h1, h2⟩ := ex_bind'.1 h
        obtain ⟨path, src, inner, o0, h3, h4, h5, h6⟩ := ihI h1 hc
        refine one (o0 := o0) (by rw [hkn]; simp) hno hnc hf (fun he => ?_) h6 h2
        exact .incl hkn hw hv (includeName_sound hl hin)
          (by simpa using h3) h4 h5 he
      split at h
      · rename_i ha
        refine go (c := none) (by simp [ha]) ?_
        rw [← ans_then]
        generalize include_ t n di dc st angle name none out' = x at h ⊢
        cases x <;> exact h
      · rename_i ha
        refine go (fun _ => rfl) ?_
        rw [← ans_bind]; exact h
    · rename_i hnt hni
      split at h
      · cases h
      rename_i out' hf
      have hkt : s.kind ≠ .text := by
        rw [kind_eq hl]
        cases hk : l.kind with
        | text => exact absurd hk hnt
        | _ => simp
      have hc := cond_iff hl
      split at h <;> rename_i hd <;> rw [hd] at hc <;> try simp only at hc
      · -- a directive without tokens
        split at h
        · cases h
        rename_i st1 hct
        exact one (o0 := []) hkt hc.1 hc.2 hf (fun he => by simpa using control_sound hl hct he) (by simp) h
      · -- an if-section
        obtain ⟨hop, -, hnm⟩ := hc
        split at h
        · cases h
        rename_i b hb
        have hcd := holds_sound (t := t) hl hb hnm
        have h0 : ((section_ t n di dc (if b then .inl ls else .inr ls) st out').ans files >>= fun r =>
            (exec t n di dc r.rest r.st #[] r.out).ans files) = .ok r := by
          rw [← ans_then]
          generalize section_ t n di dc (if b then .inl ls else .inr ls) st out' = x at h ⊢
          cases x <;> exact h
        obtain ⟨r1, h1, h2⟩ := ex_bind'.1 h0
        obtain ⟨g, tl, srest, o, rfl, h3, h4, h5, h6, h7⟩ := ihS h1 hls
        obtain ⟨g2, srest2, o2, rfl, h8, h9, h10, h11, h12⟩ := ih h2 h3 pending_nil
        obtain ⟨o', h13, h14⟩ := flush_sound (t := t) (files := files) hf hp
        have key : Exec .safecc t files st.spec (s :: g ++ tl ++ g2) r.st.spec (o ++ o2) := by
          cases b with
          | true =>
            simp only [↓reduceIte] at h7
            exact .ifTrue hcd h4 h7.1 h7.2 h11
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h7
            exact .ifFalse hcd h4 h7 h11
        refine ⟨s :: g ++ tl ++ g2, srest2, o' ++ (o ++ o2), by simp, h8, .ifSection hop h4 h5 h9, h10,
          h14 ?_ key, ?_⟩
        · rintro _ h; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
          rw [← h]; exact hkt
        · rw [h12, h6, h13]; simp
      · -- the end of the group
        rename_i cd hne
        have hcl : s.Closes := by
          cases cd with
          | opens => exact absurd rfl hne
          | elif => obtain ⟨a, hk⟩ := hc; exact closes_of (kind_named hl hk) (by simp)
          | «else» => obtain ⟨a, hk⟩ := hc; exact closes_of (kind_named hl hk) (by simp)
          | endif => obtain ⟨a, hk⟩ := hc; exact closes_of (kind_named hl hk) (by simp)
        cases h
        obtain ⟨o', h13, h14⟩ := flush_sound (t := t) (files := files) hf hp
        exact ⟨[], s :: sls, o', rfl, .cons hl hls, .nil, .inr ⟨s, sls, rfl, hcl⟩,
          by simpa using h14 (by simp) .nil, h13⟩

theorem execOk (t : Target) (files : String → Option String) : ∀ n,
    ExecOk t files n ∧ IncludeOk t files n ∧ SectionOk t files n
  | 0 => ⟨fun h => by simp [exec, Ask.ans] at h, fun h => by simp [include_, Ask.ans] at h,
      fun h => by simp [section_, Ask.ans] at h⟩
  | n + 1 =>
    have ih := execOk t files n
    ⟨exec_step ih.1 ih.2.1 ih.2.2, include_step ih.1, section_step ih.1 ih.2.2⟩

theorem preprocessAsk_sound {path src : String} {out : Array Tok}
    (h : (preprocessAsk t path src).ans files = .ok out) :
    Phase4 .safecc t files path src (out.toList.map Tok.pp) := by
  unfold preprocessAsk at h
  split at h
  · cases h
  rename_i lines hl
  obtain ⟨sls, h1, h2⟩ := fileLines_sound hl
  rw [ans_bind, ans_bind] at h
  obtain ⟨r, h3, h4⟩ := ex_bind'.1 h
  obtain ⟨r1, h5, h6⟩ := ex_bind'.1 h3
  cases h4
  obtain ⟨g, srest, o, rfl, h7, -, -, h8, h9⟩ := (execOk t files _).1 h5 h2 pending_nil
  unfold Result.atEnd at h6
  split at h6
  · rename_i hr
    cases h6
    rw [hr] at h7
    cases all2_nil h7
    refine ⟨g, r.st.spec, by simpa using h1, ?_⟩
    rw [h9]
    exact h8
  · cases h6

end safecc.Front.PP
