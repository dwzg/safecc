-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.GroupTotal

/-!
# The preprocessor takes every file with a meaning

`preprocess_complete`: if the specification gives a file tokens (`safecc.Front.PP.Phase4`, C17 §6.10), then
`preprocess` gives them, or it names one of its limits (`safecc.Front.limits`). With `preprocess_sound`, it succeeds if and
only if the file has a meaning and no limit is in the way (`preprocess_iff`).

The proof is an induction on the steps, like that of `preprocessAsk_sound`: where they are used up, the message is that
of a limit.
-/

namespace safecc.Front.PP

open safecc.Front (Item Lexes exec include_ section_ flush control found skipGroup skipRest Ask limits stepLimit
  includeLimit groupLimit predefined reserved noSpace)

variable {t : Target} {files : String → Option String}

/-! ## Results or a limit -/

/-- The result has the property `P`, or there is none for a limit. -/
def Got {α : Type} (P : α → Prop) (x : Except String α) : Prop := (∃ a, x = .ok a ∧ P a) ∨ ∃ e ∈ limits, x = .error e

theorem Got.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : Except String α} {f : α → Except String β}
    (h : Got P x) (hf : ∀ a, P a → Got Q (f a)) : Got Q (x >>= f) := by
  rcases h with ⟨a, rfl, h⟩ | ⟨e, he, rfl⟩
  · exact hf a h
  · exact .inr ⟨e, he, rfl⟩

theorem Got.steps {α : Type} {P : α → Prop} : Got P (.error stepLimit) := .inr ⟨_, by simp [limits], rfl⟩

theorem Got.imp {α : Type} {P Q : α → Prop} {x : Except String α} (h : Got P x) (hi : ∀ a, P a → Q a) : Got Q x := by
  rcases h with ⟨a, rfl, h⟩ | h
  · exact .inl ⟨a, rfl, hi a h⟩
  · exact .inr h

/-- What the specification does not say of the macros. -/
def StOk (st : St) : Prop := ∀ s m, st.env.macros.lookup s = some m → MacroOk m

theorem StOk.params {st : St} (h : StOk st) : ParamsOk st.env := fun s m hm ps hp => (h s m hm).2.2 ps hp

/-! ## Text lines -/

theorem flush_total {st : St} {pend out : Array Tok} {ts rest : List SLine} {st' : State} {o : List PTok} {n : Nat}
    (hst : StOk st) (hp : Pending ts pend) (hr : ∀ l, rest.head? = some l → l.kind ≠ .text)
    (h : Exec .safecc t files st.spec (ts ++ rest) st' o) :
    Got (fun _ => ∃ o', Exec .safecc t files st.spec rest st' o') (flush st n pend out) := by
  obtain ⟨h1, h2⟩ := hp
  unfold flush
  by_cases ht : ts = []
  · subst ht
    have : pend.isEmpty = true := by simpa using text_nil (h2.symm.trans rfl)
    rw [ite_eq_left this]
    exact .inl ⟨out, rfl, o, h⟩
  · obtain ⟨O, o1, o2, rfl, h3, h4, h5⟩ := exec_text_inv ht h1 hr h
    split
    · exact .inl ⟨out, rfl, o2, h5⟩
    · rw [h2] at h3
      rcases expandAll_total (n := n) hst.params h3 with ⟨us, h6⟩ | h6
      · rw [h6]
        obtain ⟨O', e, h7, h8, -⟩ := expandAll_sound h6
        cases repl_unique h3 h7
        rw [toksOf_flag h8] at h4
        obtain ⟨out', h9⟩ := dropPragmas_total (out := out) h4 rfl
        exact .inl ⟨out', h9, o2, h5⟩
      · rw [h6]; exact .steps

/-- A text line of a group that is processed. -/
theorem text_line {st st' : State} {χ : Choices} {s : SLine} {b : List SLine} {o : List PTok} (hs : s.kind = .text) :
    ∀ {a : List SLine}, (∀ l ∈ a, l.kind = .text) → Exec χ t files st (a ++ s :: b) st' o → s.NoLone ∧ NoVa s.text := by
  intro a ha h
  have hx : ∀ {x : SLine} {r : List SLine}, a ++ s :: b = x :: r → x.kind = .text := by
    intro x r he
    cases a with
    | nil => cases he; exact hs
    | cons y a => cases he; exact ha _ (List.mem_cons_self ..)
  generalize hT : a ++ s :: b = T at h hx
  cases h with
  | nil => simp at hT
  | @text _ _ ts rest _ _ _ h1 h2 h3 =>
    refine (h2 s ?_).2
    rcases List.append_eq_append_iff.1 hT with ⟨z, rfl, h4⟩ | ⟨z, rfl, h4⟩
    · cases z with
      | nil => exact absurd hs (h3 s (by simpa using congrArg List.head? h4.symm))
      | cons y z => cases h4; simp
    · cases z with
      | nil => exact absurd hs (h3 s (by simpa using congrArg List.head? h4))
      | cons y z =>
        have := h3 y (by rw [h4]; rfl)
        exact absurd (ha y (by simp)) this
  | null h1 | pragma h1 | define h1 | undef h1 | line h1 | incl h1 => rw [hx rfl] at h1; cases h1
  | ifTrue h1 | ifFalse h1 => obtain ⟨_, _, h2, -⟩ := cond_opens h1; rw [hx rfl] at h2; cases h2

/-! ## Directives without tokens -/

theorem line_args {s : SLine} {l : Line} (h : LineFor s l) {n : String} {b : List Tok} (hk : l.kind = .named n b) :
    ∀ t ∈ b, t.bol = false := by
  obtain ⟨-, h⟩ := h
  unfold LineOk at h
  unfold Line.kind at hk
  split at hk
  · rename_i x r hr
    rw [hr] at h
    split at hk
    · split at hk
      · cases hk
      · rename_i d a
        split at hk
        · cases hk
          intro t ht
          cases a with
          | nil => cases ht
          | cons u a =>
            rcases List.mem_cons.1 ht with rfl | ht
            · exact (h u (by simp)).1
            · exact (h t (by simp [ht])).1
        · cases hk
    · cases hk
  · cases hk

theorem set_same {st : State} {n : String} {d : Def} (h : st.macros n = some d) : st.set n (some d) = st := by
  unfold State.set
  have : (fun m => if m = n then some d else st.macros m) = st.macros := by
    funext m; split
    · rename_i h1; rw [h1, h]
    · rfl
  rw [this]

theorem one_tok {b : List Tok} {x : PTok} (h : [Elt.tok x] = text b) : ∃ u, b = [u] ∧ u.pp = x := by
  obtain ⟨u, r, rfl, -, h1, h2⟩ := text_tok h.symm
  cases text_nil h2; exact ⟨u, rfl, h1⟩

/-- A directive that is executed, but for `#include`. -/
theorem control_total {st : St} {s : SLine} {l : Line} (hs : LineFor s l) (hst : StOk st) {ls : List SLine} {st' : State}
    {o : List PTok} {n : Nat} (h : Exec .safecc t files st.spec (s :: ls) st' o) (h1 : s.kind ≠ .text) (h2 : ¬ s.Opens)
    (h3 : ∀ a, s.kind ≠ .named "include" a) :
    Got (fun st1 => StOk st1 ∧ ∃ o', Exec .safecc t files st1.spec ls st' o') (control st n l) := by
  generalize hT : s :: ls = T at h
  cases h with
  | nil => cases hT
  | @text _ _ ts _ _ _ _ h4 h5 =>
    cases ts with
    | nil => exact absurd rfl h4
    | cons x ts =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact absurd (h5 x (List.mem_cons_self ..)).1 (hT.1 ▸ h1)
  | incl hk => cases hT; exact absurd hk (h3 _)
  | ifTrue hc | ifFalse hc =>
    simp only [List.cons_append, List.cons.injEq] at hT
    exact absurd (cond_opens hc) (hT.1 ▸ h2)
  | null hk hp h =>
    cases hT
    have hl : l.kind = .null := by
      have := kind_eq hs.1
      rw [hk] at this
      cases h : l.kind <;> rw [h] at this <;> first | rfl | cases this
    have : control st n l = .ok st := by
      unfold control; rw [hl]
      show (l.proper "").map _ = _
      rw [proper_total hs.1 hp]; rfl
    exact .inl ⟨st, this, hst, _, h⟩
  | pragma hk hp hv ho h =>
    cases hT
    obtain ⟨b, hl, rfl⟩ := kind_back hs.1 hk
    have : control st n l = .ok st := by
      unfold control; rw [hl]
      show (match l.check "pragma" b with | .error e => .error e | .ok () => if _ then _ else _ : Except String St) = _
      rw [check_total hs.1 hp hv]
      refine ite_eq_left (pragmaOk_total ?_)
      rwa [toksOf_text, classed, List.map_map] at ho
    exact .inl ⟨st, this, hst, _, h⟩
  | @define _ _ _ _ nm d _ _ hk hp hd hr hv hm h =>
    cases hT
    obtain ⟨b, hl, rfl⟩ := kind_back hs.1 hk
    have hb := line_args hs hl
    obtain ⟨c, rfl⟩ := kind_noSpace hl
    obtain ⟨m, h4⟩ := parseDefine_total hd (fun h => hr (h ▸ by decide)) hv
    have h5 := parseDefine_ok hb h4
    cases (defines_unique hd (parseDefine_sound h4).1).2
    have h6 : control st n l = (match st.env.macros.lookup nm with
        | some old => if old = m then .ok st else .error s!"preprocess: {nm} redefined differently (C17 6.10.3p2)"
        | none => .ok { st with env := { st.env with macros := (nm, m) :: st.env.macros } } : Except String St) := by
      unfold control; rw [hl]
      show (match l.proper "define" with | .error e => .error e | .ok () => _ : Except String St) = _
      rw [proper_total hs.1 hp]
      show (match parseDefine (noSpace c) with | .error e => .error e | .ok (nm, mac) => _ : Except String St) = _
      rw [h4]
      exact ite_eq_right hr
    rw [h6]
    cases h7 : st.env.macros.lookup nm with
    | some old =>
      have h8 : st.spec.macros nm = some old.def := by simp [St.spec, h7]
      have h9 : old.def = m.def := by
        rcases hm with hm | hm
        · rw [h8] at hm; cases hm
        · rw [h8] at hm; exact Option.some.inj hm
      cases macro_inj (hst _ _ h7) h5 h9
      rw [set_same h8] at h
      exact .inl ⟨st, ite_eq_left rfl, hst, _, h⟩
    | none =>
      rw [← spec_define] at h
      refine .inl ⟨_, rfl, fun x m' hx => ?_, _, h⟩
      simp only [List.lookup_cons] at hx
      split at hx
      · cases hx; exact h5
      · exact hst x m' hx
  | @undef _ _ _ x _ _ hk hp hi hr hv h =>
    cases hT
    obtain ⟨b, hl, hb⟩ := kind_back hs.1 hk
    obtain ⟨u, rfl, rfl⟩ := one_tok hb
    have : control st n l = .ok { st with env := { st.env with macros := st.env.macros.filter (·.1 != u.s) } } := by
      unfold control; rw [hl]
      show (match l.check "undef" [u] with | .error e => .error e | .ok () => _ : Except String St) = _
      rw [check_total hs.1 hp (by rw [← hb]; intro y hy; cases List.mem_singleton.1 hy; exact fun h => hv h.2)]
      show (if u.kind ≠ .ident then _ else if u.s ∈ reserved then _ else _) = _
      rw [ite_eq_right (show ¬ u.kind ≠ .ident from fun h => h hi), ite_eq_right (show u.s ∉ reserved from hr)]
    rw [show st.spec.set u.pp.s none = _ from (spec_undef st u.s).symm] at h
    refine .inl ⟨_, this, fun x m' hx => ?_, _, h⟩
    simp only [lookup_filter] at hx
    split at hx
    · cases hx
    · exact hst x m' hx
  | @line _ _ _ _ O k f _ _ hk hp hv hr ha h =>
    cases hT
    obtain ⟨b, hl, rfl⟩ := kind_back hs.1 hk
    have h6 : control st n l = (match expandAll st.env n b with
        | .error e => .error e
        | .ok ts => match lineArgs ts with
          | .error e => .error e
          | .ok (k, file) => .ok { st with env := { st.env with
              lineDelta := (k : Int) - l.next, file := file.getD st.env.file } } : Except String St) := by
      unfold control; rw [hl]
      show (match l.check "line" b with | .error e => .error e | .ok () => _ : Except String St) = _
      rw [check_total hs.1 hp hv]; rfl
    rw [h6]
    rcases expandAll_total (n := n) hst.params hr with ⟨us, h7⟩ | h7
    · rw [h7]
      obtain ⟨O', e, h8, h9, -⟩ := expandAll_sound h7
      cases repl_unique hr h8
      rw [toksOf_flag h9] at ha
      simp only [lineArgs_total ha]
      refine .inl ⟨_, rfl, hst, o, ?_⟩
      rw [hs.1.2.1] at h
      exact h
    · rw [h7]; exact .steps

theorem holds_total {st : St} (hst : StOk st) {s : SLine} {l : Line} (hs : LineFor s l) {b : Bool} {n : Nat}
    (h : Cond .safecc t.dataModel st.spec.ctx s b) : Got (· = b) (l.holds t.dataModel st.env n) := by
  have one : ∀ {d : String} {x : PTok}, d = "ifdef" ∨ d = "ifndef" → s.kind = .named d [.tok x] → s.Proper → x.kind = .ident →
      x.s ≠ "__VA_ARGS__" → l.holds t.dataModel st.env n = .ok (st.spec.ctx.defined x.s == (d == "ifdef")) := by
    intro d x hd hk hp hi hv
    obtain ⟨b, hl, hb⟩ := kind_back hs.1 hk
    obtain ⟨u, rfl, rfl⟩ := one_tok hb
    unfold Line.holds; rw [hl]
    simp only
    rw [check_total hs.1 hp (by rw [← hb]; intro y hy; cases List.mem_singleton.1 hy; exact fun h => hv h.2)]
    simp only
    rw [ite_eq_right (by rcases hd with rfl | rfl <;> decide), ite_eq_left (show u.kind = .ident from hi)]
    rw [spec_ctx, defined_eq]; rfl
  cases h with
  | expr hk hp hv hc =>
    obtain ⟨a, hl, rfl⟩ := kind_back hs.1 hk
    have : l.holds t.dataModel st.env n = condValue t.dataModel st.env n a := by
      unfold Line.holds; rw [hl]
      simp only
      rw [check_total hs.1 hp hv]; rfl
    rw [this]
    rcases condValue_total (n := n) hst.params hc with ⟨b', h1⟩ | h1
    · exact .inl ⟨b', h1, ((condValue_sound h1).2 _ hc).symm⟩
    · rw [h1]; exact .steps
  | ifdef hk hp hi hv => exact .inl ⟨_, one (.inl rfl) hk hp hi hv, by simp⟩
  | ifndef hk hp hi hv => exact .inl ⟨_, one (.inr rfl) hk hp hi hv, by simp⟩

/-! ## Groups, sections and files -/

/-- The parts of an if-section at the beginning of some lines. -/
theorem if_parts {χ : Choices} {st st' : State} {i : SLine} {r : List SLine} {o : List PTok} (hi : i.Opens)
    (h : Exec χ t files st (i :: r) st' o) : ∃ b g tl ls st1 o1 o2, r = g ++ (tl ++ ls) ∧ Cond χ t.dataModel st.ctx i b ∧
      Group g ∧ Tail false tl ∧ (if b then Tail true tl ∧ Exec χ t files st g st1 o1 else Section χ t files st tl st1 o1) ∧
      Exec χ t files st1 ls st' o2 := by
  obtain ⟨n, a, hk, hn⟩ := hi
  have no : ∀ {m : String} {a' : Text}, i.kind = .named m a' → m ∉ ["if", "ifdef", "ifndef"] → False := by
    intro m a' h1 h2; rw [hk] at h1; cases h1; exact h2 hn
  generalize hT : i :: r = T at h
  cases h with
  | nil => cases hT
  | @text _ _ ts _ _ _ _ h3 h4 =>
    cases ts with
    | nil => exact absurd rfl h3
    | cons x ts =>
      simp only [List.cons_append, List.cons.injEq] at hT
      have := (h4 x (List.mem_cons_self ..)).1
      rw [← hT.1, hk] at this; cases this
  | null h3 => cases hT; rw [hk] at h3; cases h3
  | pragma h3 | define h3 | undef h3 | line h3 | incl h3 => cases hT; exact (no h3 (by decide)).elim
  | ifTrue h1 h2 h3 h4 h5 =>
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨true, _, _, _, _, _, _, rfl, h1, h2, Tail.weaken h3, by simpa using ⟨h3, h4⟩, h5⟩
  | ifFalse h1 h2 h3 h4 =>
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨false, _, _, _, _, _, _, rfl, h1, h2, section_tail h3, by simpa using h3, h4⟩

/-- What comes out where the specification leaves the lines `srest` and the state `st'`. -/
def Out (srest : List SLine) (st' : State) (r : Result) : Prop :=
  All2 LineFor srest r.rest ∧ StOk r.st ∧ r.st.spec = st'

/-- `exec` with `n` steps, where the specification has a result for the lines up to the end of the group. -/
def ExecFine (t : Target) (files : String → Option String) (n : Nat) : Prop :=
  ∀ {di dc : Nat} {lines : List Line} {st : St} {pend out : Array Tok} {g srest ts : List SLine} {st' : State}
    {o : List PTok}, All2 LineFor (g ++ srest) lines → Ends srest → Pending ts pend → StOk st →
    Exec .safecc t files st.spec (ts ++ g) st' o → Got (Out srest st') ((exec t n di dc lines st pend out).ans files)

def IncludeFine (t : Target) (files : String → Option String) (n : Nat) : Prop :=
  ∀ {di dc : Nat} {st : St} {angle : Bool} {name path src : String} {c : Option String} {out : Array Tok}
    {inner : List SLine} {st1 : State} {o : List PTok},
    (angle = false → c = files (dirOf st.path ++ name)) → StOk st → Found t files st.spec angle name path src →
    FileIs src.toList inner → Exec .safecc t files { st.spec with path, file := path, delta := 0 } inner st1 o →
    Got (fun r => StOk r.st ∧ r.st.spec = st1) ((include_ t n di dc st angle name c out).ans files)

def SectionFine (t : Target) (files : String → Option String) (n : Nat) : Prop :=
  ∀ {di dc : Nat} {b : Bool} {ls : List Line} {st : St} {out : Array Tok} {g tl srest : List SLine} {st' : State}
    {o : List PTok}, All2 LineFor (g ++ (tl ++ srest)) ls → StOk st → Group g →
    (if b then Tail true tl ∧ Exec .safecc t files st.spec g st' o else Section .safecc t files st.spec tl st' o) →
    Got (Out srest st') ((section_ t n di dc (if b then .inl ls else .inr ls) st out).ans files)

/-- A processed group and the rest of its section, which is skipped. -/
theorem skip_total {n : Nat} (ih : ExecFine t files n) {di dc : Nat} {ls : List Line} {st : St} {out : Array Tok}
    {seen : Bool} {g tl srest : List SLine} {st' : State} {o : List PTok} (hs : All2 LineFor (g ++ (tl ++ srest)) ls)
    (hst : StOk st) (ht : TailS true seen tl) (h : Exec .safecc t files st.spec g st' o) :
    Got (Out srest st') (((exec t n di dc ls st #[] out).bind (Result.skip seen)).ans files) := by
  have he : Ends (tl ++ srest) := by
    cases seen with
    | false => exact tail_ends (show Tail true tl from ht)
    | true =>
      obtain ⟨e, rfl, a, hk, -⟩ := ht
      exact .inr ⟨e, srest, rfl, closes_of hk (.inr (.inr rfl))⟩
  rw [ans_bind]
  refine (ih hs he pending_nil hst h).bind fun r ⟨h1, h2, h3⟩ => ?_
  obtain ⟨rest, h4, h5⟩ := skipRest_total h1 ⟨[], tl, rfl, (show Rem [] [] from Group.nil), ht⟩
  unfold Result.skip
  rw [h4]
  exact .inl ⟨_, rfl, h5, h2, h3⟩

theorem sectionFine_step {n : Nat} (ih1 : ExecFine t files n) (ih2 : SectionFine t files n) :
    SectionFine t files (n + 1) := by
  intro di dc b ls st out g tl srest st' o hs hst hg h
  cases b with
  | true =>
    simp only [↓reduceIte] at h ⊢
    unfold section_
    split
    · exact .inr ⟨_, by simp [limits], rfl⟩
    · exact skip_total ih1 hs hst (seen := false) h.1 h.2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    unfold section_
    obtain ⟨rest, h1, h2⟩ := skipGroup_total (stk := []) hs hg (tail_ends (section_tail h))
    rw [h1]
    cases h with
    | endif hb =>
      cases h2 with
      | @cons _ l _ ls hl hls =>
        obtain ⟨a, hk, -⟩ := id hb
        obtain ⟨b, hk', -⟩ := kind_back hl.1 hk
        simp only [hk']
        rw [bare_total hl.1 hb]
        exact .inl ⟨_, rfl, by simpa using hls, hst, rfl⟩
    | elseGroup hb hg' hf h =>
      cases h2 with
      | @cons _ l _ ls hl hls =>
        obtain ⟨a, hk, -⟩ := id hb
        obtain ⟨b, hk', -⟩ := kind_back hl.1 hk
        simp only [hk']
        rw [bare_total hl.1 hb]
        simp only
        split
        · exact .inr ⟨_, by simp [limits], rfl⟩
        · exact skip_total ih1 (seen := true) (by simpa using hls) hst ⟨_, rfl, hf⟩ h
    | elifTrue hk hp hv hc hg' ht h =>
      cases h2 with
      | @cons _ l _ ls hl hls =>
        obtain ⟨b, hk', rfl⟩ := kind_back hl.1 hk
        simp only [hk']
        rw [check_total hl.1 hp hv]
        simp only
        rcases condValue_total (n := n) hst.params hc with ⟨b', h3⟩ | h3
        · cases (condValue_sound h3).2 _ hc
          rw [h3]
          exact ih2 (b := true) (by simpa using hls) hst hg' (by simpa using ⟨ht, h⟩)
        · rw [h3]; exact .steps
    | elifFalse hk hp hv hc hg' h =>
      cases h2 with
      | @cons _ l _ ls hl hls =>
        obtain ⟨b, hk', rfl⟩ := kind_back hl.1 hk
        simp only [hk']
        rw [check_total hl.1 hp hv]
        simp only
        rcases condValue_total (n := n) hst.params hc with ⟨b', h3⟩ | h3
        · cases (condValue_sound h3).2 _ hc
          rw [h3]
          exact ih2 (b := false) (by simpa using hls) hst hg' (by simpa using h)
        · rw [h3]; exact .steps

theorem includeFine_step {n : Nat} (ih : ExecFine t files n) : IncludeFine t files (n + 1) := by
  intro di dc st angle name path src c out inner st1 o hc hst hf hi h
  unfold include_
  split
  · exact .inr ⟨_, by simp [limits], rfl⟩
  rw [found_total rfl hc hf]
  obtain ⟨lines, h1, h2⟩ := fileLines_total hi
  simp only [h1]
  rw [ans_bind]
  refine (ih (g := inner) (srest := []) (ts := []) (by simpa using h2) (.inl rfl) pending_nil (by exact hst) h).bind
    fun r ⟨h3, h4, h5⟩ => ?_
  unfold Result.atEnd
  cases hr : r.rest with
  | nil => exact .inl ⟨r, rfl, h4, h5⟩
  | cons => rw [hr] at h3; cases h3

theorem execFine_step {n : Nat} (ih : ExecFine t files n) (ihI : IncludeFine t files n) (ihS : SectionFine t files n) :
    ExecFine t files (n + 1) := by
  intro di dc lines st pend out g srest ts st' o hs he hp hst h
  unfold exec
  cases lines with
  | nil =>
    have h0 : g = [] ∧ srest = [] := by simpa using all2_nil hs
    obtain ⟨rfl, rfl⟩ := h0
    simp only
    rcases flush_total (n := n) (out := out) hst hp (rest := []) (by simp) h with ⟨out', h1, o', h2⟩ | ⟨e, h1, h2⟩
    · rw [h1]
      have : st' = st.spec := (exec_unique h2 .nil).1
      exact .inl ⟨_, rfl, .nil, hst, this.symm⟩
    · rw [h2]; exact .inr ⟨e, h1, rfl⟩
  | cons l ls =>
    -- the first line, in the group or behind it
    obtain ⟨s, sls, h0, hl, hls⟩ : ∃ s sls, g ++ srest = s :: sls ∧ LineFor s l ∧ All2 LineFor sls ls := by
      generalize g ++ srest = T at hs
      cases hs with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    have hin : ¬ s.Closes → ∃ g', g = s :: g' ∧ sls = g' ++ srest := by
      intro hc
      cases g with
      | nil =>
        rcases he with rfl | ⟨c, r, rfl, h1⟩
        · cases h0
        · cases h0; exact absurd h1 hc
      | cons x g' => cases h0; exact ⟨g', rfl, rfl⟩
    simp only
    by_cases htx : s.kind = .text
    · -- a text line
      have hk : l.kind = .text := by
        have := kind_eq hl.1
        rw [htx] at this
        cases h : l.kind <;> rw [h] at this <;> first | rfl | cases this
      obtain ⟨g', rfl, rfl⟩ := hin (by rintro ⟨_, _, h, -⟩; rw [htx] at h; cases h)
      obtain ⟨h1, h2⟩ := text_line htx (fun x hx => (hp.1 x hx).1) h
      have hq := (noLone_iff hl.1).2 h1
      have hv : l.toks.any (·.isIdent "__VA_ARGS__") = false := by
        rw [hl.1.2.2.1] at h2
        have := noVa_text.2 h2
        cases h5 : l.toks with
        | nil => rfl
        | cons t r => rw [h5] at this; simpa [noSpace, Tok.isIdent] using this
      rw [hk]
      simp only [hq, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih hls he (hp.snoc hl.1 hk hq hv) hst (by simpa using h)
    -- a directive: first the text lines before it
    have hfl := flush_total (n := n) (out := out) hst hp (rest := g) (by
      intro x hx
      cases g with
      | nil => cases hx
      | cons y g => cases hx; cases h0; exact htx) h
    have hkl : l.kind ≠ .text := fun hk => htx (by rw [kind_eq hl.1, hk])
    by_cases hin' : ∃ a, s.kind = .named "include" a
    · -- `#include`
      obtain ⟨a, hk⟩ := hin'
      have hno : ¬ s.Closes := by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; exact absurd hm (by decide)
      obtain ⟨g', rfl, rfl⟩ := hin hno
      obtain ⟨b, hk', rfl⟩ := kind_back hl.1 hk
      rw [hk']
      simp only
      rcases hfl.symm with ⟨e, h1, h2⟩ | ⟨out', h1, o', h2⟩
      · rw [h2]; exact .inr ⟨e, h1, rfl⟩
      rw [h1]
      generalize hT : s :: g' = T at h2
      cases h2 with
      | nil => cases hT
      | @text _ _ ts _ _ _ _ h4 h5 =>
        cases ts with
        | nil => exact absurd rfl h4
        | cons x ts =>
          simp only [List.cons_append, List.cons.injEq] at hT
          exact absurd (h5 x (List.mem_cons_self ..)).1 (hT.1 ▸ htx)
      | null h3 => cases hT; rw [hk] at h3; cases h3
      | pragma h3 | define h3 | undef h3 | line h3 => cases hT; rw [hk] at h3; simp at h3
      | ifTrue h3 | ifFalse h3 =>
        simp only [List.cons_append, List.cons.injEq] at hT
        obtain ⟨_, _, h4, hm⟩ := cond_opens h3
        rw [← hT.1, hk] at h4; cases h4; exact absurd hm (by decide)
      | @incl _ st1 _ _ _ angle name path src inner _ _ o2 h3 h4 h5 h6 h7 h8 h9 h10 =>
        cases hT
        rw [hk] at h3; cases h3
        rw [check_total hl.1 h4 h5]
        rcases (includeName_total (n := n) hl.1 hst.params h6).symm with h11 | ⟨⟨angle', name'⟩, h11⟩
        · rw [h11]; exact .steps
        rw [h11]
        simp only
        obtain ⟨rfl, h12⟩ := includeName_unique h6 (includeName_sound hl.1 h11)
        have h13 : String.ofList name = name' := by rw [h12]; simp
        rw [h13] at h7
        -- the file, and the lines behind the directive
        have go : ∀ {c : Option String}, (angle = false → c = files (dirOf st.path ++ name')) → Got (Out srest st')
            ((include_ t n di dc st angle name' c out').ans files >>= fun r1 =>
              (exec t n di dc ls (r1.back st) #[] r1.out).ans files) := by
          intro c hc
          refine (ihI hc hst h7 h8 h9).bind fun r ⟨h14, h15⟩ => ?_
          refine ih hls he pending_nil (by exact h14) (o := o2) ?_
          subst h15
          exact h10
        split
        · rename_i ha
          have := go (c := none) (by simp [ha])
          rw [← ans_then] at this
          generalize include_ t n di dc st angle name' none out' = x at this ⊢
          cases x <;> exact this
        · have := go (c := files (dirOf st.path ++ name')) (fun _ => rfl)
          rw [← ans_bind] at this; exact this
    -- any other directive
    have hni : ∀ b, l.kind ≠ .named "include" b := fun b hk => hin' ⟨_, kind_named hl.1 hk⟩
    split
    · rename_i hk; exact absurd hk hkl
    · rename_i hk; exact absurd hk (hni _)
    · rcases hfl with ⟨out', h1, o', h2⟩ | ⟨e, h1, h2⟩
      · rw [h1]
        simp only
        by_cases hc : s.Closes
        · -- the end of the group
          have hg : g = [] := by
            have hg0 : Group g := by
              by_cases ht0 : ts = []
              · subst ht0; exact exec_group h
              · exact exec_group h2
            exact ((group_unique .nil hg0 (.inr ⟨s, sls, rfl, hc⟩) he (by simpa using h0.symm)).1).symm
          subst hg
          have hst' : st' = st.spec := (exec_unique h2 .nil).1
          rw [List.nil_append] at h0
          have hsome : ∃ d, l.cond = some d ∧ d ≠ .opens := by
            obtain ⟨m, a, hk, hm⟩ := hc
            obtain ⟨c1, c2, c3⟩ := named_cond hl.1 hk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            · exact ⟨_, c1 rfl, by simp⟩
            · exact ⟨_, c2 rfl, by simp⟩
            · exact ⟨_, c3 rfl, by simp⟩
          obtain ⟨d, h3, h4⟩ := hsome
          rw [h3]
          refine .inl ⟨{ st, out := out', rest := l :: ls }, ?_, by rw [h0]; exact .cons hl hls, hst, hst'.symm⟩
          cases d with
          | opens => exact absurd rfl h4
          | _ => rfl
        · obtain ⟨g', rfl, rfl⟩ := hin hc
          by_cases ho : s.Opens
          · -- an if-section
            rw [opens_cond hl.1 ho]
            simp only
            obtain ⟨b, g0, tl, g2, st1, o1, o2, rfl, h3, h4, h5, h6, h7⟩ := if_parts ho h2
            rcases holds_total (n := n) hst hl h3 with ⟨b', h8, rfl⟩ | ⟨e, h8, h9⟩
            · rw [h8]
              have := (ihS (di := di) (dc := dc) (b := b') (ls := ls) (out := out') (g := g0) (tl := tl) (srest := g2 ++ srest)
                (by simpa using hls) hst h4 h6).bind (Q := Out srest st')
                (f := fun r => (exec t n di dc r.rest r.st #[] r.out).ans files) fun r ⟨h9, h10, h11⟩ =>
                  ih h9 he pending_nil h10 (by subst h11; exact h7)
              rw [← ans_then] at this
              simp only
              generalize section_ t n di dc (if b' then .inl ls else .inr ls) st out' = x at this ⊢
              cases x <;> exact this
            · rw [h9]; exact .inr ⟨e, h8, rfl⟩
          · -- a directive that gives no tokens
            rw [none_cond hl.1 ho hc]
            simp only
            rcases control_total (n := n) hl hst h2 htx ho (fun a hk => hin' ⟨a, hk⟩) with ⟨st1, h3, h4, o2, h5⟩ | ⟨e, h3, h4⟩
            · rw [h3]; exact ih hls he pending_nil h4 h5
            · rw [h4]; exact .inr ⟨e, h3, rfl⟩
      · rw [h2]; exact .inr ⟨e, h1, rfl⟩

theorem execFine (t : Target) (files : String → Option String) : ∀ n,
    ExecFine t files n ∧ IncludeFine t files n ∧ SectionFine t files n
  | 0 => ⟨fun _ _ _ _ _ => by unfold exec; exact .steps, fun _ _ _ _ _ => by unfold include_; exact .steps,
      fun _ _ _ _ => by unfold section_; exact .steps⟩
  | n + 1 =>
    have ih := execFine t files n
    ⟨execFine_step ih.1 ih.2.1 ih.2.2, includeFine_step ih.1, sectionFine_step ih.1 ih.2.2⟩

/-! ## Files -/

theorem start_ok (t : Target) (path : String) :
    StOk { env := { macros := predefined t, file := path, lineDelta := 0 }, path } := by
  intro s m h
  have key : ∀ {l : List (String × Macro)}, (∀ x ∈ l, MacroOk x.2) → l.lookup s = some m → MacroOk m := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x l ih =>
      intro h1 h2
      obtain ⟨k, v⟩ := x
      simp only [List.lookup_cons] at h2
      split at h2
      · cases h2; exact h1 _ (List.mem_cons_self ..)
      · exact ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) h2
  refine key (l := predefined t) ?_ h
  intro x hx
  simp only [predefined, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · repeat' rcases hx with rfl | hx
    all_goals first | exact ⟨by simp, by simp, by simp⟩ | (subst hx; exact ⟨by simp, by simp, by simp⟩)
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨by simp, by simp, by simp⟩
    · cases hx

/-- **The preprocessor takes every file with a meaning** (C17 §5.1.1.2p1(1) to (4), §6.10). If the specification gives
the file `path` with the text `src` the preprocessing tokens `out`, then `preprocess` gives these, or an error that is the
message of one of its limits.

The limits (`safecc.Front.limits`) are three: 200 levels of `#include`, 4,000 of groups that are processed, and the steps of
macro replacement. §5.2.4.1p1 asks an implementation for a program with 15 levels of `#include` and 63 of
conditional inclusion, so ours are above. The number of steps is no limit of the standard, but every implementation
has one: a text can double with each macro. -/
theorem preprocess_complete {path src : String} {out : List PTok} (h : Phase4 .safecc t files path src out) :
    (∃ ts, Id.run (preprocess t (fun p => files p) path src) = .ok ts ∧ ts.toList.map Tok.pp = out) ∨
      ∃ e ∈ limits, Id.run (preprocess t (fun p => files p) path src) = .error e := by
  have h0 : Id.run (preprocess t (fun p => files p) path src) = (preprocessAsk t path src).ans files :=
    go_ans files _ [] (by simp)
  have key : Got (fun _ => True) ((preprocessAsk t path src).ans files) := by
    obtain ⟨sls, st', h1, h2⟩ := h
    obtain ⟨lines, h3, h4⟩ := fileLines_total h1
    unfold preprocessAsk
    simp only [h3]
    rw [ans_bind, ans_bind]
    refine Got.bind (P := fun _ => True) (((execFine t files _).1 (g := sls) (srest := []) (ts := []) (by simpa using h4)
      (.inl rfl) pending_nil (start_ok t path) h2).bind fun r ⟨h5, _⟩ => ?_) fun r _ => .inl ⟨_, rfl, trivial⟩
    unfold Result.atEnd
    cases hr : r.rest with
    | nil => exact .inl ⟨r, rfl, trivial⟩
    | cons => rw [hr] at h5; cases h5
  rcases key with ⟨ts, h1, -⟩ | h1
  · refine .inl ⟨ts, by rw [h0, h1], ?_⟩
    exact ((preprocess_sound (h0.trans h1)).2 out h).symm
  · rw [h0]; exact .inr h1

/-- **When `preprocess` succeeds**: if and only if the file has a meaning, and no limit is in the way. -/
theorem preprocess_iff {path src : String} : (∃ ts, Id.run (preprocess t (fun p => files p) path src) = .ok ts) ↔
    (∃ out, Phase4 .safecc t files path src out) ∧
      ∀ e ∈ limits, Id.run (preprocess t (fun p => files p) path src) ≠ .error e := by
  constructor
  · rintro ⟨ts, h⟩
    exact ⟨⟨_, (preprocess_sound h).1⟩, fun e _ h' => by rw [h] at h'; cases h'⟩
  · rintro ⟨⟨out, h⟩, hl⟩
    rcases preprocess_complete h with ⟨ts, h1, -⟩ | ⟨e, he, h1⟩
    · exact ⟨ts, h1⟩
    · exact absurd h1 (hl e he)

end safecc.Front.PP
