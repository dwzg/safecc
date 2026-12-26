-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Exec

/-!
# Phase 4 has one result

`phase4_unique`: for given files, and given choices of what the standard leaves
open in macro replacement, the specification gives a file one list of
preprocessing tokens. A list of lines starts with text lines, with one directive
or with one if-section, and that is split into its parts in one way
(`safecc.Front.PP.group_unique`, `tail_unique`).
-/

namespace safecc.Front.PP

open safecc.C (DataModel)
open safecc.Front (Item Lexes reserved)

variable {χ : Choices} {t : Target} {files : String → Option String}

/-! ## Definitions and conditions -/

theorem paramList_no {ts : List PTok} {ps : List String} {va : Bool} (h : ParamList ts ps va) :
    ∀ x ∈ ts, ¬ x.Is ")" := by
  have ne : ∀ {x : PTok} {q : String}, x.Is q → q ≠ ")" → ¬ x.Is ")" := fun h1 h2 h3 => h2 (h1.2.symm.trans h3.2)
  have id : ∀ {x : PTok}, x.kind = .ident → ¬ x.Is ")" := fun h1 h2 => by have := h2.1; rw [h1] at this; cases this
  induction h with
  | none => simp
  | dots h => intro x hx; rw [List.mem_singleton.1 hx]; exact ne h (by decide)
  | last h => intro x hx; rw [List.mem_singleton.1 hx]; exact id h
  | more h1 h2 _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact id h1
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ne h2 (by decide)
      · exact ih x hx

theorem paramList_unique {ts : List PTok} {ps : List String} {va : Bool} (h : ParamList ts ps va) :
    ∀ {ps' : List String} {va' : Bool}, ParamList ts ps' va' → ps = ps' ∧ va = va' := by
  have id : ∀ {x : PTok}, x.kind = .ident → ¬ x.Is "..." := fun h1 h2 => by have := h2.1; rw [h1] at this; cases this
  induction h with
  | none => intro _ _ h; cases h; exact ⟨rfl, rfl⟩
  | dots h1 =>
    intro _ _ h
    cases h with
    | dots => exact ⟨rfl, rfl⟩
    | last h2 => exact absurd h1 (id h2)
  | last h1 =>
    intro _ _ h
    cases h with
    | dots h2 => exact absurd h2 (id h1)
    | last => exact ⟨rfl, rfl⟩
  | more _ _ _ _ ih =>
    intro _ _ h
    cases h with
    | more _ _ _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩

theorem toksOf_append (a b : Text) : toksOf (a ++ b) = toksOf a ++ toksOf b := by simp [toksOf]

theorem defines_unique {a : Text} {n n' : String} {d d' : Def} (h : Defines a n d) (h' : Defines a n' d') :
    n = n' ∧ d = d' := by
  cases h with
  | empty _ =>
    generalize hT : [Elt.tok _] = T at h'
    cases h' with
    | empty => cases hT; exact ⟨rfl, rfl⟩
    | obj => cases hT
    | fn => simp at hT
  | obj _ _ _ =>
    generalize hT : Elt.tok _ :: Elt.ws :: _ = T at h'
    cases h' with
    | empty => cases hT
    | obj => cases hT; exact ⟨rfl, rfl⟩
    | fn => simp at hT
  | @fn m l r inner body ps va h1 h2 h3 h4 h5 h6 h7 h8 =>
    generalize hT : Elt.tok m :: Elt.tok l :: inner ++ Elt.tok r :: body = T at h'
    cases h' with
    | empty => simp at hT
    | obj => simp at hT
    | @fn m' l' r' inner' body' ps' va' h1' h2' h3' h4' h5' h6' h7' h8' =>
      simp only [List.cons_append, List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, rfl, hT⟩ := hT
      have key : inner = inner' ∧ r = r' ∧ body = body' := by
        have no : ∀ {i i' z b : Text} {q : PTok} {ps : List String} {va : Bool}, ParamList (toksOf i') ps va →
            q.Is ")" → i' = i ++ (.tok q :: z) → False := by
          rintro i i' z b q ps va h hq rfl
          exact paramList_no h q (by rw [toksOf_append]; simp [toksOf]) hq
        rcases List.append_eq_append_iff.1 hT with ⟨z, h9, h10⟩ | ⟨z, h9, h10⟩
        · cases z with
          | nil => cases h10; exact ⟨by simpa using h9.symm, rfl, rfl⟩
          | cons e z =>
            simp only [List.cons_append, List.cons.injEq] at h10
            rw [← h10.1] at h9
            exact (no (b := []) h4' h3 h9).elim
        · cases z with
          | nil => cases h10; exact ⟨by simpa using h9, rfl, rfl⟩
          | cons e z =>
            simp only [List.cons_append, List.cons.injEq] at h10
            rw [← h10.1] at h9
            exact (no (b := []) h4 h3' h9).elim
      obtain ⟨rfl, rfl, rfl⟩ := key
      obtain ⟨rfl, rfl⟩ := paramList_unique h4 h4'
      exact ⟨rfl, rfl⟩

theorem cond_unique {dm : DataModel} {Γ : Ctx} {l : SLine} {b b' : Bool} (h : Cond χ dm Γ l b)
    (h' : Cond χ dm Γ l b') : b = b' := by
  cases h with
  | expr hk _ _ hc =>
    cases h' with
    | expr hk' _ _ hc' => rw [hk] at hk'; cases hk'; exact controls_unique hc hc'
    | ifdef hk' => rw [hk] at hk'; simp at hk'
    | ifndef hk' => rw [hk] at hk'; simp at hk'
  | ifdef hk =>
    cases h' with
    | expr hk' => rw [hk] at hk'; simp at hk'
    | ifdef hk' => rw [hk] at hk'; cases hk'; rfl
    | ifndef hk' => rw [hk] at hk'; simp at hk'
  | ifndef hk =>
    cases h' with
    | expr hk' => rw [hk] at hk'; simp at hk'
    | ifdef hk' => rw [hk] at hk'; simp at hk'
    | ifndef hk' => rw [hk] at hk'; cases hk'; rfl

theorem cond_opens {dm : DataModel} {Γ : Ctx} {l : SLine} {b : Bool} (h : Cond χ dm Γ l b) : l.Opens := by
  cases h with
  | expr hk => exact ⟨_, _, hk, by simp⟩
  | ifdef hk => exact ⟨_, _, hk, by simp⟩
  | ifndef hk => exact ⟨_, _, hk, by simp⟩

theorem section_tail {st st' : State} {tl : List SLine} {o : List PTok} (h : Section χ t files st tl st' o) :
    Tail false tl := by
  have main : ∀ (n : Nat) {st st' : State} {tl : List SLine} {o : List PTok}, tl.length < n →
      Section χ t files st tl st' o → Tail false tl := by
    intro n
    induction n with
    | zero => intro _ _ _ _ h; omega
    | succ n ih =>
      intro st st' tl o hn h
      cases h with
      | endif h => exact Tail.weaken (.endif h)
      | elseGroup h1 h2 h3 => exact Tail.weaken (.elseGroup h1 h2 h3)
      | elifTrue hk _ _ _ h1 h2 => exact .elifGroup hk h1 (Tail.weaken h2)
      | elifFalse hk _ _ _ h1 h2 =>
        exact .elifGroup hk h1 (ih (by simp only [List.length_append, List.length_cons] at hn; omega) h2)
  exact main _ (Nat.lt_succ_self _) h

/-! ## Inversion -/

/-- What the first line is decides which rule there is for the lines. -/
theorem exec_text_inv {st st' : State} {ts rest : List SLine} {o : List PTok} (h0 : ts ≠ [])
    (h1 : ∀ l ∈ ts, l.kind = .text ∧ l.NoLone ∧ NoVa l.text) (h2 : ∀ l, rest.head? = some l → l.kind ≠ .text)
    (h : Exec χ t files st (ts ++ rest) st' o) : ∃ O o1 o2, o = o1 ++ o2 ∧ Repl χ st.ctx [] (joined ts) O ∧
      Pragmas (toksOf O) o1 ∧ Exec χ t files st rest st' o2 := by
  obtain ⟨x, ts, rfl⟩ : ∃ x ts', ts = x :: ts' := by
    cases ts with
    | nil => exact absurd rfl h0
    | cons x ts => exact ⟨x, ts, rfl⟩
  have hx := (h1 x (List.mem_cons_self ..)).1
  generalize hT : x :: ts ++ rest = T at h
  cases h with
  | nil => cases hT
  | @text _ _ ts' rest' O o1 o2 h3 h4 h5 h6 h7 h8 =>
    have key : ∀ {a a' b b' : List SLine}, (∀ l ∈ a, l.kind = .text ∧ l.NoLone ∧ NoVa l.text) →
        (∀ l ∈ a', l.kind = .text ∧ l.NoLone ∧ NoVa l.text) → (∀ l, b.head? = some l → l.kind ≠ .text) →
        (∀ l, b'.head? = some l → l.kind ≠ .text) → a ++ b = a' ++ b' → a = a' ∧ b = b' := by
      intro a
      induction a with
      | nil =>
        intro a' b b' _ h h' _ he
        cases a' with
        | nil => exact ⟨rfl, by simpa using he⟩
        | cons y a' =>
          rw [List.nil_append] at he
          exact absurd (h y (List.mem_cons_self ..)).1 (h' y (by rw [he]; rfl))
      | cons y a ih =>
        intro a' b b' h h' hb hb' he
        cases a' with
        | nil =>
          rw [List.nil_append] at he
          exact absurd (h y (List.mem_cons_self ..)).1 (hb' y (by rw [← he]; rfl))
        | cons z a' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          obtain ⟨rfl, rfl⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
            (fun l hl => h' l (List.mem_cons_of_mem _ hl)) hb hb' he
          exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := key h1 h4 h2 h5 hT
    exact ⟨O, o1, o2, rfl, h6, h7, h8⟩
  | null h3 => cases hT; rw [hx] at h3; cases h3
  | pragma h3 => cases hT; rw [hx] at h3; cases h3
  | define h3 => cases hT; rw [hx] at h3; cases h3
  | undef h3 => cases hT; rw [hx] at h3; cases h3
  | line h3 => cases hT; rw [hx] at h3; cases h3
  | incl h3 => cases hT; rw [hx] at h3; cases h3
  | ifTrue h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨_, _, h4, -⟩ := cond_opens h3; rw [← hT.1, hx] at h4; cases h4
  | ifFalse h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨_, _, h4, -⟩ := cond_opens h3; rw [← hT.1, hx] at h4; cases h4

/-- What `Exec` says of lines whose first is a directive that is no part of an if-section. -/
def One (χ : Choices) (t : Target) (files : String → Option String) (st : State) (l : SLine) (ls : List SLine)
    (st' : State) (o : List PTok) : LineKind → Prop
  | .null => Exec χ t files st ls st' o
  | .named "pragma" a => PragmaOk (classed (toksOf a)) ∧ Exec χ t files st ls st' o
  | .named "define" a => ∃ n d, Defines a n d ∧ n ∉ reserved ∧ (st.macros n = none ∨ st.macros n = some d) ∧
      Exec χ t files (st.set n (some d)) ls st' o
  | .named "undef" a => ∃ x, a = [.tok x] ∧ x.s ∉ reserved ∧ Exec χ t files (st.set x.s none) ls st' o
  | .named "line" a => ∃ O n f, Repl χ st.ctx [] a O ∧ LineArgs (toksOf O) n f ∧
      Exec χ t files { st with delta := (n : Int) - l.next, file := f.getD st.file } ls st' o
  | .named "include" a => ∃ angle name path src inner st1 o1 o2, o = o1 ++ o2 ∧ IncludeName χ st.ctx l a angle name ∧
      Found t files st angle (String.ofList name) path src ∧ FileIs src.toList inner ∧
      Exec χ t files { st with path, file := path, delta := 0 } inner st1 o1 ∧
      Exec χ t files { st1 with path := st.path, file := st.file, delta := st.delta } ls st' o2
  | _ => False

theorem exec_one_inv {st st' : State} {l : SLine} {ls : List SLine} {o : List PTok} (h1 : l.kind ≠ .text)
    (h2 : ¬ l.Opens) (h : Exec χ t files st (l :: ls) st' o) : l.Proper ∧ One χ t files st l ls st' o l.kind := by
  generalize hT : l :: ls = T at h
  cases h with
  | nil => cases hT
  | @text _ _ ts _ _ _ _ h3 h4 =>
    cases ts with
    | nil => exact absurd rfl h3
    | cons x ts =>
      simp only [List.cons_append, List.cons.injEq] at hT
      exact absurd (h4 x (List.mem_cons_self ..)).1 (hT.1 ▸ h1)
  | null h3 hs h => cases hT; rw [h3]; exact ⟨hs, h⟩
  | pragma h3 hs _ hp h => cases hT; rw [h3]; exact ⟨hs, hp, h⟩
  | define h3 hs h4 hr _ hm h => cases hT; rw [h3]; exact ⟨hs, _, _, h4, hr, hm, h⟩
  | undef h3 hs _ hr _ h => cases hT; rw [h3]; exact ⟨hs, _, rfl, hr, h⟩
  | line h3 hs _ h4 h5 h => cases hT; rw [h3]; exact ⟨hs, _, _, _, h4, h5, h⟩
  | incl h3 hs _ h4 h5 h6 h7 h8 =>
    cases hT; rw [h3]; exact ⟨hs, _, _, _, _, _, _, _, _, rfl, h4, h5, h6, h7, h8⟩
  | ifTrue h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    exact absurd (cond_opens h3) (hT.1 ▸ h2)
  | ifFalse h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    exact absurd (cond_opens h3) (hT.1 ▸ h2)

/-- The parts of an if-section, and what they give. -/
theorem exec_if_inv {st st' : State} {i : SLine} {g tl ls : List SLine} {o : List PTok} {b : Bool}
    (h1 : Cond χ t.dataModel st.ctx i b) (hg : Group g) (ht : Tail false tl)
    (h : Exec χ t files st (i :: g ++ tl ++ ls) st' o) : ∃ st1 o1 o2, o = o1 ++ o2 ∧
      (if b then Exec χ t files st g st1 o1 else Section χ t files st tl st1 o1) ∧ Exec χ t files st1 ls st' o2 := by
  have hop := cond_opens h1
  have hnt : ∀ {n : String} {a : Text}, i.kind = .named n a → n ∈ ["if", "ifdef", "ifndef"] := by
    intro n a hk
    obtain ⟨n', a', h2, h3⟩ := hop
    rw [hk] at h2; cases h2; exact h3
  have hnk : ∀ {n : String} {a : Text}, i.kind = .named n a → n ∉ ["if", "ifdef", "ifndef"] → False :=
    fun h2 h3 => h3 (hnt h2)
  have split : ∀ {i' : SLine} {g' tl' ls' : List SLine}, Group g' → Tail false tl' →
      i :: g ++ tl ++ ls = i' :: g' ++ tl' ++ ls' → i = i' ∧ g = g' ∧ tl = tl' ∧ ls = ls' := by
    intro i' g' tl' ls' hg' ht' he
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    obtain ⟨rfl, he2⟩ := group_unique hg hg' (tail_ends ht) (tail_ends ht') he
    obtain ⟨rfl, rfl⟩ := tail_unique ht ht' he2
    exact ⟨rfl, rfl, rfl, rfl⟩
  generalize hT : i :: g ++ tl ++ ls = T at h
  cases h with
  | nil => simp at hT
  | @text _ _ ts _ _ _ _ h3 h4 =>
    cases ts with
    | nil => exact absurd rfl h3
    | cons x ts =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨_, _, h5, -⟩ := hop
      have := (h4 x (List.mem_cons_self ..)).1
      rw [← hT.1, h5] at this; cases this
  | null h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨_, _, h5, -⟩ := hop
    rw [← hT.1, h5] at h3; cases h3
  | pragma h3 | define h3 | undef h3 | line h3 | incl h3 =>
    simp only [List.cons_append, List.cons.injEq] at hT
    exact (hnk (hT.1 ▸ h3) (by decide)).elim
  | ifTrue h3 h4 h5 h6 h7 =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := split h4 (Tail.weaken h5) hT
    cases cond_unique h1 h3
    exact ⟨_, _, _, rfl, by simpa using h6, h7⟩
  | ifFalse h3 h4 h5 h6 =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := split h4 (section_tail h5) hT
    cases cond_unique h1 h3
    exact ⟨_, _, _, rfl, by simpa using h5, h6⟩

/-- **The directives of §6.10 have one result.** -/
theorem exec_unique {st st1 st2 : State} {ls : List SLine} {o1 o2 : List PTok}
    (h : Exec χ t files st ls st1 o1) (h' : Exec χ t files st ls st2 o2) : st1 = st2 ∧ o1 = o2 := by
  revert st2 o2
  refine Exec.rec (χ := χ) (t := t) (files := files)
    (motive_1 := fun st ls st1 o1 _ => ∀ {st2 o2}, Exec χ t files st ls st2 o2 → st1 = st2 ∧ o1 = o2)
    (motive_2 := fun st tl st1 o1 _ => ∀ {st2 o2}, Section χ t files st tl st2 o2 → st1 = st2 ∧ o1 = o2)
    ?nil ?text ?null ?pragma ?define ?undef ?line ?incl ?ifTrue ?ifFalse ?endif ?elseGroup ?elifTrue ?elifFalse h
  case nil =>
    intro st st2 o2 h
    generalize hT : ([] : List SLine) = T at h
    cases h with
    | nil => exact ⟨rfl, rfl⟩
    | text h => simp at hT; exact absurd hT.1 h
    | ifTrue => simp at hT
    | ifFalse => simp at hT
    | _ => cases hT
  case text =>
    intro st st' ts rest O o' out h0 h1 h2 h3 h4 _ ih st2 o2 h
    obtain ⟨O2, o3, o4, rfl, h5, h6, h7⟩ := exec_text_inv h0 h1 h2 h
    cases repl_unique h3 h5
    cases pragmas_unique h4 h6
    obtain ⟨rfl, rfl⟩ := ih h7
    exact ⟨rfl, rfl⟩
  case null =>
    intro st st' l ls out hk _ _ ih st2 o2 h
    have h1 := (exec_one_inv (by rw [hk]; simp) (by rintro ⟨_, _, h, -⟩; rw [hk] at h; cases h) h).2
    rw [hk] at h1
    exact ih h1
  case pragma =>
    intro st st' l a ls out hk _ _ _ _ ih st2 o2 h
    have h1 := (exec_one_inv (by rw [hk]; simp) (by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; revert hm; decide) h).2
    rw [hk] at h1
    exact ih h1.2
  case define =>
    intro st st' l a n d ls out hk _ hd _ _ _ _ ih st2 o2 h
    have h1 := (exec_one_inv (by rw [hk]; simp) (by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; revert hm; decide) h).2
    rw [hk] at h1
    obtain ⟨n', d', h2, -, -, h3⟩ := h1
    obtain ⟨rfl, rfl⟩ := defines_unique hd h2
    exact ih h3
  case undef =>
    intro st st' l x ls out hk _ _ _ _ _ ih st2 o2 h
    have h1 := (exec_one_inv (by rw [hk]; simp) (by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; revert hm; decide) h).2
    rw [hk] at h1
    obtain ⟨x', h2, -, h3⟩ := h1
    cases h2
    exact ih h3
  case line =>
    intro st st' l a O n f ls out hk _ _ hr hl _ ih st2 o2 h
    have h1 := (exec_one_inv (by rw [hk]; simp) (by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; revert hm; decide) h).2
    rw [hk] at h1
    obtain ⟨O', n', f', h2, h3, h4⟩ := h1
    cases repl_unique hr h2
    obtain ⟨rfl, rfl⟩ := lineArgs_unique hl h3
    exact ih h4
  case incl =>
    intro st st1 st' l a angle name path src inner ls o out hk _ _ hn hf hi _ _ ih1 ih2 st2 o2 h
    have h1 := (exec_one_inv (by rw [hk]; simp) (by rintro ⟨_, _, h, hm⟩; rw [hk] at h; cases h; revert hm; decide) h).2
    rw [hk] at h1
    obtain ⟨angle', name', path', src', inner', st3, o3, o4, rfl, h2, h3, h4, h5, h6⟩ := h1
    obtain ⟨rfl, rfl⟩ := includeName_unique hn h2
    obtain ⟨rfl, rfl⟩ := found_unique hf h3
    cases fileIs_unique hi h4
    obtain ⟨rfl, rfl⟩ := ih1 h5
    obtain ⟨rfl, rfl⟩ := ih2 h6
    exact ⟨rfl, rfl⟩
  case ifTrue =>
    intro st st1 st' i g tl ls o out hc hg ht _ _ ih1 ih2 st2 o2 h
    obtain ⟨st3, o3, o4, rfl, h1, h2⟩ := exec_if_inv hc hg (Tail.weaken ht) h
    obtain ⟨rfl, rfl⟩ := ih1 (by simpa using h1)
    obtain ⟨rfl, rfl⟩ := ih2 h2
    exact ⟨rfl, rfl⟩
  case ifFalse =>
    intro st st1 st' i g tl ls o out hc hg hs _ ih1 ih2 st2 o2 h
    obtain ⟨st3, o3, o4, rfl, h1, h2⟩ := exec_if_inv hc hg (section_tail hs) h
    obtain ⟨rfl, rfl⟩ := ih1 (by simpa using h1)
    obtain ⟨rfl, rfl⟩ := ih2 h2
    exact ⟨rfl, rfl⟩
  case endif =>
    intro st e hb st2 o2 h
    obtain ⟨a, hk, -⟩ := hb
    generalize hT : [e] = T at h
    cases h with
    | endif => exact ⟨rfl, rfl⟩
    | elseGroup => simp at hT
    | elifTrue h =>
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
    | elifFalse h =>
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
  case elseGroup =>
    intro st st' e f g o hb hg hf _ ih st2 o2 h
    obtain ⟨a, hk, -⟩ := hb
    generalize hT : e :: g ++ [f] = T at h
    cases h with
    | endif => simp at hT
    | elseGroup _ hg' hf' h =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      have cl : ∀ {f : SLine}, f.Bare "endif" true → Ends [f] := by
        rintro f ⟨a, h, -⟩; exact .inr ⟨f, [], rfl, closes_of h (.inr (.inr rfl))⟩
      obtain ⟨rfl, -⟩ := group_unique hg hg' (cl hf) (cl hf') hT
      exact ih h
    | elifTrue h =>
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
    | elifFalse h =>
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
  case elifTrue =>
    intro st st' e a g tl o hk _ _ hc hg ht _ ih st2 o2 h
    generalize hT : e :: g ++ tl = T at h
    cases h with
    | endif h =>
      obtain ⟨b, h, -⟩ := h
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
    | elseGroup h =>
      obtain ⟨b, h, -⟩ := h
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
    | elifTrue _ _ _ _ hg' ht' h =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨rfl, -⟩ := group_unique hg hg' (by simpa using tail_ends (y := []) ht)
        (by simpa using tail_ends (y := []) ht') hT
      exact ih h
    | elifFalse hk' _ _ hc' =>
      simp only [List.cons_append, List.cons.injEq] at hT
      rw [← hT.1, hk] at hk'; cases hk'
      cases controls_unique hc hc'
  case elifFalse =>
    intro st st' e a g tl o hk _ _ hc hg ht ih st2 o2 h
    generalize hT : e :: g ++ tl = T at h
    cases h with
    | endif h =>
      obtain ⟨b, h, -⟩ := h
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
    | elseGroup h =>
      obtain ⟨b, h, -⟩ := h
      simp only [List.cons_append, List.cons.injEq] at hT; rw [← hT.1, hk] at h; simp at h
    | elifTrue hk' _ _ hc' =>
      simp only [List.cons_append, List.cons.injEq] at hT
      rw [← hT.1, hk] at hk'; cases hk'
      cases controls_unique hc hc'
    | elifFalse _ _ _ _ hg' ht' =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨rfl, rfl⟩ := group_unique hg hg' (by simpa using tail_ends (y := []) (section_tail ht))
        (by simpa using tail_ends (y := []) (section_tail ht')) hT
      exact ih ht'

/-! ## Every if-section is complete -/

/-- Lines that give something are a group (§6.10p1). -/
theorem exec_group {st st' : State} {ls : List SLine} {o : List PTok} (h : Exec χ t files st ls st' o) : Group ls := by
  have other : ∀ {l : SLine} {ls : List SLine}, (∀ n a, l.kind = .named n a →
      n ∉ ["if", "ifdef", "ifndef"] ∧ n ∉ ["elif", "else", "endif"]) → Group ls → Group (l :: ls) := fun h1 h2 =>
    .line (fun ⟨n, a, hk, hn⟩ => (h1 n a hk).1 hn) (fun ⟨n, a, hk, hn⟩ => (h1 n a hk).2 hn) h2
  refine Exec.rec (χ := χ) (t := t) (files := files) (motive_1 := fun _ ls _ _ _ => Group ls)
    (motive_2 := fun _ _ _ _ _ => True)
    ?nil ?text ?null ?pragma ?define ?undef ?line ?incl ?ifTrue ?ifFalse ?endif ?elseGroup ?elifTrue ?elifFalse h
  case nil => intro _; exact .nil
  case text =>
    intro _ _ ts rest _ _ _ _ h1 _ _ _ _ ih
    have key : ∀ {ts : List SLine}, (∀ l ∈ ts, l.kind = .text ∧ l.NoLone ∧ NoVa l.text) → Group (ts ++ rest) := by
      intro ts h1
      induction ts with
      | nil => exact ih
      | cons l ts ih2 =>
        refine other ?_ (ih2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx)))
        intro n a hk; rw [(h1 l (List.mem_cons_self ..)).1] at hk; cases hk
    exact key h1
  case null => intro _ _ _ _ _ hk _ _ ih; exact other (fun n a h => by rw [hk] at h; cases h) ih
  case pragma => intro _ _ _ _ _ _ hk _ _ _ _ ih; exact other (fun n a h => by rw [hk] at h; cases h; decide) ih
  case define =>
    intro _ _ _ _ _ _ _ _ hk _ _ _ _ _ _ ih; exact other (fun n a h => by rw [hk] at h; cases h; decide) ih
  case undef => intro _ _ _ _ _ _ hk _ _ _ _ _ ih; exact other (fun n a h => by rw [hk] at h; cases h; decide) ih
  case line => intro _ _ _ _ _ _ _ _ _ hk _ _ _ _ _ ih; exact other (fun n a h => by rw [hk] at h; cases h; decide) ih
  case incl =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hk _ _ _ _ _ _ _ _ ih; exact other (fun n a h => by rw [hk] at h; cases h; decide) ih
  case ifTrue => intro _ _ _ _ _ _ _ _ _ hc hg ht _ _ _ ih; exact .ifSection (cond_opens hc) hg (Tail.weaken ht) ih
  case ifFalse => intro _ _ _ _ _ _ _ _ _ hc hg hs _ _ ih; exact .ifSection (cond_opens hc) hg (section_tail hs) ih
  all_goals intros; trivial

/-- The names of the directives of a group fit together: `open_` has for each if-section that is open whether
its `#else` was seen. -/
def nest : List Bool → List (Option String) → Option (List Bool)
  | open_, [] => some open_
  | open_, some n :: ls =>
    if n = "if" ∨ n = "ifdef" ∨ n = "ifndef" then nest (false :: open_) ls
    else match n, open_ with
    | "elif", false :: r => nest (false :: r) ls
    | "elif", _ => none
    | "else", false :: r => nest (true :: r) ls
    | "else", _ => none
    | "endif", _ :: r => nest r ls
    | "endif", _ => none
    | _, _ => nest open_ ls
  | open_, none :: ls => nest open_ ls

/-- The name of a directive. -/
def SLine.name (l : SLine) : Option String := match l.kind with | .named n _ => some n | _ => none

theorem nest_group : ∀ (n : Nat), (∀ {g : List SLine}, g.length < n → Group g → ∀ (o : List Bool) (r : List (Option String)),
      nest o (g.map SLine.name ++ r) = nest o r) ∧
    ∀ {tl : List SLine} {b : Bool}, tl.length < n → Tail b tl → ∀ (o : List Bool) (r : List (Option String)),
      nest (false :: o) (tl.map SLine.name ++ r) = nest o r := by
  intro n
  induction n with
  | zero => exact ⟨fun h => by omega, fun h => by omega⟩
  | succ n ih =>
    obtain ⟨ihg, iht⟩ := ih
    have nm : ∀ {l : SLine} {n : String} {a : Text}, l.kind = .named n a → l.name = some n := by
      intro l n a h; unfold SLine.name; rw [h]
    refine ⟨?_, ?_⟩
    · intro g hn h o r
      cases h with
      | nil => rfl
      | @line l ls h1 h2 h3 =>
        have h4 := ihg (by simp at hn; omega) h3 o r
        simp only [List.map_cons, List.cons_append]
        cases hk : l.name with
        | none => simp only [nest]; exact h4
        | some m =>
          obtain ⟨a, ha⟩ : ∃ a, l.kind = .named m a := by
            unfold SLine.name at hk; split at hk
            · rename_i h; cases hk; exact ⟨_, h⟩
            · cases hk
          have h5 : m ∉ ["if", "ifdef", "ifndef"] := fun h => h1 ⟨m, a, ha, h⟩
          have h6 : m ∉ ["elif", "else", "endif"] := fun h => h2 ⟨m, a, ha, h⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h5 h6
          simp only [nest]
          rw [ite_eq_right (by simp [h5])]
          split <;> first | exact h4 | (exfalso; simp_all)
      | @ifSection i g tl ls h1 h2 h3 h4 =>
        obtain ⟨m, a, hk, hm⟩ := h1
        simp only [List.length_append, List.length_cons] at hn
        simp only [List.map_append, List.map_cons, List.cons_append, List.append_assoc, nm hk, nest]
        rw [ite_eq_left (by simpa using hm), ihg (by omega) h2, iht (by omega) h3, ihg (by omega) h4]
    · intro tl b hn h o r
      cases h with
      | endif h => obtain ⟨a, hk, -⟩ := h; simp [nm hk, nest]
      | elseGroup h1 h2 h3 =>
        obtain ⟨a, hk, -⟩ := h1
        obtain ⟨a', hk', -⟩ := h3
        simp only [List.length_append, List.length_cons] at hn
        simp only [List.map_append, List.map_cons, List.cons_append, List.append_assoc, nm hk, nest]
        simp only [String.reduceEq, or_self, ↓reduceIte]
        rw [ihg (by omega) h2]
        simp [nm hk', nest]
      | elifGroup hk h2 h3 =>
        simp only [List.length_append, List.length_cons] at hn
        simp only [List.map_append, List.map_cons, List.cons_append, List.append_assoc, nm hk, nest]
        simp only [String.reduceEq, or_self, ↓reduceIte]
        rw [ihg (by omega) h2, iht (by omega) h3]

/-- Lines whose directives do not fit together have no meaning: an `#elif` or `#else` behind `#else`, one of
them or `#endif` without `#if`, or an `#if` without `#endif`. -/
theorem exec_nest {st st' : State} {ls : List SLine} {o : List PTok} (h : Exec χ t files st ls st' o) :
    nest [] (ls.map SLine.name) = some [] := by
  have := (nest_group _).1 (Nat.lt_succ_self _) (exec_group h) [] []
  simpa [nest] using this

/-- **Translation phase 4 has one result** (C17 §6.10), for given files and given choices of what the
standard leaves open in macro replacement. -/
theorem phase4_unique {path src : String} {o o' : List PTok} (h : Phase4 χ t files path src o)
    (h' : Phase4 χ t files path src o') : o = o' := by
  obtain ⟨ls, st, h1, h2⟩ := h
  obtain ⟨ls', st', h3, h4⟩ := h'
  cases fileIs_unique h1 h3
  exact (exec_unique h2 h4).2

/-- **The preprocessor does what §6.10 says.** What `preprocess` gives for the file `path` with the text
`src`, where the files that it can include are `files`, are the preprocessing tokens after translation
phase 4 (C17 §5.1.1.2p1(1) to (4)), for the choices of safecc in macro replacement; and the specification
allows no others.

The headers, the predefined macros, the reserved names and the place where a file is searched for are the
implementation's; in `Phase4` they are the functions that the preprocessor uses (`builtinHeader`,
`predefined`, `reserved`, `dirOf`). A mistake there is in both, and this theorem does not show it.
Nothing is said of a file that is rejected.

The driver runs the same function with files that are read (`Ask.go`), each once; so its result is that for
any `files` that has the texts that were read. -/
theorem preprocess_sound {path src : String} {out : Array Tok}
    (h : Id.run (preprocess t (fun p => files p) path src) = .ok out) :
    Phase4 .safecc t files path src (out.toList.map Tok.pp) ∧
      ∀ out', Phase4 .safecc t files path src out' → out' = out.toList.map Tok.pp := by
  have h1 : (preprocessAsk t path src).ans files = .ok out := by
    rw [← go_ans files _ [] (by simp)]; exact h
  have h2 := preprocessAsk_sound h1
  exact ⟨h2, fun _ h => phase4_unique h h2⟩

end safecc.Front.PP
