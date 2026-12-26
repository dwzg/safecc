-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.ExecSpec
import safecc.Front.PP.Lines

/-!
# Lines and groups

What a line is for the preprocessor (`Line.kind`) and for the specification
(`safecc.Front.PP.SLine.kind`); the groups that `skipGroup` and `skipRest` skip are
groups of the specification; and a list of lines has an if-section in one way.
-/

namespace safecc.Front.PP

open safecc.Front (Item skipGroup skipRest)

/-! ## Lines -/

theorem kind_eq {s : SLine} {l : Line} (h : SameLine s l) : s.kind = match l.kind with
    | .text => .text | .null => .null | .named n a => .named n (text a) | .other => .other := by
  unfold SLine.kind Line.kind
  rw [h.2.2.1]
  cases l.toks with
  | nil => rfl
  | cons t r =>
    simp only [noSpace, text, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    by_cases ht : t.isHash = true
    · have ht' : (Tok.pp { t with sp := false }).IsHash := (isHash_iff t).1 ht
      rw [ite_eq_left ht', ite_eq_left ht]
      cases r with
      | nil => rfl
      | cons d a =>
        rw [noLead_text]
        simp only [noSpace, text, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        by_cases hd : d.kind = .ident
        · rw [ite_eq_left (show (Tok.pp { d with sp := false }).kind = .ident from hd), ite_eq_left hd,
            noLead_text]
          rfl
        · rw [ite_eq_right (show ¬ (Tok.pp { d with sp := false }).kind = .ident from hd), ite_eq_right hd]
    · have ht' : ¬ (Tok.pp { t with sp := false }).IsHash := fun h => ht ((isHash_iff t).2 h)
      rw [ite_eq_right ht', ite_eq_right ht]

theorem kind_named {s : SLine} {l : Line} (h : SameLine s l) {n : String} {a : List Tok}
    (hk : l.kind = .named n a) : s.kind = .named n (text a) := by rw [kind_eq h, hk]

theorem afterHash_eq {s : SLine} {l : Line} (h : SameLine s l) : s.afterHash = l.afterHash := by
  unfold SLine.afterHash Line.afterHash; rw [h.1]

theorem spaceOk_iff {s : SLine} {l : Line} (h : SameLine s l) : l.spaceOk = true ↔ s.SpaceOk := by
  unfold Line.spaceOk SLine.SpaceOk
  rw [afterHash_eq h, List.all_eq_true]
  simp only [Bool.and_eq_true, bne_iff_ne]
  constructor
  · intro h; exact ⟨fun hm => (h _ hm).1 rfl, fun hm => (h _ hm).2 rfl⟩
  · rintro ⟨h1, h2⟩ i hi; exact ⟨fun h => h1 (h ▸ hi), fun h => h2 (h ▸ hi)⟩

theorem noLone_iff {s : SLine} {l : Line} (h : SameLine s l) : l.noLone = true ↔ s.NoLone := by
  unfold Line.noLone SLine.NoLone
  rw [← h.1, List.all_eq_true]
  simp

theorem proper_ok {s : SLine} {l : Line} (h : SameLine s l) {n : String} (hp : l.proper n = .ok ()) : s.Proper := by
  unfold Line.proper at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp
    · rename_i h1 h2
      exact ⟨(noLone_iff h).1 (by simpa using h1), (spaceOk_iff h).1 (by simpa using h2)⟩

/-- The names of the directives of if-sections. -/
theorem cond_iff {s : SLine} {l : Line} (h : SameLine s l) :
    match l.cond with
    | none => ¬ s.Opens ∧ ¬ s.Closes
    | some .opens => s.Opens ∧ ¬ s.Closes ∧ ∃ n a, l.kind = .named n a ∧ (n = "if" ∨ n = "ifdef" ∨ n = "ifndef")
    | some .elif => ∃ a, l.kind = .named "elif" a
    | some .else => ∃ a, l.kind = .named "else" a
    | some .endif => ∃ a, l.kind = .named "endif" a := by
  have hk := kind_eq h
  unfold Line.cond SLine.Opens SLine.Closes
  cases hl : l.kind with
  | named n a =>
    rw [hl] at hk
    simp only at hk ⊢
    have ho : (∃ n' a', s.kind = .named n' a' ∧ n' ∈ ["if", "ifdef", "ifndef"]) ↔
        (n = "if" ∨ n = "ifdef" ∨ n = "ifndef") := by simp [hk]
    have hc : (∃ n' a', s.kind = .named n' a' ∧ n' ∈ ["elif", "else", "endif"]) ↔
        (n = "elif" ∨ n = "else" ∨ n = "endif") := by simp [hk]
    rw [ho, hc]
    by_cases h1 : n = "if" ∨ n = "ifdef" ∨ n = "ifndef"
    · rw [ite_eq_left h1]
      exact ⟨h1, by rcases h1 with rfl | rfl | rfl <;> decide, n, a, rfl, h1⟩
    rw [ite_eq_right h1]
    by_cases h2 : n = "elif"
    · subst h2; exact ⟨a, rfl⟩
    rw [ite_eq_right h2]
    by_cases h3 : n = "else"
    · subst h3; exact ⟨a, rfl⟩
    rw [ite_eq_right h3]
    by_cases h4 : n = "endif"
    · subst h4; exact ⟨a, rfl⟩
    rw [ite_eq_right h4]
    exact ⟨h1, fun h => h.elim h2 fun h => h.elim h3 h4⟩
  | _ =>
    rw [hl] at hk
    simp only at hk ⊢
    simp [hk]

theorem bare_ok {l : Line} (h : l.bare = .ok ()) : ∃ n, l.kind = .named n [] ∧ l.proper n = .ok () := by
  unfold Line.bare at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · cases h
  · cases h

/-- `#n` with nothing behind it. -/
theorem bare_sound {s : SLine} {l : Line} (h : SameLine s l) {n : String} {a : List Tok}
    (hk : l.kind = .named n a) (hb : l.bare = .ok ()) (strict : Bool) : s.Bare n strict := by
  obtain ⟨n', h1, h2⟩ := bare_ok hb
  rw [h1] at hk; cases hk
  exact ⟨_, kind_named h h1, fun _ => ⟨rfl, proper_ok h h2⟩⟩

theorem name_bare {s : SLine} {l : Line} (h : SameLine s l) {n : String} {a : List Tok}
    (hk : l.kind = .named n a) : s.Bare n false := ⟨_, kind_named h hk, by simp⟩

theorem closes_of {s : SLine} {n : String} {a : Text} (h : s.kind = .named n a)
    (hn : n = "elif" ∨ n = "else" ∨ n = "endif") : s.Closes := ⟨n, a, h, by simpa using hn⟩

/-! ## Skipped groups -/

/-- The rest of an if-section after its `#else`, if `seen`, or before that. -/
def TailS (strict : Bool) : Bool → List SLine → Prop
  | false, tl => Tail strict tl
  | true, tl => ∃ e : SLine, tl = [e] ∧ e.Bare "endif" strict

/-- What completes the if-sections that are open, and a group behind them. -/
def Rem : List Bool → List SLine → Prop
  | [], g => Group g
  | seen :: r, ls => ∃ g tl g', ls = g ++ tl ++ g' ∧ Group g ∧ TailS false seen tl ∧ Rem r g'

theorem Rem.line {s : SLine} (h1 : ¬ s.Opens) (h2 : ¬ s.Closes) : ∀ {stk : List Bool} {ls : List SLine},
    Rem stk ls → Rem stk (s :: ls)
  | [], _, h => Group.line h1 h2 h
  | _ :: _, _, ⟨g, tl, g', he, h3, h4, h5⟩ => ⟨s :: g, tl, g', by rw [he]; rfl, .line h1 h2 h3, h4, h5⟩

/-- An if-section, and what completes the ones around it. -/
theorem Rem.open {s : SLine} (h1 : s.Opens) {stk : List Bool} {ls : List SLine} (h : Rem (false :: stk) ls) :
    Rem stk (s :: ls) := by
  obtain ⟨g, tl, g', rfl, h2, h3, h4⟩ := h
  cases stk with
  | nil => simpa [Rem] using Group.ifSection h1 h2 h3 h4
  | cons seen r =>
    obtain ⟨g1, tl1, g1', rfl, h5, h6, h7⟩ := h4
    exact ⟨s :: g ++ tl ++ g1, tl1, g1', by simp, Group.ifSection h1 h2 h3 h5, h6, h7⟩

theorem Rem.elif {s : SLine} {a : Text} (h1 : s.kind = .named "elif" a) {stk : List Bool} {ls : List SLine}
    (h : Rem (false :: stk) ls) : Rem (false :: stk) (s :: ls) := by
  obtain ⟨g, tl, g', rfl, h2, h3, h4⟩ := h
  exact ⟨[], s :: g ++ tl, g', by simp, .nil, .elifGroup h1 h2 h3, h4⟩

theorem Rem.else {s : SLine} (h1 : s.Bare "else" false) {stk : List Bool} {ls : List SLine}
    (h : Rem (true :: stk) ls) : Rem (false :: stk) (s :: ls) := by
  obtain ⟨g, tl, g', rfl, h2, ⟨e, rfl, h3⟩, h4⟩ := h
  exact ⟨[], s :: g ++ [e], g', by simp, .nil, .elseGroup h1 h2 h3, h4⟩

theorem Rem.endif {s : SLine} (h1 : s.Bare "endif" false) {seen : Bool} {stk : List Bool} {ls : List SLine}
    (h : Rem stk ls) : Rem (seen :: stk) (s :: ls) := by
  refine ⟨[], [s], ls, by simp, .nil, ?_, h⟩
  cases seen with
  | false => exact .endif h1
  | true => exact ⟨s, rfl, h1⟩

/-- What a group ends before: nothing, or an `#elif`, `#else` or `#endif`. -/
def Ends (ls : List SLine) : Prop := ls = [] ∨ ∃ c r, ls = c :: r ∧ c.Closes

theorem skipGroup_sound : ∀ {ls : List Line} {stk : List Bool} {rest : List Line} {sls : List SLine},
    skipGroup stk ls = .ok rest → All2 SameLine sls ls → rest ≠ [] → ∃ g srest, sls = g ++ srest ∧
      All2 SameLine srest rest ∧ Rem stk g ∧ Ends srest
  | [], stk, rest, sls, h, _, hr => by
    simp only [skipGroup, Except.ok.injEq] at h; exact absurd h.symm hr
  | l :: ls, stk, rest, _, h, .cons (a := s) (as := sls) hs hls, hr => by
    have hc := cond_iff hs
    unfold skipGroup at h
    -- the line stands before what is skipped behind it
    have step : ∀ {stk' : List Bool}, skipGroup stk' ls = .ok rest →
        (∀ {g : List SLine}, Rem stk' g → Rem stk (s :: g)) →
        ∃ g srest, s :: sls = g ++ srest ∧ All2 SameLine srest rest ∧ Rem stk g ∧ Ends srest := by
      intro stk' h hk
      obtain ⟨g, srest, rfl, h1, h2, h3⟩ := skipGroup_sound h hls hr
      exact ⟨s :: g, srest, rfl, h1, hk h2, h3⟩
    have stop : ∀ {n : String} {a : List Tok}, l.kind = .named n a → (n = "elif" ∨ n = "else" ∨ n = "endif") →
        stk = [] → rest = l :: ls →
        ∃ g srest, s :: sls = g ++ srest ∧ All2 SameLine srest rest ∧ Rem stk g ∧ Ends srest := by
      rintro n a hk hn rfl rfl
      exact ⟨[], s :: sls, rfl, .cons hs hls, .nil, .inr ⟨s, sls, rfl, closes_of (kind_named hs hk) hn⟩⟩
    split at h <;> rename_i hd <;> rw [hd] at hc <;> simp only at hc
    · exact step h (Rem.line hc.1 hc.2)
    · exact step h (Rem.open hc.1)
    · obtain ⟨a, hc⟩ := hc
      split at h
      · cases h; exact stop hc (.inl rfl) rfl rfl
      · split at h
        · cases h
        · rename_i hs'; simp only [Bool.not_eq_true] at hs'; subst hs'
          exact step h (Rem.elif (kind_named hs hc))
    · obtain ⟨a, hc⟩ := hc
      split at h
      · cases h; exact stop hc (.inr (.inl rfl)) rfl rfl
      · split at h
        · cases h
        · rename_i hs'; simp only [Bool.not_eq_true] at hs'; subst hs'
          exact step h (Rem.else (name_bare hs hc))
    · obtain ⟨a, hc⟩ := hc
      split at h
      · cases h; exact stop hc (.inr (.inr rfl)) rfl rfl
      · exact step h (Rem.endif (name_bare hs hc))

/-- What completes the if-sections inside of a skipped group, and the section around it. -/
def RemS (seen : Bool) (stk : List Bool) (ls : List SLine) : Prop :=
  ∃ g tl, ls = g ++ tl ∧ Rem stk g ∧ TailS true seen tl

theorem skipRest_sound : ∀ {ls : List Line} {seen : Bool} {stk : List Bool} {rest : List Line}
    {sls : List SLine}, skipRest seen stk ls = .ok rest → All2 SameLine sls ls →
    ∃ g srest, sls = g ++ srest ∧ All2 SameLine srest rest ∧ RemS seen stk g
  | [], _, _, _, _, h, _ => by cases h
  | l :: ls, seen, stk, rest, _, h, .cons (a := s) (as := sls) hs hls => by
    have hc := cond_iff hs
    unfold skipRest at h
    have step : ∀ {seen' : Bool} {stk' : List Bool}, skipRest seen' stk' ls = .ok rest →
        (∀ {g : List SLine}, RemS seen' stk' g → RemS seen stk (s :: g)) →
        ∃ g srest, s :: sls = g ++ srest ∧ All2 SameLine srest rest ∧ RemS seen stk g := by
      intro seen' stk' h hk
      obtain ⟨g, srest, rfl, h1, h2⟩ := skipRest_sound h hls
      exact ⟨s :: g, srest, rfl, h1, hk h2⟩
    have inner : ∀ {stk' : List Bool}, (∀ {g : List SLine}, Rem stk' g → Rem stk (s :: g)) →
        ∀ {g : List SLine}, RemS seen stk' g → RemS seen stk (s :: g) := by
      rintro stk' h _ ⟨g, tl, rfl, h1, h2⟩
      exact ⟨s :: g, tl, rfl, h h1, h2⟩
    split at h <;> rename_i hd <;> rw [hd] at hc <;> simp only at hc
    · exact step h (inner (Rem.line hc.1 hc.2))
    · exact step h (inner (Rem.open hc.1))
    · obtain ⟨a, hc⟩ := hc
      split at h
      · split at h
        · cases h
        · rename_i hs'; simp only [Bool.not_eq_true] at hs'; subst hs'
          refine step h ?_
          rintro _ ⟨g, tl, rfl, h1, h2⟩
          exact ⟨[], s :: g ++ tl, by simp, .nil, .elifGroup (kind_named hs hc) h1 h2⟩
      · split at h
        · cases h
        · rename_i hs'; simp only [Bool.not_eq_true] at hs'; subst hs'
          exact step h (inner (Rem.elif (kind_named hs hc)))
    · obtain ⟨a, hc⟩ := hc
      split at h
      · split at h
        · cases h
        · rename_i hs'; simp only [Bool.not_eq_true] at hs'; subst hs'
          split at h
          · rename_i hb
            refine step h ?_
            rintro _ ⟨g, tl, rfl, h1, ⟨e, rfl, h2⟩⟩
            exact ⟨[], s :: g ++ [e], by simp, .nil, .elseGroup (bare_sound hs hc hb _) h1 h2⟩
          · cases h
      · split at h
        · cases h
        · rename_i hs'; simp only [Bool.not_eq_true] at hs'; subst hs'
          exact step h (inner (Rem.else (name_bare hs hc)))
    · obtain ⟨a, hc⟩ := hc
      split at h
      · split at h
        · rename_i hb
          cases h
          refine ⟨[s], sls, rfl, hls, [], [s], rfl, .nil, ?_⟩
          have := bare_sound hs hc hb true
          cases seen with
          | false => exact .endif this
          | true => exact ⟨s, rfl, this⟩
        · cases h
      · exact step h (inner (Rem.endif (name_bare hs hc)))

/-! ## One split -/

theorem kinds_exclusive {l : SLine} (h : l.Opens) : ¬ l.Closes := by
  obtain ⟨n, a, h1, h2⟩ := h
  rintro ⟨n', a', h3, h4⟩
  rw [h1] at h3; cases h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 h4
  rcases h2 with rfl | rfl | rfl <;> exact absurd h4 (by decide)

theorem tail_starts {strict : Bool} {tl : List SLine} (h : Tail strict tl) : ∃ c r, tl = c :: r ∧ c.Closes := by
  cases h with
  | endif h => obtain ⟨a, h, -⟩ := h; exact ⟨_, _, rfl, closes_of h (.inr (.inr rfl))⟩
  | elseGroup h => obtain ⟨a, h, -⟩ := h; exact ⟨_, _, rfl, closes_of h (.inr (.inl rfl))⟩
  | elifGroup h => exact ⟨_, _, rfl, closes_of h (.inl rfl)⟩

/-- What a list of lines begins with is one group, if a group is followed by an `#elif`, `#else` or
`#endif`, or by nothing; and one if-section. -/
theorem split_unique' : (∀ (n : Nat) {g g' x x' : List SLine}, g.length < n → Group g → Group g' → Ends x →
      Ends x' → g ++ x = g' ++ x' → g = g' ∧ x = x') ∧
    ∀ (n : Nat) {s s' : Bool} {tl tl' x x' : List SLine}, tl.length < n → Tail s tl → Tail s' tl' →
      tl ++ x = tl' ++ x' → tl = tl' ∧ x = x' := by
  -- by the length, for both together
  have main : ∀ n : Nat, (∀ {g g' x x' : List SLine}, g.length < n → Group g → Group g' → Ends x →
        Ends x' → g ++ x = g' ++ x' → g = g' ∧ x = x') ∧
      ∀ {s s' : Bool} {tl tl' x x' : List SLine}, tl.length < n → Tail s tl → Tail s' tl' →
        tl ++ x = tl' ++ x' → tl = tl' ∧ x = x' := by
    intro n
    induction n with
    | zero => exact ⟨fun h => by omega, fun h => by omega⟩
    | succ n ih =>
      obtain ⟨ihg, iht⟩ := ih
      -- a group does not begin with what ends one
      have no : ∀ {g x x' : List SLine}, Group g → Ends x → x = g ++ x' → g = [] := by
        intro g x x' h hx he
        cases h with
        | nil => rfl
        | line _ h =>
          rcases hx with rfl | ⟨c, r, rfl, hc⟩
          · cases he
          · cases he; exact absurd hc h
        | ifSection h =>
          rcases hx with rfl | ⟨c, r, rfl, hc⟩
          · simp at he
          · simp only [List.cons_append, List.cons.injEq] at he
            exact absurd hc (he.1 ▸ kinds_exclusive h)
      have ends : ∀ {tl y : List SLine} {s : Bool}, Tail s tl → Ends (tl ++ y) := by
        intro tl y s h
        obtain ⟨c, r, rfl, hc⟩ := tail_starts h
        exact .inr ⟨c, r ++ y, rfl, hc⟩
      refine ⟨?_, ?_⟩
      · intro g g' x x' hn hg hg' hx hx' he
        by_cases h0 : g = []
        · subst h0
          cases no hg' hx he
          exact ⟨rfl, he⟩
        by_cases h0' : g' = []
        · subst h0'
          exact absurd (no hg hx' he.symm) h0
        cases hg with
        | nil => exact absurd rfl h0
        | line h1 h2 h3 =>
          cases hg' with
          | nil => exact absurd rfl h0'
          | line _ _ h4 =>
            simp only [List.cons_append, List.cons.injEq] at he
            obtain ⟨rfl, he⟩ := he
            obtain ⟨rfl, rfl⟩ := ihg (by simp at hn; omega) h3 h4 hx hx' he
            exact ⟨rfl, rfl⟩
          | ifSection h4 =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd h4 (he.1 ▸ h1)
        | ifSection h1 h2 h3 h4 =>
          cases hg' with
          | nil => exact absurd rfl h0'
          | line h5 =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd h1 (he.1 ▸ h5)
          | ifSection _ h6 h7 h8 =>
            simp only [List.cons_append, List.append_assoc, List.cons.injEq] at he
            obtain ⟨rfl, he⟩ := he
            simp only [List.length_append, List.length_cons] at hn
            obtain ⟨rfl, he2⟩ := ihg (by omega) h2 h6 (ends h3) (ends h7) he
            obtain ⟨rfl, he3⟩ := iht (by omega) h3 h7 he2
            obtain ⟨rfl, rfl⟩ := ihg (by omega) h4 h8 hx hx' he3
            exact ⟨rfl, rfl⟩
      · intro s s' tl tl' x x' hn h h' he
        have clash : ∀ {c c' : SLine} {n n' : String} {a a' : Text}, c.kind = .named n a → c'.kind = .named n' a' →
            c = c' → n = n' := by
          rintro c _ n n' a a' h1 h2 rfl; rw [h1] at h2; cases h2; rfl
        have cl : ∀ {f : SLine} {b : Bool} {y : List SLine}, f.Bare "endif" b → Ends (f :: y) := by
          rintro f b y ⟨a, h, -⟩; exact .inr ⟨f, y, rfl, closes_of h (.inr (.inr rfl))⟩
        cases h with
        | endif h1 =>
          obtain ⟨_, h1, -⟩ := h1
          cases h' with
          | endif => simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
                     exact ⟨by rw [he.1], he.2⟩
          | elseGroup h2 =>
            obtain ⟨_, h2, -⟩ := h2
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd (clash h1 h2 he.1) (by decide)
          | elifGroup h2 =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd (clash h1 h2 he.1) (by decide)
        | elseGroup h1 h3 h4 =>
          obtain ⟨_, h1, -⟩ := h1
          cases h' with
          | endif h2 =>
            obtain ⟨_, h2, -⟩ := h2
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd (clash h1 h2 he.1) (by decide)
          | elseGroup _ h5 h6 =>
            simp only [List.cons_append, List.append_assoc, List.cons.injEq, List.nil_append] at he
            obtain ⟨rfl, he⟩ := he
            obtain ⟨rfl, he2⟩ := ihg (by simp at hn; omega) h3 h5 (cl h4) (cl h6) he
            cases he2; exact ⟨rfl, rfl⟩
          | elifGroup h2 =>
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd (clash h1 h2 he.1) (by decide)
        | elifGroup h1 h3 h4 =>
          cases h' with
          | endif h2 =>
            obtain ⟨_, h2, -⟩ := h2
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd (clash h1 h2 he.1) (by decide)
          | elseGroup h2 =>
            obtain ⟨_, h2, -⟩ := h2
            simp only [List.cons_append, List.cons.injEq] at he
            exact absurd (clash h1 h2 he.1) (by decide)
          | elifGroup _ h5 h6 =>
            simp only [List.cons_append, List.append_assoc, List.cons.injEq] at he
            obtain ⟨rfl, he⟩ := he
            simp only [List.length_append, List.length_cons] at hn
            obtain ⟨rfl, he2⟩ := ihg (by omega) h3 h5 (ends h4) (ends h6) he
            obtain ⟨rfl, rfl⟩ := iht (by omega) h4 h6 he2
            exact ⟨rfl, rfl⟩
  exact ⟨fun n => (main n).1, fun n => (main n).2⟩

theorem group_unique {g g' x x' : List SLine} (h : Group g) (h' : Group g') (hx : Ends x) (hx' : Ends x')
    (he : g ++ x = g' ++ x') : g = g' ∧ x = x' :=
  split_unique'.1 _ (Nat.lt_succ_self _) h h' hx hx' he

theorem tail_unique {s s' : Bool} {tl tl' x x' : List SLine} (h : Tail s tl) (h' : Tail s' tl')
    (he : tl ++ x = tl' ++ x') : tl = tl' ∧ x = x' :=
  split_unique'.2 _ (Nat.lt_succ_self _) h h' he

theorem tail_ends {s : Bool} {tl y : List SLine} (h : Tail s tl) : Ends (tl ++ y) := by
  obtain ⟨c, r, rfl, hc⟩ := tail_starts h
  exact .inr ⟨c, r ++ y, rfl, hc⟩

end safecc.Front.PP
