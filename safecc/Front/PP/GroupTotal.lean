-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.DirectTotal

/-!
# Lines and groups: what has a meaning is read

The other direction of `safecc.Front.PP.Group`: `skipGroup` and `skipRest` skip the groups of the specification.
And what the lines of a file have that the specification does not speak of (`LineOk`), so that two definitions that are
one for it (§6.10.3p1, p2) are one for the preprocessor (`macro_inj`).
-/

namespace safecc.Front.PP

open safecc.Front (Item skipGroup skipRest noSpace)

/-! ## Tokens and macros -/

/-- Behind the first token of a line none begins one, and none is out of macro replacement. -/
def LineOk (l : Line) : Prop := ∀ t ∈ l.toks.drop 1, t.bol = false ∧ t.fixed = false

/-- The line of the preprocessor is that of the specification. -/
def LineFor (s : SLine) (l : Line) : Prop := SameLine s l ∧ LineOk l

theorem toLines_ok : ∀ {is : List Item} {ns : List Nat} {toks : List Tok} {items : List Item} {ws : Bool},
    (∀ t ∈ toks.reverse.drop 1, t.bol = false ∧ t.fixed = false) → ∀ l ∈ toLines is ns toks items ws, LineOk l
  | [], _, _, _, _, _, l, h => by simp [toLines] at h
  | it :: rest, ns, toks, items, ws, ht, l, h => by
    unfold toLines at h
    cases it with
    | nl =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ht
      · exact toLines_ok (by simp) l h
    | ws s => exact toLines_ok ht l h
    | tok k s =>
      refine toLines_ok ?_ l h
      intro t h1
      rw [List.reverse_cons] at h1
      cases h2 : toks with
      | nil => rw [h2] at h1; simp at h1
      | cons a b =>
        rw [List.drop_append_of_le_length (by rw [h2]; simp)] at h1
        rcases List.mem_append.1 h1 with h1 | h1
        · exact ht t h1
        · rw [List.mem_singleton.1 h1, h2]; exact ⟨rfl, rfl⟩

theorem all2_and {α β : Type} {R : α → β → Prop} {P : β → Prop} {as : List α} {bs : List β} (h : All2 R as bs)
    (hp : ∀ b ∈ bs, P b) : All2 (fun a b => R a b ∧ P b) as bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons ⟨h, hp _ (List.mem_cons_self ..)⟩ (ih fun b hb => hp b (List.mem_cons_of_mem _ hb))

theorem all2_same {as : List SLine} {bs : List Line} (h : All2 LineFor as bs) : All2 SameLine as bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.1 ih

/-- A file with a meaning is read, and its lines are those that it has. -/
theorem fileLines_total {src : String} {sls : List SLine} (h : FileIs src.toList sls) :
    ∃ ls, fileLines src = .ok ls ∧ All2 LineFor sls ls := by
  cases h1 : fileLines src with
  | error e => exact absurd h (fileLines_none h1 sls)
  | ok ls =>
    obtain ⟨sls', h2, h3⟩ := fileLines_sound h1
    cases fileIs_unique h h2
    refine ⟨ls, rfl, all2_and h3 ?_⟩
    unfold fileLines at h1
    obtain ⟨cs, -, h1⟩ := except_bind_ok h1
    obtain ⟨is, -, h1⟩ := except_bind_ok h1
    split at h1
    · cases h1
    · cases h1; exact toLines_ok (by simp)

/-- What `parseDefine` leaves in a definition. -/
def MacroOk (m : Macro) : Prop :=
  (∀ t ∈ m.body, t.bol = false) ∧ (m.params = none → m.variadic = false) ∧
    ∀ ps, m.params = some ps → (params ps m.variadic).Nodup

theorem text_inj {a b : List Tok} (ha : ∀ t ∈ a, t.bol = false) (hb : ∀ t ∈ b, t.bol = false) (h : text a = text b) :
    a = b := by
  have h1 := flag_text a
  rw [h, flag_text b] at h1
  replace h1 := congrArg Prod.fst h1
  simp only at h1
  clear h
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => cases h1
  | cons t a ih =>
    cases b with
    | nil => cases h1
    | cons u b =>
      simp only [List.map_cons, List.cons.injEq] at h1
      rw [ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h1.2]
      congr 1
      have h2 := ha t (List.mem_cons_self ..)
      have h3 := hb u (List.mem_cons_self ..)
      have h4 := h1.1
      cases t; cases u
      simp only [ft, Tok.pp, FElt.tok.injEq, PTok.mk.injEq] at h2 h3 h4 ⊢
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h4
      rw [h2, h3]

/-- Definitions that are one for the specification are one for the preprocessor (§6.10.3p1, p2). -/
theorem macro_inj {m m' : Macro} (h : MacroOk m) (h' : MacroOk m') (he : m.def = m'.def) : m = m' := by
  obtain ⟨p, v, b⟩ := m
  obtain ⟨p', v', b'⟩ := m'
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨h1', h2', -⟩ := h'
  simp only [Macro.def] at he h1 h2 h1' h2'
  cases p with
  | none =>
    cases p' with
    | some => cases he
    | none => cases h2 rfl; cases h2' rfl; rw [text_inj h1 h1' (Def.obj.inj he)]
  | some ps =>
    cases p' with
    | none => cases he
    | some ps' =>
      simp only [Def.fn.injEq] at he
      obtain ⟨rfl, rfl, he⟩ := he
      rw [text_inj h1 h1' he]

theorem parseDefine_ok {a : List Tok} {n : String} {m : Macro} (ha : ∀ t ∈ a, t.bol = false)
    (h : parseDefine a = .ok (n, m)) : MacroOk m := by
  cases a with
  | nil => cases h
  | cons x rest =>
    have body : ∀ {b : List Tok}, (∀ t ∈ b, t ∈ rest) → ∀ t ∈ noSpace (b.map ({ · with line := 0 })), t.bol = false := by
      intro b hb t ht
      cases b with
      | nil => cases ht
      | cons u b =>
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ha u (List.mem_cons_of_mem _ (hb u (List.mem_cons_self ..)))
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
          exact ha w (List.mem_cons_of_mem _ (hb w (List.mem_cons_of_mem _ hw)))
    unfold parseDefine at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · rename_i lp r
      split at h
      · split at h
        · cases h
        rename_i v hv
        obtain ⟨ps, va, rest⟩ := v
        simp only [params_eq] at h
        split at h
        · cases h
        split at h
        · cases h
        split at h
        · cases h
        cases h
        obtain ⟨inner, rp, ps', rfl, -, -, rfl, -, h6, h7⟩ := params_sound hv
        refine ⟨body fun t ht => by simp [ht], by simp, fun ps hps => ?_⟩
        cases hps
        show (params _ va).Nodup
        unfold params
        split
        · exact List.nodup_append.2 ⟨h6, by simp, fun x hx y hy => by
            rw [List.mem_singleton.1 hy]; exact (h7 x hx).1⟩
        · exact h6
      · split at h
        · cases h
        split at h
        · cases h
        split at h
        · cases h
        cases h
        exact ⟨body fun t ht => ht, by simp, by simp⟩
    · cases h; exact ⟨by simp, by simp, by simp⟩

/-! ## Lines -/

/-- A directive of the specification is one of the preprocessor. -/
theorem kind_back {s : SLine} {l : Line} (h : SameLine s l) {n : String} {a : Text} (hk : s.kind = .named n a) :
    ∃ b, l.kind = .named n b ∧ a = text b := by
  have := kind_eq h
  rw [hk] at this
  cases hl : l.kind with
  | named m b => rw [hl] at this; cases this; exact ⟨b, rfl, rfl⟩
  | _ => rw [hl] at this; cases this

theorem text_nil {b : List Tok} (h : text b = []) : b = [] := by
  cases b with
  | nil => rfl
  | cons t b => simp [text] at h

theorem bare_total {s : SLine} {l : Line} (h : SameLine s l) {n : String} (hb : s.Bare n true) : l.bare = .ok () := by
  obtain ⟨a, h1, h2⟩ := hb
  obtain ⟨rfl, h3⟩ := h2 rfl
  obtain ⟨b, h4, h5⟩ := kind_back h h1
  cases text_nil h5.symm
  unfold Line.bare
  rw [h4]; exact proper_total h h3 n

theorem cond_named {l : Line} {n : String} {b : List Tok} (h : l.kind = .named n b) : l.cond =
    if n = "if" ∨ n = "ifdef" ∨ n = "ifndef" then some .opens
    else if n = "elif" then some .elif
    else if n = "else" then some .else
    else if n = "endif" then some .endif
    else none := by unfold Line.cond; rw [h]

/-! ## Skipped groups -/

/-- What the first line of a list is that completes the if-sections that are open. -/
theorem Rem.first {s : SLine} : ∀ {stk : List Bool} {g : List SLine}, Rem stk (s :: g) →
    (¬ s.Opens ∧ ¬ s.Closes ∧ Rem stk g) ∨ (s.Opens ∧ Rem (false :: stk) g) ∨
    (∃ r, stk = false :: r ∧ (∃ a, s.kind = .named "elif" a) ∧ Rem (false :: r) g) ∨
    (∃ r, stk = false :: r ∧ (∃ a, s.kind = .named "else" a) ∧ Rem (true :: r) g) ∨
    (∃ b r, stk = b :: r ∧ (∃ a, s.kind = .named "endif" a) ∧ Rem r g)
  | [], g, h => by
    generalize hT : s :: g = T at h
    cases h with
    | nil => cases hT
    | line h1 h2 h3 => cases hT; exact .inl ⟨h1, h2, h3⟩
    | @ifSection i g0 tl ls h1 h2 h3 h4 =>
      simp only [List.cons_append, List.cons.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      exact .inr (.inl ⟨h1, g0, tl, ls, rfl, h2, h3, h4⟩)
  | seen :: r, g, h => by
    obtain ⟨g1, tl1, g1', he, h1, h2, h3⟩ := h
    cases h1 with
    | nil =>
      cases seen with
      | true =>
        obtain ⟨e, rfl, a, hk, -⟩ := h2
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .inr (.inr (.inr (.inr ⟨_, _, rfl, ⟨a, hk⟩, h3⟩)))
      | false =>
        cases (show Tail false tl1 from h2) with
        | endif hb =>
          obtain ⟨a, hk, -⟩ := hb
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .inr (.inr (.inr (.inr ⟨_, _, rfl, ⟨a, hk⟩, h3⟩)))
        | @elseGroup _ e f g2 hb hg hf =>
          obtain ⟨a, hk, -⟩ := hb
          simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .inr (.inr (.inr (.inl ⟨_, rfl, ⟨a, hk⟩, g2, [f], g1', by simp, hg, ⟨f, rfl, hf⟩, h3⟩)))
        | @elifGroup _ e a g2 tl2 hk hg ht =>
          simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .inr (.inr (.inl ⟨_, rfl, ⟨a, hk⟩, g2, tl2, g1', by simp, hg, ht, h3⟩))
    | line h4 h5 h6 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inl ⟨h4, h5, _, tl1, g1', by simp, h6, h2, h3⟩
    | @ifSection i g0 tl ls h4 h5 h6 h7 =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inl ⟨h4, g0, tl, ls ++ (tl1 ++ g1'), by simp, h5, h6, ls, tl1, g1', by simp, h7, h2, h3⟩)

theorem Rem.nil_stk {stk : List Bool} (h : Rem stk []) : stk = [] := by
  cases stk with
  | nil => rfl
  | cons seen r =>
    obtain ⟨g, tl, g', he, -, h2, -⟩ := h
    simp only [List.nil_eq, List.append_eq_nil_iff] at he
    obtain ⟨⟨-, rfl⟩, -⟩ := he
    cases seen with
    | false => obtain ⟨_, _, h, -⟩ := tail_starts (show Tail false [] from h2); cases h
    | true => obtain ⟨_, h, -⟩ := h2; cases h

theorem none_cond {s : SLine} {l : Line} (hs : SameLine s l) (h1 : ¬ s.Opens) (h2 : ¬ s.Closes) : l.cond = none := by
  have hc := cond_iff hs
  cases h : l.cond with
  | none => rfl
  | some d =>
    rw [h] at hc
    cases d with
    | opens => exact absurd hc.1 h1
    | elif => obtain ⟨a, ha⟩ := hc; exact absurd (closes_of (kind_named hs ha) (.inl rfl)) h2
    | «else» => obtain ⟨a, ha⟩ := hc; exact absurd (closes_of (kind_named hs ha) (.inr (.inl rfl))) h2
    | endif => obtain ⟨a, ha⟩ := hc; exact absurd (closes_of (kind_named hs ha) (.inr (.inr rfl))) h2

theorem opens_cond {s : SLine} {l : Line} (hs : SameLine s l) (h : s.Opens) : l.cond = some .opens := by
  obtain ⟨n, a, hk, hn⟩ := h
  obtain ⟨b, hb, -⟩ := kind_back hs hk
  rw [cond_named hb, ite_eq_left (by simpa using hn)]

theorem named_cond {s : SLine} {l : Line} (hs : SameLine s l) {n : String} {a : Text} (h : s.kind = .named n a) :
    (n = "elif" → l.cond = some .elif) ∧ (n = "else" → l.cond = some .else) ∧ (n = "endif" → l.cond = some .endif) := by
  obtain ⟨b, hb, -⟩ := kind_back hs h
  rw [cond_named hb]
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> rfl

/-- `skipGroup` finds the end of a group. -/
theorem skipGroup_total : ∀ {g : List SLine} {stk : List Bool} {srest : List SLine} {ls : List Line},
    All2 LineFor (g ++ srest) ls → Rem stk g → Ends srest → ∃ rest, skipGroup stk ls = .ok rest ∧ All2 LineFor srest rest
  | [], stk, srest, ls, hls, h, he => by
    cases h.nil_stk
    rw [List.nil_append] at hls
    rcases he with rfl | ⟨c, r, rfl, n, a, hk, hn⟩
    · cases hls; exact ⟨[], by simp [skipGroup], .nil⟩
    · cases hls with
      | @cons _ l _ ls hs hls =>
        refine ⟨l :: ls, ?_, .cons hs hls⟩
        obtain ⟨h1, h2, h3⟩ := named_cond hs.1 hk
        unfold skipGroup
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl
        · rw [h1 rfl]
        · rw [h2 rfl]
        · rw [h3 rfl]
  | s :: g, stk, srest, _, .cons (b := l) (bs := ls) hs hls, h, he => by
    unfold skipGroup
    rcases h.first with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨r, rfl, ⟨a, hk⟩, h2⟩ | ⟨r, rfl, ⟨a, hk⟩, h2⟩ | ⟨b, r, rfl, ⟨a, hk⟩, h2⟩
    · rw [none_cond hs.1 h1 h2]; exact skipGroup_total hls h3 he
    · rw [opens_cond hs.1 h1]; exact skipGroup_total hls h2 he
    · rw [(named_cond hs.1 hk).1 rfl]; exact skipGroup_total hls h2 he
    · rw [(named_cond hs.1 hk).2.1 rfl]; exact skipGroup_total hls h2 he
    · rw [(named_cond hs.1 hk).2.2 rfl]; exact skipGroup_total hls h2 he

/-- `skipRest` finds the end of an if-section. -/
theorem skipRest_total : ∀ {g : List SLine} {seen : Bool} {stk : List Bool} {srest : List SLine} {ls : List Line},
    All2 LineFor (g ++ srest) ls → RemS seen stk g → ∃ rest, skipRest seen stk ls = .ok rest ∧ All2 LineFor srest rest
  | [], seen, stk, srest, ls, hls, h => by
    obtain ⟨g, tl, he, -, h2⟩ := h
    simp only [List.nil_eq, List.append_eq_nil_iff] at he
    obtain ⟨-, rfl⟩ := he
    cases seen with
    | false => obtain ⟨_, _, h, -⟩ := tail_starts (show Tail true [] from h2); cases h
    | true => obtain ⟨_, h, -⟩ := h2; cases h
  | s :: g, seen, stk, srest, _, .cons (b := l) (bs := ls) hs hls, h => by
    obtain ⟨g0, tl, he, h1, h2⟩ := h
    unfold skipRest
    cases g0 with
    | cons x g0 =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have go : ∀ {stk'}, Rem stk' g0 → RemS seen stk' (g0 ++ tl) := fun h => ⟨g0, tl, rfl, h, h2⟩
      rcases h1.first with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨r, rfl, ⟨a, hk⟩, h2⟩ | ⟨r, rfl, ⟨a, hk⟩, h2⟩ | ⟨b, r, rfl, ⟨a, hk⟩, h2⟩
      · rw [none_cond hs.1 h1 h2]; exact skipRest_total hls (go h3)
      · rw [opens_cond hs.1 h1]; exact skipRest_total hls (go h2)
      · rw [(named_cond hs.1 hk).1 rfl]; exact skipRest_total hls (go h2)
      · rw [(named_cond hs.1 hk).2.1 rfl]; exact skipRest_total hls (go h2)
      · rw [(named_cond hs.1 hk).2.2 rfl]; exact skipRest_total hls (go h2)
    | nil =>
      cases h1.nil_stk
      rw [List.nil_append] at he
      have last : s.Bare "endif" true → g = [] → ∃ rest, (match l.cond with
          | none => skipRest seen [] ls
          | some .opens => skipRest seen [false] ls
          | some .elif => if seen then afterElse "elif" else skipRest seen [] ls
          | some .else =>
            if seen then afterElse "else"
            else match l.bare with
              | .ok () => skipRest true [] ls
              | .error e => .error e
          | some .endif => match l.bare with
            | .ok () => .ok ls
            | .error e => .error e : Except String (List Line)) = .ok rest ∧ All2 LineFor srest rest := by
        rintro hb rfl
        have hb' := hb
        obtain ⟨a, hk, -⟩ := hb'
        rw [(named_cond hs.1 hk).2.2 rfl, bare_total hs.1 hb]
        exact ⟨ls, rfl, hls⟩
      cases seen with
      | true =>
        obtain ⟨e, rfl, hb⟩ := h2
        cases he; exact last hb rfl
      | false =>
        cases (show Tail true tl from h2) with
        | endif hb => cases he; exact last hb rfl
        | @elseGroup _ e f g2 hb hg hf =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hb' := hb
          obtain ⟨a, hk, -⟩ := hb'
          rw [(named_cond hs.1 hk).2.1 rfl, bare_total hs.1 hb]
          exact skipRest_total hls ⟨g2, [f], rfl, hg, f, rfl, hf⟩
        | @elifGroup _ e a g2 tl2 hk hg ht =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          rw [(named_cond hs.1 hk).1 rfl]
          exact skipRest_total hls ⟨g2, tl2, rfl, hg, ht⟩

end safecc.Front.PP
