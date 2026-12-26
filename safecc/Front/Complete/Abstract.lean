-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Direct

/-!
# The parser reads abstract declarators, and type names
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

/-- The suffixes of an abstract declarator, one after the other. -/
inductive Suffixes : List (List Tree) → Names → Names → Prop
  | nil {Γ : Names} : Suffixes [] Γ Γ
  | array {ss : List Sym} {us : List Tree} {l : List (List Tree)} {Γ Γ₁ Γ' : Names} : ss ∈ arrayForms →
      Part ss us Γ Γ₁ → Suffixes l Γ₁ Γ' → Suffixes ((pt "[" :: us) :: l) Γ Γ'
  | func {ss : List Sym} {us : List Tree} {l : List (List Tree)} {Γ Γ₁ Γ' : Names} : ss ∈ funcForms →
      ss ≠ [.n .identifierList, .t (.punct ")")] → Part ss us Γ Γ₁ → Suffixes l Γ₁ Γ' →
      Suffixes ((pt "(" :: us) :: l) Γ Γ'

/-- The direct abstract declarator in front of a suffix. -/
def front (d : DirectDecl) : List Tree := if d.isNone then [] else [d.absTree]

/-- The suffixes behind an abstract declarator, or at its beginning. -/
theorem abs_loop (g : Good N) : ∀ (l : List (List Tree)) {Γ₁ Γ' : Names} {d : DirectDecl}
    {s : PState} {r : List Token} {n : Nat}, Suffixes l Γ₁ Γ' → (∀ us ∈ l, ∀ u ∈ us, sizeOf u < N) →
    next r ∉ dclCont → At s Γ₁ (yieldss l ++ r) → 32 * (yieldss l ++ r).length + 1 ≤ n → d.hasName = false →
    Runs (declSuffix n d) s fun d' s' => At s' Γ' r ∧ d'.hasName = false ∧ (l ≠ [] ∨ d.isNone = false → d'.isNone = false) ∧
      front d' = l.foldl (fun t us => [.node .directAbstractDeclarator (t ++ us)]) (front d)
  | [], Γ₁, Γ', d, s, r, n, hl, _, hr, ha, hn, hd => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hl
    have ha : At s Γ₁ r := by simpa [yieldss] using ha
    unfold declSuffix
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ s ⟨rfl, rfl⟩
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ s ⟨rfl, rfl⟩
    exact .pure ⟨ha, hd, by simp, rfl⟩
  | us :: l, Γ₁, Γ', d, s, r, n, hl, hz, hr, ha, hn, hd => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hz' : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N := fun v hv => hz v (by simp [hv])
    have hz0 : ∀ u ∈ us, sizeOf u < N := hz us (by simp)
    have e1 : yieldss (us :: l) ++ r = yields us ++ (yieldss l ++ r) := by simp [yieldss]
    rw [e1] at ha hn
    cases hl with
    | array h4 h5 h3 =>
      simp only [yields_cons, yield_pt, List.cons_append, List.nil_append] at ha hn
      refine array_then g h4 h5 (fun u hu => hz0 u (by simp [hu])) ha hn fun qs size s1 e a1 a2 a3 => ?_
      refine (abs_loop g l h3 hz' hr a1 a3 (by rw [DirectDecl.hasName]; exact hd)).mono ?_
      rintro d' s2 ⟨a4, a5, a6, a7⟩
      refine ⟨a4, a5, fun _ => a6 (.inr rfl), ?_⟩
      rw [a7, List.foldl_cons]
      congr 1
      show [DirectDecl.absTree _] = _
      rw [DirectDecl.absTree.eq_def, ← e]; cases size <;> simp [front]
    | func h4 h0 h5 h3 =>
      simp only [yields_cons, yield_pt, List.cons_append, List.nil_append] at ha hn
      refine func_then g h4 h5 (fun u hu => hz0 u (by simp [hu])) ha hn fun ps v s1 a1 _ _ e _ a3 => ?_
      refine (abs_loop g l h3 hz' hr a1 a3 (by rw [DirectDecl.hasName]; exact hd)).mono ?_
      rintro d' s2 ⟨a4, a5, a6, a7⟩
      refine ⟨a4, a5, fun _ => a6 (.inr rfl), ?_⟩
      rw [a7, List.foldl_cons]
      congr 1
      show [DirectDecl.absTree _] = _
      rw [DirectDecl.absTree.eq_def, ← e h0]; simp [front]

theorem abs_forms {ss : List Sym} (h : ss ∈ prods .directAbstractDeclarator) :
    ∃ a, (a = [] ∨ a = [.n .directAbstractDeclarator]) ∧ ((∃ ss' ∈ arrayForms, ss = a ++ .t (.punct "[") :: ss') ∨
      (∃ ss' ∈ funcForms, ss' ≠ [.n .identifierList, .t (.punct ")")] ∧ ss = a ++ .t (.punct "(") :: ss') ∨
      ss = a ++ [.t (.punct "["), .t (.punct "*"), .t (.punct "]")] ∨
      a = [] ∧ ss = [.t (.punct "("), .n .abstractDeclarator, .t (.punct ")")]) := by
  have : ∀ ss ∈ prods .directAbstractDeclarator, ∃ a ∈ [[], [Sym.n .directAbstractDeclarator]],
      ((∃ ss' ∈ arrayForms, ss = a ++ .t (.punct "[") :: ss') ∨
      (∃ ss' ∈ funcForms, ss' ≠ [.n .identifierList, .t (.punct ")")] ∧ ss = a ++ .t (.punct "(") :: ss') ∨
      ss = a ++ [.t (.punct "["), .t (.punct "*"), .t (.punct "]")] ∨
      a = [] ∧ ss = [.t (.punct "("), .n .abstractDeclarator, .t (.punct ")")]) := by decide +kernel
  obtain ⟨a, h1, h2⟩ := this ss h
  exact ⟨a, by simpa using h1, h2⟩

theorem Suffixes.append {l l' : List (List Tree)} {Γ Γ₁ Γ' : Names} (h : Suffixes l Γ Γ₁) (h' : Suffixes l' Γ₁ Γ') :
    Suffixes (l ++ l') Γ Γ' := by
  induction h with
  | nil => exact h'
  | array h1 h2 _ ih => exact .array h1 h2 (ih h')
  | func h1 h0 h2 _ ih => exact .func h1 h0 h2 (ih h')

/-- A direct abstract declarator: perhaps one in parentheses, and its suffixes. -/
theorem abs_unroll {t : Tree} {Γ Γ' : Names} (h : Is .directAbstractDeclarator t Γ Γ') : ∃ b l Γ₀,
    Suffixes l Γ₀ Γ' ∧ [t] = l.foldl (fun t us => [.node .directAbstractDeclarator (t ++ us)]) b ∧
    t.yield = yields b ++ yieldss l ∧ (∀ us ∈ l, ∀ u ∈ us, sizeOf u < sizeOf t) ∧
    (b = [] ∧ Γ₀ = Γ ∧ l ≠ [] ∨ ∃ D, b = [.node .directAbstractDeclarator [pt "(", D, pt ")"]] ∧ Is .abstractDeclarator D Γ Γ₀ ∧
      sizeOf D < sizeOf t) := by
  obtain ⟨ss, ts, rfl, h1, h2, h0⟩ := h.parts rfl (by decide) (by decide)
  have hsz : ∀ u ∈ ts, sizeOf u < sizeOf (Tree.node .directAbstractDeclarator ts) := fun u hu => by
    have := List.sizeOf_lt_of_mem hu; simp; omega
  obtain ⟨a, ha, h3⟩ := abs_forms h1
  -- the last suffix, behind the others
  have last : ∀ {ss' : List Sym}, ss = a ++ ss' → (∀ {us Γ₁}, Part ss' us Γ₁ Γ' → (∃ u, ts = u :: us ∨ ts = us) →
      Suffixes [us] Γ₁ Γ') → ∃ b l Γ₀, Suffixes l Γ₀ Γ' ∧
      [Tree.node .directAbstractDeclarator ts] = l.foldl (fun t us => [.node .directAbstractDeclarator (t ++ us)]) b ∧
      (Tree.node .directAbstractDeclarator ts).yield = yields b ++ yieldss l ∧
      (∀ us ∈ l, ∀ u ∈ us, sizeOf u < sizeOf (Tree.node .directAbstractDeclarator ts)) ∧
      (b = [] ∧ Γ₀ = Γ ∧ l ≠ [] ∨ ∃ D, b = [.node .directAbstractDeclarator [pt "(", D, pt ")"]] ∧
        Is .abstractDeclarator D Γ Γ₀ ∧ sizeOf D < sizeOf (Tree.node .directAbstractDeclarator ts)) := by
    intro ss' e k
    rcases ha with rfl | rfl
    · subst e
      refine ⟨[], [ts], Γ, k h2 ⟨pt "", .inr rfl⟩, rfl, by simp [yield_node, yields_nil, yieldss], by simpa using hsz, .inl ⟨rfl, rfl, by simp⟩⟩
    · subst e
      obtain ⟨u, us, Γ₁, rfl, h4, h5⟩ := h2.one
      have := hsz u (by simp)
      obtain ⟨b, l, Γ₀, b1, b2, b3, b4, b5⟩ := abs_unroll h4
      refine ⟨b, l ++ [us], Γ₀, b1.append (k h5 ⟨u, .inl rfl⟩), ?_, ?_, ?_, ?_⟩
      · rw [List.foldl_append, ← b2]; rfl
      · rw [yield_node, yields_cons, b3]; simp [yieldss]
      · intro vs hv v hv'
        rcases List.mem_append.1 hv with hv | hv
        · have := b4 vs hv v hv'; omega
        · cases List.mem_singleton.1 hv; exact hsz v (by simp [hv'])
      · rcases b5 with ⟨h, h', h''⟩ | ⟨D, h, h', h''⟩
        · exact .inl ⟨h, h', by simp⟩
        · exact .inr ⟨D, h, h', by omega⟩
  rcases h3 with ⟨ss', h4, e⟩ | ⟨ss', h4, h5, e⟩ | e | ⟨rfl, e⟩
  · refine last e fun {us Γ₁} h6 _ => ?_
    obtain ⟨us, rfl, h7⟩ := h6.pu
    exact .array h4 h7 .nil
  · refine last e fun {us Γ₁} h6 _ => ?_
    obtain ⟨us, rfl, h7⟩ := h6.pu
    exact .func h4 h5 h7 .nil
  · exfalso
    rcases ha with rfl | rfl
    · subst e
      obtain ⟨rfl, -⟩ := h2.shape
      cases h0
    · subst e
      obtain ⟨u, _, h6, rfl, -⟩ := h2.shape
      obtain ⟨us, rfl⟩ := root_n h6.root
      cases h0
  · subst e
    obtain ⟨D, _, h6, rfl, rfl⟩ := h2.shape
    exact ⟨_, [], _, .nil, rfl, by simp [yields_cons, yields_nil, yieldss], by simp, .inr ⟨D, rfl, h6, hsz D (by simp)⟩⟩
termination_by sizeOf t

/-- `direct-abstract-declarator` (§6.7.7). -/
theorem directAbs_reads (g : Good N) {t : Tree} {m : DMode} {Γ Γ' : Names} (hs : sizeOf t < N)
    (h : Is .directAbstractDeclarator t Γ Γ') (hm : m ≠ .concrete) {s : PState} {r : List Token} {n : Nat}
    (hr : next r ∉ dclCont) (ha : At s Γ (t.yield ++ r)) (hn : 32 * (t.yield ++ r).length + 2 ≤ n) :
    Runs (directDecl n m) s fun d s' => At s' Γ' r ∧ d.absTree = t ∧ d.isNone = false ∧ d.hasName = false := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hf := h.first r
  obtain ⟨b, l, Γ₀, b1, b2, b3, b4, b5⟩ := abs_unroll h
  have hz : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N := fun us hu u hv => by have := b4 us hu u hv; omega
  -- from the suffixes
  have fin : ∀ {d : DirectDecl} {s1 : PState}, front d = b → (l ≠ [] ∨ d.isNone = false) → d.hasName = false →
      At s1 Γ₀ (yieldss l ++ r) → 32 * (yieldss l ++ r).length + 1 ≤ n →
      Runs (declSuffix n d) s1 fun d s' => At s' Γ' r ∧ d.absTree = t ∧ d.isNone = false ∧ d.hasName = false := by
    intro d s1 e e' e'' a1 hn
    refine (abs_loop g l b1 hz hr a1 hn e'').mono ?_
    rintro d' s2 ⟨a2, a3, a4, a5⟩
    have a6 := a4 e'
    refine ⟨a2, ?_, a6, a3⟩
    rw [e, ← b2] at a5
    unfold front at a5
    rw [a6] at a5
    exact (List.cons.inj a5).1
  rw [b3, List.append_assoc] at ha hn
  unfold directDecl
  rcases b5 with ⟨rfl, rfl, b6⟩ | ⟨D, rfl, b6, b7⟩
  · -- a suffix at the beginning
    have ha : At s Γ₀ (yieldss l ++ r) := ha
    have hn : 32 * (yieldss l ++ r).length + 2 ≤ n + 1 := hn
    have go := fin (d := .none) (s1 := s) rfl (.inl b6) (by rw [DirectDecl.hasName]) ha (by omega)
    cases b1 with
    | nil => exact absurd rfl b6
    | @array ss us l _ Γ₁ _ _ _ _ =>
      have ha : At s Γ₀ (.punct "[" :: (yields us ++ (yieldss l ++ r))) := by simpa [yieldss, yields_cons] using ha
      refine .step (peek_eq ha) (.no ?_ go)
      cases m <;> first | rfl | exact absurd rfl hm
    | @func ss us l _ Γ₁ _ h1 h2 h3 _ =>
      have e : yieldss ((pt "(" :: us) :: l) ++ r = .punct "(" :: (yields us ++ (yieldss l ++ r)) := by
        simp [yieldss, yields_cons]
      have ha1 : At s Γ₀ (.punct "(" :: (yields us ++ (yieldss l ++ r))) := by rw [← e]; exact ha
      refine .step (peek_eq ha1) ?_
      -- a type or the closing parenthesis is next
      have h4 : (yields us ++ (yieldss l ++ r)).head? ≠ some (.kw "__counted_by") ∧
          (typeNext Γ₀ (yields us ++ (yieldss l ++ r)) || (yields us ++ (yieldss l ++ r)).head? == some (.punct ")")) = true := by
        simp only [funcForms, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · obtain ⟨T, _, h5, rfl, rfl⟩ := h3.shape
          have h6 := h5.first (.punct ")" :: (yieldss l ++ r))
          obtain ⟨-, v, i, is, Γ₂, -, c1, -, c3, -⟩ := ptl_parts h5
          obtain ⟨_, c4, -⟩ := c1.inv
          simp only [yields_cons, yields_nil, yield_pt, List.cons_append, List.nil_append, List.append_assoc]
          refine ⟨?_, by rw [typeNext_of h6 (by decide) (by decide), Bool.true_or]⟩
          rw [c3, List.append_assoc]; exact param_counted c4 _
        · exact absurd rfl h2
        · obtain ⟨rfl, rfl⟩ := h3.shape
          simp [yields_cons, yields_nil]
      refine .step (typeAt1_eq ha1 h4.1) (.step (peekAt_eq ha1 1) ?_)
      rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?, h4.2]
      rw [ite_eq_left (by cases m <;> first | rfl | exact absurd rfl hm)]
      exact go
  · -- an abstract declarator in parentheses
    simp only [yields_cons, yields_nil, yield_node, yield_pt, List.append_nil, List.cons_append, List.nil_append,
      List.append_assoc, List.length_cons, List.length_append] at ha hn
    have h8 := b6.first (.punct ")" :: (yieldss l ++ r))
    refine .step (peek_eq ha) ?_
    refine .step (typeAt1_eq ha (first_kw h8 (by decide))) (.step (peekAt_eq ha 1) ?_)
    rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?, typeNext_no h8 (by decide),
      show ((D.yield ++ .punct ")" :: (yieldss l ++ r)).head? == some (.punct ")")) = false by
        simpa using first_punct h8 (by decide) (by decide) (by decide)]
    refine .no (by simp) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine (g.abs (by omega) b6 hm s1 _ n (by ends_here) a1.1 (by enough_fuel)).bind ?_
    rintro d s2 ⟨a2, a3, a4, a5⟩
    refine .no a4 ?_
    refine (runs_expectP a2).bind fun _ s3 a6 => ?_
    refine fin ?_ (.inr rfl) (by rw [DirectDecl.hasName]; exact a5) a6.1 (by enough_fuel)
    show [DirectDecl.absTree _] = _
    rw [DirectDecl.absTree, a3]

/-- `abstract-declarator` (§6.7.7), where one without an identifier is read, or one of both kinds. -/
theorem abs_reads (g : Good N) {t : Tree} {m : DMode} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (h : Is .abstractDeclarator t Γ Γ') (hm : m ≠ .concrete) : Reads absCont 20 (declarator · m) t.yield Γ Γ'
      (fun d => d.absTree = t ∧ d.isEmpty = false ∧ d.hasName = false) := by
  intro s r n hr ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  rw [show prods .abstractDeclarator = [[.n .pointer], [.n .pointer, .n .directAbstractDeclarator],
    [.n .directAbstractDeclarator]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  have hr1 : next r ∉ dclCont := fun h => hr (sub_mem (a := dclCont) (by decide) h)
  have hfst : ∀ {u : Tree} {Γ₁ : Names}, Is .directAbstractDeclarator u Γ₁ Γ' → next (u.yield ++ r) ∉ cont .pointer := by
    intro u Γ₁ h h7
    have : raw _ ∈ (Scoping.first .directAbstractDeclarator).map raw := List.mem_map.2 ⟨_, h.first r, rfl⟩
    rw [raw_looks] at this
    exact disj_mem (a := cont .pointer) (b := (Scoping.first .directAbstractDeclarator).map raw) (by decide) h7 this
  unfold declarator
  rcases h1 with rfl | rfl | rfl
  · obtain ⟨p, _, h4, rfl, rfl⟩ := h2.shape
    refine (pointers_reads (.inl rfl) h2 (fun h => hr (sub_mem (a := cont .pointer) (by decide) h))
      (by simpa [yield_node] using ha) (by simp only [yield_node] at hn; omega)).bind ?_
    rintro ptrs s1 ⟨a1, a2, a3⟩
    refine Runs.bind (Q := fun d s' => d = .none ∧ s' = s1) (noDirect a1 hm hr (by omega) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    have h5 : ptrs.isEmpty = false := by
      cases ptrs with
      | nil => cases a3
      | cons => rfl
    refine .pure ⟨a1, ?_, ?_, ?_⟩
    · rw [Declarator.absTree, a3]; rfl
    · simp [Declarator.isEmpty, h5]
    · rw [Declarator.hasName, DirectDecl.hasName]
  · obtain ⟨p, Γ₁, h4, u, _, h5, rfl, rfl⟩ := h2.shape
    have hz : sizeOf u < N := by simp at hs; omega
    tokens_at ha hn
    refine (pointers_reads (.inl rfl) (us := [p]) (Γ' := Γ₁) ⟨by simp [Tree.roots, h4.root], by simp [Tree.wfList, h4.wf],
      by simp [takenList, h4.taken], .cons h4.rule .nil⟩ (hfst h5) (by simpa [yields_cons, yields_nil] using ha)
      (by simp only [yields_cons, yields_nil, List.append_nil]; enough_fuel)).bind ?_
    rintro ptrs s1 ⟨a1, a2, a3⟩
    refine (directAbs_reads g hz h5 hm hr1 a1 (by enough_fuel)).bind ?_
    rintro d s2 ⟨a4, a5, a6, a7⟩
    refine .pure ⟨a4, ?_, ?_, ?_⟩
    · rw [Declarator.absTree, a3, a6, a5]; rfl
    · simp [Declarator.isEmpty, a6]
    · rw [Declarator.hasName]; exact a7
  · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
    have hz : sizeOf u < N := by simp at hs; omega
    tokens_at ha hn
    refine (pointers_reads (.inr rfl) (us := []) (Γ' := Γ) ⟨rfl, rfl, rfl, .nil⟩ (hfst h5) (by simpa [yields_nil] using ha)
      (by simp only [yields_nil, List.nil_append]; enough_fuel)).bind ?_
    rintro ptrs s1 ⟨a1, a2, a3⟩
    refine (directAbs_reads g hz h5 hm hr1 a1 (by enough_fuel)).bind ?_
    rintro d s2 ⟨a4, a5, a6, a7⟩
    refine .pure ⟨a4, ?_, ?_, ?_⟩
    · rw [Declarator.absTree, a3, a6, a5]; rfl
    · simp [Declarator.isEmpty, a6]
    · rw [Declarator.hasName]; exact a7

/-- `type-name` (§6.7.7). -/
theorem type_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (h : Is .typeName t Γ Γ') :
    Reads (absCont ++ declCont) 24 typeName t.yield Γ Γ' (fun a => a.tree = t) := by
  intro s r n hr ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr1 : next r ∉ absCont := fun h => hr (List.mem_append_left _ h)
  have hr2 : next r ∉ declCont := fun h => hr (List.mem_append_right _ h)
  obtain ⟨ss, ts, rfl, h1, h2, h3, h4, h5, h6⟩ := h.node
  rw [show prods .typeName = [[.n .specifierQualifierList, .n .abstractDeclarator], [.n .specifierQualifierList]]
    from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  unfold typeName
  cases h6 with
  | plain hp => cases hp
  | @typeName _ _ u ds h7 h8 =>
  rcases h1 with rfl | rfl
  · obtain ⟨_, _, h9, d, _, h10, e, rfl⟩ := (Part.mk h2 h3 h4 h8).shape
    cases e
    have hz : sizeOf u < N ∧ sizeOf d < N := by simp at hs; omega
    tokens_at ha hn
    have h11 : next (d.yield ++ r) ∉ declCont := by
      intro h7
      have : raw _ ∈ (Scoping.first .abstractDeclarator).map raw := List.mem_map.2 ⟨_, h10.first r, rfl⟩
      rw [raw_looks] at this
      exact disj_mem (a := declCont) (b := (Scoping.first .abstractDeclarator).map raw) (by decide) h7 this
    refine (g.specs hz.1 (.inr rfl) h9 h7 h5 s _ n h11 ha (by enough_fuel)).bind fun a s1 a1 => ?_
    refine (g.abs hz.2 h10 (by decide) s1 r n hr1 a1.1 (by enough_fuel)).bind fun d' s2 a2 => .pure ⟨a2.1, ?_⟩
    show TypeName.tree _ = _
    rw [TypeName.tree, a1.2, a2.2.2.1, a2.2.1]; rfl
  · obtain ⟨_, _, h9, e, rfl⟩ := (Part.mk h2 h3 h4 h8).shape
    cases e
    have hz : sizeOf u < N := by simp at hs; omega
    tokens_at ha hn
    refine (g.specs hz (.inr rfl) h9 h7 h5 s _ n hr2 ha (by enough_fuel)).bind fun a s1 a1 => ?_
    refine Runs.bind (Q := fun d s' => d = .mk [] .none ∧ s' = s1) (noDeclarator a1.1 (by decide) hr1 (by omega) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨a1.1, by show TypeName.tree _ = _; rw [TypeName.tree, a1.2]; rfl⟩

/-! ## All of them -/

/-- The parser reads every tree of these nonterminals. -/
theorem good : ∀ N, Good N
  | 0 => by constructor <;> intros <;> omega
  | N + 1 => by
    have g := good N
    exact {
      expr := all_exprs g
      type := type_reads g
      generic := generic_reads g
      args := args_reads g
      items := items_reads g
      specs := specs_reads g
      conc := conc_reads g
      abs := abs_reads g }

end safecc.Front.Parse
