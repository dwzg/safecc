-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.Nodes

/-!
# The nodes of declarations
-/

namespace safecc.Front.Scoping

open safecc.Front

/-! ## Declarations -/

/-- A static assertion has no type specifier. -/
theorem static_type {t : Tree} (hr : t.root (.n .staticAssertDeclaration) = true) (hw : t.wf = true) :
    oneType t = false := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, -⟩ := wf_node hw
  have : ss = [.t (.kw "_Static_assert"), .t (.punct "("), .n .constantExpression, .t (.punct ","),
      .t .string, .t (.punct ")"), .t (.punct ";")] := by productions at a1; exact a1
  subst this
  obtain ⟨_, ts, rfl, -, h⟩ := roots_cons a2
  obtain ⟨_, ts, rfl, -, h⟩ := roots_cons h
  obtain ⟨_, ts, rfl, -, h⟩ := roots_cons h
  have : ∀ {x : NT} {a b c : Tree} {l : List Tree}, specs (.node x (a :: b :: c :: l)) = [] := by
    intros; simp [specs]
  rw [oneType_one, this]; rfl

/-- The parts of a declaration. -/
theorem declaration_parts {ss : List Sym} {ts : List Tree} {Γ Γ' : Names} (hs : ss ∈ prods .declaration)
    (hr : Tree.roots ss ts = true) (hw : Tree.wfList ts = true) (h : Scoped Γ (.node .declaration ts) Γ') :
    (ss = [.n .staticAssertDeclaration] ∧ Kids Scoped Γ ts Γ') ∨
    ∃ s ds rs Γa, ts = s :: ds ∧ (rs = [.n .initDeclaratorList, .t (.punct ";")] ∨ rs = [.t (.punct ";")]) ∧
      s.root (.n .declarationSpecifiers) = true ∧ s.wf = true ∧ oneType s = true ∧ Scoped Γ s Γa ∧
      Tree.roots rs ds = true ∧ Tree.wfList ds = true ∧ Kids (Inits (hasTypedef s)) Γa ds Γ' := by
  productions at hs
  have go : ∀ {rs}, ss = .n .declarationSpecifiers :: rs →
      (rs = [.n .initDeclaratorList, .t (.punct ";")] ∨ rs = [.t (.punct ";")]) →
      ∃ s ds rs Γa, ts = s :: ds ∧ (rs = [.n .initDeclaratorList, .t (.punct ";")] ∨ rs = [.t (.punct ";")]) ∧
        s.root (.n .declarationSpecifiers) = true ∧ s.wf = true ∧ oneType s = true ∧ Scoped Γ s Γa ∧
        Tree.roots rs ds = true ∧ Tree.wfList ds = true ∧ Kids (Inits (hasTypedef s)) Γa ds Γ' := by
    rintro rs rfl hrs
    obtain ⟨s, ds, rfl, a1, a2⟩ := roots_cons hr
    obtain ⟨w1, w2⟩ := wfList_cons hw
    cases h with
    | declaration ho h1 h2 => exact ⟨s, ds, rs, _, rfl, hrs, a1, w1, ho, h1, a2, w2, h2.kids⟩
    | plain hp =>
      obtain ⟨us, rfl⟩ := root_n a1
      unfold plain at hp; split at hp <;> simp_all
  rcases hs with rfl | rfl | rfl
  · exact .inr (go rfl (.inl rfl))
  · exact .inr (go rfl (.inr rfl))
  · refine .inl ⟨rfl, ?_⟩
    obtain ⟨s, rfl, a1⟩ := roots_one hr
    cases h with
    | declaration ho => rw [static_type a1 (wf_one hw)] at ho; cases ho
    | plain _ h => exact h.kids

/-- The specifiers in front of two sequences of parts. -/
theorem first_specs {n : Nat} (hk : Same Scoped n) {x : NT} (hx : specNT x) {s s' : Tree}
    {Γ Γ₁ Γ₂ : Names} {q q' : List Token} (hs : sizeOf s < n ∨ sizeOf s' < n)
    (s1 : s.root (.n x) = true) (t1 : s'.root (.n x) = true) (s2 : s.wf = true) (t2 : s'.wf = true)
    (s3 : Scoped Γ s Γ₁) (t3 : Scoped Γ s' Γ₂) (s4 : oneType s = true) (t4 : oneType s' = true)
    (hy : s.yield ++ q = s'.yield ++ q') (h : next q ∉ cont x) (h' : next q' ∉ cont x) : s = s' :=
  same_specs hk hx (sizeOf s + 1) (l := []) (by omega) hs s1 t1 s2 t2 s3 t3 hy h h' s4 t4

theorem Known.next_raw {S : Names → Tree → Names → Prop} {n : Nat} (hk : Known S n) {ss : List Sym}
    {ts : List Tree} {Γ Γ' : Names} {l : List Look} (hr : Tree.roots ss ts = true)
    (hw : Tree.wfList ts = true) (h : Kids S Γ ts Γ') (hne : ss ≠ []) (hd : disj (rawSeq ss) l = true)
    (r : List Token) : next (yields ts ++ r) ∉ l := by
  rw [← raw_looks Γ]
  exact disj_mem hd (List.mem_map.2 ⟨_, hk.next_seq hr hw h hne r, rfl⟩)

theorem case_declaration {n : Nat} (hk : Same Scoped n) (hi : ∀ td, Same (Inits td) n) :
    Case n .declaration := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  have clash : ∀ {ts : List Tree} {s : Tree} {q q' : List Token} {Δ Δ' : Names},
      Tree.roots [.n .staticAssertDeclaration] ts = true → Tree.wfList ts = true → Kids Scoped Γ ts Δ →
      s.root (.n .declarationSpecifiers) = true → s.wf = true → Scoped Γ s Δ' →
      yields ts ++ q = s.yield ++ q' → False := by
    intro ts s q q' Δ Δ' h1 h2 h3 h4 h5 h6 h7
    have := next_ok h1 h2 h3 (by simp) q
    rw [h7] at this
    exact absurd (first_ok s h4 h5 h6 q') (disj_mem (a := firstSeq [.n .staticAssertDeclaration]) (by decide) this)
  rcases declaration_parts a1 a2 a3 h with ⟨rfl, k⟩ | ⟨s, ds, rs, Γa, rfl, c1, c2, c3, c4, c5, c6, c7, c8⟩ <;>
    rcases declaration_parts b1 b2 b3 h' with ⟨rfl, k'⟩ | ⟨s', ds', rs', Γa', rfl, d1, d2, d3, d4, d5, d6, d7, d8⟩
  · exact (known hk).seq (N := []) (by decide) a2 b2 a3 b3 k k' hs hy
      ⟨by simp, fun h => by rw [openIfLast_fam a2 rfl] at h; cases h⟩
      ⟨by simp, fun h => by rw [openIfLast_fam b2 rfl] at h; cases h⟩
  · rw [yields_cons, List.append_assoc] at hy; exact (clash a2 a3 k d2 d3 d5 hy).elim
  · rw [yields_cons, List.append_assoc] at hy; exact (clash b2 b3 k' c2 c3 c5 hy.symm).elim
  · rw [yields_cons, yields_cons, List.append_assoc, List.append_assoc] at hy
    have e : s = s' := by
      refine first_specs hk (.inl rfl) (hs.imp (· s (by simp)) (· s' (by simp))) c2 d2 c3 d3 c5 d5 c4 d4 hy ?_ ?_
      · rcases c1 with rfl | rfl <;> exact (known_inits (hi _)).next_raw c6 c7 c8 (by simp) (by decide) r
      · rcases d1 with rfl | rfl <;> exact (known_inits (hi _)).next_raw d6 d7 d8 (by simp) (by decide) r'
    subst e
    cases c5.unique d5
    have ho : seqOk [] rs rs' = true := by
      rcases c1 with rfl | rfl <;> rcases d1 with rfl | rfl <;> decide
    have hl : ∀ {rs : List Sym}, rs = [.n .initDeclaratorList, .t (.punct ";")] ∨ rs = [.t (.punct ";")] →
        lastFam rs = false := by rintro rs (rfl | rfl) <;> rfl
    rw [(known_inits (hi _)).seq (N := []) ho c6 d6 c7 d7 c8 d8
      (hs.imp (fun h t ht => h t (by simp [ht])) (fun h t ht => h t (by simp [ht]))) (List.append_cancel_left hy)
      ⟨by simp, fun h => by rw [openIfLast_fam c6 (hl c1)] at h; cases h⟩
      ⟨by simp, fun h => by rw [openIfLast_fam d6 (hl d1)] at h; cases h⟩]

/-- The parts of a node with a list of specifiers in front, by `Scoped`. -/
theorem case_front {n : Nat} (hk : Same Scoped n) {x y : NT} {rss : List (List Sym)} (hy : specNT y)
    {Γ Γa Γa' Γ₁ Γ₂ : Names} {s s' : Tree} {ds ds' : List Tree} {rs rs' : List Sym} {r r' : List Token}
    (hs : (∀ t ∈ s :: ds, sizeOf t < n) ∨ (∀ t ∈ s' :: ds', sizeOf t < n))
    (m : rs ∈ rss) (m' : rs' ∈ rss)
    (hn : ∀ rs ∈ rss, lastFam rs = false ∧ (rs = [] ∨ disj (rawSeq rs) (cont y) = true))
    (hnx : sub (cont y) (cont x) = true ∨ [] ∉ rss)
    (ho : seqOk (cont x) rs rs' = true)
    (c2 : s.root (.n y) = true) (c3 : s.wf = true) (c4 : oneType s = true) (c5 : Scoped Γ s Γa)
    (c6 : Tree.roots rs ds = true) (c7 : Tree.wfList ds = true) (c8 : Kids Scoped Γa ds Γ₁)
    (d2 : s'.root (.n y) = true) (d3 : s'.wf = true) (d4 : oneType s' = true) (d5 : Scoped Γ s' Γa')
    (d6 : Tree.roots rs' ds' = true) (d7 : Tree.wfList ds' = true) (d8 : Kids Scoped Γa' ds' Γ₂)
    (h : yields (s :: ds) ++ r = yields (s' :: ds') ++ r') (he : next r ∉ cont x) (he' : next r' ∉ cont x) :
    s :: ds = s' :: ds' := by
  rw [yields_cons, yields_cons, List.append_assoc, List.append_assoc] at h
  have fin : ∀ {rs ds Δ Δ' q}, rs ∈ rss → Tree.roots rs ds = true → Tree.wfList ds = true →
      Kids Scoped Δ ds Δ' → next q ∉ cont x → next (yields ds ++ q) ∉ cont y := by
    intro rs ds Δ Δ' q h1 h2 h3 h4 h5
    by_cases hrs : rs = []
    · subst hrs; cases roots_nil h2
      rcases hnx with hnx | hnx
      · exact fun h => h5 (sub_mem hnx (by simpa [yields_nil] using h))
      · exact absurd h1 hnx
    · exact (known hk).next_raw h2 h3 h4 hrs ((hn rs h1).2.resolve_left hrs) q
  have e : s = s' := first_specs hk hy (hs.imp (· s (by simp)) (· s' (by simp))) c2 d2 c3 d3 c5 d5 c4 d4 h
    (fin m c6 c7 c8 he) (fin m' d6 d7 d8 he')
  subst e
  cases c5.unique d5
  rw [(known hk).seq ho c6 d6 c7 d7 c8 d8
    (hs.imp (fun h t ht => h t (by simp [ht])) (fun h t ht => h t (by simp [ht]))) (List.append_cancel_left h)
    ⟨he, fun h => by rw [openIfLast_fam c6 (hn _ m).1] at h; cases h⟩
    ⟨he', fun h => by rw [openIfLast_fam d6 (hn _ m').1] at h; cases h⟩]

theorem case_typeName {n : Nat} (hk : Same Scoped n) : Case n .typeName := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  have hp : ∀ ss ∈ prods .typeName, ∃ rs ∈ [[.n .abstractDeclarator], []], ss = .n .specifierQualifierList :: rs := by
    decide
  obtain ⟨rs, m, rfl⟩ := hp ss a1
  obtain ⟨rs', m', rfl⟩ := hp ss' b1
  obtain ⟨s, ds, rfl, c2, c6⟩ := roots_cons a2
  obtain ⟨s', ds', rfl, d2, d6⟩ := roots_cons b2
  cases h with
  | plain hp => cases hp
  | typeName c4 h =>
    cases h' with
    | plain hp => cases hp
    | typeName d4 h' =>
      cases h with
      | cons c5 c8 =>
        cases h' with
        | cons d5 d8 =>
          have ho : ∀ rs ∈ [[Sym.n .abstractDeclarator], []], ∀ rs' ∈ [[Sym.n .abstractDeclarator], []],
              seqOk (cont .typeName) rs rs' = true := by decide
          exact case_front hk (.inr rfl) hs m m' (by decide) (.inl (by decide)) (ho _ m _ m') c2
            (wfList_cons a3).1 c4 c5 c6 (wfList_cons a3).2 c8.kids d2 (wfList_cons b3).1 d4 d5 d6
            (wfList_cons b3).2 d8.kids hy he he'

theorem case_member {n : Nat} (hk : Same Scoped n) : Case n .structDeclaration := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  have hp : ∀ ss ∈ prods .structDeclaration, ss = [.n .staticAssertDeclaration] ∨
      ∃ rs ∈ [[.n .structDeclaratorList, .t (.punct ";")], [.t (.punct ";")]],
        ss = .n .specifierQualifierList :: rs := by decide
  have kids : ∀ {ts Γ'}, Scoped Γ (.node .structDeclaration ts) Γ' → Kids Scoped Γ ts Γ' := by
    intro ts Γ' h
    cases h with | plain _ h => exact h.kids | members _ h => exact h.kids
  have front : ∀ {ts : List Tree} {rs : List Sym} {Δ : Names},
      Tree.roots (.n .specifierQualifierList :: rs) ts = true → Tree.wfList ts = true →
      Scoped Γ (.node .structDeclaration ts) Δ → ∃ s ds Γa, ts = s :: ds ∧
        s.root (.n .specifierQualifierList) = true ∧ s.wf = true ∧ oneType s = true ∧ Scoped Γ s Γa ∧
        Tree.roots rs ds = true ∧ Tree.wfList ds = true ∧ Kids Scoped Γa ds Δ := by
    intro ts rs Δ h1 h2 h3
    obtain ⟨s, ds, rfl, c2, c6⟩ := roots_cons h1
    obtain ⟨w1, w2⟩ := wfList_cons h2
    cases h3 with
    | plain hp =>
      obtain ⟨us, rfl⟩ := root_n c2
      unfold plain at hp; split at hp <;> simp_all
    | members ho h => cases h with | cons c5 c8 => exact ⟨s, ds, _, rfl, c2, w1, ho, c5, c6, w2, c8.kids⟩
  have clash : ∀ {ts ts' : List Tree} {q q' : List Token} {Δ Δ' : Names} {rs : List Sym},
      Tree.roots [.n .staticAssertDeclaration] ts = true → Tree.wfList ts = true → Kids Scoped Γ ts Δ →
      Tree.roots (.n .specifierQualifierList :: rs) ts' = true → Tree.wfList ts' = true →
      Kids Scoped Γ ts' Δ' → yields ts ++ q = yields ts' ++ q' → False := by
    intro ts ts' q q' Δ Δ' rs h1 h2 h3 h4 h5 h6 h7
    have a := next_ok h1 h2 h3 (by simp) q
    have b := next_ok h4 h5 h6 (by simp) q'
    rw [h7] at a
    have : firstSeq (.n .specifierQualifierList :: rs) = first .specifierQualifierList := by simp [firstSeq]
    rw [this] at b
    exact absurd b (disj_mem (a := firstSeq [.n .staticAssertDeclaration]) (by decide) a)
  rcases hp ss a1 with rfl | ⟨rs, m, rfl⟩ <;> rcases hp ss' b1 with rfl | ⟨rs', m', rfl⟩
  · exact (known hk).seq (N := []) (by decide) a2 b2 a3 b3 (kids h) (kids h') hs hy
      ⟨by simp, fun h => by rw [openIfLast_fam a2 rfl] at h; cases h⟩
      ⟨by simp, fun h => by rw [openIfLast_fam b2 rfl] at h; cases h⟩
  · exact (clash a2 a3 (kids h) b2 b3 (kids h') hy).elim
  · exact (clash b2 b3 (kids h') a2 a3 (kids h) hy.symm).elim
  · obtain ⟨s, ds, Γa, rfl, c2, c3, c4, c5, c6, c7, c8⟩ := front a2 a3 h
    obtain ⟨s', ds', Γa', rfl, d2, d3, d4, d5, d6, d7, d8⟩ := front b2 b3 h'
    have ho : ∀ rs ∈ [[Sym.n .structDeclaratorList, .t (.punct ";")], [.t (.punct ";")]],
        ∀ rs' ∈ [[Sym.n .structDeclaratorList, .t (.punct ";")], [.t (.punct ";")]],
        seqOk (cont .structDeclaration) rs rs' = true := by decide
    exact case_front hk (.inr rfl) hs m m' (by decide) (.inr (by decide)) (ho _ m _ m') c2 c3 c4 c5 c6 c7 c8
      d2 d3 d4 d5 d6 d7 d8 hy he he'

theorem case_parameter {n : Nat} (hk : Same Scoped n) : Case n .parameterDeclaration := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  have hp : ∀ ss ∈ prods .parameterDeclaration, ∃ rs ∈ [[.n .declarator], [.n .abstractDeclarator], []],
      ss = .n .declarationSpecifiers :: rs := by decide
  obtain ⟨rs, m, rfl⟩ := hp ss a1
  obtain ⟨rs', m', rfl⟩ := hp ss' b1
  have front : ∀ {ts : List Tree} {rs : List Sym} {Δ : Names},
      Tree.roots (.n .declarationSpecifiers :: rs) ts = true → Tree.wfList ts = true →
      Scoped Γ (.node .parameterDeclaration ts) Δ → ∃ s ds Γa Δ', ts = s :: ds ∧
        s.root (.n .declarationSpecifiers) = true ∧ s.wf = true ∧ oneType s = true ∧ Scoped Γ s Γa ∧
        Tree.roots rs ds = true ∧ Tree.wfList ds = true ∧ Kids Scoped Γa ds Δ' ∧
        ∀ d, ds = [d] → ∀ z, nameOf d = some z → Γa.typedef z = true → behindParen false d = false := by
    intro ts rs Δ h1 h2 h3
    obtain ⟨s, ds, rfl, c2, c6⟩ := roots_cons h1
    obtain ⟨w1, w2⟩ := wfList_cons h2
    cases h3 with
    | plain hp => cases hp
    | parameter ho c5 hn hb c8 =>
      refine ⟨s, _, _, _, rfl, c2, w1, ho, c5, c6, w2, .cons c8 .nil, ?_⟩
      rintro d e z hz ht; cases e; rw [hn] at hz; cases hz; exact hb ht
    | unnamed ho hn h =>
      cases h with
      | cons c5 c8 =>
        refine ⟨s, ds, _, _, rfl, c2, w1, ho, c5, c6, w2, c8.kids, ?_⟩
        rintro d rfl z hz; rw [hn d (by simp)] at hz; cases hz
  obtain ⟨s, ds, Γa, Δ, rfl, c2, c3, c4, c5, c6, c7, c8, c9⟩ := front a2 a3 h
  obtain ⟨s', ds', Γa', Δ', rfl, d2, d3, d4, d5, d6, d7, d8, d9⟩ := front b2 b3 h'
  cases ho : seqOk (cont .parameterDeclaration) rs rs' with
  | true =>
    exact case_front hk (.inl rfl) hs m m' (by decide) (.inl (by decide)) ho c2 c3 c4 c5 c6 c7 c8
      d2 d3 d4 d5 d6 d7 d8 hy he he'
  | false =>
    exfalso
    have hbad : ∀ rs ∈ [[Sym.n .declarator], [.n .abstractDeclarator], []],
        ∀ rs' ∈ [[Sym.n .declarator], [.n .abstractDeclarator], []],
        seqOk (cont .parameterDeclaration) rs rs' = false →
        rs = [.n .declarator] ∧ rs' = [.n .abstractDeclarator] ∨
        rs = [.n .abstractDeclarator] ∧ rs' = [.n .declarator] := by decide
    rw [yields_cons, yields_cons, List.append_assoc, List.append_assoc] at hy
    have fin : ∀ {rs ds Δ Δ' q}, rs ∈ [[Sym.n .declarator], [.n .abstractDeclarator], []] →
        Tree.roots rs ds = true → Tree.wfList ds = true → Kids Scoped Δ ds Δ' →
        next q ∉ cont .parameterDeclaration → next (yields ds ++ q) ∉ cont .declarationSpecifiers := by
      intro rs ds Δ Δ' q h1 h2 h3 h4 h5
      by_cases hrs : rs = []
      · subst hrs; cases roots_nil h2
        exact fun h => h5 (sub_mem (a := cont .declarationSpecifiers) (by decide) (by simpa [yields_nil] using h))
      · have : ∀ rs ∈ [[Sym.n .declarator], [.n .abstractDeclarator], []], rs = [] ∨
          disj (rawSeq rs) (cont .declarationSpecifiers) = true := by decide
        exact (known hk).next_raw h2 h3 h4 hrs ((this rs h1).resolve_left hrs) q
    have e : s = s' := first_specs hk (.inl rfl) (hs.imp (· s (by simp)) (· s' (by simp))) c2 d2 c3 d3 c5 d5 c4 d4 hy
      (fin m c6 c7 c8 he) (fin m' d6 d7 d8 he')
    subst e
    cases c5.unique d5
    have hy := List.append_cancel_left hy
    rcases hbad _ m _ m' ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨d, rfl, e1⟩ := roots_one c6
      obtain ⟨a, rfl, e2⟩ := roots_one d6
      obtain ⟨_, c8⟩ := kids_one c8
      obtain ⟨_, d8⟩ := kids_one d8
      have ap : Apart n (sizeOf d + sizeOf a + 1) .declarator .abstractDeclarator := (apart hk _).1
      exact ap (b := false) (by omega)
        (hs.imp (· d (by simp)) (· a (by simp))) e1 (wf_one c7) c8 e2 (wf_one d7) d8
        (by simpa [yields_cons, yields_nil] using hy)
        (fun _ h => he' (sub_mem (a := absCont) (by decide) h)) (c9 d rfl)
    · obtain ⟨a, rfl, e2⟩ := roots_one c6
      obtain ⟨d, rfl, e1⟩ := roots_one d6
      obtain ⟨_, c8⟩ := kids_one c8
      obtain ⟨_, d8⟩ := kids_one d8
      have ap : Apart n (sizeOf d + sizeOf a + 1) .declarator .abstractDeclarator := (apart hk _).1
      exact ap (b := false) (by omega)
        (hs.symm.imp (· d (by simp)) (· a (by simp))) e1 (wf_one d7) d8 e2 (wf_one c7) c8
        (by simpa [yields_cons, yields_nil] using hy.symm)
        (fun _ h => he (sub_mem (a := absCont) (by decide) h)) (d9 d rfl)

/-- The parts of a function definition. -/
theorem function_parts {ts : List Tree} {Γ Γ' : Names} (hw : (Tree.node .functionDefinition ts).wf = true)
    (h : Scoped Γ (.node .functionDefinition ts) Γ') : ∃ s d body rs Γa Γb x ps Δ, ts = s :: d :: body ∧
      (rs = [.n .declarationList, .n .compoundStatement] ∨ rs = [.n .compoundStatement]) ∧
      s.root (.n .declarationSpecifiers) = true ∧ s.wf = true ∧ oneType s = true ∧ Scoped Γ s Γa ∧
      d.root (.n .declarator) = true ∧ d.wf = true ∧ Scoped Γa d Γb ∧ nameOf d = some x ∧ Params Γa d ps ∧
      Tree.roots rs body = true ∧ Tree.wfList body = true ∧
      Kids Scoped (ps :: Γb.declare x false) body Δ := by
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  have : ∃ rs, (rs = [.n .declarationList, .n .compoundStatement] ∨ rs = [.n .compoundStatement]) ∧
      ss = .n .declarationSpecifiers :: .n .declarator :: rs := by
    productions at a1
    rcases a1 with rfl | rfl
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩
  obtain ⟨rs, hrs, rfl⟩ := this
  obtain ⟨s, ts, rfl, b1, b2⟩ := roots_cons a2
  obtain ⟨d, body, rfl, b3, b4⟩ := roots_cons b2
  obtain ⟨w1, w2⟩ := wfList_cons a3
  obtain ⟨w3, w4⟩ := wfList_cons w2
  cases h with
  | plain hp => cases hp
  | function ho h1 h2 hn hp h3 =>
    exact ⟨s, d, body, rs, _, _, _, _, _, rfl, hrs, b1, w1, ho, h1, b3, w3, h2, hn, hp, b4, w4, h3.kids⟩

theorem case_function {n : Nat} (hk : Same Scoped n) : Case n .functionDefinition := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨s, d, body, rs, Γa, Γb, x, ps, Δ, rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    function_parts hw h
  obtain ⟨s', d', body', rs', Γa', Γb', x', ps', Δ', rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ :=
    function_parts hw' h'
  simp only [yields_cons, List.append_assoc] at hy
  have dn : ∀ {d : Tree} {Δ Δ' : Names} {q}, d.root (.n .declarator) = true → d.wf = true → Scoped Δ d Δ' →
      next (d.yield ++ q) ∉ cont .declarationSpecifiers := by
    intro d Δ Δ' q h1 h2 h3
    rw [← raw_looks Δ]
    have : ∀ l ∈ first .declarator, raw l ∉ cont .declarationSpecifiers := by decide
    exact this _ (first_ok d h1 h2 h3 q)
  have e : s = s' := first_specs hk (.inl rfl) (hs.imp (· s (by simp)) (· s' (by simp))) a2 b2 a3 b3 a5 b5 a4 b4 hy
    (dn a6 a7 a8) (dn b6 b7 b8)
  subst e
  cases a5.unique b5
  have hy := List.append_cancel_left hy
  have bn : ∀ {rs : List Sym} {body : List Tree} {Δ Δ' : Names} {q},
      (rs = [.n .declarationList, .n .compoundStatement] ∨ rs = [.n .compoundStatement]) →
      Tree.roots rs body = true → Tree.wfList body = true → Kids Scoped Δ body Δ' →
      next (yields body ++ q) ∉ cont .declarator := by
    rintro rs body Δ Δ' q (rfl | rfl) h1 h2 h3 <;>
      exact (known hk).next_raw h1 h2 h3 (by simp) (by decide) q
  have e : d = d' := hk (s := .n .declarator) (hs.imp (· d (by simp)) (· d' (by simp))) rfl a6 b6 a7 b7 a8 b8 hy
    (by rw [end_n]; exact bn a1 a11 a12 a13) (by rw [end_n]; exact bn b1 b11 b12 b13)
  subst e
  cases a8.unique b8
  cases a9.symm.trans b9
  cases a10.unique b10
  have ho : seqOk [] rs rs' = true := by
    rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl <;> decide
  have hl : ∀ {rs : List Sym}, rs = [.n .declarationList, .n .compoundStatement] ∨ rs = [.n .compoundStatement] →
      lastFam rs = false := by rintro rs (rfl | rfl) <;> rfl
  rw [(known hk).seq (N := []) ho a11 b11 a12 b12 a13 b13
    (hs.imp (fun h t ht => h t (by simp [ht])) (fun h t ht => h t (by simp [ht]))) (List.append_cancel_left hy)
    ⟨by simp, fun h => by rw [openIfLast_fam a11 (hl a1)] at h; cases h⟩
    ⟨by simp, fun h => by rw [openIfLast_fam b11 (hl b1)] at h; cases h⟩]

theorem case_enumerator {n : Nat} (hk : Same Scoped n) : Case n .enumerator := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  have hp : ∀ ss ∈ prods .enumerator, ∃ rs ∈ [[], [.t (.punct "="), .n .constantExpression]],
      ss = .n .enumerationConstant :: rs := by decide
  obtain ⟨rs, m, rfl⟩ := hp ss a1
  obtain ⟨rs', m', rfl⟩ := hp ss' b1
  cases h with
  | plain hp => cases hp
  | enumerator h =>
    cases h' with
    | plain hp => cases hp
    | enumerator h' =>
      simp only [Tree.roots, Bool.and_eq_true] at a2 b2
      simp only [yields_cons, yields_nil, yield_node, yield_leaf, List.append_nil, List.cons_append,
        List.nil_append, List.cons.injEq, Token.ident.injEq] at hy
      obtain ⟨rfl, hy⟩ := hy
      have ho : ∀ rs ∈ [[], [Sym.t (.punct "="), .n .constantExpression]],
          ∀ rs' ∈ [[], [Sym.t (.punct "="), .n .constantExpression]],
          seqOk (cont .enumerator) rs rs' = true := by decide
      have hl : ∀ rs ∈ [[], [Sym.t (.punct "="), .n .constantExpression]], lastFam rs = false := by decide
      rw [(known hk).seq (ho _ m _ m') a2.2 b2.2 (wfList_cons a3).2 (wfList_cons b3).2 h.kids h'.kids
        (hs.imp (fun h t ht => h t (by simp [ht])) (fun h t ht => h t (by simp [ht]))) hy
        ⟨he, fun h => by rw [openIfLast_fam a2.2 (hl _ m)] at h; cases h⟩
        ⟨he', fun h => by rw [openIfLast_fam b2.2 (hl _ m')] at h; cases h⟩]

/-! ## Statements -/

theorem case_iteration {n : Nat} (hk : Same Scoped n) : Case n .iterationStatement := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  cases h with
  | plain hp => cases hp
  | iteration h =>
    cases h' with
    | plain hp => cases hp
    | iteration h' => exact (known_parts hk).node (by decide +kernel) hw hw' h.kids h'.kids hs hy he he'

end safecc.Front.Scoping
