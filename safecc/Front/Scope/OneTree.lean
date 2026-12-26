-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.Declarations

/-!
# A program has one derivation

`right_unique`: of the derivations that the grammar of Annex A.2 has for the tokens of a program, the
rules of `safecc.Front.Scoping` leave at most one. So `parse` gives the only one (`parse_sound`), and
no rule is missing there.

The proof is by the size of the smaller tree, for all symbols at once: the parts of two trees of the same
symbol are compared from left to right. Where they differ first, the next token decides, by the tables of
`safecc.Front.Scope.First`; the other files have the cases where more is needed.
-/

namespace safecc.Front.Scoping

open safecc.Front

theorem next_kw (s : String) (r : List Token) : next (.kw s :: r) = .kw s := by
  simp [next, looks_cons, look, raw]

/-- The parts `keyword ( expression ) statement` of a statement, and what follows them. -/
theorem if_parts {ss : List Sym} {ts : List Tree} {Γ Γ' : Names}
    (hr : Tree.roots (.t (.kw "if") :: .t (.punct "(") :: .n .expression :: .t (.punct ")") :: .n .statement :: ss)
      ts = true) (hw : Tree.wfList ts = true) (h : Kids PartStep Γ ts Γ') :
    ∃ e s us Γe Γs, ts = .leaf (.kw "if") :: .leaf (.punct "(") :: e :: .leaf (.punct ")") :: s :: us ∧
      e.root (.n .expression) = true ∧ e.wf = true ∧ Scoped Γ e Γe ∧
      s.root (.n .statement) = true ∧ s.wf = true ∧ Scoped ([] :: Γe) s Γs ∧
      Tree.roots ss us = true ∧ Tree.wfList us = true ∧ Kids PartStep Γe us Γ' := by
  obtain ⟨t1, us, rfl, a1, a2⟩ := roots_cons hr
  obtain ⟨t2, us, rfl, a3, a4⟩ := roots_cons a2
  obtain ⟨e, us, rfl, a5, a6⟩ := roots_cons a4
  obtain ⟨t3, us, rfl, a7, a8⟩ := roots_cons a6
  obtain ⟨s, us, rfl, a9, a10⟩ := roots_cons a8
  cases leaf_kw a1; cases leaf_punct a3; cases leaf_punct a7
  obtain ⟨w1, w2⟩ := wfList_cons (wfList_cons (wfList_cons hw).2).2
  obtain ⟨w3, w4⟩ := wfList_cons (wfList_cons w2).2
  have leaf : ∀ {k Γ Γ'}, PartStep Γ (.leaf k) Γ' → Γ' = Γ := by
    intro k Γ Γ' h; rw [PartStep, ite_eq_right (by simp [isStmt])] at h; exact leaf_scoped h
  cases h with
  | cons h1 h =>
    cases leaf h1
    cases h with
    | cons h2 h =>
      cases leaf h2
      cases h with
      | cons h3 h =>
        obtain ⟨vs, rfl⟩ := root_n a5
        rw [PartStep, ite_eq_right (by simp [isStmt])] at h3
        cases h with
        | cons h4 h =>
          cases leaf h4
          cases h with
          | cons h5 h =>
            obtain ⟨vs, rfl⟩ := root_n a9
            rw [PartStep, ite_eq_left (by rfl)] at h5
            obtain ⟨⟨_, h5⟩, rfl⟩ := h5
            exact ⟨_, _, us, _, _, rfl, a5, w1, h3, a9, w3, h5, a10, w4, h⟩

theorem case_selection {n : Nat} (hk : Same Scoped n) : Case n .selectionStatement := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  cases h with
  | plain hp => cases hp
  | selection hd h =>
    cases h' with
    | plain hp => cases hp
    | selection hd' h' =>
      have hl : (prods .selectionStatement).all (fun ss => !lastFam ss || fam .selectionStatement ||
          (cont .selectionStatement).contains (.kw "else")) = true := by decide
      cases ho : seqOk [] ss ss' with
      | true =>
        exact (known_parts hk).seq ho a2 b2 a3 b3 h.kids h'.kids hs hy (node_tail hl a1 a2 he)
          (node_tail hl b1 b2 he')
      | false =>
        have hbad : ∀ ss ∈ prods .selectionStatement, ∀ ss' ∈ prods .selectionStatement, seqOk [] ss ss' = false →
            ∃ rs ∈ [[], [Sym.t (.kw "else"), .n .statement]], ∃ rs' ∈ [[], [Sym.t (.kw "else"), .n .statement]],
              ss = .t (.kw "if") :: .t (.punct "(") :: .n .expression :: .t (.punct ")") :: .n .statement :: rs ∧
              ss' = .t (.kw "if") :: .t (.punct "(") :: .n .expression :: .t (.punct ")") :: .n .statement :: rs' := by
          decide +kernel
        obtain ⟨rs, m, rs', m', rfl, rfl⟩ := hbad ss a1 ss' b1 ho
        obtain ⟨e, s, us, Γe, Γs, rfl, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := if_parts a2 a3 h.kids
        obtain ⟨e', s', us', Γe', Γs', rfl, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := if_parts b2 b3 h'.kids
        simp only [yields_cons, yield_leaf, List.append_assoc, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at hy
        have q : ∀ {q}, End (.n .expression) e (.punct ")" :: q) := by
          intro q; rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]
          rw [next_punct (by decide)]; decide
        have : e = e' := hk (s := .n .expression) (hs.imp (· e (by simp)) (· e' (by simp))) rfl c1 d1 c2 d2 c3 d3 hy
          q (by rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]; rw [next_punct (by decide)]; decide)
        subst this
        cases c3.unique d3
        have hy := List.append_cancel_left hy
        simp only [List.cons.injEq, true_and] at hy
        -- the first substatement: with `else` behind it, it does not end in an `if` without one
        have fin : ∀ {e s : Tree} {us : List Tree} {rs : List Sym} {q : List Token},
            rs ∈ [[], [Sym.t (.kw "else"), .n .statement]] → Tree.roots rs us = true →
            dangling (.leaf (.kw "if") :: .leaf (.punct "(") :: e :: .leaf (.punct ")") :: s :: us) = false →
            End (.n .selectionStatement) (.node .selectionStatement
              (.leaf (.kw "if") :: .leaf (.punct "(") :: e :: .leaf (.punct ")") :: s :: us)) q →
            End (.n .statement) s (yields us ++ q) := by
          intro e s us rs q h1 h2 h3 h4
          rw [end_n] at h4 ⊢
          simp only [fam, ite_true] at h4 ⊢
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · cases roots_nil h2
            intro _; rw [yields_nil, List.nil_append]; exact h4 (by simp [openIf])
          · obtain ⟨t, us, rfl, i1, i2⟩ := roots_cons h2
            obtain ⟨s2, rfl, i3⟩ := roots_one i2
            intro h; simp [dangling, h] at h3
        have : s = s' := hk (s := .n .statement) (hs.imp (· s (by simp)) (· s' (by simp))) rfl c4 d4 c5 d5 c6 d6 hy
          (fin m c7 hd he) (fin m' d7 hd' he')
        subst this
        have hy := List.append_cancel_left hy
        have no : ∀ {us' : List Tree} {q q' : List Token} {Δ : Names},
            End (.n .selectionStatement) (.node .selectionStatement
              [.leaf (.kw "if"), .leaf (.punct "("), e, .leaf (.punct ")"), s]) q →
            Tree.roots [Sym.t (.kw "else"), .n .statement] us' = true → q = yields us' ++ q' → False := by
          intro us' q q' _ h1 h2 h3
          obtain ⟨t, us, rfl, i1, i2⟩ := roots_cons h2
          cases leaf_kw i1
          rw [end_n] at h1
          refine h1 (by simp [openIf]) ?_
          rw [h3, yields_cons, yield_leaf]; exact next_kw _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m m'
        rcases m with rfl | rfl <;> rcases m' with rfl | rfl
        · cases roots_nil c7; cases roots_nil d7; rfl
        · cases roots_nil c7
          exact (no (Δ := []) he d7 (by simpa [yields_nil] using hy)).elim
        · cases roots_nil d7
          exact (no (Δ := []) he' c7 (by simpa [yields_nil] using hy.symm)).elim
        · have tl : ∀ {us : List Tree} {q : List Token}, Tree.roots [Sym.t (.kw "else"), .n .statement] us = true →
              End (.n .selectionStatement) (.node .selectionStatement
                (.leaf (.kw "if") :: .leaf (.punct "(") :: e :: .leaf (.punct ")") :: s :: us)) q → Tail [] us q := by
            intro us q h1 h2
            refine ⟨by simp, fun h => ?_⟩
            rw [end_n] at h2
            refine h2 (openIf_last rfl ?_)
            obtain ⟨t, us, rfl, i1, i2⟩ := roots_cons h1
            simpa [openIfLast] using h
          rw [(known_parts hk).seq (N := []) (by decide) c7 d7 c8 d8 c9 d9
            (hs.imp (fun h t ht => h t (by simp [ht])) (fun h t ht => h t (by simp [ht]))) hy (tl c7 he) (tl d7 he')]

/-- What stands behind an identifier that a declaration begins with is no `:`. -/
theorem declaration_colon {t : Tree} {Γ Γ' : Names} {r q : List Token} {z : String}
    (hr : t.root (.n .declaration) = true) (hw : t.wf = true) (h : Scoped Γ t Γ')
    (hy : t.yield ++ r = .ident z :: .punct ":" :: q) : False := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  rw [yield_node] at hy
  rcases declaration_parts a1 a2 a3 h with ⟨rfl, k⟩ | ⟨s, ds, rs, Γa, rfl, c1, c2, c3, c4, c5, c6, c7, c8⟩
  · have := next_ok a2 a3 k (by simp) r
    rw [hy] at this
    rcases looks_ident Γ z (.punct ":" :: q) with h | h <;> rw [h] at this <;> exact absurd this (by decide)
  · rw [yields_cons, List.append_assoc] at hy
    obtain ⟨q', e1, e2⟩ := specs_colon (.inl rfl) c2 c3 c5 hy
    rw [e1] at hy
    simp only [List.cons_append, List.cons.injEq, true_and] at hy
    rcases e2 with rfl | ⟨k, q'', rfl, h2⟩
    · have hf : ∀ {rs : List Sym}, rs = [.n .initDeclaratorList, .t (.punct ";")] ∨ rs = [.t (.punct ";")] →
          rs ≠ [] ∧ .punct ":" ∉ firstSeq rs := by rintro rs (rfl | rfl) <;> decide
      have := looks_seq (S := Inits (hasTypedef s)) (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ _ r h1 h2 h3 => first_inits _ h1 h2 h3 r) c6 c7 c8 (hf c1).1 r
      rw [List.nil_append] at hy
      rw [hy, looks_colon] at this
      exact (hf c1).2 this
    · simp only [List.cons_append, List.cons.injEq] at hy
      exact h2 hy.1

theorem case_item {n : Nat} (hk : Same Scoped n) : Case n .blockItem := by
  refine by_pairs hk rfl (fun _ => rfl) (by decide) ?_
  intro ss ss' ts ts' Γ Γ₁ Γ₂ r r' a1 b1 ho hs a2 b2 a3 b3 k k' hy he he'
  have : ∀ ss ∈ prods .blockItem, ∀ ss' ∈ prods .blockItem, seqOk (cont .blockItem) ss ss' = false →
      ss = [.n .declaration] ∧ ss' = [.n .statement] ∨ ss = [.n .statement] ∧ ss' = [.n .declaration] := by
    decide +kernel
  have go : ∀ {ts ts' : List Tree} {Γ₁ Γ₂ : Names} {r r' : List Token},
      Tree.roots [.n .declaration] ts = true → Tree.roots [.n .statement] ts' = true →
      Tree.wfList ts = true → Tree.wfList ts' = true → Kids Scoped Γ ts Γ₁ → Kids Scoped Γ ts' Γ₂ →
      yields ts ++ r = yields ts' ++ r' → False := by
    intro ts ts' Γ₁ Γ₂ r r' a2 b2 a3 b3 k k' hy
    obtain ⟨d, rfl, c1⟩ := roots_one a2
    obtain ⟨s, rfl, c2⟩ := roots_one b2
    obtain ⟨_, k⟩ := kids_one k
    obtain ⟨_, k'⟩ := kids_one k'
    simp only [yields_cons, yields_nil, List.append_nil] at hy
    have f1 := first_ok d c1 (wf_one a3) k r
    have f2 := first_ok s c2 (wf_one b3) k' r'
    rw [← hy] at f2
    have : ∀ l ∈ first .declaration, l ∈ first .statement → l = .typedefName := by decide
    have hl := this _ f1 f2
    obtain ⟨z, q, h1⟩ := ident_of (.inr hl)
    -- the statement is a labeled one
    obtain ⟨us, rfl⟩ := root_n c2
    obtain ⟨rs, d1, d2, d3⟩ := wf_node (wf_one b3)
    obtain ⟨_, k2, -⟩ := scoped_kids rfl k'
    have f3 := next_ok d2 d3 k2 (by rintro rfl; revert d1; decide) r'
    rw [yield_node] at hy
    change looks Γ _ ∈ _ at f3
    rw [← hy, hl] at f3
    have : ∀ ss ∈ prods .statement, Look.typedefName ∈ firstSeq ss → ss = [.n .labeledStatement] := by decide +kernel
    cases this rs d1 f3
    obtain ⟨l, rfl, e1⟩ := roots_one d2
    simp only [yields_cons, yields_nil, List.append_nil] at hy
    obtain ⟨q', rfl⟩ := labeled_yield e1 (wf_one d3) (hy ▸ h1)
    exact declaration_colon c1 (wf_one a3) k h1
  rcases this ss a1 ss' b1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go a2 b2 a3 b3 k k' hy
  · exact go b2 a2 b3 a3 k' k hy.symm

theorem next_comma (r : List Token) : next (.punct "," :: r) = .punct "," ∨ next (.punct "," :: r) = .commaEnd := by
  unfold next; rw [looks_cons, ite_eq_right (by simp)]
  split
  · exact .inr rfl
  · rw [ite_eq_right (by simp)]; exact .inl rfl

/-- A function definition is no declaration. -/
theorem clash_external {n : Nat} (hk : Same Scoped n) {f d : Tree} {Γ Γ₁ Γ₂ : Names} {r r' : List Token}
    (hs : sizeOf f ≤ n ∨ sizeOf d ≤ n) (f1 : f.root (.n .functionDefinition) = true) (f2 : f.wf = true)
    (f3 : Scoped Γ f Γ₁) (d1 : d.root (.n .declaration) = true) (d2 : d.wf = true) (d3 : Scoped Γ d Γ₂)
    (hy : f.yield ++ r = d.yield ++ r') : False := by
  obtain ⟨ts, rfl⟩ := root_n f1
  obtain ⟨us, rfl⟩ := root_n d1
  obtain ⟨s, d, body, rs, Γa, Γb, x, ps, Δ, rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    function_parts f2 f3
  obtain ⟨ss', b1, b2, b3⟩ := wf_node d2
  have szf : ∀ {t}, t ∈ s :: d :: body → sizeOf t < sizeOf (Tree.node .functionDefinition (s :: d :: body)) :=
    node_size
  have szd : ∀ {t}, t ∈ us → sizeOf t < sizeOf (Tree.node .declaration us) := node_size
  rw [yield_node, yield_node, yields_cons, yields_cons, List.append_assoc, List.append_assoc] at hy
  rcases declaration_parts b1 b2 b3 d3 with ⟨rfl, k⟩ | ⟨s', ds, rs', Γa', rfl, c1, c2, c3, c4, c5, c6, c7, c8⟩
  · have := next_ok b2 b3 k (by simp) r'
    rw [← hy] at this
    exact absurd (first_ok s a2 a3 a5 _) (disj_mem (a := firstSeq [.n .staticAssertDeclaration]) (by decide) this)
  · rw [yields_cons, List.append_assoc] at hy
    have look_ds := fun q => looks_seq (S := Inits (hasTypedef s')) (r := q) (fun _ _ _ h => by cases h; rfl)
      (fun _ _ _ h => by cases h) (fun _ _ _ _ _ r h1 h2 h3 => first_inits _ h1 h2 h3 r) c6 c7 c8
      (by rcases c1 with rfl | rfl <;> simp)
    have e : s = s' := by
      refine first_specs hk (.inl rfl) (hs.imp (fun h => ?_) (fun h => ?_)) a2 c2 a3 c3 a5 c5 a4 c4 hy ?_ ?_
      · have := szf (t := s) (by simp); omega
      · have := szd (t := s') (by simp); omega
      · rw [← raw_looks Γa]
        have : ∀ l ∈ first .declarator, raw l ∉ cont .declarationSpecifiers := by decide
        exact this _ (first_ok d a6 a7 a8 _)
      · rw [← raw_looks Γa']
        have := look_ds r'
        rcases c1 with rfl | rfl
        · exact disj_mem (a := rawSeq [.n .initDeclaratorList, .t (.punct ";")]) (by decide) (List.mem_map.2 ⟨_, this, rfl⟩)
        · exact disj_mem (a := rawSeq [.t (.punct ";")]) (by decide) (List.mem_map.2 ⟨_, this, rfl⟩)
    subst e
    cases a5.unique c5
    have hy := List.append_cancel_left hy
    rcases c1 with rfl | rfl
    · obtain ⟨l, ds, rfl, e1, e2⟩ := roots_cons c6
      obtain ⟨t, rfl, e3⟩ := roots_one e2
      cases leaf_punct e3
      cases c8 with
      | cons c8 _ =>
        obtain ⟨d', q, Γd, g1, g2, g3, g4, g5, g6⟩ := left_declarator l e1 (wfList_cons c7).1 c8
        simp only [yields_cons, yields_nil, yield_leaf, List.append_nil, List.append_assoc, g5,
          List.cons_append, List.nil_append] at hy
        -- what follows the declarator in the declaration
        have hq : ∃ o q', q ++ .punct ";" :: r' = .punct o :: q' ∧ (o = "=" ∨ o = "," ∨ o = ";") := by
          rcases g6 with rfl | ⟨o, q', rfl, h⟩
          · exact ⟨_, _, rfl, by simp⟩
          · exact ⟨o, _, rfl, by rcases h with h | h <;> simp [h]⟩
        obtain ⟨o, q', hq, ho⟩ := hq
        rw [hq] at hy
        have hbody := next_ok a11 a12 a13 (by rcases a1 with rfl | rfl <;> simp) r
        have e : d = d' := by
          refine hk (s := .n .declarator) (hs.imp (fun h => ?_) (fun h => ?_)) rfl a6 g1 a7 g2 a8 g3 hy ?_ ?_
          · have := szf (t := d) (by simp); omega
          · have := szd (t := l) (by simp); omega
          · rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]
            rcases a1 with rfl | rfl <;> exact (known hk).next_raw a11 a12 a13 (by simp) (by decide) r
          · rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]
            rcases ho with rfl | rfl | rfl
            · rw [next_punct (by decide)]; decide
            · rcases next_comma q' with h | h <;> rw [h] <;> decide
            · rw [next_punct (by decide)]; decide
        subst e
        have hy := List.append_cancel_left hy
        have hr : raw (looks (ps :: Γb.declare x false) (yields body ++ r)) ∈ rawSeq rs :=
          List.mem_map.2 ⟨_, hbody, rfl⟩
        rw [raw_looks, hy] at hr
        have hn : ∀ l ∈ [Look.punct "=", .punct ",", .commaEnd, .punct ";"],
            l ∉ rawSeq [.n .declarationList, .n .compoundStatement] ∧ l ∉ rawSeq [.n .compoundStatement] := by decide
        have hr : next (.punct o :: q') ∈ rawSeq [.n .declarationList, .n .compoundStatement] ∨
            next (.punct o :: q') ∈ rawSeq [.n .compoundStatement] := by
          rcases a1 with rfl | rfl
          · exact .inl hr
          · exact .inr hr
        have hm : next (.punct o :: q') ∈ [Look.punct "=", .punct ",", .commaEnd, .punct ";"] := by
          rcases ho with rfl | rfl | rfl
          · rw [next_punct (by decide)]; simp
          · rcases next_comma q' with h | h <;> rw [h] <;> simp
          · rw [next_punct (by decide)]; simp
        rcases hr with hr | hr
        · exact (hn _ hm).1 hr
        · exact (hn _ hm).2 hr
    · have := look_ds r'
      rw [← hy] at this
      exact absurd (first_ok d a6 a7 a8 _) (disj_mem (a := firstSeq [.t (.punct ";")]) (by decide) this)

theorem case_external {n : Nat} (hk : Same Scoped n) : Case n .externalDeclaration := by
  refine by_pairs hk rfl (fun _ => rfl) (by decide) ?_
  intro ss ss' ts ts' Γ Γ₁ Γ₂ r r' a1 b1 ho hs a2 b2 a3 b3 k k' hy he he'
  have : ∀ ss ∈ prods .externalDeclaration, ∀ ss' ∈ prods .externalDeclaration,
      seqOk (cont .externalDeclaration) ss ss' = false →
      ss = [.n .functionDefinition] ∧ ss' = [.n .declaration] ∨
      ss = [.n .declaration] ∧ ss' = [.n .functionDefinition] := by decide +kernel
  rcases this ss a1 ss' b1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    obtain ⟨f, rfl, c1⟩ := roots_one a2
    obtain ⟨d, rfl, c2⟩ := roots_one b2
    obtain ⟨_, k⟩ := kids_one k
    obtain ⟨_, k'⟩ := kids_one k'
    simp only [yields_cons, yields_nil, List.append_nil] at hy
  · exact clash_external hk (hs.imp (fun h => Nat.le_of_lt (h f (by simp))) (fun h => Nat.le_of_lt (h d (by simp))))
      c1 (wf_one a3) k c2 (wf_one b3) k' hy
  · exact clash_external hk (hs.symm.imp (fun h => Nat.le_of_lt (h d (by simp))) (fun h => Nat.le_of_lt (h f (by simp))))
      c2 (wf_one b3) k' c1 (wf_one a3) k hy.symm

/-! ## All together -/

theorem scoped_step {n : Nat} (hk : Same Scoped n) (hi : ∀ td, Same (Inits td) n) : Same Scoped (n + 1) := by
  intro s t t' Γ Γ₁ Γ₂ r r' hs hsp hr hr' hw hw' h h' hy he he'
  cases s with
  | t c =>
    obtain ⟨k, rfl, -⟩ := root_t hr
    obtain ⟨k', rfl, -⟩ := root_t hr'
    simp only [yield_leaf, List.cons_append, List.nil_append, List.cons.injEq] at hy
    rw [hy.1]
  | n x =>
    cases hx : hard x with
    | false => exact same_node hk hx hs hr hr' hw hw' h h' hy he he'
    | true =>
      obtain ⟨ts, rfl⟩ := root_n hr
      obtain ⟨ts', rfl⟩ := root_n hr'
      rw [yield_node, yield_node] at hy
      have hc : Case n x := by
        cases x <;> first
        | (cases hx; done)
        | (cases hsp; done)
        | exact case_unary hk
        | exact case_cast hk
        | exact case_assign hk
        | exact case_statement hk
        | exact case_item hk
        | exact case_external hk
        | exact case_enumerator hk
        | exact case_declaration hk hi
        | exact case_parameter hk
        | exact case_selection hk
        | exact case_iteration hk
        | exact case_function hk
        | exact case_member hk
        | exact case_typeName hk
      rw [hc (hs.imp kids_size kids_size) hw hw' h h' hy he he']

theorem inits_step {n : Nat} (hk : Same Scoped n) {td : Bool} (hi : Same (Inits td) n) :
    Same (Inits td) (n + 1) := by
  intro s t t' Γ Γ₁ Γ₂ r r' hs hsp hr hr' hw hw' h h' hy he he'
  cases h with
  | leaf =>
    cases s with
    | n x => cases hr
    | t c =>
      obtain ⟨k', rfl, -⟩ := root_t hr'
      simp only [yield_leaf, List.cons_append, List.nil_append, List.cons.injEq] at hy
      rw [hy.1]
  | list h =>
    cases s with
    | t c => cases hr
    | n x =>
      have hx : x = .initDeclaratorList := by simpa [Tree.root] using hr
      subst hx
      exact (known_inits hi).list (by decide +kernel) rfl (fun h => by cases h with | list h => exact h.kids)
        (hs.imp (by omega) (by omega)) hr hr' hw hw' (.list h) h' hy he he'
  | declarator h hn hv =>
    cases s with
    | t c => cases hr
    | n x =>
      have hx : x = .initDeclarator := by simpa [Tree.root] using hr
      subst hx
      cases h' with
      | leaf => cases hr'
      | list => cases hr'
      | declarator h' hn' hv' =>
        obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
        obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
        have hp : ∀ ss ∈ prods .initDeclarator, ∃ rs ∈ [[], [.t (.punct "="), .n .initializer]],
            ss = .n .declarator :: rs := by decide
        obtain ⟨rs, m, rfl⟩ := hp ss a1
        obtain ⟨rs', m', rfl⟩ := hp ss' b1
        simp only [Tree.roots, Bool.and_eq_true] at a2 b2
        obtain ⟨w1, w2⟩ := wfList_cons a3
        obtain ⟨w3, w4⟩ := wfList_cons b3
        rw [yield_node, yield_node, yields_cons, yields_cons, List.append_assoc, List.append_assoc] at hy
        rw [end_n] at he he'
        simp only [fam, Bool.false_eq_true, ite_false] at he he'
        have fin : ∀ {rs : List Sym} {val : List Tree} {d : Tree} {Δ Δ' : Names} {q : List Token},
            rs ∈ [[], [Sym.t (.punct "="), .n .initializer]] → Tree.roots rs val = true → Tree.wfList val = true →
            ScopedList Δ val Δ' → next q ∉ cont .initDeclarator → End (.n .declarator) d (yields val ++ q) := by
          intro rs val d Δ Δ' q h1 h2 h3 h4 h5
          rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · cases roots_nil h2
            exact fun h => h5 (sub_mem (a := cont .declarator) (by decide) (by simpa [yields_nil] using h))
          · exact (known hk).next_raw h2 h3 h4.kids (by simp) (by decide) q
        rename_i d x val _ d' x' val'
        have e : d = d' := hk (s := .n .declarator)
          (hs.imp (fun h => kids_size h d (by simp)) (fun h => kids_size h d' (by simp))) rfl a2.1 b2.1 w1 w3 h h' hy
          (fin m a2.2 w2 hv he) (fin m' b2.2 w4 hv' he')
        subst e
        cases h.unique h'
        cases hn.symm.trans hn'
        have ho : ∀ rs ∈ [[], [Sym.t (.punct "="), .n .initializer]], ∀ rs' ∈ [[], [Sym.t (.punct "="), .n .initializer]],
            seqOk (cont .initDeclarator) rs rs' = true := by decide
        have hl : ∀ rs ∈ [[], [Sym.t (.punct "="), .n .initializer]], lastFam rs = false := by decide
        rw [(known hk).seq (ho _ m _ m') a2.2 b2.2 w2 w4 hv.kids hv'.kids
          (hs.imp (fun h t ht => kids_size h t (by simp [ht])) (fun h t ht => kids_size h t (by simp [ht])))
          (List.append_cancel_left hy)
          ⟨he, fun h => by rw [openIfLast_fam a2.2 (hl _ m)] at h; cases h⟩
          ⟨he', fun h => by rw [openIfLast_fam b2.2 (hl _ m')] at h; cases h⟩]

theorem same_all (n : Nat) : Same Scoped n ∧ ∀ td, Same (Inits td) n := by
  induction n with
  | zero => exact ⟨fun h => by omega, fun _ _ _ _ _ _ _ _ _ h => by omega⟩
  | succ n ih => exact ⟨scoped_step ih.1 ih.2, fun td => inits_step ih.1 (ih.2 td)⟩

mutual
/-- A derivation tree passes the check of `safecc.Front.Tree.check_sound`. -/
theorem derives_wf {s : Sym} {ts : List Token} {t : Tree} (h : Derives s ts t) :
    t.root s = true ∧ t.wf = true ∧ t.yield = ts := by
  cases h with
  | leaf h => exact ⟨h, rfl, yield_leaf _⟩
  | node hm h =>
    obtain ⟨a1, a2, a3⟩ := derives_list h
    refine ⟨by simp [Tree.root], ?_, by rw [yield_node, a3]⟩
    simp only [Tree.wf, Bool.and_eq_true, List.any_eq_true]
    exact ⟨⟨_, hm, a1⟩, a2⟩

theorem derives_list {ss : List Sym} {ts : List Token} {us : List Tree} (h : DerivesList ss ts us) :
    Tree.roots ss us = true ∧ Tree.wfList us = true ∧ yields us = ts := by
  cases h with
  | nil => exact ⟨rfl, rfl, yields_nil⟩
  | cons h1 h2 =>
    obtain ⟨a1, a2, a3⟩ := derives_wf h1
    obtain ⟨b1, b2, b3⟩ := derives_list h2
    exact ⟨by simp [Tree.roots, a1, b1], by simp [Tree.wfList, a2, b2], by rw [yields_cons, a3, b3]⟩
end

/-- Two derivations of the same tokens that both obey the rules of `Scoped` are the same tree. -/
theorem scoped_unique {ts : List Token} {t t' : Tree} {Γ Γ' : Names} (h : Derives (.n .translationUnit) ts t)
    (k : Scoped initial t Γ) (h' : Derives (.n .translationUnit) ts t') (k' : Scoped initial t' Γ') : t = t' := by
  obtain ⟨a1, a2, a3⟩ := derives_wf h
  obtain ⟨b1, b2, b3⟩ := derives_wf h'
  have e : ∀ t, End (.n .translationUnit) t [] := by
    intro t; rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]; decide
  exact (same_all (sizeOf t + 1)).1 (r := []) (r' := []) (.inl (by omega)) rfl a1 b1 a2 b2 k k'
    (by rw [a3, b3]) (e t) (e t')

/-- **A program has one derivation.** Two derivations of the same tokens that both obey the rules by which the
standard chooses are the same tree. -/
theorem right_unique {ts : List Token} {t t' : Tree} (h : Right ts t) (h' : Right ts t') : t = t' := by
  obtain ⟨h, ⟨_, k⟩, -⟩ := h
  obtain ⟨h', ⟨_, k'⟩, -⟩ := h'
  exact scoped_unique h k h' k'

end safecc.Front.Scoping
