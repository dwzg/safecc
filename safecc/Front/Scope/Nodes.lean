-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.Labels

/-!
# The nodes that need more than the next token: expressions and labels

`by_pairs` leaves the pairs of productions that the tables do not tell apart.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- The statement for the nodes of `x` whose parts, on one side, are smaller than `n`. -/
def Case (n : Nat) (x : NT) : Prop :=
  ∀ {ts ts' : List Tree} {Γ Γ₁ Γ₂ : Names} {r r' : List Token},
    (∀ t ∈ ts, sizeOf t < n) ∨ (∀ t ∈ ts', sizeOf t < n) → (Tree.node x ts).wf = true →
    (Tree.node x ts').wf = true → Scoped Γ (.node x ts) Γ₁ → Scoped Γ (.node x ts') Γ₂ →
    yields ts ++ r = yields ts' ++ r' → End (.n x) (.node x ts) r → End (.n x) (.node x ts') r' → ts = ts'

theorem node_tail {x : NT}
    (hl : (prods x).all (fun ss => !lastFam ss || fam x || (cont x).contains (.kw "else")) = true)
    {us : List Tree} {q : List Token} {rs : List Sym} (h1 : rs ∈ prods x) (h2 : Tree.roots rs us = true)
    (h3 : End (.n x) (.node x us) q) : Tail (if fam x then [] else cont x) us q := by
  rw [end_n] at h3
  split at h3
  · rename_i hf
    rw [ite_eq_left hf]
    exact ⟨by simp, fun h => h3 (openIf_last hf h)⟩
  · rename_i hf
    rw [ite_eq_right hf]
    refine ⟨h3, fun h => ?_⟩
    have := List.all_eq_true.1 hl rs h1
    simp only [hf, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with hl | hl
    · rw [openIfLast_fam h2 hl] at h; cases h
    · intro h4; rw [h4] at h3; exact h3 (List.contains_iff_mem.1 hl)

/-- For the nodes with parts by `Scoped`, the pairs of productions that the tables do not tell apart are left. -/
theorem by_pairs {n : Nat} (hk : Same Scoped n) {x : NT} (hx : special x = false)
    (hin : ∀ Γ, inside x Γ = Γ)
    (hl : (prods x).all (fun ss => !lastFam ss || fam x || (cont x).contains (.kw "else")) = true)
    (hbad : ∀ {ss ss' : List Sym} {ts ts' : List Tree} {Γ Γ₁ Γ₂ : Names} {r r' : List Token},
      ss ∈ prods x → ss' ∈ prods x → seqOk (if fam x then [] else cont x) ss ss' = false →
      (∀ t ∈ ts, sizeOf t < n) ∨ (∀ t ∈ ts', sizeOf t < n) →
      Tree.roots ss ts = true → Tree.roots ss' ts' = true → Tree.wfList ts = true → Tree.wfList ts' = true →
      Kids Scoped Γ ts Γ₁ → Kids Scoped Γ ts' Γ₂ → yields ts ++ r = yields ts' ++ r' →
      End (.n x) (.node x ts) r → End (.n x) (.node x ts') r' → False) : Case n x := by
  intro ts ts' Γ Γ₁ Γ₂ r r' hs hw hw' h h' hy he he'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  obtain ⟨_, k, -⟩ := scoped_kids hx h
  obtain ⟨_, k', -⟩ := scoped_kids hx h'
  rw [hin] at k k'
  cases ho : seqOk (if fam x then [] else cont x) ss ss' with
  | true => exact (known hk).seq ho a2 b2 a3 b3 k k' hs hy (node_tail hl a1 a2 he) (node_tail hl b1 b2 he')
  | false => exact (hbad a1 b1 ho hs a2 b2 a3 b3 k k' hy he he').elim

theorem roots_one {s : Sym} {ts : List Tree} (h : Tree.roots [s] ts = true) :
    ∃ t, ts = [t] ∧ t.root s = true := by
  obtain ⟨t, us, rfl, h1, h2⟩ := roots_cons h
  cases roots_nil h2; exact ⟨t, rfl, h1⟩

theorem wf_one {t : Tree} (h : Tree.wfList [t] = true) : t.wf = true := (wfList_cons h).1

theorem kids_one {S : Names → Tree → Names → Prop} {Γ Γ' : Names} {t : Tree} (h : Kids S Γ [t] Γ') :
    ∃ Γ₁, S Γ t Γ₁ := by cases h with | cons h _ => exact ⟨_, h⟩

/-- `( type-name )` in front of other parts. -/
theorem type_parts {ss : List Sym} {ts : List Tree} {Γ Γ' : Names}
    (hr : Tree.roots (.t (.punct "(") :: .n .typeName :: .t (.punct ")") :: ss) ts = true)
    (hw : Tree.wfList ts = true) (h : Kids Scoped Γ ts Γ') : ∃ tn us Γt, ts = .leaf (.punct "(") :: tn ::
      .leaf (.punct ")") :: us ∧ tn.root (.n .typeName) = true ∧ tn.wf = true ∧ Scoped Γ tn Γt ∧
      Tree.roots ss us = true ∧ Tree.wfList us = true ∧ Kids Scoped Γt us Γ' := by
  obtain ⟨t, us, rfl, a1, a2⟩ := roots_cons hr
  obtain ⟨tn, us, rfl, a3, a4⟩ := roots_cons a2
  obtain ⟨t', us, rfl, a5, a6⟩ := roots_cons a4
  cases leaf_punct a1; cases leaf_punct a5
  obtain ⟨w1, w2⟩ := wfList_cons (wfList_cons hw).2
  cases h with
  | cons h1 h =>
    cases leaf_scoped h1
    cases h with
    | cons h2 h =>
      cases h with
      | cons h3 h => cases leaf_scoped h3; exact ⟨tn, us, _, rfl, a3, w1, h2, a6, (wfList_cons w2).2, h⟩

theorem case_unary {n : Nat} (hk : Same Scoped n) : Case n .unaryExpression := by
  refine by_pairs hk rfl (fun _ => rfl) (by decide) ?_
  intro ss ss' ts ts' Γ Γ₁ Γ₂ r r' a1 b1 ho hs a2 b2 a3 b3 k k' hy he he'
  have : ∀ ss ∈ prods .unaryExpression, ∀ ss' ∈ prods .unaryExpression,
      seqOk (cont .unaryExpression) ss ss' = false →
      ss = [.t (.kw "sizeof"), .n .unaryExpression] ∧
        ss' = [.t (.kw "sizeof"), .t (.punct "("), .n .typeName, .t (.punct ")")] ∨
      ss = [.t (.kw "sizeof"), .t (.punct "("), .n .typeName, .t (.punct ")")] ∧
        ss' = [.t (.kw "sizeof"), .n .unaryExpression] := by decide +kernel
  have go : ∀ {ts ts' : List Tree} {Γ₁ Γ₂ : Names} {r r' : List Token},
      (∀ t ∈ ts, sizeOf t < n) ∨ (∀ t ∈ ts', sizeOf t < n) →
      Tree.roots [.t (.kw "sizeof"), .n .unaryExpression] ts = true →
      Tree.roots [.t (.kw "sizeof"), .t (.punct "("), .n .typeName, .t (.punct ")")] ts' = true →
      Tree.wfList ts = true → Tree.wfList ts' = true → Kids Scoped Γ ts Γ₁ → Kids Scoped Γ ts' Γ₂ →
      yields ts ++ r = yields ts' ++ r' → next r' ∉ unaryCont → False := by
    intro ts ts' Γ₁ Γ₂ r r' hs a2 b2 a3 b3 k k' hy he
    obtain ⟨t, us, rfl, c1, c2⟩ := roots_cons a2
    obtain ⟨u, rfl, c3⟩ := roots_one c2
    obtain ⟨t', us', rfl, d1, d2⟩ := roots_cons b2
    cases leaf_kw c1; cases leaf_kw d1
    cases k with
    | cons k1 k =>
      cases leaf_scoped k1
      cases k' with
      | cons k1' k' =>
        cases leaf_scoped k1'
        obtain ⟨tn, vs, Γt, rfl, e1, e2, e3, e4, -, -⟩ := type_parts d2 (wfList_cons b3).2 k'
        cases roots_nil e4
        obtain ⟨_, k⟩ := kids_one k
        refine clash_sizeof hk (hs.imp (· u (by simp)) (· tn (by simp))) c3 (wf_one (wfList_cons a3).2) k
          e1 e2 e3 (r := r) (r' := r') ?_ he
        simpa [yields_cons, yields_nil, yield_leaf] using hy
  rcases this ss a1 ss' b1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go hs a2 b2 a3 b3 k k' hy he'
  · exact go hs.symm b2 a2 b3 a3 k' k hy.symm he

theorem case_cast {n : Nat} (hk : Same Scoped n) : Case n .castExpression := by
  refine by_pairs hk rfl (fun _ => rfl) (by decide) ?_
  intro ss ss' ts ts' Γ Γ₁ Γ₂ r r' a1 b1 ho hs a2 b2 a3 b3 k k' hy he he'
  have : ∀ ss ∈ prods .castExpression, ∀ ss' ∈ prods .castExpression,
      seqOk (cont .castExpression) ss ss' = false →
      ss = [.n .unaryExpression] ∧
        ss' = [.t (.punct "("), .n .typeName, .t (.punct ")"), .n .castExpression] ∨
      ss = [.t (.punct "("), .n .typeName, .t (.punct ")"), .n .castExpression] ∧
        ss' = [.n .unaryExpression] := by decide +kernel
  have go : ∀ {ts ts' : List Tree} {Γ₁ Γ₂ : Names} {r r' : List Token},
      (∀ t ∈ ts, sizeOf t < n) ∨ (∀ t ∈ ts', sizeOf t < n) →
      Tree.roots [.n .unaryExpression] ts = true →
      Tree.roots [.t (.punct "("), .n .typeName, .t (.punct ")"), .n .castExpression] ts' = true →
      Tree.wfList ts = true → Tree.wfList ts' = true → Kids Scoped Γ ts Γ₁ → Kids Scoped Γ ts' Γ₂ →
      yields ts ++ r = yields ts' ++ r' → False := by
    intro ts ts' Γ₁ Γ₂ r r' hs a2 b2 a3 b3 k k' hy
    obtain ⟨u, rfl, c3⟩ := roots_one a2
    obtain ⟨tn, vs, Γt, rfl, e1, e2, e3, e4, e5, e6⟩ := type_parts b2 b3 k'
    obtain ⟨c, rfl, f1⟩ := roots_one e4
    obtain ⟨_, k⟩ := kids_one k
    obtain ⟨_, e6⟩ := kids_one e6
    refine clash_cast hk (hs.imp (· u (by simp)) (· tn (by simp))) c3 (wf_one a3) k
      e1 e2 e3 f1 (wf_one e5) e6 (r := r) (q := r') ?_
    simpa [yields_cons, yields_nil, yield_leaf] using hy
  rcases this ss a1 ss' b1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go hs a2 b2 a3 b3 k k' hy
  · exact go hs.symm b2 a2 b3 a3 k' k hy.symm

theorem case_assign {n : Nat} (hk : Same Scoped n) : Case n .assignmentExpression := by
  refine by_pairs hk rfl (fun _ => rfl) (by decide) ?_
  intro ss ss' ts ts' Γ Γ₁ Γ₂ r r' a1 b1 ho hs a2 b2 a3 b3 k k' hy he he'
  have : ∀ ss ∈ prods .assignmentExpression, ∀ ss' ∈ prods .assignmentExpression,
      seqOk (cont .assignmentExpression) ss ss' = false →
      ss = [.n .conditionalExpression] ∧
        ss' = [.n .unaryExpression, .n .assignmentOperator, .n .assignmentExpression] ∨
      ss = [.n .unaryExpression, .n .assignmentOperator, .n .assignmentExpression] ∧
        ss' = [.n .conditionalExpression] := by decide +kernel
  have go : ∀ {ts ts' : List Tree} {Γ₁ Γ₂ : Names} {r r' : List Token},
      (∀ t ∈ ts, sizeOf t < n) ∨ (∀ t ∈ ts', sizeOf t < n) →
      Tree.roots [.n .conditionalExpression] ts = true →
      Tree.roots [.n .unaryExpression, .n .assignmentOperator, .n .assignmentExpression] ts' = true →
      Tree.wfList ts = true → Tree.wfList ts' = true → Kids Scoped Γ ts Γ₁ → Kids Scoped Γ ts' Γ₂ →
      yields ts ++ r = yields ts' ++ r' → next r ∉ assignCont → False := by
    intro ts ts' Γ₁ Γ₂ r r' hs a2 b2 a3 b3 k k' hy he
    obtain ⟨c, rfl, c3⟩ := roots_one a2
    obtain ⟨u, us, rfl, d1, d2⟩ := roots_cons b2
    obtain ⟨o, us, rfl, d3, d4⟩ := roots_cons d2
    obtain ⟨w1, w2⟩ := wfList_cons b3
    obtain ⟨_, k⟩ := kids_one k
    cases k' with
    | cons k1' _ =>
      obtain ⟨vs, rfl⟩ := root_n d3
      obtain ⟨rs, e1, e2, -⟩ := wf_node (wfList_cons w2).1
      have : ∀ ss ∈ prods .assignmentOperator, ∃ o ∈ ["=", "*=", "/=", "%=", "+=", "-=", "<<=", ">>=", "&=",
          "^=", "|="], ss = [.t (.punct o)] := by decide
      obtain ⟨o, h1, rfl⟩ := this rs e1
      obtain ⟨l, rfl, e3⟩ := roots_one e2
      cases leaf_punct e3
      refine clash_assign hk (o := o) (hs.imp (· c (by simp)) (· u (by simp))) c3 (wf_one a3) k d1 w1 k1'
        (List.mem_map.2 ⟨o, h1, rfl⟩) (r := r) (r' := yields us ++ r') ?_ he
      simpa [yields_cons, yields_nil, yield_leaf, yield_node] using hy
  rcases this ss a1 ss' b1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go hs a2 b2 a3 b3 k k' hy he
  · exact go hs.symm b2 a2 b3 a3 k' k hy.symm he'

/-! ## Labels -/

theorem labeled_yield {t : Tree} {z : String} {r q : List Token} (hr : t.root (.n .labeledStatement) = true)
    (hw : t.wf = true) (hy : t.yield ++ r = .ident z :: q) : ∃ q', q = .punct ":" :: q' := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, -⟩ := wf_node hw
  productions at a1
  rcases a1 with rfl | rfl | rfl
  · obtain ⟨t, us, rfl, b1, b2⟩ := roots_cons a2
    obtain ⟨t', us, rfl, b3, b4⟩ := roots_cons b2
    obtain ⟨k, rfl, -⟩ := root_t b1
    cases leaf_punct b3
    simp only [yields_cons, yield_node, yield_leaf, List.cons_append, List.nil_append, List.cons.injEq] at hy
    exact ⟨_, hy.2.symm⟩
  all_goals
    obtain ⟨t, us, rfl, b1, b2⟩ := roots_cons a2
    cases leaf_kw b1
    simp [yields_cons, yield_node, yield_leaf] at hy

theorem no_label {l r q : List Token} {k : Token} {z : String} (h : NoColon (l ++ [k]) z) (hl : l ≠ [])
    (hy : l ++ k :: r = .ident z :: .punct ":" :: q) : False := by
  obtain ⟨q', h1, h2⟩ := h
  have : l ++ k :: r = (l ++ [k]) ++ r := by simp
  rw [this, h1] at hy
  rcases h2 with rfl | ⟨k', q'', rfl, h2⟩
  · cases l with
    | nil => exact hl rfl
    | cons _ l => simp at h1
  · simp only [List.cons_append, List.cons.injEq] at hy
    exact h2 hy.2.1

theorem ident_of {Γ : Names} {l : List Token} (h : looks Γ l = .name ∨ looks Γ l = .typedefName) :
    ∃ z q, l = .ident z :: q := by
  cases l with
  | nil => rcases h with h | h <;> cases h
  | cons k q =>
    have h1 := base_looks Γ k q
    cases k <;> first | exact ⟨_, _, rfl⟩ | (rcases h with h | h <;> rw [h] at h1 <;> cases h1)

theorem case_statement {n : Nat} (hk : Same Scoped n) : Case n .statement := by
  refine by_pairs hk rfl (fun _ => rfl) (by decide) ?_
  intro ss ss' ts ts' Γ Γ₁ Γ₂ r r' a1 b1 ho hs a2 b2 a3 b3 k k' hy he he'
  have : ∀ ss ∈ prods .statement, ∀ ss' ∈ prods .statement, seqOk [] ss ss' = false →
      ss = [.n .labeledStatement] ∧ ss' = [.n .expressionStatement] ∨
      ss = [.n .expressionStatement] ∧ ss' = [.n .labeledStatement] := by decide +kernel
  have go : ∀ {ts ts' : List Tree} {Γ₁ Γ₂ : Names} {r r' : List Token},
      Tree.roots [.n .labeledStatement] ts = true → Tree.roots [.n .expressionStatement] ts' = true →
      Tree.wfList ts = true → Tree.wfList ts' = true → Kids Scoped Γ ts Γ₁ → Kids Scoped Γ ts' Γ₂ →
      yields ts ++ r = yields ts' ++ r' → False := by
    intro ts ts' Γ₁ Γ₂ r r' a2 b2 a3 b3 k k' hy
    obtain ⟨l, rfl, c1⟩ := roots_one a2
    obtain ⟨e, rfl, c2⟩ := roots_one b2
    obtain ⟨_, k⟩ := kids_one k
    obtain ⟨_, k'⟩ := kids_one k'
    simp only [yields_cons, yields_nil, List.append_nil] at hy
    have f1 := first_ok l c1 (wf_one a3) k r
    have f2 := first_ok e c2 (wf_one b3) k' r'
    rw [← hy] at f2
    have : ∀ l ∈ first .labeledStatement, l ∈ first .expressionStatement → l = .name := by decide
    obtain ⟨z, q, h1⟩ := ident_of (.inl (this _ f1 f2))
    obtain ⟨q', rfl⟩ := labeled_yield c1 (wf_one a3) h1
    rw [hy] at h1
    obtain ⟨us, rfl⟩ := root_n c2
    obtain ⟨rs, d1, d2, d3⟩ := wf_node (wf_one b3)
    obtain ⟨_, k2, -⟩ := scoped_kids rfl k'
    change Kids Scoped Γ us _ at k2
    productions at d1
    rcases d1 with rfl | rfl
    · obtain ⟨x, us, rfl, e1, e2⟩ := roots_cons d2
      obtain ⟨s, rfl, e3⟩ := roots_one e2
      cases leaf_punct e3
      cases k2 with
      | cons k2 _ =>
        simp only [yield_node, yields_cons, yields_nil, yield_leaf, List.append_nil, List.append_assoc,
          List.cons_append, List.nil_append] at h1
        have hc := expr_colon x (by decide) e1 (wfList_cons d3).1 k2 h1
        refine no_label (hc.append (l' := [.punct ";"]) (.inr ⟨_, _, rfl, by simp⟩)) ?_ h1
        obtain ⟨_, h, -⟩ := hc; rw [h]; simp
    · obtain ⟨s, rfl, e3⟩ := roots_one d2
      cases leaf_punct e3
      simp [yield_node, yields_cons, yields_nil, yield_leaf] at h1
  rcases this ss a1 ss' b1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact go a2 b2 a3 b3 k k' hy
  · exact go b2 a2 b3 a3 k' k hy.symm

end safecc.Front.Scoping
