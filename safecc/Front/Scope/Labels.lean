-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.Specifiers

/-!
# What stands behind an identifier

An identifier before a `:` begins a labeled statement, and no expression (`expr_colon`) or list of
specifiers (`specs_colon`). `left_declarator` has the first declarator of a list.
-/

namespace safecc.Front.Scoping

open safecc.Front

theorem looks_ident (Γ : Names) (z : String) (r : List Token) :
    looks Γ (.ident z :: r) = .typedefName ∨ looks Γ (.ident z :: r) = .name := by
  simp only [looks_cons, reduceCtorEq, false_and, ite_false, look]; split <;> simp

theorem looks_colon (Γ : Names) (r : List Token) : looks Γ (.punct ":" :: r) = .punct ":" := by
  simp [looks_cons, look]

/-- What stands behind an identifier that a list of tokens begins with is no `:`. -/
def NoColon (l : List Token) (z : String) : Prop :=
  ∃ q, l = .ident z :: q ∧ (q = [] ∨ ∃ k q', q = k :: q' ∧ k ≠ .punct ":")

theorem NoColon.append {l l' : List Token} {z : String} (h : NoColon l z)
    (h' : l' = [] ∨ ∃ k q', l' = k :: q' ∧ k ≠ .punct ":") : NoColon (l ++ l') z := by
  obtain ⟨q, rfl, h⟩ := h
  refine ⟨q ++ l', rfl, ?_⟩
  rcases h with rfl | ⟨k, q', rfl, h⟩
  · simpa using h'
  · exact .inr ⟨k, _, rfl, h⟩

theorem no_colon_of {Γ : Names} {l r : List Token} {f : List Look} (h : looks Γ (l ++ r) ∈ f)
    (hf : .punct ":" ∉ f) : l = [] ∨ ∃ k q', l = k :: q' ∧ k ≠ .punct ":" := by
  cases l with
  | nil => exact .inl rfl
  | cons k q =>
    refine .inr ⟨k, q, rfl, ?_⟩
    rintro rfl
    rw [List.cons_append, looks_colon] at h; exact hf h

def exprL : List NT :=
  [.expression, .assignmentExpression, .unaryExpression, .postfixExpression, .primaryExpression] ++ chainL

/-- An expression that begins with an identifier has no `:` behind it. -/
theorem expr_colon (t : Tree) {x : NT} (hx : x ∈ exprL) {Γ Γ' : Names} {r q : List Token} {z : String}
    (hr : t.root (.n x) = true) (hw : t.wf = true) (h : Scoped Γ t Γ') (hy : t.yield ++ r = .ident z :: q) :
    NoColon t.yield z := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  have below : ∀ u ∈ ts, ∀ y ∈ exprL, u.root (.n y) = true → u.wf = true → ∀ Γ Γ' r q, Scoped Γ u Γ' →
      u.yield ++ r = .ident z :: q → NoColon u.yield z :=
    fun u hu y hy a b Γ Γ' r q h h' => expr_colon u hy a b h h'
  have hsp : special x = false := by
    have : exprL.all (fun x => !special x) = true := by decide
    simpa using List.all_eq_true.1 this x hx
  have hin : inside x Γ = Γ := by
    unfold inside; split <;> first | rfl | (exact absurd hx (by decide))
  obtain ⟨Γ₂, hl, -⟩ := scoped_kids hsp h
  rw [hin] at hl
  have hp : exprL.all (fun x => (prods x).all fun ss => match ss with
      | [.t .ident] => true
      | .n y :: r => (exprL.contains y && (r == [] || !(firstSeq r).contains (.punct ":"))) ||
          disj [.typedefName, .name] (first y)
      | ss => ss ≠ [] && disj [.typedefName, .name] (firstSeq ss)) = true := by decide +kernel
  have hp := List.all_eq_true.1 (List.all_eq_true.1 hp x hx) ss a1
  rw [yield_node] at hy ⊢
  split at hp
  · obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons a2
    cases roots_nil b2
    obtain ⟨k, rfl, -⟩ := root_t b1
    simp only [yields_cons, yields_nil, yield_leaf, List.append_nil, List.cons_append, List.nil_append,
      List.cons.injEq] at hy ⊢
    exact ⟨[], by rw [hy.1], .inl rfl⟩
  · rename_i y ss'
    obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons a2
    obtain ⟨w1, w2⟩ := wfList_cons a3
    rw [yields_cons, List.append_assoc] at hy
    rw [yields_cons]
    cases hl with
    | cons k1 k2 =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
      rcases hp with ⟨h1, h2⟩ | h1
      · refine (below u (by simp) y (List.contains_iff_mem.1 h1) b1 w1 _ _ _ _ k1 hy).append ?_
        rcases h2 with h2 | h2
        · have : ss' = [] := by simpa using h2
          subst this; cases roots_nil b2; exact .inl yields_nil
        · by_cases hn : ss' = []
          · subst hn; cases roots_nil b2; exact .inl yields_nil
          · exact no_colon_of (next_ok b2 w2 k2 hn []) (by simpa using h2)
      · have := first_ok u b1 w1 k1 (yields us ++ r)
        rw [hy] at this
        rcases looks_ident Γ z q with h | h <;> rw [h] at this <;>
          exact absurd this (disj_mem h1 (by simp))
  · rename_i h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have := next_ok a2 a3 hl hp.1 r
    rw [hy] at this
    rcases looks_ident Γ z q with h | h <;> rw [h] at this <;>
      exact absurd this (disj_mem hp.2 (by simp))
termination_by sizeOf t

/-- The same for specifiers. -/
theorem specs_colon {t : Tree} {x : NT} (hx : specNT x) {Γ Γ' : Names} {r q : List Token} {z : String}
    (hr : t.root (.n x) = true) (hw : t.wf = true) (h : Scoped Γ t Γ') (hy : t.yield ++ r = .ident z :: q) :
    NoColon t.yield z := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨_, k, -⟩ := scoped_kids (by rcases hx with rfl | rfl <;> rfl) h
  rw [show inside x Γ = Γ by rcases hx with rfl | rfl <;> rfl] at k
  obtain ⟨y, y1, y2⟩ := spec_prods hx a1
  have : ∃ ss', ss = .n y :: ss' ∧ (ss' = [] ∨ ss' = [.n x]) := by
    rcases y2 with rfl | rfl
    · exact ⟨_, rfl, .inl rfl⟩
    · exact ⟨_, rfl, .inr rfl⟩
  obtain ⟨ss', rfl, e⟩ := this
  obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons a2
  obtain ⟨w1, w2⟩ := wfList_cons a3
  rw [yield_node, yields_cons] at hy ⊢
  rw [List.append_assoc] at hy
  cases k with
  | cons k1 k2 =>
    have h1 := first_ok u b1 w1 k1 (yields us ++ r)
    rw [hy] at h1
    have : ∀ y ∈ specY, .name ∉ first y ∧ (.typedefName ∈ first y → y = .typeSpecifier) := by decide
    have hl : looks Γ (.ident z :: q) = .typedefName := by
      rcases looks_ident Γ z q with h | h
      · exact h
      · rw [h] at h1; exact absurd h1 (this y y1).1
    cases (this y y1).2 (hl ▸ h1)
    -- the first specifier is the identifier
    have hu : u.yield = [.ident z] := by
      obtain ⟨vs, rfl⟩ := root_n b1
      obtain ⟨rs, c1, c2, c3⟩ := wf_node w1
      obtain ⟨_, k3, -⟩ := scoped_kids rfl k1
      have hf := next_ok c2 c3 k3 (by rintro rfl; revert c1; decide) (yields us ++ r)
      rw [yield_node] at hy ⊢
      have : ∀ ss ∈ prods .typeSpecifier, Look.typedefName ∈ firstSeq ss → ss = [.n .typedefName] := by
        decide +kernel
      cases this rs c1 (by rw [hy] at hf; change looks Γ _ ∈ _ at hf; rw [hl] at hf; exact hf)
      obtain ⟨v, vs, rfl, d1, d2⟩ := roots_cons c2
      cases roots_nil d2
      obtain ⟨ws, rfl⟩ := root_n d1
      obtain ⟨rs, e1, e2, -⟩ := wf_node (wfList_cons c3).1
      have : rs = [.t .ident] := by productions at e1; exact e1
      subst this
      obtain ⟨w, ws, rfl, g1, g2⟩ := roots_cons e2
      cases roots_nil g2
      obtain ⟨k, rfl, -⟩ := root_t g1
      simp only [yields_cons, yields_nil, yield_node, yield_leaf, List.append_nil, List.cons_append,
        List.nil_append, List.cons.injEq] at hy ⊢
      exact ⟨hy.1, trivial⟩
    rw [hu]
    refine NoColon.append ⟨[], rfl, .inl rfl⟩ ?_
    rcases e with rfl | rfl
    · cases roots_nil b2; exact .inl yields_nil
    · refine no_colon_of (next_ok b2 w2 k2 (by simp) []) ?_
      rcases hx with rfl | rfl <;> decide

/-- What a list of declarators begins with. -/
theorem left_declarator {td : Bool} (t : Tree) {Γ Γ' : Names} (hr : t.root (.n .initDeclaratorList) = true)
    (hw : t.wf = true) (h : Inits td Γ t Γ') : ∃ d q Γd, d.root (.n .declarator) = true ∧ d.wf = true ∧
      Scoped Γ d Γd ∧ sizeOf d < sizeOf t ∧ t.yield = d.yield ++ q ∧
      (q = [] ∨ ∃ s q', q = .punct s :: q' ∧ (s = "=" ∨ s = ",")) := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  have hsz : ∀ {t}, t ∈ ts → sizeOf t < sizeOf (Tree.node .initDeclaratorList ts) := node_size
  cases h with
  | list h =>
    productions at a1
    rcases a1 with rfl | rfl
    · obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons a2
      cases roots_nil b2
      cases h with
      | cons h _ =>
        obtain ⟨vs, rfl⟩ := root_n b1
        obtain ⟨rs, c1, c2, c3⟩ := wf_node (wfList_cons a3).1
        have s1 := hsz (t := Tree.node .initDeclarator vs) (by simp)
        cases h with
        | declarator h1 _hn _hv =>
          rename_i d x val
          have s2 := node_size (x := .initDeclarator) (ts := d :: val) (t := d) (by simp)
          productions at c1
          rcases c1 with rfl | rfl
          · simp only [Tree.roots, Bool.and_eq_true] at c2
            cases val with
            | cons => simp [Tree.roots] at c2
            | nil =>
              exact ⟨d, [], _, c2.1, (wfList_cons c3).1, h1, by omega,
                by simp [yield_node, yields_cons, yields_nil], .inl rfl⟩
          · obtain ⟨d', val', e, c4, c5⟩ := roots_cons c2
            cases e
            obtain ⟨e, val, rfl, c6, -⟩ := roots_cons c5
            cases leaf_punct c6
            exact ⟨d, .punct "=" :: yields val, _, c4, (wfList_cons c3).1, h1, by omega,
              by simp [yield_node, yields_cons, yields_nil, yield_leaf], .inr ⟨_, _, rfl, .inl rfl⟩⟩
    · obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons a2
      obtain ⟨c, us, rfl, b3, -⟩ := roots_cons b2
      cases leaf_punct b3
      have s1 := hsz (t := u) (by simp)
      cases h with
      | cons h _ =>
        obtain ⟨d, q, Γd, d1, d2, d3, d4, d5, d6⟩ := left_declarator u b1 (wfList_cons a3).1 h
        refine ⟨d, q ++ .punct "," :: yields us, Γd, d1, d2, d3, by omega, by
          simp [yield_node, yields_cons, yield_leaf, d5], ?_⟩
        rcases d6 with rfl | ⟨s, q', rfl, h⟩
        · exact .inr ⟨",", _, rfl, .inr rfl⟩
        · exact .inr ⟨s, _, rfl, h⟩
termination_by sizeOf t

end safecc.Front.Scoping
