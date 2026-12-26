-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.Declarators

/-!
# Two lists of specifiers for the same tokens

`same_specs`: a typedef name that follows goes on with a list only if that has no type specifier
(§6.7.2p2), and by the same rule `_Atomic (` begins a type specifier only if it has none.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-! ## Specifiers -/

/-- `oneType` for a list. -/
def one (l : List Tree) : Bool :=
  match l.filter isType with
  | [] => false
  | [_] => true
  | ss => !ss.any standsAlone

theorem oneType_one (t : Tree) : oneType t = one (specs t) := rfl

theorem one_isType {l : List Tree} (h : one l = true) : ∃ s ∈ l, isType s = true := by
  unfold one at h
  cases h1 : l.filter isType with
  | nil => rw [h1] at h; cases h
  | cons s _ => exact ⟨s, List.mem_filter.1 (h1 ▸ List.mem_cons_self ..)⟩

theorem one_two {a b : List Tree} {s : Tree} (h : ∃ t ∈ a, isType t = true) (hs : isType s = true)
    (hs' : standsAlone s = true) : one (a ++ s :: b) = false := by
  obtain ⟨t, h1, h2⟩ := h
  have h3 : t ∈ a.filter isType := List.mem_filter.2 ⟨h1, h2⟩
  unfold one
  rw [List.filter_append, List.filter_cons, ite_eq_left hs]
  cases h4 : a.filter isType with
  | nil => rw [h4] at h3; cases h3
  | cons u us =>
    split
    · rfl
    · rename_i h5; cases us <;> simp at h5
    · simp [hs']

def specNT (x : NT) : Prop := x = .declarationSpecifiers ∨ x = .specifierQualifierList

def specY : List NT :=
  [.storageClassSpecifier, .typeSpecifier, .typeQualifier, .functionSpecifier, .alignmentSpecifier]

theorem spec_prods {x : NT} (hx : specNT x) {ss : List Sym} (h : ss ∈ prods x) :
    ∃ y ∈ specY, ss = [.n y] ∨ ss = [.n y, .n x] := by
  rcases hx with rfl | rfl <;> productions at h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [specY]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [specY]

theorem specs_one (x : NT) (s : Tree) : specs (.node x [s]) = [s] := by rw [specs]
theorem specs_two (x : NT) (s r : Tree) : specs (.node x [s, r]) = s :: specs r := by rw [specs]

/-- A type specifier that begins with an identifier is a typedef name, and one that begins with `_Atomic` an
atomic type specifier. -/
theorem alone {t : Tree} {Γ Γ' : Names} {r : List Token} (hr : t.root (.n .typeSpecifier) = true)
    (hw : t.wf = true) (h : Scoped Γ t Γ')
    (hl : looks Γ (t.yield ++ r) = .typedefName ∨ looks Γ (t.yield ++ r) = .kw "_Atomic") :
    isType t = true ∧ standsAlone t = true := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨_, k, -⟩ := scoped_kids rfl h
  have hf := next_ok a2 a3 k (by rintro rfl; revert a1; decide) r
  rw [yield_node] at hl
  have : ∀ ss ∈ prods .typeSpecifier, Look.typedefName ∈ firstSeq ss ∨ .kw "_Atomic" ∈ firstSeq ss →
      ss = [.n .typedefName] ∨ ss = [.n .atomicTypeSpecifier] := by decide +kernel
  have := this ss a1 (by
    rcases hl with h | h
    · exact .inl (h ▸ hf)
    · exact .inr (h ▸ hf))
  rcases this with rfl | rfl <;>
  · obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons a2
    cases roots_nil b2
    obtain ⟨vs, rfl⟩ := root_n b1
    exact ⟨rfl, rfl⟩

/-- An atomic type specifier has a parenthesis behind its keyword, and a qualifier `_Atomic` ends with it. -/
theorem atomic_yield {t : Tree} {Γ Γ' : Names} {r : List Token} (hr : t.root (.n .typeSpecifier) = true)
    (hw : t.wf = true) (h : Scoped Γ t Γ') (hl : looks Γ (t.yield ++ r) = .kw "_Atomic") :
    ∃ q, t.yield = .kw "_Atomic" :: .punct "(" :: q := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨_, k, -⟩ := scoped_kids rfl h
  have hf := next_ok a2 a3 k (by rintro rfl; revert a1; decide) r
  rw [yield_node] at hl
  have : ∀ ss ∈ prods .typeSpecifier, Look.kw "_Atomic" ∈ firstSeq ss → ss = [.n .atomicTypeSpecifier] := by
    decide +kernel
  cases this ss a1 (hl ▸ hf)
  obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons a2
  cases roots_nil b2
  obtain ⟨vs, rfl⟩ := root_n b1
  obtain ⟨ss, c1, c2, -⟩ := wf_node (wfList_cons a3).1
  have : ss = [.t (.kw "_Atomic"), .t (.punct "("), .n .typeName, .t (.punct ")")] := by
    productions at c1; exact c1
  subst this
  obtain ⟨t1, vs, rfl, d1, d2⟩ := roots_cons c2
  obtain ⟨t2, vs, rfl, d3, d4⟩ := roots_cons d2
  cases leaf_kw d1; cases leaf_punct d3
  exact ⟨_, by simp [yield_node, yields_cons, yields_nil, yield_leaf]; rfl⟩

theorem qualifier_yield {t : Tree} {r q : List Token} (hr : t.root (.n .typeQualifier) = true)
    (hw : t.wf = true) (hy : t.yield ++ r = .kw "_Atomic" :: q) :
    t.yield = [.kw "_Atomic"] ∧ isType t = false := by
  obtain ⟨ts, rfl⟩ := root_n hr
  refine ⟨?_, rfl⟩
  obtain ⟨ss, a1, a2, -⟩ := wf_node hw
  productions at a1
  rcases a1 with rfl | rfl | rfl | rfl | rfl <;>
  · obtain ⟨t1, vs, rfl, d1, d2⟩ := roots_cons a2
    cases leaf_kw d1
    first
    | (simp [yield_node, yields_cons, yield_leaf] at hy; done)
    | (cases roots_nil d2; simp [yield_node, yields_cons, yields_nil, yield_leaf])

theorem looks_paren (Γ : Names) (r : List Token) :
    looks Γ (.punct "(" :: r) = .parenType ∨ looks Γ (.punct "(" :: r) = .punct "(" := by
  rw [looks_cons]; split
  · exact .inl rfl
  · rw [ite_eq_right (by simp), ite_eq_right (by simp)]; exact .inr rfl

/-- A list of specifiers that begins with a typedef name. -/
theorem typedef_first {t : Tree} {x : NT} (hx : specNT x) {Γ Γ' : Names} {r : List Token}
    (hr : t.root (.n x) = true) (hw : t.wf = true) (h : Scoped Γ t Γ')
    (hl : looks Γ (t.yield ++ r) = .typedefName) :
    ∃ s l, specs t = s :: l ∧ isType s = true ∧ standsAlone s = true := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨_, k, -⟩ := scoped_kids (by rcases hx with rfl | rfl <;> rfl) h
  rw [show inside x Γ = Γ by rcases hx with rfl | rfl <;> rfl] at k
  obtain ⟨y, hy, e⟩ := spec_prods hx a1
  have hh : ∃ t us ss', ss = .n y :: ss' ∧ ts = t :: us ∧ t.root (.n y) = true ∧
      ∃ l, specs (.node x ts) = t :: l := by
    rcases e with rfl | rfl
    · obtain ⟨t, us, rfl, b1, b2⟩ := roots_cons a2
      cases roots_nil b2
      exact ⟨t, [], [], rfl, rfl, b1, _, specs_one x t⟩
    · obtain ⟨t, us, rfl, b1, b2⟩ := roots_cons a2
      obtain ⟨t', us, rfl, b3, b4⟩ := roots_cons b2
      cases roots_nil b4
      exact ⟨t, _, _, rfl, rfl, b1, _, specs_two x t t'⟩
  obtain ⟨t, us, ss', rfl, rfl, b1, l, e'⟩ := hh
  cases k with
  | cons k _ =>
    rw [yield_node, yields_cons, List.append_assoc] at hl
    have w := (wfList_cons a3).1
    have h1 := first_ok t b1 w k (yields us ++ r)
    have : ∀ y ∈ specY, Look.typedefName ∈ first y → y = .typeSpecifier := by decide
    cases this y hy (hl ▸ h1)
    exact ⟨t, l, e', alone b1 w k (.inl hl)⟩

/-- Two lists of specifiers for the same tokens, behind the specifiers `l`, where one is smaller than `n`
and the first one than `m`. -/
def SameSpecs (n m : Nat) (x : NT) : Prop :=
  ∀ {t t' : Tree} {l : List Tree} {Γ Γ₁ Γ₂ : Names} {r r' : List Token}, sizeOf t < m →
    sizeOf t < n ∨ sizeOf t' < n → t.root (.n x) = true → t'.root (.n x) = true → t.wf = true →
    t'.wf = true → Scoped Γ t Γ₁ → Scoped Γ t' Γ₂ → t.yield ++ r = t'.yield ++ r' → next r ∉ cont x →
    next r' ∉ cont x → one (l ++ specs t) = true → one (l ++ specs t') = true → t = t'

theorem specs_step {n m : Nat} (hk : Same Scoped n) {x : NT} (hx : specNT x) (ih : SameSpecs n m x) :
    SameSpecs n (m + 1) x := by
  intro t t' l Γ Γ₁ Γ₂ r r' hm hs hr hr' hw hw' h h' hy he he' ho ho'
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ts', rfl⟩ := root_n hr'
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  have hin : inside x Γ = Γ := by rcases hx with rfl | rfl <;> rfl
  obtain ⟨_, k, -⟩ := scoped_kids (by rcases hx with rfl | rfl <;> rfl) h
  obtain ⟨_, k', -⟩ := scoped_kids (by rcases hx with rfl | rfl <;> rfl) h'
  rw [hin] at k k'
  obtain ⟨y, y1, y2⟩ := spec_prods hx a1
  obtain ⟨y', z1, z2⟩ := spec_prods hx b1
  -- the first specifier and the others
  have parts : ∀ {y ss ts}, (ss = [.n y] ∨ ss = [.n y, .n x]) → Tree.roots ss ts = true →
      ∃ s, s.root (.n y) = true ∧ (ts = [s] ∨ ∃ u, ts = [s, u] ∧ u.root (.n x) = true) := by
    rintro y ss ts (rfl | rfl) h
    · obtain ⟨t, us, rfl, b1, b2⟩ := roots_cons h
      cases roots_nil b2
      exact ⟨t, b1, .inl rfl⟩
    · obtain ⟨t, us, rfl, b1, b2⟩ := roots_cons h
      obtain ⟨t', us, rfl, b3, b4⟩ := roots_cons b2
      cases roots_nil b4
      exact ⟨t, b1, .inr ⟨t', rfl, b3⟩⟩
  obtain ⟨s, s1, s2⟩ := parts y2 a2
  obtain ⟨s', t1, t2⟩ := parts z2 b2
  have hcx : ∀ l ∈ first x, raw l ∉ cont x → l = .typedefName := by
    rcases hx with rfl | rfl <;> decide
  have hbr : .punct "{" ∈ cont x := by rcases hx with rfl | rfl <;> decide
  have hfb : ∀ l ∈ first x, raw l ≠ .punct "{" ∧ l ≠ .punct "(" ∧ l ≠ .parenType := by
    rcases hx with rfl | rfl <;> decide
  -- the end of the first one
  have fin : ∀ {y s ts q Δ Γ}, y ∈ specY → (ts = [s] ∨ ∃ u, ts = [s, u] ∧ u.root (.n x) = true) →
      Tree.wfList ts = true → Kids Scoped Δ ts Γ → next q ∉ cont x →
      ∃ us, ts = s :: us ∧ End (.n y) s (yields us ++ q) := by
    intro y s ts q Δ Γ h1 h2 h3 h4 h5
    have h6 : fam y = false ∧ ∀ l ∈ cont y, l = .punct "{" := by
      revert h1; revert y; decide
    have h7 : next (match ts with | _ :: us => yields us ++ q | [] => []) ≠ .punct "{" := by
      rcases h2 with rfl | ⟨u, rfl, h2⟩
      · simp only [yields_nil, List.nil_append]; intro h; rw [h] at h5; exact h5 hbr
      · cases h4 with
        | cons _ h4 =>
          cases h4 with
          | cons h4 _ =>
            have := first_ok u h2 (wfList_cons (wfList_cons h3).2).1 h4 q
            simp only [yields_cons, yields_nil, List.append_nil]
            rw [← raw_looks]; exact (hfb _ this).1
    rcases h2 with rfl | ⟨u, rfl, h2⟩ <;>
    · refine ⟨_, rfl, ?_⟩
      rw [end_n, h6.1]
      simp only [Bool.false_eq_true, ite_false]
      intro h; exact h7 (h6.2 _ h)
  obtain ⟨us, e1, e2⟩ := fin y1 s2 a3 k he
  obtain ⟨us', f1, f2⟩ := fin z1 t2 b3 k' he'
  subst e1; subst f1
  obtain ⟨w1, w2⟩ := wfList_cons a3
  obtain ⟨w3, w4⟩ := wfList_cons b3
  rw [yield_node, yield_node, yields_cons, yields_cons, List.append_assoc, List.append_assoc] at hy
  cases k with
  | cons k k2 =>
    cases k' with
    | cons k' k2' =>
      have g1 := first_ok s s1 w1 k (yields us ++ r)
      have g2 := first_ok s' t1 w3 k' (yields us' ++ r')
      -- `_Atomic` begins a type specifier on one side only
      have atomic : ∀ {s s' : Tree} {us us' : List Tree} {r r' : List Token} {Δ Δ' Δ'' : Names},
          s.root (.n .typeSpecifier) = true → s.wf = true → Scoped Γ s Δ →
          s'.root (.n .typeQualifier) = true → s'.wf = true → Scoped Γ s' Δ' →
          looks Γ (s.yield ++ (yields us ++ r)) = .kw "_Atomic" →
          s.yield ++ (yields us ++ r) = s'.yield ++ (yields us' ++ r') →
          (us' = [] ∨ ∃ u, us' = [u] ∧ u.root (.n x) = true) → Tree.wfList us' = true →
          Kids Scoped Δ' us' Δ'' → (∃ m, specs (.node x (s :: us)) = s :: m) →
          one (l ++ specs (.node x (s :: us))) = true → one (l ++ specs (.node x (s' :: us'))) = true →
          False := by
        intro s s' us us' r r' Δ Δ' Δ'' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⟨m, h12⟩ h13 h14
        obtain ⟨i1, i2⟩ := alone h1 h2 h3 (.inr h7)
        obtain ⟨q, i3⟩ := atomic_yield h1 h2 h3 h7
        rw [i3] at h8
        obtain ⟨i4, i5⟩ := qualifier_yield h4 h5 h8.symm
        rw [i4] at h8
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h8
        rcases h9 with rfl | ⟨u, rfl, h9⟩
        · rw [specs_one] at h14
          obtain ⟨v, j1, j2⟩ := one_isType h14
          rcases List.mem_append.1 j1 with j1 | j1
          · rw [h12, one_two ⟨v, j1, j2⟩ i1 i2] at h13; cases h13
          · cases List.mem_singleton.1 j1; rw [i5] at j2; cases j2
        · cases h11 with
          | cons h11 _ =>
            have := first_ok u h9 (wfList_cons h10).1 h11 r'
            simp only [yields_cons, yields_nil, List.append_nil] at h8
            rw [← h8] at this
            rcases looks_paren Δ' (q ++ (yields us ++ r)) with h | h <;> rw [h] at this
            · exact (hfb _ this).2.2 rfl
            · exact (hfb _ this).2.1 rfl
      have rest : ∀ {s : Tree} {us : List Tree}, (s :: us = [s] ∨ ∃ u, s :: us = [s, u] ∧ u.root (.n x) = true) →
          (us = [] ∨ ∃ u, us = [u] ∧ u.root (.n x) = true) := by
        rintro s us (h | ⟨u, h, h'⟩) <;> cases h
        · exact .inl rfl
        · exact .inr ⟨u, rfl, h'⟩
      have more : ∀ {s : Tree} {us : List Tree}, (s :: us = [s] ∨ ∃ u, s :: us = [s, u] ∧ u.root (.n x) = true) →
          ∃ m, specs (.node x (s :: us)) = s :: m := by
        rintro s us (h | ⟨u, h, h'⟩) <;> cases h
        · exact ⟨_, specs_one x s⟩
        · exact ⟨_, specs_two x s u⟩
      -- where one list ends, the other one goes on with a typedef name
      have short : ∀ {s u : Tree} {Δ Δ' : Names} {r r' : List Token}, s.root (.n y) = true → [u] = [u] →
          Kids Scoped Δ [u] Δ' → u.wf = true → u.root (.n x) = true → r = u.yield ++ r' → next r ∉ cont x →
          one (l ++ specs (.node x [s])) = true → one (l ++ specs (.node x [s, u])) = false := by
        intro s u Δ Δ' r r' _ _ h1 h2 h3 h4 h5 h6
        cases h1 with
        | cons h1 _ =>
          have h7 := first_ok u h3 h2 h1 r'
          rw [← h4] at h7
          rw [← raw_looks Δ] at h5
          obtain ⟨v, m, i1, i2, i3⟩ := typedef_first hx h3 h2 h1 (h4 ▸ hcx _ h7 h5)
          rw [specs_one] at h6
          rw [specs_two, i1, show l ++ s :: v :: m = (l ++ [s]) ++ v :: m by simp]
          exact one_two (one_isType h6) i2 i3
      by_cases hyy : y = y'
      · subst hyy
        have hsp : isSpecs (.n y) = false := by
          have : ∀ y ∈ specY, isSpecs (.n y) = false := by decide
          exact this y y1
        have := hk (s := .n y) (hs.imp (fun h => by have := node_size (x := x) (ts := s :: us) (t := s) (by simp); omega)
          (fun h => by have := node_size (x := x) (ts := s' :: us') (t := s') (by simp); omega)) hsp s1 t1 w1 w3 k k' hy e2 f2
        subst this
        cases k.unique k'
        have hy := List.append_cancel_left hy
        rcases s2 with e | ⟨u, e, u1⟩ <;> cases e <;> rcases t2 with e | ⟨u', e, u1'⟩ <;> cases e
        · rfl
        · exact absurd ho' (by
            rw [short s1 rfl k2' (wfList_cons w4).1 u1' (by simpa [yields_cons, yields_nil] using hy) he ho]; simp)
        · exact absurd ho (by
            rw [short s1 rfl k2 (wfList_cons w2).1 u1 (by simpa [yields_cons, yields_nil] using hy.symm) he' ho']; simp)
        · cases k2 with
          | cons k2 _ =>
            cases k2' with
            | cons k2' _ =>
              have := node_size (x := x) (ts := [s, u]) (t := u) (by simp)
              have := node_size (x := x) (ts := [s, u']) (t := u') (by simp)
              rw [specs_two] at ho ho'
              rw [ih (t := u) (l := l ++ [s]) (by omega) (hs.imp (by omega) (by omega)) u1 u1' (wfList_cons w2).1
                (wfList_cons w4).1 k2 k2' (by simpa [yields_cons, yields_nil] using hy) he he' (by simpa using ho)
                (by simpa using ho')]
      · have hsp : ∀ y ∈ specY, ∀ y' ∈ specY, y ≠ y' → ∀ l ∈ first y, l ∈ first y' → l = .kw "_Atomic" ∧
            (y = .typeSpecifier ∧ y' = .typeQualifier ∨ y = .typeQualifier ∧ y' = .typeSpecifier) := by
          decide +kernel
        rw [hy] at g1
        obtain ⟨hl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hsp y y1 y' z1 hyy _ g1 g2
        · refine (atomic s1 w1 k t1 w3 k' (hy ▸ hl) hy (rest t2) w4 k2' (more s2) ho ho').elim
        · refine (atomic t1 w3 k' s1 w1 k hl hy.symm (rest s2) w2 k2 (more t2) ho' ho).elim

theorem same_specs {n : Nat} (hk : Same Scoped n) {x : NT} (hx : specNT x) (m : Nat) : SameSpecs n m x := by
  induction m with
  | zero => intro t; intros; omega
  | succ m ih => exact specs_step hk hx ih

end safecc.Front.Scoping
