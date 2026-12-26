-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.Expressions

/-!
# A declarator, and an abstract declarator, for the same tokens

`apart`: a parameter declaration with a name, and one without, are never for the same tokens, by
the rule of §6.7.6.3p11 on a typedef name behind a parenthesis.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-! ## Declarators -/

theorem direct_prods {ss : List Sym} (h : ss ∈ prods .directDeclarator) :
    ss = [.t .ident] ∨ ss = [.t (.punct "("), .n .declarator, .t (.punct ")")] ∨
      ∃ r, ss = .n .directDeclarator :: r := by
  productions at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem abstract_prods {ss : List Sym} (h : ss ∈ prods .directAbstractDeclarator) :
    (∃ r, ss = .n .directAbstractDeclarator :: r) ∨ (∃ r, ss = .t (.punct "[") :: r) ∨
      ss = [.t (.punct "("), .n .abstractDeclarator, .t (.punct ")")] ∨
      ss = [.t (.punct "("), .t (.punct ")")] ∨
      ss = [.t (.punct "("), .n .parameterTypeList, .t (.punct ")")] := by
  productions at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem node_size {x : NT} {ts : List Tree} {t : Tree} (h : t ∈ ts) : sizeOf t < sizeOf (Tree.node x ts) := by
  have := List.sizeOf_lt_of_mem h; simp; omega

theorem nameOf_suffix {t : Tree} {ts : List Tree} (h : t.root (.n .directDeclarator) = true) (b : Bool) :
    nameOf (.node .directDeclarator (t :: ts)) = nameOf t ∧
      behindParen b (.node .directDeclarator (t :: ts)) = behindParen b t := by
  obtain ⟨us, rfl⟩ := root_n h
  constructor
  · rw [nameOf] <;> simp
  · rw [behindParen] <;> simp

/-- A declarator that begins with an identifier has it as its name. -/
theorem ident_declarator (d : Tree) {x : NT} {r q : List Token} {z : String}
    (hx : x = .declarator ∨ x = .directDeclarator) (hr : d.root (.n x) = true) (hw : d.wf = true)
    (hy : d.yield ++ r = .ident z :: q) : nameOf d = some z ∧ ∀ b, behindParen b d = b := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  rw [yield_node] at hy
  rcases hx with rfl | rfl
  · productions at a1
    rcases a1 with rfl | rfl
    · obtain ⟨p, ts, rfl, b1, b2⟩ := roots_cons a2
      obtain ⟨us, rfl⟩ := root_n b1
      obtain ⟨ss, c1, c2, -⟩ := wf_node (wfList_cons a3).1
      have : ∃ r, ss = .t (.punct "*") :: r := by
        productions at c1
        rcases c1 with rfl | rfl | rfl | rfl <;> simp
      obtain ⟨r, rfl⟩ := this
      obtain ⟨t, us, rfl, c3, -⟩ := roots_cons c2
      cases leaf_punct c3
      simp [yields_cons, yield_node, yield_leaf] at hy
    · obtain ⟨t, ts, rfl, b1, b2⟩ := roots_cons a2
      cases roots_nil b2
      rw [yields_cons, yields_nil, List.append_nil] at hy
      have := node_size (x := .declarator) (ts := [t]) (t := t) (by simp)
      have h := ident_declarator t (.inr rfl) b1 (wfList_cons a3).1 hy
      exact ⟨by simp [nameOf, nameLast, h.1], fun b => by simp [behindParen, behindParenLast, h.2]⟩
  · rcases direct_prods a1 with rfl | rfl | ⟨r', rfl⟩
    · obtain ⟨t, ts, rfl, b1, b2⟩ := roots_cons a2
      cases roots_nil b2
      obtain ⟨k, rfl, -⟩ := root_t b1
      simp only [yields_cons, yields_nil, yield_leaf, List.append_nil, List.cons_append, List.nil_append,
        List.cons.injEq] at hy
      cases hy.1
      exact ⟨by simp [nameOf], fun b => by simp [behindParen]⟩
    · obtain ⟨t, ts, rfl, b1, -⟩ := roots_cons a2
      cases leaf_punct b1
      simp [yields_cons, yield_leaf] at hy
    · obtain ⟨t, ts, rfl, b1, b2⟩ := roots_cons a2
      rw [yields_cons, List.append_assoc] at hy
      have := node_size (x := .directDeclarator) (ts := t :: ts) (t := t) (by simp)
      have h := ident_declarator t (.inr rfl) b1 (wfList_cons a3).1 hy
      exact ⟨(nameOf_suffix b1 true).1.trans h.1, fun b => (nameOf_suffix b1 b).2.trans (h.2 b)⟩
termination_by sizeOf d

theorem typedef_look {Γ : Names} {l : List Token} (h : looks Γ l = .typedefName) :
    ∃ z q, l = .ident z :: q ∧ Γ.typedef z = true := by
  cases l with
  | nil => cases h
  | cons k q =>
    have h1 := base_looks Γ k q
    rw [h] at h1
    cases k <;> simp [look, base] at h1
    rename_i z
    by_cases hz : Γ.typedef z = true
    · exact ⟨z, q, rfl, hz⟩
    · simp [hz] at h1

def quiet : List NT := [.pointer, .typeQualifierList, .typeQualifier]

theorem quiet_kids {ts : List Tree} {Γ Γ' : Names}
    (hq : ∀ t ∈ ts, ∀ Γ Γ', Scoped Γ t Γ' → Γ' = Γ) (h : Kids Scoped Γ ts Γ') : Γ' = Γ := by
  induction ts generalizing Γ with
  | nil => cases h; rfl
  | cons t ts ih =>
    cases h with
    | cons h1 h2 =>
      cases hq t (by simp) _ _ h1
      exact ih (fun t ht => hq t (by simp [ht])) h2

/-- A pointer declares nothing. -/
theorem quiet_scoped (t : Tree) {x : NT} (hx : x ∈ quiet) (hr : t.root (.n x) = true) (hw : t.wf = true)
    {Γ Γ' : Names} (h : Scoped Γ t Γ') : Γ' = Γ := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  have below : ∀ t ∈ ts, ∀ y ∈ quiet, t.root (.n y) = true → t.wf = true → ∀ Γ Γ', Scoped Γ t Γ' →
      Γ' = Γ := fun t ht y hy a b Γ Γ' h => quiet_scoped t hy a b h
  have hsp : special x = false := by
    have : quiet.all (fun x => !special x) = true := by decide
    simpa using List.all_eq_true.1 this x hx
  have hin : inside x Γ = Γ := by
    unfold inside; split <;> first | rfl | (exact absurd hx (by decide))
  obtain ⟨Γ₂, hl, he⟩ := scoped_kids hsp h
  rw [hin] at hl
  rw [← he (by rintro rfl; revert hx; decide) (by rintro rfl; revert hx; decide)]
  have hp : quiet.all (fun x => (prods x).all fun ss => ss.all fun
      | .t _ => true
      | .n y => quiet.contains y) = true := by decide +kernel
  have hp := List.all_eq_true.1 (List.all_eq_true.1 hp x hx) ss a1
  have go : ∀ {ss : List Sym} {us : List Tree}, (∀ u ∈ us, u ∈ ts) → ss.all (fun
      | .t _ => true
      | .n y => quiet.contains y) = true → Tree.roots ss us = true → Tree.wfList us = true →
      ∀ t ∈ us, ∀ Γ Γ', Scoped Γ t Γ' → Γ' = Γ := by
    intro ss
    induction ss with
    | nil => intro us _ _ h; cases roots_nil h; simp
    | cons s ss ih =>
      intro us hu hp hr hw
      obtain ⟨u, us, rfl, b1, b2⟩ := roots_cons hr
      obtain ⟨w1, w2⟩ := wfList_cons hw
      simp only [List.all_cons, Bool.and_eq_true] at hp
      intro t ht Γ Γ' h
      rcases List.mem_cons.1 ht with rfl | ht
      · cases s with
        | t c => obtain ⟨k, rfl, -⟩ := root_t b1; exact leaf_scoped h
        | n y =>
          exact below t (hu t (by simp)) y (List.contains_iff_mem.1 hp.1) b1 w1 Γ Γ' h
      · exact ih (fun u h => hu u (by simp [h])) hp.2 b2 w2 t ht Γ Γ' h
  exact quiet_kids (go (fun _ h => h) hp a2 a3) hl
termination_by sizeOf t

/-- A declarator is no abstract declarator, if its name is not a typedef name behind a parenthesis; for
trees that are together smaller than `m`. `x` and `y` are `declarator` and `abstract-declarator`, or their
direct forms, before which there is nothing to say of what follows. -/
def Apart (n m : Nat) (x y : NT) : Prop :=
  ∀ {d a : Tree} {b : Bool} {Γ Γd Γa : Names} {r r' : List Token}, sizeOf d + sizeOf a < m →
    sizeOf d < n ∨ sizeOf a < n → d.root (.n x) = true → d.wf = true → Scoped Γ d Γd →
    a.root (.n y) = true → a.wf = true → Scoped Γ a Γa → d.yield ++ r = a.yield ++ r' →
    (y = .abstractDeclarator → next r' ∉ absCont) →
    (∀ z, nameOf d = some z → Γ.typedef z = true → behindParen b d = false) → False

theorem apart_step {n m : Nat} (hk : Same Scoped n)
    (ih : Apart n m .directDeclarator .directAbstractDeclarator) :
    Apart n (m + 1) .declarator .abstractDeclarator := by
  intro d a b Γ Γd Γa r r' hm hs d1 d2 d3 a1 a2 a3 hy he hn
  replace he := he rfl
  obtain ⟨ts, rfl⟩ := root_n d1
  obtain ⟨us, rfl⟩ := root_n a1
  obtain ⟨ss, b1, b2, b3⟩ := wf_node d2
  obtain ⟨ss', c1, c2, c3⟩ := wf_node a2
  obtain ⟨_, kd, -⟩ := scoped_kids rfl d3
  obtain ⟨_, ka, -⟩ := scoped_kids rfl a3
  change Kids Scoped Γ ts _ at kd
  change Kids Scoped Γ us _ at ka
  rw [yield_node, yield_node] at hy
  have cd := next_ok b2 b3 kd (by rintro rfl; revert b1; decide) r
  have ca := next_ok c2 c3 ka (by rintro rfl; revert c1; decide) r'
  rw [hy] at cd
  productions at b1
  productions at c1
  have hsd : ∀ {t}, t ∈ ts → sizeOf t < sizeOf (Tree.node .declarator ts) := node_size
  have hsa : ∀ {t}, t ∈ us → sizeOf t < sizeOf (Tree.node .abstractDeclarator us) := node_size
  rcases b1 with rfl | rfl
  · obtain ⟨p, ts, rfl, p1, b4⟩ := roots_cons b2
    obtain ⟨t, ts, rfl, t1, b5⟩ := roots_cons b4
    cases roots_nil b5
    obtain ⟨p2, w⟩ := wfList_cons b3
    obtain ⟨t2, -⟩ := wfList_cons w
    cases kd with
    | cons p3 kd =>
      cases kd with
      | cons t3 _ =>
        have hd := first_ok t t1 t2 t3 r
        simp only [yields_cons, yields_nil, List.append_nil, List.append_assoc] at hy
        -- the pointers are the same
        have same : ∀ {p' : Tree} {Γp q}, p' ∈ us → p'.root (.n .pointer) = true → p'.wf = true →
            Scoped Γ p' Γp → p.yield ++ (t.yield ++ r) = p'.yield ++ q → next q ∉ cont .pointer → p = p' := by
          intro p' Γp q h0 h1 h2 h3 h4 h5
          refine hk (s := .n .pointer) (hs.imp (fun h => ?_) (fun h => ?_)) rfl p1 h1 p2 h2 p3 h3 h4 ?_ ?_
          · have := hsd (t := p) (by simp); omega
          · have := hsa h0; omega
          · rw [end_n, ← raw_looks _ (t.yield ++ r)]
            have : ∀ l ∈ first .directDeclarator, raw l ∉ cont .pointer := by decide
            exact this _ hd
          · rw [end_n]; exact h5
        rcases c1 with rfl | rfl | rfl
        · obtain ⟨p', us, rfl, q1, c4⟩ := roots_cons c2
          cases roots_nil c4
          cases ka with
          | cons q3 _ =>
            simp only [yields_cons, yields_nil, List.append_nil] at hy
            have := same (by simp) q1 (wfList_cons c3).1 q3 hy (fun h => he (sub_mem (a := cont .pointer) (by decide) h))
            subst this
            rw [← List.append_cancel_left hy, ← raw_looks _ (t.yield ++ r)] at he
            have : ∀ l ∈ first .directDeclarator, raw l ∈ absCont := by decide
            exact he (this _ hd)
        · obtain ⟨p', us, rfl, q1, c4⟩ := roots_cons c2
          obtain ⟨t', us, rfl, u1, c5⟩ := roots_cons c4
          cases roots_nil c5
          obtain ⟨q2, w'⟩ := wfList_cons c3
          obtain ⟨u2, -⟩ := wfList_cons w'
          cases ka with
          | cons q3 ka =>
            cases ka with
            | cons u3 _ =>
              simp only [yields_cons, yields_nil, List.append_nil, List.append_assoc] at hy
              have := same (by simp) q1 q2 q3 hy (by
                rw [← raw_looks _ (t'.yield ++ r')]
                have : ∀ l ∈ first .directAbstractDeclarator, raw l ∉ cont .pointer := by decide
                exact this _ (first_ok t' u1 u2 u3 r'))
              subst this
              cases Scoped.unique p3 q3
              have s1 := hsd (t := t) (by simp)
              have s2 := hsa (t := t') (by simp)
              refine ih (b := false) (by omega) (hs.imp (by omega) (by omega)) t1 t2 t3 u1 u2 u3
                (List.append_cancel_left hy) (by simp) ?_
              intro z hz ht
              cases quiet_scoped p (by decide) p1 p2 p3
              have := hn z (by simpa [nameOf, nameLast] using hz) ht
              simpa [behindParen, behindParenLast] using this
        · exact absurd cd (disj_mem (a := firstSeq [.n .directAbstractDeclarator]) (by decide) ca)
  · obtain ⟨t, ts, rfl, t1, b5⟩ := roots_cons b2
    cases roots_nil b5
    cases kd with
    | cons t3 _ =>
      rcases c1 with rfl | rfl | rfl
      · exact absurd cd (disj_mem (a := firstSeq [.n .pointer]) (by decide) ca)
      · exact absurd cd (disj_mem (a := firstSeq [.n .pointer, .n .directAbstractDeclarator]) (by decide) ca)
      · obtain ⟨t', us, rfl, u1, c5⟩ := roots_cons c2
        cases roots_nil c5
        cases ka with
        | cons u3 _ =>
          simp only [yields_cons, yields_nil, List.append_nil] at hy
          have s1 := hsd (t := t) (by simp)
          have s2 := hsa (t := t') (by simp)
          refine ih (b := b) (by omega) (hs.imp (by omega) (by omega)) t1 (wfList_cons b3).1 t3 u1
            (wfList_cons c3).1 u3 hy (by simp) ?_
          intro z hz ht
          have := hn z (by simpa [nameOf, nameLast] using hz) ht
          simpa [behindParen, behindParenLast] using this

theorem apart_direct {n m : Nat} (ih : Apart n m .declarator .abstractDeclarator)
    (ih' : Apart n m .directDeclarator .directAbstractDeclarator) :
    Apart n (m + 1) .directDeclarator .directAbstractDeclarator := by
  intro d a b Γ Γd Γa r r' hm hs d1 d2 d3 a1 a2 a3 hy _ hn
  obtain ⟨ts, rfl⟩ := root_n d1
  obtain ⟨us, rfl⟩ := root_n a1
  obtain ⟨ss, b1, b2, b3⟩ := wf_node d2
  obtain ⟨ss', c1, c2, c3⟩ := wf_node a2
  obtain ⟨_, kd, -⟩ := scoped_kids rfl d3
  obtain ⟨_, ka, -⟩ := scoped_kids rfl a3
  change Kids Scoped Γ ts _ at kd
  change Kids Scoped Γ us _ at ka
  have hsd : ∀ {t}, t ∈ ts → sizeOf t < sizeOf (Tree.node .directDeclarator ts) := node_size
  have hsa : ∀ {t}, t ∈ us → sizeOf t < sizeOf (Tree.node .directAbstractDeclarator us) := node_size
  rcases direct_prods b1 with rfl | rfl | ⟨q, rfl⟩
  · obtain ⟨t, ts, rfl, t1, b4⟩ := roots_cons b2
    cases roots_nil b4
    obtain ⟨k, rfl, h⟩ := root_t t1
    have := first_ok _ a1 a2 a3 r'
    rw [← hy] at this
    simp only [yield_node, yields_cons, yields_nil, yield_leaf, List.append_nil, List.cons_append,
      List.nil_append] at this
    cases k <;> simp [Term.matches] at h
    rename_i z
    have h1 : looks Γ (.ident z :: r) = .typedefName ∨ looks Γ (.ident z :: r) = .name := by
      simp only [looks_cons, reduceCtorEq, false_and, ite_false, look]; split <;> simp
    rcases h1 with h1 | h1 <;> rw [h1] at this <;> exact absurd this (by decide)
  · obtain ⟨t, ts, rfl, t1, b4⟩ := roots_cons b2
    obtain ⟨d', ts, rfl, t2, b5⟩ := roots_cons b4
    obtain ⟨t', ts, rfl, t3, b6⟩ := roots_cons b5
    cases roots_nil b6
    cases leaf_punct t1; cases leaf_punct t3
    obtain ⟨w1, -⟩ := wfList_cons (wfList_cons b3).2
    cases kd with
    | cons e1 kd =>
      cases leaf_scoped e1
      cases kd with
      | cons e2 _ =>
        have hyd : (Tree.node .directDeclarator [.leaf (.punct "("), d', .leaf (.punct ")")]).yield ++ r =
            .punct "(" :: (d'.yield ++ .punct ")" :: r) := by
          simp [yield_node, yields_cons, yields_nil, yield_leaf]
        have fd := first_ok d' t2 w1 e2 (.punct ")" :: r)
        have hn' : ∀ z, nameOf d' = some z → Γ.typedef z = true → behindParen true d' = false := by
          intro z hz ht
          have := hn z (by rw [nameOf]; exact hz) ht
          rwa [behindParen] at this
        rcases abstract_prods c1 with ⟨q, rfl⟩ | ⟨q, rfl⟩ | rfl | rfl | rfl
        · obtain ⟨u, us, rfl, u1, u2⟩ := roots_cons c2
          cases ka with
          | cons f1 _ =>
            rw [yield_node _ (u :: us), yields_cons, List.append_assoc] at hy
            have := hsa (t := u) (by simp)
            exact ih' (by omega) (hs.imp id (by omega)) d1 d2 d3 u1 (wfList_cons c3).1 f1 hy (by simp) hn
        · obtain ⟨u, us, rfl, u1, u2⟩ := roots_cons c2
          cases leaf_punct u1
          rw [hyd, yield_node, yields_cons, yield_leaf] at hy
          simp at hy
        · obtain ⟨u, us, rfl, u1, u2⟩ := roots_cons c2
          obtain ⟨a', us, rfl, u3, u4⟩ := roots_cons u2
          obtain ⟨u', us, rfl, u5, u6⟩ := roots_cons u4
          cases roots_nil u6
          cases leaf_punct u1; cases leaf_punct u5
          cases ka with
          | cons f1 ka =>
            cases leaf_scoped f1
            cases ka with
            | cons f2 _ =>
              have s1 := hsd (t := d') (by simp)
              have s2 := hsa (t := a') (by simp)
              rw [hyd] at hy
              simp only [yield_node, yields_cons, yields_nil, yield_leaf, List.append_assoc, List.cons_append,
                List.nil_append, List.cons.injEq, true_and] at hy
              exact ih (b := true) (by omega) (hs.imp (by omega) (by omega)) t2 w1 e2 u3
                (wfList_cons (wfList_cons c3).2).1 f2 hy
                (fun _ => by rw [next_punct (by decide)]; decide) hn'
        · obtain ⟨u, us, rfl, u1, u2⟩ := roots_cons c2
          obtain ⟨u', us, rfl, u3, u4⟩ := roots_cons u2
          cases leaf_punct u1; cases leaf_punct u3
          rw [hyd] at hy
          simp only [yield_node, yields_cons, yield_leaf, List.cons_append,
            List.nil_append, List.cons.injEq, true_and] at hy
          rw [hy] at fd
          exact absurd fd (by simp [looks_cons, look]; decide)
        · obtain ⟨u, us, rfl, u1, u2⟩ := roots_cons c2
          obtain ⟨pt, us, rfl, u3, u4⟩ := roots_cons u2
          cases leaf_punct u1
          cases ka with
          | cons f1 ka =>
            cases leaf_scoped f1
            cases ka with
            | cons f2 _ =>
              rw [hyd] at hy
              simp only [yield_node, yields_cons, yield_leaf, List.append_assoc, List.cons_append,
                List.nil_append, List.cons.injEq, true_and] at hy
              have fa := first_ok pt u3 (wfList_cons (wfList_cons c3).2).1 f2 (yields us ++ r')
              rw [← hy] at fa
              have both : ∀ l ∈ first .parameterTypeList, l ∈ first .declarator → l = .typedefName := by decide
              obtain ⟨z, q, h1, h2⟩ := typedef_look (both _ fa fd)
              obtain ⟨h3, h4⟩ := ident_declarator d' (.inl rfl) t2 w1 h1
              have := hn' z h3 h2
              rw [h4] at this; cases this
  · obtain ⟨t, ts, rfl, t1, t2⟩ := roots_cons b2
    cases kd with
    | cons e1 _ =>
      rw [yield_node _ (t :: ts), yields_cons, List.append_assoc] at hy
      have := hsd (t := t) (by simp)
      refine ih' (b := b) (by omega) (hs.imp (by omega) id) t1 (wfList_cons b3).1 e1 a1 a2 a3 hy (by simp) ?_
      intro z hz ht
      have := hn z ((nameOf_suffix t1 b).1.trans hz) ht
      rwa [(nameOf_suffix t1 b).2] at this
theorem apart {n : Nat} (hk : Same Scoped n) (m : Nat) : Apart n m .declarator .abstractDeclarator ∧
    Apart n m .directDeclarator .directAbstractDeclarator := by
  induction m with
  | zero => exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  | succ m ih => exact ⟨apart_step hk ih.2, apart_direct ih.1 ih.2⟩

end safecc.Front.Scoping
