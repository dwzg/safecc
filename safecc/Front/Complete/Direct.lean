-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Parameters

/-!
# The parser reads function declarators, and whole declarators
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

/-! ## Function declarators (§6.7.6.3) -/

/-- The parts of a parameter type list. -/
theorem ptl_parts {t : Tree} {Γ Γ' : Names} (h : Is .parameterTypeList t Γ Γ') : Γ' = Γ ∧ ∃ (v : Bool) (i : Tree)
    (is : List Tree) (Γ₁ : Names), t = .node .parameterTypeList (leftList .parameterList [pt ","] (single (i :: is)) ::
      (if v then [pt ",", pt "..."] else [])) ∧ Items .parameterDeclaration (i :: is) ([] :: Γ) Γ₁ ∧
      ScopedList ([] :: Γ) (leftList .parameterList [pt ","] (single (i :: is)) ::
        (if v then [pt ",", pt "..."] else [])) Γ₁ ∧
      t.yield = i.yield ++ (sepYield [","] is ++ (if v then [.punct ",", .punct "..."] else [])) ∧
      ∀ u ∈ i :: is, sizeOf u < sizeOf t := by
  obtain ⟨ss, ts, rfl, h1, h2, h3, h4, h5, h6⟩ := h.node
  rw [show prods .parameterTypeList = [[.n .parameterList], [.n .parameterList, .t (.punct ","), .t (.punct "...")]]
    from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  cases h6 with
  | plain hp => cases hp
  | @parameters _ Γ₁ _ h6 =>
  refine ⟨rfl, ?_⟩
  rcases h1 with rfl | rfl
  · obtain ⟨l, _, h7, rfl, rfl⟩ := (Part.mk h2 h3 h4 h6).shape
    obtain ⟨i, is, e, a1, a2, a3⟩ := h7.items [","] (y := .parameterDeclaration) (by decide) rfl (by decide) (by decide)
    refine ⟨false, i, is, _, by rw [e]; rfl, a1, by rw [e] at h6; exact h6, ?_, fun u hu => ?_⟩
    · rw [yield_node, yields_cons, yields_nil, a2]; simp
    · have := a3 u hu; simp; omega
  · obtain ⟨l, _, h7, rfl, rfl⟩ := (Part.mk h2 h3 h4 h6).shape
    obtain ⟨i, is, e, a1, a2, a3⟩ := h7.items [","] (y := .parameterDeclaration) (by decide) rfl (by decide) (by decide)
    refine ⟨true, i, is, _, by rw [e]; rfl, a1, by rw [e] at h6; exact h6, ?_, fun u hu => ?_⟩
    · rw [yield_node, yields_cons, a2]; simp [yields_cons, yields_nil]
    · have := a3 u hu; simp; omega

theorem param_counted {t : Tree} {Γ Γ' : Names} (h : Is .parameterDeclaration t Γ Γ') (r : List Token) :
    (t.yield ++ r).head? ≠ some (.kw "__counted_by") := by
  obtain ⟨ss, ts, rfl, h1, h2, h3, h4, -, h5⟩ := h.node
  have h6 : ∃ ss', ss = .n .declarationSpecifiers :: ss' := by
    have : ∀ ss ∈ prods .parameterDeclaration, ss = .n .declarationSpecifiers :: ss.tail := by decide
    exact ⟨_, this ss h1⟩
  obtain ⟨ss', rfl⟩ := h6
  obtain ⟨u, ts, rfl, h7, -⟩ := roots_cons h2
  simp only [takenList, Bool.and_eq_true] at h4
  rw [yield_node, yields_cons, List.append_assoc]
  have h8 : ∃ Γ₁, Scoped Γ u Γ₁ := by
    cases h5 with
    | plain hp => cases hp
    | parameter _ c2 => exact ⟨_, c2⟩
    | unnamed _ _ c2 => cases c2 with | cons c3 _ => exact ⟨_, c3⟩
  obtain ⟨Γ₁, h8⟩ := h8
  exact specs_counted (.inr rfl) ⟨h7, (wfList_cons h3).1, h4.1, h8⟩ _

theorem identList_some (x : String) (xs : List String) :
    identList? ((x :: xs).map fun x => .mk [] (.mk [] (.ident x))) = some (x :: xs) := by
  unfold identList?
  rw [ite_eq_right (by simp)]
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, List.mapM_cons, ih]; rfl

theorem identList_none {p : Param} {ps : List Param} (h : p.ident? = none) : identList? (p :: ps) = none := by
  unfold identList?
  rw [ite_eq_right (by simp), List.mapM_cons, h]; rfl

/-- What stands in the parentheses of a function declarator. -/
def funcForms : List (List Sym) :=
  [[.n .parameterTypeList, .t (.punct ")")], [.n .identifierList, .t (.punct ")")], [.t (.punct ")")]]

/-- A function declarator, and then the loop goes on. -/
theorem func_then (g : Good N) {us : List Tree} {ss : List Sym} {d : DirectDecl} {Γ Γ' : Names} (hss : ss ∈ funcForms)
    (h : Part ss us Γ Γ') (hz : ∀ u ∈ us, sizeOf u < N) {s : PState} {q : List Token} {n : Nat}
    (ha : At s Γ (.punct "(" :: (yields us ++ q))) (hn : 32 * (Token.punct "(" :: (yields us ++ q)).length + 1 ≤ n + 1)
    {Q : DirectDecl → PState → Prop} (k : ∀ ps v s', At s' Γ' q → Γ' = Γ →
      (if ps.isEmpty then [] else match identList? ps with
        | some ids => [leftList .identifierList [pt ","] (single (ids.map idt))]
        | none => [Param.list ps v]) ++ [pt ")"] = us →
      (ss ≠ [.n .identifierList, .t (.punct ")")] → (if ps.isEmpty then [] else [Param.list ps v]) ++ [pt ")"] = us) →
      ((∃ vs Γ₁, us = [.node .parameterTypeList vs, pt ")"] ∧ ScopedList ([] :: Γ) vs Γ₁ ∧
          s'.params = if isJustName d then Γ₁.headD [] else s.params) ∨
        (∀ r vs, us ≠ [.node .parameterTypeList vs, r]) ∧ s'.params = s.params) →
      32 * q.length + 1 ≤ n → Runs (declSuffix n (.func d ps v)) s' Q) : Runs (declSuffix (n + 1) d) s Q := by
  unfold declSuffix
  refine (runs_eatP_no ha (by simp)).bind ?_
  rintro _ s ⟨rfl, rfl⟩
  refine (runs_eatP ha).bind ?_
  rintro _ s1 ⟨rfl, a1⟩
  simp only [List.length_cons] at hn
  simp only [funcForms, List.mem_cons, List.not_mem_nil, or_false] at hss
  rcases hss with rfl | rfl | rfl
  · obtain ⟨t, _, h1, rfl, rfl⟩ := h.shape
    obtain ⟨rfl, v, i, is, Γ₁, rfl, b1, b2, b3, b4⟩ := ptl_parts h1
    have hz := hz _ (List.mem_cons_self ..)
    have b5 := h1.first (.punct ")" :: q)
    rw [yields_cons, yields_cons, yields_nil, yield_pt, b3] at a1 hn
    rw [b3] at b5
    simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 hn b5
    refine (runs_eatP_no a1.1 (first_punct b5 (by decide) (by decide) (by decide))).bind ?_
    rintro _ s1 ⟨rfl, rfl⟩
    obtain ⟨_, b6, -⟩ := b1.inv
    refine .step (typeAt0_eq a1.1 (param_counted b6 _)) ?_
    rw [typeNext_of b5 (by decide) (by decide)]
    refine .no rfl (get_bind ?_)
    refine (runs_inScope (q := []) a1.1 (Q := fun a s' => At s' Γ' q ∧ a.2.1 = v ∧ a.2.2 = Γ₁.headD [] ∧
      Param.trees a.1 = i :: is ∧ ∀ p ∈ a.1, p.ident? = none) fun s2 a2 _ => ?_).bind ?_
    · refine (params_loop g v is b1 (fun u hu => Nat.lt_trans (b4 u hu) hz) a2 (by
        simp only [List.length_append, List.length_cons] at hn ⊢; omega)).bind ?_
      rintro ⟨ps, v'⟩ s3 ⟨a3, rfl, as, e, a4, a5⟩
      obtain rfl : ps = as := e
      refine get_bind (.pure ⟨_, _, a3, fun s4 a6 _ => ⟨a6, rfl, a3.names.top, a4, a5⟩⟩)
    · rintro ⟨ps, v', here⟩ s2 ⟨a2, rfl, rfl, a4, a5⟩
      refine modify_bind ?_
      have b7 : ps.isEmpty = false := by
        cases ps with
        | nil => rw [param_trees] at a4; cases a4
        | cons => rfl
      have b8 : identList? ps = none := by
        cases ps with
        | nil => cases b7
        | cons p ps => exact identList_none (a5 p (by simp))
      have b9 : Param.list ps v' = .node .parameterTypeList (leftList .parameterList [pt ","] (single (i :: is)) ::
          (if v' then [pt ",", pt "..."] else [])) := by rw [Param.list, a4]
      refine k ps v' _ (a2.params _) rfl (by rw [b7, b8, b9]; rfl) (fun _ => by rw [b7, b9]; rfl) (.inl ⟨_, _, rfl, b2, ?_⟩)
        (by simp only [List.length_append, List.length_cons] at hn; omega)
      show (if isJustName d = true then _ else _) = _
      rw [a1.2]
  · obtain ⟨t, _, h1, rfl, rfl⟩ := h.shape
    obtain ⟨rfl, x, xs, rfl, b2, b3⟩ := ident_items h1
    rw [yields_cons, yields_cons, yields_nil, yield_pt, b2] at a1 hn
    simp only [List.append_assoc, List.cons_append, List.nil_append] at a1 hn
    refine (runs_eatP_no a1.1 (by simp)).bind ?_
    rintro _ s1 ⟨rfl, rfl⟩
    refine .step (typeAt0_eq a1.1 (by simp)) ?_
    rw [show typeNext _ (.ident x :: _) = false from by
      simp only [typeNext, look, (b3 x (by simp)).1]; decide]
    have hl : xs.length ≤ (xs.flatMap (fun y => [Token.punct ",", .ident y])).length := by
      rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate_nat]; omega
    refine (identList_reads xs (acc := []) b3 a1.1 (by
      simp only [List.length_append, List.length_cons] at hn; omega)).bind ?_
    rintro _ s2 ⟨a2, a3, rfl⟩
    refine k _ false s2 a2 rfl ?_ (fun h => absurd rfl h) (.inr ⟨?_, a3.trans a1.2⟩)
      (by simp only [List.length_append, List.length_cons] at hn; omega)
    · rw [List.nil_append, identList_some]; rfl
    · intro r vs h
      have := h1.root
      rw [(List.cons.inj h).1] at this; cases this
  · obtain ⟨rfl, rfl⟩ := h.shape
    refine (runs_eatP a1.1).bind ?_
    rintro _ s2 ⟨rfl, a2⟩
    exact k [] false s2 a2.1 rfl rfl (fun _ => rfl) (.inr ⟨by simp, a2.2.trans a1.2⟩)
      (by simp only [List.length_append] at hn; omega)

/-! ## The parameters of the function that a declarator declares -/

mutual
theorem isName_tree (d : DirectDecl) : isName d.tree = isJustName d := by
  cases d with
  | none => rw [DirectDecl.tree, isJustName]; rfl
  | ident x => rw [DirectDecl.tree, isJustName]; rfl
  | paren d => rw [DirectDecl.tree, isJustName, ← isNameD_tree d, pt, isName]
  | array d q e =>
    obtain ⟨us, h⟩ := direct_root d
    rw [DirectDecl.tree.eq_def, isJustName]
    simp only [h]
    rw [isName] <;> simp
  | func d ps v =>
    obtain ⟨us, h⟩ := direct_root d
    rw [DirectDecl.tree.eq_def, isJustName]
    simp only [h]
    rw [isName] <;> simp

theorem isNameD_tree (d : Declarator) : isName d.tree = isJustNameD d := by
  cases d with
  | mk ps d =>
    rw [Declarator.tree]
    cases ps with
    | nil => rw [isJustNameD, ← isName_tree d]; rfl
    | cons p ps => rw [isJustNameD]; rfl
end

mutual
/-- A name has no parameters. -/
theorem name_params {Γ : Names} (d : DirectDecl) (h : isJustName d = true) : Params Γ d.tree [] := by
  cases d with
  | none => rw [isJustName] at h; cases h
  | ident x => rw [DirectDecl.tree]; exact .outer rfl rfl .leaf
  | paren d => rw [isJustName] at h; rw [DirectDecl.tree]; exact .paren (nameD_params d h)
  | array d q e => rw [isJustName] at h; cases h
  | func d ps v => rw [isJustName] at h; cases h

theorem nameD_params {Γ : Names} (d : Declarator) (h : isJustNameD d = true) : Params Γ d.tree [] := by
  cases d with
  | mk ps d =>
    cases ps with
    | nil => rw [isJustNameD] at h; rw [Declarator.tree]; exact .declarator (name_params d h)
    | cons p ps => rw [isJustNameD] at h; cases h
end

/-- What holds of the parameters that the parser keeps behind a part of a declarator that begins where `Γ` is
visible and ends where `Γ₁` is. -/
def DStep (Γ Γ₁ : Names) (d : DirectDecl) (q q' : Scope) : Prop :=
  isJustName d = true ∧ q' = q ∧ Γ₁ = Γ ∨ isJustName d = false ∧ (Params Γ d.tree q' ∨ Params Γ d.tree [] ∧ q' = q)

theorem DStep.pstep {Γ Γ₁ : Names} {d : DirectDecl} {q q' : Scope} (h : DStep Γ Γ₁ d q q') :
    PStep Γ Γ₁ d.tree q q' := by unfold PStep; rw [isName_tree]; exact h

/-- What a declarator does to them: the parameters of the function that it declares are there, if none were there
before. -/
theorem PStep.params {Γ Γ₁ : Names} {d : Declarator} {q : Scope} (h : PStep Γ Γ₁ d.tree [] q) : Params Γ d.tree q := by
  rcases h with ⟨h, rfl, -⟩ | ⟨-, h | ⟨h, rfl⟩⟩
  · exact nameD_params d (by rw [← isNameD_tree]; exact h)
  · exact h
  · exact h

/-- Behind a suffix that is no parameter type list next to the name. -/
theorem DStep.other {Γ Γ₁ Γ₂ : Names} {d d' : DirectDecl} {q q' : Scope} {us : List Tree} (h : DStep Γ Γ₁ d q q')
    (hd : d'.tree = .node .directDeclarator (d.tree :: us)) (hn : isJustName d' = false)
    (hu : isJustName d = true → ∀ l r vs, us ≠ [l, .node .parameterTypeList vs, r]) : DStep Γ Γ₂ d' q q' := by
  refine .inr ⟨hn, ?_⟩
  rw [hd]
  rcases h with ⟨h, rfl, -⟩ | ⟨h1, h⟩
  · exact .inr ⟨.none (by rw [isName_tree]; exact h) (hu h), rfl⟩
  · have h2 : Scoping.isParen d.tree = false := by obtain ⟨us, h⟩ := direct_root d; rw [h]; rfl
    have h3 : isName d.tree = false := by rw [isName_tree]; exact h1
    exact h.imp (.outer h3 h2) fun h => ⟨.outer h3 h2 h.1, h.2⟩

/-- Behind the parameter type list next to the name. -/
theorem DStep.own {Γ Γ₂ : Names} {d d' : DirectDecl} {q : Scope} {l r : Tree} {vs : List Tree} {Γ₃ : Names}
    (hj : isJustName d = true) (hd : d'.tree = .node .directDeclarator [d.tree, l, .node .parameterTypeList vs, r])
    (hn : isJustName d' = false) (h : ScopedList ([] :: Γ) vs Γ₃) : DStep Γ Γ₂ d' q (Γ₃.headD []) := by
  refine .inr ⟨hn, .inl ?_⟩
  rw [hd]; exact .here (by rw [isName_tree]; exact hj) h

/-! ## Direct declarators -/

theorem arrayForm_part {us : List Tree} {ss : List Sym} {Γ Γ' : Names} (hss : ss ∈ arrayForms) (h : Part ss us Γ Γ')
    (l' l r : Tree) (vs : List Tree) : l' :: us ≠ [l, .node .parameterTypeList vs, r] := by
  intro e
  cases (List.cons.inj e).2
  have h1 : ∀ ss ∈ arrayForms, ss.head? ≠ some (.n .parameterTypeList) ∧ ss ≠ [] := by decide
  obtain ⟨h2, h3⟩ := h1 ss hss
  cases ss with
  | nil => exact h3 rfl
  | cons a ss =>
    have h4 := h.roots
    simp only [Tree.roots, Bool.and_eq_true] at h4
    cases a with
    | t c => exact absurd h4.1 (by simp [Tree.root])
    | n x =>
      have : x = .parameterTypeList := by simpa [Tree.root] using h4.1
      subst this; exact h2 rfl

theorem dcl_sufs {ss : List Sym} (h : ss ∈ sufs .directDeclarator) : (∃ ss' ∈ arrayForms, ss = .t (.punct "[") :: ss') ∨
    (∃ ss' ∈ funcForms, ss = .t (.punct "(") :: ss') ∨ ss = [.t (.punct "["), .t (.punct "*"), .t (.punct "]")] ∨
      ss = [.t (.punct "["), .n .typeQualifierList, .t (.punct "*"), .t (.punct "]")] := by
  have : ∀ ss ∈ sufs .directDeclarator, (∃ ss' ∈ arrayForms, ss = .t (.punct "[") :: ss') ∨
    (∃ ss' ∈ funcForms, ss = .t (.punct "(") :: ss') ∨ ss = [.t (.punct "["), .t (.punct "*"), .t (.punct "]")] ∨
      ss = [.t (.punct "["), .n .typeQualifierList, .t (.punct "*"), .t (.punct "]")] := by decide +kernel
  exact this ss h

/-- The suffixes of a declarator. -/
theorem suffix_loop (g : Good N) {Γ : Names} {q0 : Scope} : ∀ (l : List (List Tree)) {Γ₁ Γ' : Names} {d : DirectDecl}
    {s : PState} {r : List Token} {n : Nat}, Steps .directDeclarator l Γ₁ Γ' → (∀ us ∈ l, ∀ u ∈ us, sizeOf u < N) →
    next r ∉ dclCont → At s Γ₁ (yieldss l ++ r) → 32 * (yieldss l ++ r).length + 1 ≤ n → DStep Γ Γ₁ d q0 s.params →
    Runs (declSuffix n d) s fun d' s' => At s' Γ' r ∧
      d'.tree = l.foldl (fun t us => .node .directDeclarator (t :: us)) d.tree ∧ DStep Γ Γ' d' q0 s'.params
  | [], Γ₁, Γ', d, s, r, n, hl, _, hr, ha, hn, hd => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hl
    have ha : At s Γ₁ r := by simpa [yieldss] using ha
    unfold declSuffix
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ s ⟨rfl, rfl⟩
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ s ⟨rfl, rfl⟩
    exact .pure ⟨ha, rfl, hd⟩
  | us :: l, Γ₁, Γ', d, s, r, n, hl, hz, hr, ha, hn, hd => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hz' : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N := fun v hv => hz v (by simp [hv])
    have hz0 : ∀ u ∈ us, sizeOf u < N := hz us (by simp)
    have e1 : yieldss (us :: l) ++ r = yields us ++ (yieldss l ++ r) := by simp [yieldss]
    rw [e1] at ha hn
    cases hl with
    | @cons _ u _ _ _ Γ₂ _ h1 h0 h2 h3 =>
    rcases dcl_sufs h1 with ⟨ss, h4, rfl⟩ | ⟨ss, h4, rfl⟩ | rfl | rfl
    · obtain ⟨us, rfl, h5⟩ := h2.pu
      simp only [yields_cons, yield_pt, List.cons_append, List.nil_append] at ha hn
      refine array_then g h4 h5 (fun u hu => hz0 u (by simp [hu])) ha hn fun qs size s1 e a1 a2 a3 => ?_
      have e2 : (DirectDecl.array d qs size).tree = .node .directDeclarator (d.tree :: pt "[" :: us) := by
        rw [DirectDecl.tree.eq_def, ← e]; cases size <;> simp
      refine (suffix_loop g l h3 hz' hr a1 a3 (hd.other e2 (by rw [isJustName])
        (fun _ l r vs => arrayForm_part h4 h5 _ l r vs) |> fun h => a2 ▸ h)).mono ?_
      rintro d' s2 ⟨a4, a5, a6⟩
      exact ⟨a4, by rw [a5, e2]; rfl, a6⟩
    · obtain ⟨us, rfl, h5⟩ := h2.pu
      simp only [yields_cons, yield_pt, List.cons_append, List.nil_append] at ha hn
      refine func_then g h4 h5 (fun u hu => hz0 u (by simp [hu])) ha hn fun ps v s1 a1 e0 e _ a2 a3 => ?_
      have e2 : (DirectDecl.func d ps v).tree = .node .directDeclarator (d.tree :: pt "(" :: us) := by
        rw [DirectDecl.tree.eq_def, ← e]; rfl
      have h6 : DStep Γ Γ₂ (.func d ps v) q0 s1.params := by
        rcases a2 with ⟨vs, Γ₃, rfl, a4, a5⟩ | ⟨a4, a5⟩
        · cases hj : isJustName d with
          | true =>
            rw [hj, ite_eq_left rfl] at a5
            rw [a5]
            rcases hd with ⟨-, -, rfl⟩ | ⟨h, -⟩
            · exact .own hj e2 (by rw [isJustName]) a4
            · rw [hj] at h; cases h
          | false =>
            rw [hj, ite_eq_right (by simp)] at a5
            rw [a5]
            exact hd.other e2 (by rw [isJustName]) (fun h => by rw [hj] at h; cases h)
        · rw [a5]
          exact hd.other e2 (by rw [isJustName]) fun _ l r vs h => a4 r vs (List.cons.inj h).2
      refine (suffix_loop g l h3 hz' hr a1 a3 h6).mono ?_
      rintro d' s2 ⟨a4, a5, a6⟩
      exact ⟨a4, by rw [a5, e2]; rfl, a6⟩
    · obtain ⟨rfl, rfl⟩ := h2.shape
      cases h0
    · obtain ⟨t, _, h6, rfl, rfl⟩ := h2.shape
      obtain ⟨ts, rfl⟩ := root_n h6.root
      simp [refused, pt] at h0

/-! ## Declarators (§6.7.6) -/

theorem pointer_names {t : Tree} {Γ Γ' : Names} (h : Is .pointer t Γ Γ') : Γ' = Γ := by
  have quals : ∀ {t : Tree} {Γ Γ' : Names}, Is .typeQualifierList t Γ Γ' → Γ' = Γ := by
    intro t Γ Γ' h
    obtain ⟨i, is, -, h1, -⟩ := h.items [] (y := .typeQualifier) (by decide) rfl (by decide) (by decide)
    clear h
    revert h1
    generalize i :: is = l
    intro h1
    induction h1 with
    | nil => rfl
    | cons h2 _ ih => exact ih.trans (qual_cases h2).1
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  rw [show prods .pointer = [[.t (.punct "*"), .n .typeQualifierList], [.t (.punct "*")],
    [.t (.punct "*"), .n .typeQualifierList, .n .pointer], [.t (.punct "*"), .n .pointer]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl | rfl
  · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape; exact quals h3
  · obtain ⟨rfl, rfl⟩ := h2.shape; rfl
  · obtain ⟨u, _, h3, p, _, h4, rfl, rfl⟩ := h2.shape
    have : sizeOf p < sizeOf (Tree.node .pointer [pt "*", u, p]) := by simp; omega
    exact (pointer_names h4).trans (quals h3)
  · obtain ⟨p, _, h4, rfl, rfl⟩ := h2.shape
    have : sizeOf p < sizeOf (Tree.node .pointer [pt "*", p]) := by simp; omega
    exact pointer_names h4
termination_by sizeOf t

mutual
theorem behind_mono (t : Tree) (h : behindParen true t = false) : behindParen false t = false := by
  unfold behindParen at h ⊢
  split at h
  · rfl
  · exact behindLast_mono _ h
  · cases h
  · exact h
  · exact behind_mono _ h
  · rfl
termination_by sizeOf t

theorem behindLast_mono (ts : List Tree) (h : behindParenLast true ts = false) : behindParenLast false ts = false := by
  unfold behindParenLast at h ⊢
  split at h
  · rfl
  · exact behind_mono _ h
  · exact h
termination_by sizeOf ts
end

/-- The suffixes of a direct declarator have no part in its name. -/
theorem rebuild_name (b : List Tree) : ∀ (l : List (List Tree)) (c : Bool),
    nameOf (rebuild .directDeclarator b l) = nameOf (.node .directDeclarator b) ∧
      behindParen c (rebuild .directDeclarator b l) = behindParen c (.node .directDeclarator b) := by
  have go : ∀ (l : List (List Tree)) (t : Tree) (c : Bool), t.root (.n .directDeclarator) = true →
      nameOf (l.foldl (fun t us => .node .directDeclarator (t :: us)) t) = nameOf t ∧
        behindParen c (l.foldl (fun t us => .node .directDeclarator (t :: us)) t) = behindParen c t := by
    intro l
    induction l with
    | nil => intro t c _; exact ⟨rfl, rfl⟩
    | cons us l ih =>
      intro t c ht
      obtain ⟨h1, h2⟩ := ih (.node .directDeclarator (t :: us)) c rfl
      obtain ⟨h3, h4⟩ := nameOf_suffix (ts := us) ht c
      exact ⟨h1.trans h3, h2.trans h4⟩
  intro l c
  exact go l _ c rfl

/-- `declarator` (§6.7.6), where one with an identifier is read, or one of both kinds. -/
theorem conc_reads (g : Good N) {t : Tree} {m : DMode} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (h : Is .declarator t Γ Γ')
    (hm : m ≠ .abstract) (hb : m = .either → ∀ x, nameOf t = some x → Γ.typedef x = true → behindParen false t = false)
    (s : PState) (r : List Token) (n : Nat) (hr : next r ∉ dclCont) (ha : At s Γ (t.yield ++ r))
    (hn : 32 * (t.yield ++ r).length + 20 ≤ n) :
    Runs (declarator n m) s fun d s' => At s' Γ' r ∧ d.tree = t ∧ PStep Γ Γ' t s.params s'.params := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  rw [show prods .declarator = [[.n .pointer, .n .directDeclarator], [.n .directDeclarator]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  -- a pointer, if there is one, and a direct declarator
  obtain ⟨ps, u, sp, rfl, hsp, hp, h3⟩ : ∃ ps u sp, ts = ps ++ [u] ∧ (sp = [Sym.n .pointer] ∨ sp = []) ∧
      Part sp ps Γ Γ ∧ Is .directDeclarator u Γ Γ' := by
    rcases h1 with rfl | rfl
    · obtain ⟨p, _, h4, u, _, h5, rfl, rfl⟩ := h2.shape
      cases pointer_names h4
      exact ⟨[p], u, _, rfl, .inl rfl, ⟨by simp [Tree.roots, h4.root], by simp [Tree.wfList, h4.wf],
        by simp [takenList, h4.taken], .cons h4.rule .nil⟩, h5⟩
    · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
      exact ⟨[], u, _, rfl, .inr rfl, ⟨rfl, rfl, rfl, .nil⟩, h5⟩
  have hu : sizeOf u < N := by
    have := List.sizeOf_lt_of_mem (show u ∈ ps ++ [u] by simp); simp only [Tree.node.sizeOf_spec] at hs; omega
  rw [yield_node, yields_append, yields_cons, yields_nil, List.append_nil, List.append_assoc] at ha hn
  have h6 : next (u.yield ++ r) ∉ cont .pointer := by
    intro h7
    have : raw _ ∈ (Scoping.first .directDeclarator).map raw := List.mem_map.2 ⟨_, h3.first r, rfl⟩
    rw [raw_looks] at this
    exact disj_mem (a := cont .pointer) (b := (Scoping.first .directDeclarator).map raw) (by decide) h7 this
  unfold declarator
  refine (pointers_reads hsp hp h6 ha (by omega)).bind ?_
  rintro ptrs s1 ⟨a1, a2, rfl⟩
  have hn1 : 32 * (u.yield ++ r).length + 18 ≤ n := by simp only [List.length_append] at hn ⊢; omega
  -- the direct declarator
  suffices H : Runs (directDecl (n + 1) m) s1 fun d s' => At s' Γ' r ∧ d.tree = u ∧ PStep Γ Γ' u s1.params s'.params by
    refine H.bind ?_
    rintro d s2 ⟨a3, rfl, a5⟩
    refine .pure ⟨a3, by rw [Declarator.tree], ?_⟩
    rw [← a2]
    unfold pointerOpt
    split
    · rcases a5 with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, h'.imp .declarator fun h => ⟨.declarator h.1, h.2⟩⟩
    · rcases a5 with ⟨h, h', h''⟩ | ⟨h, h'⟩
      · exact .inr ⟨rfl, .inr ⟨.pointer (name_params d (by rw [← isName_tree]; exact h)), h'⟩⟩
      · exact .inr ⟨rfl, h'.imp .pointer fun h => ⟨.pointer h.1, h.2⟩⟩
  obtain ⟨sb, b, l, Γ₀, e, b1, b2, b3, b4, b5, b6, b7⟩ := h3.steps rfl (by decide) (by decide)
  have hname : nameOf (.node .declarator (pointerOpt ptrs ++ [u])) = nameOf (.node .directDeclarator b) := by
    rw [nameOf, nameLast_pointers, e, (rebuild_name b l true).1]
  have hbeh : behindParen false (.node .declarator (pointerOpt ptrs ++ [u])) =
      behindParen false (.node .directDeclarator b) := by
    have : behindParenLast false (pointerOpt ptrs ++ [u]) = behindParen false u := by
      unfold pointerOpt; split <;> rfl
    rw [behindParen, this, e, (rebuild_name b l false).2]
  rw [hname, hbeh] at hb
  rw [b5, List.append_assoc] at a1 hn1
  rw [show bases .directDeclarator = [[.t .ident], [.t (.punct "("), .n .declarator, .t (.punct ")")]] from rfl] at b1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at b1
  have hz : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N := fun us hu u hv => by have := b7 us hu u hv; omega
  unfold directDecl
  rcases b1 with rfl | rfl
  · obtain ⟨x, rfl, rfl⟩ := b2.shape
    have hx : (x == "__func__") = false := b3
    tokens_at a1 hn1
    refine .step (peek_eq a1) ?_
    refine .no (by cases m <;> first | rfl | exact absurd rfl hm) ?_
    refine .step (notFunc_eq hx s1) ?_
    refine (runs_advance a1).bind fun _ s2 a3 => ?_
    refine (suffix_loop g (Γ := Γ₀) (q0 := s1.params) l b4 hz hr a3.1 (by enough_fuel)
      (.inl ⟨by rw [isJustName], a3.2, rfl⟩)).mono ?_
    rintro d s3 ⟨a4, a5, a6⟩
    have a7 : d.tree = u := by rw [a5, e, DirectDecl.tree]; rfl
    exact ⟨a4, a7, a7 ▸ a6.pstep⟩
  · obtain ⟨D, _, h7, rfl, rfl⟩ := b2.shape
    have hD : sizeOf D < N := by have := b6 D (by simp); omega
    tokens_at a1 hn1
    have hnD : nameOf (.node .directDeclarator [pt "(", D, pt ")"]) = nameOf D := by rw [pt, nameOf]
    have hbD : behindParen false (.node .directDeclarator [pt "(", D, pt ")"]) = behindParen true D := by
      rw [pt, behindParen]
    rw [hnD, hbD] at hb
    refine .step (peek_eq a1) ?_
    have h8 := h7.first (.punct ")" :: (yieldss l ++ r))
    -- no parameter list
    have cond : ∀ {β : Type} {f : Bool → Bool → P β} {R : β → PState → Prop}, (∀ a b, (m != .concrete && (a || b)) = false →
        Runs (f a b) s1 R) → Runs (typeAt 1 >>= fun a => peekAt 1 >>= fun b => f a (b == some (.punct ")"))) s1 R := by
      intro β f R k
      refine .step (typeAt1_eq a1 (first_kw h8 (by decide))) (.step (peekAt_eq a1 1) (k _ _ ?_))
      by_cases hm' : m = .concrete
      · subst hm'; rfl
      · have hm2 : m = .either := by cases m <;> first | rfl | exact absurd rfl hm | exact absurd rfl hm'
        have h9 : typeNext Γ (D.yield ++ .punct ")" :: (yieldss l ++ r)) = false := by
          cases h10 : typeNext Γ (D.yield ++ .punct ")" :: (yieldss l ++ r)) with
          | false => rfl
          | true =>
            exfalso
            cases h11 : D.yield ++ .punct ")" :: (yieldss l ++ r) with
            | nil => rw [h11] at h10; cases h10
            | cons k q =>
              rw [h11] at h10 h8
              have h12 : base (looks Γ (k :: q)) ∈ (Scoping.first .declarator).map base := List.mem_map.2 ⟨_, h8, rfl⟩
              rw [base_looks] at h12
              rw [typeNext] at h10
              have h13 : ∀ l ∈ (Scoping.first .declarator).map base, beginsType l = true → l = .typedefName := by decide
              have h14 := h13 _ h12 h10
              cases k with
              | ident x =>
                replace h14 : (if Γ.typedef x = true then Look.typedefName else .name) = .typedefName := h14
                split at h14
                · rename_i ht
                  obtain ⟨h15, h16⟩ := ident_declarator D (.inl rfl) h7.root h7.wf h11
                  have := hb hm2 x h15 ht
                  rw [h16] at this; cases this
                · cases h14
              | _ => cases h14
        have h10 : ((.punct "(" :: (D.yield ++ .punct ")" :: (yieldss l ++ r)) : List Token)[1]? == some (.punct ")")) = false := by
          rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]
          simpa using first_punct h8 (by decide) (by decide) (by decide)
        rw [h9, h10]; simp
    refine cond fun a b hab => .no hab ?_
    refine (runs_advance a1).bind fun _ s2 a3 => ?_
    refine (g.conc hD h7 hm (fun h x h9 h10 => behind_mono D (hb h x h9 h10)) s2 _ n (by ends_here) a3.1
      (by enough_fuel)).bind ?_
    rintro d s3 ⟨a4, rfl, a6⟩
    refine .no (declarator_nonempty rfl h7.wf) ?_
    refine (runs_expectP a4).bind fun _ s4 a7 => ?_
    have h9 : DStep Γ Γ₀ (.paren d) s1.params s4.params := by
      rw [a7.2]
      unfold DStep
      rw [isJustName, ← isNameD_tree, ← a3.2, DirectDecl.tree]
      exact a6.imp id fun h => ⟨h.1, h.2.imp .paren fun h => ⟨.paren h.1, h.2⟩⟩
    refine (suffix_loop g (Γ := Γ) (q0 := s1.params) l b4 hz hr a7.1 (by enough_fuel) h9).mono ?_
    rintro d' s5 ⟨a8, a9, a10⟩
    have a11 : d'.tree = u := by rw [a9, e, DirectDecl.tree]; rfl
    exact ⟨a8, a11, a11 ▸ a10.pstep⟩

end safecc.Front.Parse
