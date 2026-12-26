-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Expressions

/-!
# The parser reads the lists in expressions, and initializers
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

theorem raws_eq (lvl : Nat) (es : List Expr) : Expr.raws lvl es = es.map (·.at lvl) := by
  induction es with
  | nil => rw [Expr.raws]; rfl
  | cons e es ih => rw [Expr.raws, ih]; rfl

/-- The `leftList` of items is the tree of a left-recursive production. -/
theorem leftList_rebuild (x : NT) (sep : List Tree) (i : List Tree) (is : List (List Tree)) :
    leftList x sep (i :: is) = rebuild x i (is.map (sep ++ ·)) := by
  unfold leftList rebuild; rw [List.foldl_map]; rfl

/-! ## Arguments and generic associations -/

theorem args_loop (g : Good N) : ∀ (is : List Tree) {i : Tree} {acc : List Expr} {Γ Γ' : Names} {s : PState}
    {r : List Token} {n : Nat}, Items .assignmentExpression (i :: is) Γ Γ' → (∀ u ∈ i :: is, sizeOf u < N) →
    At s Γ (i.yield ++ (sepYield [","] is ++ .punct ")" :: r)) →
    32 * (i.yield ++ (sepYield [","] is ++ Token.punct ")" :: r)).length + 20 ≤ n →
    Runs (args n acc) s fun a s' => At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ Expr.raws 1 as = i :: is
  | is, i, acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    unfold args
    have hnx : next (sepYield [","] is ++ .punct ")" :: r) ∉ contE 1 := by
      cases is with
      | nil => rw [sepYield_nil, List.nil_append]; ends_here
      | cons j is =>
        rw [sepYield_cons]
        rcases next_comma (j.yield ++ sepYield [","] is ++ .punct ")" :: r) with e | e <;>
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at e ⊢ <;> rw [e] <;> decide
    refine (g.expr (j := 1) (k := 1) (hz i (by simp)) (by omega) (by omega) (by omega) h1 s _ n hnx ha
      (by omega)).bind fun e s1 a1 => ?_
    cases is with
    | nil =>
      cases h2
      refine (runs_eatP_no a1.1 (by simp [sepYield])).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine (runs_expectP (by simpa [sepYield] using a1.1)).bind fun _ s2 a2 => .pure ⟨a2.1, [e], rfl, ?_⟩
      rw [raws_eq]; simp [a1.2.2]
    | cons j is =>
      rw [sepYield_cons] at a1 hn
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.length_append,
        List.length_cons] at a1 hn
      refine (runs_eatP a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      refine (args_loop g is (acc := acc ++ [e]) h2 (fun u hu => hz u (by simp [List.mem_cons.1 hu])) a2.1
        (by enough_fuel)).mono ?_
      rintro _ s3 ⟨a3, as, rfl, a4⟩
      refine ⟨a3, e :: as, by simp, ?_⟩
      rw [raws_eq] at a4 ⊢; simp [a4, a1.2.2]

/-- `argument-expression-list` (§6.5.2) and the parenthesis behind it. -/
theorem args_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (h : Is .argumentExpressionList t Γ Γ') : Reads [] 20 (args · []) (t.yield ++ [.punct ")"]) Γ Γ'
      (fun a => a.isEmpty = false ∧ leftList .argumentExpressionList [pt ","] (single (Expr.raws 1 a)) = t) := by
  intro s r n _ ha hn
  obtain ⟨i, is, h1, h2, h3, h4⟩ := h.items [","] (y := .assignmentExpression) (by decide) rfl (by decide) (by decide)
  rw [h3] at ha hn
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ha hn
  refine (args_loop g is h2 (fun u hu => by have := h4 u hu; omega) ha hn).mono ?_
  rintro a s' ⟨a1, as, h5, a2⟩
  obtain rfl : a = as := h5
  refine ⟨a1, ?_, by rw [a2, h1]; rfl⟩
  cases a with
  | nil => rw [raws_eq] at a2; cases a2
  | cons => rfl

theorem generic_trees (as : List GenericAssoc) : GenericAssoc.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [GenericAssoc.trees]; rfl
  | cons e es ih => rw [GenericAssoc.trees, ih]; rfl

theorem generic_loop (g : Good N) : ∀ (is : List Tree) {i : Tree} {acc : List GenericAssoc} {Γ Γ' : Names} {s : PState}
    {r : List Token} {n : Nat}, Items .genericAssociation (i :: is) Γ Γ' → (∀ u ∈ i :: is, sizeOf u < N) →
    next r ∉ .commaEnd :: cont .genericAssocList → At s Γ (i.yield ++ (sepYield [","] is ++ r)) →
    32 * (i.yield ++ (sepYield [","] is ++ r)).length + 28 ≤ n →
    Runs (genericAssocs n acc) s fun a s' => At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ GenericAssoc.trees as = i :: is
  | is, i, acc, Γ, Γ', s, r, n, hi, hz, hr, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    have hi := hz i (by simp)
    have hnx : next (sepYield [","] is ++ r) ∉ assignCont := by
      cases is with
      | nil => exact fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      | cons j is =>
        rw [sepYield_cons]
        rcases next_comma (j.yield ++ sepYield [","] is ++ r) with e | e <;>
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at e ⊢ <;> rw [e] <;> decide
    -- the rest, behind an association
    have rest : ∀ {a : GenericAssoc} {s1 : PState}, a.tree = i → At s1 Γ₁ (sepYield [","] is ++ r) →
        Runs (do if ← eatP "," then genericAssocs n (acc ++ [a]) else return acc ++ [a]) s1 fun a s' =>
          At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ GenericAssoc.trees as = i :: is := by
      intro a s1 e a1
      cases is with
      | nil =>
        cases h2
        refine (runs_eatP_no a1 (by simpa [sepYield] using head_comma hr (by decide) (by simp))).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact .pure ⟨by simpa [sepYield] using a1, [a], rfl, by rw [generic_trees]; simp [e]⟩
      | cons j is =>
        rw [sepYield_cons] at a1 hn
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.length_append,
          List.length_cons] at a1 hn
        refine (runs_eatP a1).bind ?_
        rintro _ s2 ⟨rfl, a2⟩
        refine (generic_loop g is (acc := acc ++ [a]) h2 (fun u hu => hz u (by simp [List.mem_cons.1 hu])) hr a2.1
          (by enough_fuel)).mono ?_
        rintro _ s3 ⟨a3, as, rfl, a4⟩
        exact ⟨a3, a :: as, by simp, by rw [generic_trees] at a4 ⊢; simp [a4, e]⟩
    unfold genericAssocs
    obtain ⟨ss, ts, rfl, h3, h4, -⟩ := h1.parts rfl (by decide) (by decide)
    rw [show prods .genericAssociation = [[.n .typeName, .t (.punct ":"), .n .assignmentExpression],
      [.t (.kw "default"), .t (.punct ":"), .n .assignmentExpression]] from rfl] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl
    · obtain ⟨T, _, h5, e, _, h6, rfl, rfl⟩ := h4.shape
      have hz2 : sizeOf T < N ∧ sizeOf e < N := by simp at hi; omega
      tokens_at ha hn
      refine (runs_eatK_no ha (first_kw (h5.first _) (by decide))).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine (Runs.map (Q := fun a s' => ∃ T', a = some T' ∧
        At s' _ (.punct ":" :: (e.yield ++ (sepYield [","] is ++ r))) ∧ T'.tree = T)
        ((g.type hz2.1 h5 _ (.punct ":" :: (e.yield ++ (sepYield [","] is ++ r))) n (by ends_here) ha (by enough_fuel)).mono
          fun a s' h => ⟨a, rfl, h⟩)).bind ?_
      rintro _ s1 ⟨T, rfl, a1, rfl⟩
      refine (runs_expectP a1).bind fun _ s2 a2 => ?_
      refine (g.expr (j := 1) (k := 1) hz2.2 (by omega) (by omega) (by omega) h6 s2 _ n hnx a2.1
        (by enough_fuel)).bind fun e s3 a3 => ?_
      exact rest (by unfold GenericAssoc.tree; rw [← a3.2.2]; rfl) a3.1
    · obtain ⟨e, _, h6, rfl, rfl⟩ := h4.shape
      tokens_at ha hn
      refine (runs_eatK ha).bind ?_
      rintro _ s1 ⟨rfl, a1⟩
      refine (Runs.pure (Q := fun a s' => a = none ∧ s' = s1) ⟨rfl, rfl⟩).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine (runs_expectP a1.1).bind fun _ s2 a2 => ?_
      refine (g.expr (j := 1) (k := 1) (by simp at hi; omega) (by omega) (by omega) (by omega) h6 s2 _ n hnx a2.1
        (by enough_fuel)).bind fun e s3 a3 => ?_
      exact rest (by unfold GenericAssoc.tree; rw [← a3.2.2]; rfl) a3.1

/-- `generic-assoc-list` (§6.5.1.1). -/
theorem generic_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (h : Is .genericAssocList t Γ Γ') : Reads (.commaEnd :: cont .genericAssocList) 28 (genericAssocs · []) t.yield Γ Γ'
      (fun a => leftList .genericAssocList [pt ","] (single (GenericAssoc.trees a)) = t) := by
  intro s r n hr ha hn
  obtain ⟨i, is, h1, h2, h3, h4⟩ := h.items [","] (y := .genericAssociation) (by decide) rfl (by decide) (by decide)
  rw [h3, List.append_assoc] at ha hn
  refine (generic_loop g is h2 (fun u hu => by have := h4 u hu; omega) hr ha hn).mono ?_
  rintro a s' ⟨a1, as, h5, a2⟩
  obtain rfl : a = as := h5
  refine ⟨a1, ?_⟩
  show leftList _ _ (single (GenericAssoc.trees a)) = t
  rw [a2, h1]; rfl

/-! ## Initializers (§6.7.9) -/

/-- `constant-expression` (§6.6). -/
theorem const_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N) (h : Is .constantExpression t Γ Γ') :
    Reads condCont 18 cond t.yield Γ Γ' (fun e => .node .constantExpression [lift 2 e.level e.raw] = t) := by
  intro s r n hr ha hn
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  cases List.mem_singleton.1 (show ss ∈ [[.n .conditionalExpression]] from h1)
  obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
  tokens_at ha hn
  refine (g.expr (j := 2) (k := 2) (by simp at hs; omega) (by omega) (by omega) (by omega) h4 s r n hr ha
    (by enough_fuel)).mono fun e s1 a1 => ⟨a1.1, by rw [← a1.2.2]; rfl⟩

theorem designator_trees (as : List Designator) : Designator.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [Designator.trees]; rfl
  | cons e es ih => rw [Designator.trees, ih]; rfl

theorem designators_loop (g : Good N) : ∀ (is : List Tree) {acc : List Designator} {Γ Γ' : Names} {s : PState}
    {r : List Token} {n : Nat}, Items .designator is Γ Γ' → (∀ u ∈ is, sizeOf u < N) →
    next r ∉ cont .designatorList → At s Γ (sepYield [] is ++ r) → 32 * (sepYield [] is ++ r).length + 20 ≤ n →
    Runs (designators n acc) s fun a s' => At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ Designator.trees as = is
  | [], acc, Γ, Γ', s, r, n, hi, hz, hr, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hi
    unfold designators
    have ha : At s Γ r := ha
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨ha, [], by simp, by rw [designator_trees]; rfl⟩
  | i :: is, acc, Γ, Γ', s, r, n, hi, hz, hr, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    have hi := hz i (by simp)
    have rest : ∀ {a : Designator} {s1 : PState}, a.tree = i → At s1 Γ₁ (sepYield [] is ++ r) →
        32 * (sepYield [] is ++ r).length + 20 ≤ n →
        Runs (designators n (acc ++ [a])) s1 fun a s' =>
          At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ Designator.trees as = i :: is := by
      intro a s1 e a1 hn
      refine (designators_loop g is h2 (fun u hu => hz u (by simp [hu])) hr a1 hn).mono ?_
      rintro _ s2 ⟨a2, as, rfl, a3⟩
      exact ⟨a2, a :: as, by simp, by rw [designator_trees] at a3 ⊢; simp [a3, e]⟩
    rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc] at ha hn
    unfold designators
    obtain ⟨ss, ts, rfl, h3, h4, -⟩ := h1.parts rfl (by decide) (by decide)
    rw [show prods .designator = [[.t (.punct "["), .n .constantExpression, .t (.punct "]")],
      [.t (.punct "."), .t .ident]] from rfl] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl
    · obtain ⟨e, _, h6, rfl, rfl⟩ := h4.shape
      tokens_at ha hn
      refine (runs_eatP ha).bind ?_
      rintro _ s1 ⟨rfl, a1⟩
      refine (const_reads g (by simp at hi; omega) h6 s1 _ n (by ends_here) a1.1 (by enough_fuel)).bind fun e s2 a2 => ?_
      refine (runs_expectP a2.1).bind fun _ s3 a3 => ?_
      exact rest (by unfold Designator.tree; rw [← a2.2]) a3.1 (by enough_fuel)
    · obtain ⟨y, rfl, rfl⟩ := h4.shape
      tokens_at ha hn
      refine (runs_eatP_no ha (by simp)).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine (runs_eatP ha).bind ?_
      rintro _ s1 ⟨rfl, a1⟩
      refine (runs_expectIdent a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      exact rest (by unfold Designator.tree; rfl) a2.1 (by enough_fuel)

/-- `designation` (§6.7.9), if there is one: the designators and the `=`. -/
theorem designation_reads (g : Good N) {us : List Tree} {ss : List Sym} {Γ Γ' : Names}
    (hd : ss = [.n .designation] ∨ ss = []) (hs : ∀ u ∈ us, sizeOf u < N) (h : Part ss us Γ Γ') {s : PState}
    {r : List Token} {n : Nat} (hr : next r ∉ [.punct "[", .punct "."]) (ha : At s Γ (yields us ++ r))
    (hn : 32 * (yields us ++ r).length + 20 ≤ n) {β : Type} {f : List Designator → P β} {Q : β → PState → Prop}
    (q : ∀ (ds : List Designator) s', At s' Γ' r → (if ds.isEmpty then []
      else [Tree.node .designation [leftList .designatorList [] (single (Designator.trees ds)), pt "="]]) = us →
        Runs (f ds) s' Q) :
    Runs (do
      let ds ← designators n []
      if !ds.isEmpty then expectP "="
      f ds) s Q := by
  rcases hd with rfl | rfl
  · obtain ⟨d, _, h1, rfl, rfl⟩ := h.shape
    obtain ⟨ss, ts, rfl, h2, h3, -⟩ := h1.parts rfl (by decide) (by decide)
    cases List.mem_singleton.1 (show ss ∈ [[.n .designatorList, .t (.punct "=")]] from h2)
    obtain ⟨l, _, h4, rfl, rfl⟩ := h3.shape
    obtain ⟨i, is, e, h5, h6, h7⟩ := h4.items [] (y := .designator) (by decide) rfl (by decide) (by decide)
    have hl : sizeOf l < N := by have := hs _ (List.mem_singleton.2 rfl); simp at this; omega
    tokens_at ha hn
    have e1 : l.yield = sepYield [] (i :: is) := by rw [h6, sepYield_cons]; rfl
    rw [e1] at ha
    refine (designators_loop g (i :: is) h5 (fun u hu => by have := h7 u hu; omega) (by ends_here) ha
      (by rw [e1] at hn; enough_fuel)).bind ?_
    rintro ds s1 ⟨a1, as, h8, a2⟩
    obtain rfl : ds = as := h8
    have h9 : ds.isEmpty = false := by
      cases ds with
      | nil => rw [designator_trees] at a2; cases a2
      | cons => rfl
    rw [h9]
    refine (runs_expectP a1).bind fun _ s2 a3 => ?_
    exact q ds s2 a3.1 (by rw [h9, a2, e]; rfl)
  · obtain ⟨rfl, rfl⟩ := h.shape
    have ha : At s Γ' r := by simpa [yields_nil] using ha
    refine (designators_loop g [] (acc := []) .nil (by simp) (r := r) hr ha
      (by simpa [yields_nil, sepYield] using hn)).bind ?_
    rintro ds s1 ⟨a1, as, h8, a2⟩
    obtain rfl : ds = as := h8
    obtain rfl : ds = [] := by
      cases ds with
      | nil => rfl
      | cons => rw [designator_trees] at a2; cases a2
    exact q [] s1 a1 rfl

/-- `initializer` (§6.7.9). -/
theorem init_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N) (h : Is .initializer t Γ Γ') :
    Reads assignCont 20 initializer t.yield Γ Γ' (fun e => e.tree = t) := by
  intro s r n hr ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  rw [show prods .initializer = [[.n .assignmentExpression], [.t (.punct "{"), .n .initializerList, .t (.punct "}")],
    [.t (.punct "{"), .n .initializerList, .t (.punct ","), .t (.punct "}")]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  unfold initializer
  rcases h1 with rfl | rfl | rfl
  · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
    tokens_at ha hn
    refine (runs_eatP_no ha (first_punct (h4.first r) (by decide) (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (g.expr (j := 1) (k := 1) (by simp at hs; omega) (by omega) (by omega) (by omega) h4 _ r n hr ha
      (by enough_fuel)).bind fun e s1 a1 => .pure ⟨a1.1, ?_⟩
    unfold Init.tree; rw [← a1.2.2]; rfl
  · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
    tokens_at ha hn
    refine (runs_eatP ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine (g.items (by simp at hs; omega) h4 false s1 r n (by simp) (by simpa using a1.1)
      (by simp only [Bool.false_eq_true, ite_false]; enough_fuel)).bind ?_
    rintro ⟨is, c⟩ s2 ⟨a2, rfl, a3⟩
    refine .pure ⟨a2, ?_⟩
    unfold Init.tree; rw [← a3]; rfl
  · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
    tokens_at ha hn
    refine (runs_eatP ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine (g.items (by simp at hs; omega) h4 true s1 r n (by simp) (by simpa using a1.1)
      (by simp only [ite_true]; enough_fuel)).bind ?_
    rintro ⟨is, c⟩ s2 ⟨a2, rfl, a3⟩
    refine .pure ⟨a2, ?_⟩
    unfold Init.tree; rw [← a3]; rfl

theorem item_trees (as : List InitItem) : InitItem.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [InitItem.trees]; rfl
  | cons e es ih => rw [InitItem.trees, ih]; rfl

/-- The items of an initializer list: the parts of each are a designation, if there is one, and an initializer. -/
theorem items_loop (g : Good N) (b : Bool) : ∀ (l : List (List Tree)) {us : List Tree} {ss : List Sym}
    {acc : List InitItem} {Γ Γ₁ Γ' : Names} {s : PState} {r : List Token} {n : Nat},
    (ss = [.n .designation, .n .initializer] ∨ ss = [.n .initializer]) → Part ss us Γ Γ₁ →
    Steps .initializerList l Γ₁ Γ' → (∀ u ∈ us, sizeOf u < N) → (∀ us ∈ l, ∀ u ∈ us, sizeOf u < N) →
    At s Γ (yields us ++ (yieldss l ++ ((if b then [.punct ","] else []) ++ .punct "}" :: r))) →
    32 * (yields us ++ (yieldss l ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r))).length + 24 ≤ n →
    Runs (initItems n acc) s fun a s' => At s' Γ' r ∧ a.2 = b ∧
      ∃ as, a.1 = acc.reverse ++ as ∧ (InitItem.trees as).head? = some us ∧
        (InitItem.trees as).tail.map (pt "," :: ·) = l
  | l, us, ss, acc, Γ, Γ₁, Γ', s, r, n, hss, h, hl, hz, hz', ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    -- the parts of the item
    obtain ⟨sd, ds, i, Γ₂, hsd, rfl, h1, h2⟩ : ∃ sd ds i Γ₂, (sd = [Sym.n .designation] ∨ sd = []) ∧ us = ds ++ [i] ∧
        Part sd ds Γ Γ₂ ∧ Is .initializer i Γ₂ Γ₁ := by
      rcases hss with rfl | rfl
      · obtain ⟨d, _, Δ, rfl, h1, h2⟩ := h.one
        obtain ⟨i, _, h3, e, rfl⟩ := h2.shape
        cases e
        refine ⟨_, [d], i, Δ, .inl rfl, rfl, ⟨?_, ?_, ?_, .cons h1.rule .nil⟩, h3⟩
        · simp [Tree.roots, h1.root]
        · simp [Tree.wfList, h1.wf]
        · simp [takenList, h1.taken]
      · obtain ⟨i, _, h3, rfl, rfl⟩ := h.shape
        exact ⟨[], [], i, Γ, .inr rfl, rfl, ⟨rfl, rfl, rfl, .nil⟩, h3⟩
    have hi : sizeOf i < N := hz i (by simp)
    rw [yields_append, yields_cons, yields_nil, List.append_nil, List.append_assoc] at ha hn
    generalize hq : yieldss l ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r) = q at ha hn
    -- what follows the item
    have hq' : next q ∉ assignCont := by
      subst hq
      cases l with
      | nil =>
        cases b with
        | false => show next (.punct "}" :: r) ∉ _; ends_here
        | true =>
          show next (.punct "," :: .punct "}" :: r) ∉ _
          rcases next_comma (.punct "}" :: r) with e | e <;> rw [e] <;> decide
      | cons v l =>
        cases hl with
        | cons h3 _ h4 _ =>
          rw [show sufs .initializerList = [[.t (.punct ","), .n .designation, .n .initializer], [.t (.punct ","),
            .n .initializer]] from rfl] at h3
          have : ∃ v', v = pt "," :: v' := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with rfl | rfl <;> obtain ⟨v', rfl, -⟩ := h4.pu <;> exact ⟨v', rfl⟩
          obtain ⟨v', rfl⟩ := this
          have e1 : yieldss ((pt "," :: v') :: l) ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r) =
            .punct "," :: (yields v' ++ (yieldss l ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r))) := by
            simp [yieldss, yields_cons]
          rw [e1]
          rcases next_comma (yields v' ++ (yieldss l ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r)))
            with e | e <;> rw [e] <;> decide
    have hf : next (i.yield ++ q) ∉ [.punct "[", .punct "."] := by
      rw [← raw_looks Γ₂]
      have h3 : raw (looks Γ₂ (i.yield ++ q)) ∈ (first .initializer).map raw := List.mem_map.2 ⟨_, h2.first q, rfl⟩
      exact disj_mem (a := (first .initializer).map raw) (by decide) h3
    unfold initItems
    refine designation_reads g hsd (fun u hu => hz u (by simp [hu])) h1 hf ha (by simp only [List.length_append] at hn ⊢; omega)
      fun ds' s1 a1 e1 => ?_
    refine (init_reads g hi h2 s1 q n hq' a1 (by simp only [List.length_append] at hn ⊢; omega)).bind fun e s2 a2 => ?_
    have e2 : (InitItem.mk ds' e).tree = ds ++ [i] := by unfold InitItem.tree; rw [← e1, a2.2]
    subst hq
    cases l with
    | nil =>
      cases hl
      cases b with
      | false =>
        have a3 : At s2 Γ₁ (.punct "}" :: r) := by simpa [yieldss] using a2.1
        refine (runs_eatP_no a3 (by simp)).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine (runs_expectP a3).bind fun _ s3 a4 => .pure ⟨a4.1, rfl, [_], List.reverse_cons, ?_⟩
        rw [item_trees]; simp [e2]
      | true =>
        have a3 : At s2 Γ₁ (.punct "," :: .punct "}" :: r) := by simpa [yieldss] using a2.1
        refine (runs_eatP a3).bind ?_
        rintro _ s3 ⟨rfl, a4⟩
        refine (runs_eatP a4.1).bind ?_
        rintro _ s4 ⟨rfl, a5⟩
        refine .pure ⟨a5.1, rfl, [_], List.reverse_cons, ?_⟩
        rw [item_trees]; simp [e2]
    | cons v l =>
      cases hl with
      | @cons sv _ _ _ _ Γ₃ _ h3 _ h4 h5 =>
        rw [show sufs .initializerList = [[.t (.punct ","), .n .designation, .n .initializer], [.t (.punct ","),
          .n .initializer]] from rfl] at h3
        obtain ⟨v', sv', rfl, hv, h4⟩ : ∃ v' sv', v = pt "," :: v' ∧ (sv' = [Sym.n .designation, .n .initializer] ∨
            sv' = [.n .initializer]) ∧ Part sv' v' Γ₁ Γ₃ := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl <;> obtain ⟨v', rfl, h5⟩ := h4.pu
          · exact ⟨v', _, rfl, .inl rfl, h5⟩
          · exact ⟨v', _, rfl, .inr rfl, h5⟩
        have e1 : yieldss ((pt "," :: v') :: l) ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r) =
          .punct "," :: (yields v' ++ (yieldss l ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r))) := by
          simp [yieldss, yields_cons]
        rw [e1] at a2 hn
        refine (runs_eatP a2.1).bind ?_
        rintro _ s3 ⟨rfl, a3⟩
        have e3 : (yields v' ++ (yieldss l ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r))).head? ≠
            some (.punct "}") := by
          have h6 := looks_seq (S := Scoped) (fun _ _ _ => leaf_scoped) (fun _ _ _ => operator_scoped)
            (fun t _ x Γ Γ' r a b c => first_ok t a b c r) h4.roots h4.wf h4.rule.kids
            (by rcases hv with rfl | rfl <;> simp) (yieldss l ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r))
          exact first_punct h6 (by rcases hv with rfl | rfl <;> decide) (by decide) (by decide)
        refine (runs_eatP_no a3.1 e3).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine (items_loop g b l hv h4 h5 (fun u hu => hz' (pt "," :: v') (by simp) u (by simp [hu]))
          (fun us hu => hz' us (by simp [hu])) a3.1 (by simp only [List.length_append, List.length_cons] at hn ⊢; omega)).mono ?_
        rintro a s4 ⟨a4, a5, as, a6, a7, a8⟩
        refine ⟨a4, a5, .mk ds' e :: as, by rw [a6]; simp, ?_, ?_⟩
        · rw [InitItem.trees]; simp [e2]
        · rw [InitItem.trees]
          cases h7 : InitItem.trees as with
          | nil => rw [h7] at a7; cases a7
          | cons w ws => rw [h7] at a7 a8; cases a7; simpa using a8

/-- `initializer-list` (§6.7.9), a comma if there is one, and the brace. -/
theorem items_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (h : Is .initializerList t Γ Γ')
    (b : Bool) : Reads [] 24 (initItems · []) (t.yield ++ (if b then [.punct ","] else []) ++ [.punct "}"]) Γ Γ'
      (fun a => a.2 = b ∧ leftList .initializerList [pt ","] (InitItem.trees a.1) = t) := by
  intro s r n _ ha hn
  obtain ⟨ss, us, l, Γ₁, h1, h2, h3, -, h4, h5, h6, h7⟩ := h.steps rfl (by decide) (by decide)
  rw [show bases .initializerList = [[.n .designation, .n .initializer], [.n .initializer]] from rfl] at h2
  rw [h5] at ha hn
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ha hn
  refine (items_loop g b l (by simpa using h2) h3 h4 (fun u hu => by have := h6 u hu; omega)
    (fun us hu u hv => by have := h7 us hu u hv; omega) ha hn).mono ?_
  rintro a s1 ⟨a1, a2, as, a3, a4, a5⟩
  refine ⟨a1, a2, ?_⟩
  rw [a3, h1]
  cases h8 : InitItem.trees as with
  | nil => rw [h8] at a4; cases a4
  | cons w ws =>
    rw [h8] at a4 a5; cases a4
    rw [List.reverse_nil, List.nil_append, h8, leftList_rebuild, ← a5]; rfl

end safecc.Front.Parse
