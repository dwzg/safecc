-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Abstract

/-!
# The parser reads declarations
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

/-! ## `typedef` among the specifiers -/

theorem specs_list (x : NT) : ∀ ss : List Spec, Scoping.specs (Spec.list x ss) = ss.map (·.tree)
  | [] => by rw [Spec.list]; rfl
  | [s] => by rw [Spec.list]; rfl
  | s :: s' :: ss => by
    rw [Spec.list, Scoping.specs, specs_list x (s' :: ss)]
    · rfl
    · simp

theorem typedef_eq {ss : List Spec} {t : Tree} (h : Spec.list .declarationSpecifiers ss = t) :
    isTypedefDecl ss = hasTypedef t := by
  subst h
  unfold isTypedefDecl hasTypedef
  rw [specs_list, List.any_map]
  congr 1
  funext a
  cases a with
  | storage k =>
    rw [Function.comp, Spec.tree]
    by_cases h : k = "typedef"
    · subst h; rfl
    · split
      · rename_i e; cases e; exact absurd rfl h
      · split
        · rename_i e; cases e; exact absurd rfl h
        · rfl
  | _ => rw [Function.comp, Spec.tree]

/-! ## Declarators with initializers (§6.7) -/

/-- `t` is a tree of a declarator with its initializer, or of a list of them, that is meant and taken. -/
structure IsInit (td : Bool) (x : NT) (t : Tree) (Γ Γ' : Names) : Prop where
  root : t.root (.n x) = true
  wf : t.wf = true
  taken : taken t = true
  rule : Inits td Γ t Γ'

inductive InitItems (td : Bool) : List Tree → Names → Names → Prop
  | nil {Γ : Names} : InitItems td [] Γ Γ
  | cons {t : Tree} {ts : List Tree} {Γ Γ₁ Γ' : Names} : IsInit td .initDeclarator t Γ Γ₁ → InitItems td ts Γ₁ Γ' →
      InitItems td (t :: ts) Γ Γ'

theorem InitItems.snoc {td : Bool} {t : Tree} {ts : List Tree} {Γ Γ₁ Γ' : Names} (h : InitItems td ts Γ Γ₁)
    (ht : IsInit td .initDeclarator t Γ₁ Γ') : InitItems td (ts ++ [t]) Γ Γ' := by
  induction h with
  | nil => exact .cons ht .nil
  | cons h1 _ ih => exact .cons h1 (ih ht)

theorem init_items (n : Nat) {td : Bool} {t : Tree} {Γ Γ' : Names} (hn : sizeOf t ≤ n)
    (h : IsInit td .initDeclaratorList t Γ Γ') :
    ∃ i is, t = leftList .initDeclaratorList [pt ","] (single (i :: is)) ∧ InitItems td (i :: is) Γ Γ' ∧
      t.yield = i.yield ++ sepYield [","] is := by
  induction n generalizing t Γ' with
  | zero => cases t <;> simp at hn
  | succ n ih =>
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨ts, rfl⟩ := root_n h1
  obtain ⟨ss, a1, a2, a3⟩ := wf_node h2
  simp only [Scoping.taken, Bool.and_eq_true] at h3
  cases h4 with
  | list h4 =>
  rw [show prods .initDeclaratorList = [[.n .initDeclarator], [.n .initDeclaratorList, .t (.punct ","), .n .initDeclarator]]
    from rfl] at a1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at a1
  rcases a1 with rfl | rfl
  · obtain ⟨u, _, rfl, b1, b2⟩ := roots_cons a2
    cases roots_nil b2
    simp only [takenList, Bool.and_eq_true] at h3
    cases h4 with
    | cons c1 c2 =>
    cases c2
    exact ⟨u, [], rfl, .cons ⟨b1, (wfList_cons a3).1, h3.2.1, c1⟩ .nil, by simp [yield_node, yields_cons, yields_nil, sepYield]⟩
  · obtain ⟨u, _, rfl, b1, b2⟩ := roots_cons a2
    obtain ⟨_, _, rfl, b3, b4⟩ := roots_cons b2
    obtain ⟨k, rfl, hk⟩ := root_t b3
    cases k <;> simp [Term.matches] at hk
    subst hk
    obtain ⟨v, _, rfl, b5, b6⟩ := roots_cons b4
    cases roots_nil b6
    simp only [takenList, Bool.and_eq_true] at h3
    cases h4 with
    | cons c1 c2 =>
    cases c2 with
    | cons c3 c4 =>
    cases c3
    cases c4 with
    | cons c5 c6 =>
    cases c6
    have := wfList_cons a3
    have hz : sizeOf u < sizeOf (Tree.node .initDeclaratorList [u, .leaf (.punct ","), v]) := by
      simp only [Tree.node.sizeOf_spec, List.cons.sizeOf_spec]; omega
    obtain ⟨i, is, e, d1, d2⟩ := ih (by omega) ⟨b1, this.1, h3.2.1, c1⟩
    refine ⟨i, is ++ [v], ?_, d1.snoc ⟨b5, (wfList_cons (wfList_cons this.2).2).1, h3.2.2.2.1, c5⟩, ?_⟩
    · rw [leftList_snoc, ← e]; rfl
    · rw [yield_node, yields_cons, d2]; simp [yields_cons, yields_nil, sepYield, yield_leaf]

theorem IsInit.items {td : Bool} {t : Tree} {Γ Γ' : Names} (h : IsInit td .initDeclaratorList t Γ Γ') :
    ∃ i is, t = leftList .initDeclaratorList [pt ","] (single (i :: is)) ∧ InitItems td (i :: is) Γ Γ' ∧
      t.yield = i.yield ++ sepYield [","] is := init_items _ (Nat.le_refl _) h

theorem next_semi (is : List Tree) (r : List Token) {C : List Look} (h1 : .punct "," ∉ C) (h2 : .commaEnd ∉ C)
    (h3 : .punct ";" ∉ C) : next (sepYield [","] is ++ .punct ";" :: r) ∉ C := by
  cases is with
  | nil => show next (.punct ";" :: r) ∉ C; rw [next_punct (by decide)]; exact h3
  | cons j is =>
    rw [sepYield_cons]
    rcases next_comma (j.yield ++ sepYield [","] is ++ .punct ";" :: r) with e | e
    · exact fun h => h1 (e ▸ h)
    · exact fun h => h2 (e ▸ h)

theorem init_inv {td : Bool} {u : Tree} {us : List Tree} {Γ Γ' : Names} (h : Inits td Γ (.node .initDeclarator (u :: us)) Γ') :
    ∃ Γ₁ x, Scoped Γ u Γ₁ ∧ nameOf u = some x ∧ ScopedList (Γ₁.declare x td) us Γ' := by
  cases h with | declarator h1 h2 h3 => exact ⟨_, _, h1, h2, h3⟩

/-- The declarators of a declaration, behind the first declarator `d`. -/
theorem inits_loop {td : Bool} : ∀ (is : List Tree) {i : Tree} {acc : List InitDeclarator} {Γ Γ' : Names} {s : PState}
    {r : List Token} {n : Nat} {d : Declarator} {u : Tree} {us : List Tree} {Γ₁ Γ₂ : Names},
    i = .node .initDeclarator (u :: us) → IsInit td .initDeclarator i Γ Γ₂ → InitItems td is Γ₂ Γ' → d.tree = u →
    Scoped Γ u Γ₁ → At s Γ₁ (yields us ++ (sepYield [","] is ++ .punct ";" :: r)) →
    32 * (yields us ++ (sepYield [","] is ++ Token.punct ";" :: r)).length + 21 ≤ n →
    Runs (initDeclarators n td d acc) s fun a s' => At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ as.map (·.tree) = i :: is
  | is, i, acc, Γ, Γ', s, r, n, d, u, us, Γ₁, Γ₂, hi, h1, h2, hd, hu, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hi
    obtain ⟨b1, b2, b3, b4⟩ := h1
    obtain ⟨ss, a1, a2, a3⟩ := wf_node b2
    simp only [Scoping.taken, takenList, Bool.and_eq_true] at b3
    obtain ⟨Γ₁', x, c1, c2, c3⟩ := init_inv b4
    cases hu.unique c1
    have hx : declName d = some x := by rw [← declName_tree, hd, c2]
    -- the rest, behind an item
    have rest : ∀ {v : Option Init} {s1 : PState}, (InitDeclarator.tree { d := d, init := v }) = .node .initDeclarator (u :: us) →
        At s1 Γ₂ (sepYield [","] is ++ .punct ";" :: r) → 32 * (sepYield [","] is ++ Token.punct ";" :: r).length + 21 ≤ n + 1 →
        Runs (do
          let acc := acc ++ [{ d := d, init := v }]
          if ← eatP "," then
            let d' ← declarator n .concrete
            initDeclarators n td d' acc
          else
            expectP ";"
            return acc) s1 fun a s' => At s' Γ' r ∧ ∃ as, a = acc ++ as ∧
              as.map (·.tree) = .node .initDeclarator (u :: us) :: is := by
      intro v s1 e a1 hn
      cases is with
      | nil =>
        cases h2
        have a1 : At s1 _ (.punct ";" :: r) := a1
        refine (runs_eatP_no a1 (by simp)).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact (runs_expectP a1).bind fun _ s2 a2 => .pure ⟨a2.1, [_], rfl, by simp [e]⟩
      | cons j is =>
        rw [sepYield_cons] at a1 hn
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.length_append,
          List.length_cons] at a1 hn
        refine (runs_eatP a1).bind ?_
        rintro _ s2 ⟨rfl, a2⟩
        cases h2 with
        | cons h3 h4 =>
        obtain ⟨us', e'⟩ := root_n h3.root
        obtain ⟨ss', x1, x2, x3⟩ := wf_node (e' ▸ h3.wf)
        obtain ⟨u', vs, rfl, x4⟩ : ∃ u' vs, us' = u' :: vs ∧ u'.root (.n .declarator) = true := by
          have : ∀ ss ∈ prods .initDeclarator, ss = .n .declarator :: ss.tail := by decide
          rw [this ss' x1] at x2
          obtain ⟨u', vs, h, h', -⟩ := roots_cons x2
          exact ⟨u', vs, h, h'⟩
        have x5 : taken u' = true := by
          have := h3.taken; rw [e'] at this
          simp only [Scoping.taken, takenList, Bool.and_eq_true] at this; exact this.2.1
        have x6 : ∃ Γ₃, Scoped Γ₂ u' Γ₃ := by
          have := h3.rule; rw [e'] at this
          obtain ⟨_, _, h, -⟩ := init_inv this; exact ⟨_, h⟩
        obtain ⟨Γ₃, x6⟩ := x6
        have x7 : Is .declarator u' Γ₂ Γ₃ := ⟨x4, (wfList_cons x3).1, x5, x6⟩
        rw [e', yield_node, yields_cons] at a2 hn
        simp only [List.append_assoc, List.length_append] at a2 hn
        have hnx : next (yields vs ++ (sepYield [","] is ++ .punct ";" :: r)) ∉ dclCont := by
          rw [show prods .initDeclarator = [[.n .declarator], [.n .declarator, .t (.punct "="), .n .initializer]] from rfl] at x1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at x1
          rcases x1 with rfl | rfl
          · obtain ⟨_, _, e1, -, x8⟩ := roots_cons x2
            cases e1; cases roots_nil x8
            exact next_semi is r (by decide) (by decide) (by decide)
          · obtain ⟨_, _, e1, -, x8⟩ := roots_cons x2
            cases e1
            obtain ⟨_, _, rfl, x9, -⟩ := roots_cons x8
            obtain ⟨k, rfl, hk⟩ := root_t x9
            cases k <;> simp [Term.matches] at hk
            subst hk
            rw [yields_cons, yield_leaf]
            show next (.punct "=" :: _) ∉ _
            rw [next_punct (by decide)]; decide
        refine ((good _).conc (Nat.lt_succ_self _) x7 (by decide) (by intro h; cases h) _ _ n hnx a2.1
          (by simp only [List.length_append, List.length_cons]; omega)).bind ?_
        rintro d' s3 ⟨a3, a4, -⟩
        refine (inits_loop is (acc := acc ++ [_]) e' h3 h4 a4 x6 a3 (by simp only [List.length_append, List.length_cons]; omega)).mono ?_
        rintro _ s4 ⟨a5, as, rfl, a6⟩
        exact ⟨a5, { d := d, init := v } :: as, by simp, by simp [a6, e]⟩
    unfold initDeclarators
    simp only [hx]
    refine (runs_declare ha x td).bind fun _ s1 a4 => ?_
    rw [show prods .initDeclarator = [[.n .declarator], [.n .declarator, .t (.punct "="), .n .initializer]] from rfl] at a1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a1
    rcases a1 with rfl | rfl
    · obtain ⟨_, _, e1, -, x8⟩ := roots_cons a2
      cases e1; cases roots_nil x8
      cases c3
      have a5 : At s1 _ (sepYield [","] is ++ .punct ";" :: r) := a4.1
      refine Runs.bind (Q := fun v s' => v = none ∧ s' = s1) ?_ ?_
      · refine (runs_eatP_no a5 (head_punct (C := [.punct "="]) (next_semi is r (by decide) (by decide) (by decide)) (by decide)
          (by decide))).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact .pure ⟨rfl, rfl⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact rest (by rw [InitDeclarator.tree, hd]) a5 (by simpa [yields_nil] using hn)
    · obtain ⟨_, _, e1, -, x8⟩ := roots_cons a2
      cases e1
      obtain ⟨w, _, x9, e2, rfl⟩ : ∃ w Γ₃, Is .initializer w (Γ₁.declare x td) Γ₃ ∧ us = [pt "=", w] ∧ Γ₂ = Γ₃ := by
        obtain ⟨w, Γ₃, h, e, e'⟩ := (Part.mk x8 (wfList_cons a3).2 b3.2.2 c3).shape
        exact ⟨w, Γ₃, h, e, e'⟩
      subst e2
      rw [yields_cons, yields_cons, yields_nil, yield_pt] at a4 hn
      simp only [List.cons_append, List.nil_append, List.append_nil, List.length_cons, List.length_append] at a4 hn
      refine Runs.bind (Q := fun v s' => ∃ v', v = some v' ∧ v'.tree = w ∧ At s' Γ₂ (sepYield [","] is ++ .punct ";" :: r)) ?_ ?_
      · refine (runs_eatP a4.1).bind ?_
        rintro _ s2 ⟨rfl, a5⟩
        refine (init_reads (good _) (Nat.lt_succ_self _) x9 s2 _ n (next_semi is r (by decide) (by decide) (by decide)) a5.1
          (by enough_fuel)).bind fun v' s3 a6 => .pure ⟨v', rfl, a6.2, a6.1⟩
      rintro _ s3 ⟨v', rfl, a6, a7⟩
      refine rest ?_ a7 (by enough_fuel)
      show Tree.node .initDeclarator [d.tree, pt "=", v'.tree] = _
      rw [hd, a6]

/-- The specifiers of a declaration, and what is behind them, from the rule for it. -/
theorem decl_parts {t : Tree} {Γ Γ' : Names} (h : Is .declaration t Γ Γ') :
    (∃ u, t = .node .declaration [u] ∧ Is .staticAssertDeclaration u Γ Γ') ∨
    ∃ u Γ₁, Is .declarationSpecifiers u Γ Γ₁ ∧ oneType u = true ∧ badRestrict u = false ∧
      (t = .node .declaration [u, pt ";"] ∧ Γ' = Γ₁ ∨
        ∃ l, t = .node .declaration [u, l, pt ";"] ∧ IsInit (hasTypedef u) .initDeclaratorList l Γ₁ Γ') := by
  obtain ⟨ss, ts, rfl, h1, h2, h3, h4, h5, h6⟩ := h.node
  rw [show prods .declaration = [[.n .declarationSpecifiers, .n .initDeclaratorList, .t (.punct ";")],
    [.n .declarationSpecifiers, .t (.punct ";")], [.n .staticAssertDeclaration]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl
  · obtain ⟨u, _, rfl, b1, b2⟩ := roots_cons h2
    obtain ⟨l, _, rfl, b3, b4⟩ := roots_cons b2
    obtain ⟨_, _, rfl, b5, b6⟩ := roots_cons b4
    cases roots_nil b6
    obtain ⟨k, rfl, hk⟩ := root_t b5
    cases k <;> simp [Term.matches] at hk
    subst hk
    simp only [takenList, Bool.and_eq_true] at h4
    cases h6 with
    | plain hp => obtain ⟨us, rfl⟩ := root_n b1; exact absurd hp (by simp [plain])
    | declaration c1 c2 c3 =>
      cases c3 with
      | cons c4 c5 =>
      cases c5 with
      | cons c6 c7 =>
      cases c6; cases c7
      exact .inr ⟨u, _, ⟨b1, (wfList_cons h3).1, h4.1, c2⟩, c1, h5, .inr ⟨l, rfl, b3, (wfList_cons (wfList_cons h3).2).1, h4.2.1, c4⟩⟩
  · obtain ⟨u, _, rfl, b1, b2⟩ := roots_cons h2
    obtain ⟨_, _, rfl, b5, b6⟩ := roots_cons b2
    cases roots_nil b6
    obtain ⟨k, rfl, hk⟩ := root_t b5
    cases k <;> simp [Term.matches] at hk
    subst hk
    simp only [takenList, Bool.and_eq_true] at h4
    cases h6 with
    | plain hp => obtain ⟨us, rfl⟩ := root_n b1; exact absurd hp (by simp [plain])
    | declaration c1 c2 c3 =>
      cases c3 with
      | cons c4 c5 =>
      cases c4; cases c5
      exact .inr ⟨u, _, ⟨b1, (wfList_cons h3).1, h4.1, c2⟩, c1, h5, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨u, _, rfl, b1, b2⟩ := roots_cons h2
    cases roots_nil b2
    simp only [takenList, Bool.and_eq_true] at h4
    refine .inl ⟨u, rfl, b1, (wfList_cons h3).1, h4.1, ?_⟩
    cases h6 with
    | plain _ h => cases h with | cons h h' => cases h'; exact h
    | declaration c1 => obtain ⟨us, rfl⟩ := root_n b1; rw [assert_noType h3] at c1; cases c1

/-- What follows the specifiers of a declaration or of a function definition. -/
theorem next_declarator {x : NT} (hx : x = .declarator ∨ x = .initDeclaratorList) {l : List Token} {Γ : Names}
    (h : looks Γ l ∈ Scoping.first x) : next l ∉ declCont ∧ l.head? ≠ some (.punct ";") := by
  have h1 : raw _ ∈ (Scoping.first x).map raw := List.mem_map.2 ⟨_, h, rfl⟩
  rw [raw_looks] at h1
  rcases hx with rfl | rfl
  · exact ⟨fun h7 => disj_mem (a := declCont) (b := (Scoping.first .declarator).map raw) (by decide) h7 h1,
      first_punct h (by decide) (by decide) (by decide)⟩
  · exact ⟨fun h7 => disj_mem (a := declCont) (b := (Scoping.first .initDeclaratorList).map raw) (by decide) h7 h1,
      first_punct h (by decide) (by decide) (by decide)⟩

/-- The declarators of a declaration, from the first one, and the semicolon. -/
theorem inits_reads {td : Bool} {l : Tree} {Γ Γ' : Names} (h : IsInit td .initDeclaratorList l Γ Γ') {s : PState}
    {r : List Token} {n : Nat} (ha : At s Γ (l.yield ++ .punct ";" :: r))
    (hn : 32 * (l.yield ++ Token.punct ";" :: r).length + 21 ≤ n) :
    Runs (declarator n .concrete) s fun d s1 => (∃ Γ₁ p q, At s1 Γ₁ (.punct p :: q) ∧ p ∈ ["=", ",", ";"]) ∧
      Runs (initDeclarators n td d []) s1 fun a s' => At s' Γ' r ∧ a.isEmpty = false ∧ leftList .initDeclaratorList [pt ","] (single (a.map (·.tree))) = l := by
  obtain ⟨i, is, rfl, h1, h2⟩ := h.items
  cases h1 with
  | cons h3 h4 =>
  obtain ⟨us', e'⟩ := root_n h3.root
  obtain ⟨ss', x1, x2, x3⟩ := wf_node (e' ▸ h3.wf)
  have x0 : ∀ ss ∈ prods .initDeclarator, ss = [.n .declarator] ∨ ss = [.n .declarator, .t (.punct "="), .n .initializer] := by
    decide
  obtain ⟨u, vs, rfl, x4, x8⟩ : ∃ u vs, us' = u :: vs ∧ u.root (.n .declarator) = true ∧
      (vs = [] ∨ ∃ v, vs = [pt "=", v]) := by
    rcases x0 ss' x1 with rfl | rfl
    · obtain ⟨u, _, e, a, b⟩ := roots_cons x2
      cases roots_nil b; exact ⟨u, [], e, a, .inl rfl⟩
    · obtain ⟨u, _, e, a, b⟩ := roots_cons x2
      obtain ⟨_, _, rfl, c, d⟩ := roots_cons b
      obtain ⟨v, _, rfl, _, f⟩ := roots_cons d
      cases roots_nil f
      obtain ⟨k, rfl, hk⟩ := root_t c
      cases k <;> simp [Term.matches] at hk
      subst hk
      exact ⟨u, _, e, a, .inr ⟨v, rfl⟩⟩
  have x5 : taken u = true := by
    have := h3.taken; rw [e'] at this
    simp only [Scoping.taken, takenList, Bool.and_eq_true] at this; exact this.2.1
  obtain ⟨Γ₃, x, x6, -, -⟩ := init_inv (e' ▸ h3.rule)
  have x7 : Is .declarator u Γ Γ₃ := ⟨x4, (wfList_cons x3).1, x5, x6⟩
  rw [h2, e', yield_node, yields_cons] at ha hn
  simp only [List.append_assoc] at ha hn
  have hnx : next (yields vs ++ (sepYield [","] is ++ .punct ";" :: r)) ∉ dclCont := by
    rcases x8 with rfl | ⟨v, rfl⟩
    · exact next_semi is r (by decide) (by decide) (by decide)
    · rw [yields_cons, yield_pt]
      show next (.punct "=" :: _) ∉ _
      rw [next_punct (by decide)]; decide
  refine ((good _).conc (Nat.lt_succ_self _) x7 (by decide) (by intro h; cases h) s _ n hnx ha (by omega)).mono ?_
  rintro d s3 ⟨a3, a4, -⟩
  refine ⟨?_, ?_⟩
  · rcases x8 with rfl | ⟨v, rfl⟩
    · cases is with
      | nil => exact ⟨_, ";", _, a3, by simp⟩
      | cons j is => exact ⟨_, ",", _, by simpa [yields_nil, sepYield_cons] using a3, by simp⟩
    · exact ⟨_, "=", _, by simpa [yields_cons] using a3, by simp⟩
  refine (inits_loop is (acc := []) e' h3 h4 a4 x6 a3 (by simp only [List.length_append] at hn ⊢; omega)).mono ?_
  rintro a s4 ⟨a5, as, e, a6⟩
  obtain rfl : a = as := e
  refine ⟨a5, ?_, by rw [a6]⟩
  cases a with
  | nil => cases a6
  | cons => rfl

/-- `declaration` (§6.7). -/
theorem decl_reads {t : Tree} {Γ Γ' : Names} (h : Is .declaration t Γ Γ') {s : PState} {r : List Token} {n : Nat}
    (ha : At s Γ (t.yield ++ r)) (hn : 32 * (t.yield ++ r).length + 21 ≤ n) :
    Runs (declaration n) s fun d s' => At s' Γ' r ∧ d.tree = t := by
  have hf := h.first r
  unfold declaration
  rcases decl_parts h with ⟨u, rfl, h1⟩ | ⟨u, Γ₁, h1, h2, h3, h4⟩
  · rw [yield_node, yields_cons, yields_nil, List.append_nil] at ha hn
    refine (assert_reads (good _) (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) h1 (n := n) ha (by omega)).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine a1.bind ?_
    rintro ⟨e, m⟩ s2 ⟨a2, a3⟩
    exact .pure ⟨a2, by rw [Decl.tree, ← a3]; first | done | rfl⟩
  · have hk : (t.yield ++ r).head? ≠ some (.kw "_Static_assert") := by
      rcases h4 with ⟨rfl, -⟩ | ⟨l, rfl, -⟩ <;> rw [yield_node, yields_cons, List.append_assoc] <;>
        exact first_kw (h1.first _) (by decide)
    refine (runs_eatK_no ha hk).bind ?_
    rintro _ s ⟨rfl, rfl⟩
    rcases h4 with ⟨rfl, rfl⟩ | ⟨l, rfl, h4⟩
    · tokens_at ha hn
      refine ((good _).specs (Nat.lt_succ_self _) (.inl rfl) h1 h2 h3 s _ n (by ends_here) ha (by enough_fuel)).bind
        fun a s1 a1 => ?_
      refine (runs_eatP a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      exact .pure ⟨a2.1, by rw [Decl.tree, a1.2]; rfl⟩
    · tokens_at ha hn
      obtain ⟨i, is, _, h5, h6⟩ := h4.items
      have h7 : looks Γ₁ (l.yield ++ .punct ";" :: r) ∈ Scoping.first .initDeclaratorList :=
        first_inits l h4.root h4.wf h4.rule _
      obtain ⟨h8, h9⟩ := next_declarator (.inr rfl) h7
      refine ((good _).specs (Nat.lt_succ_self _) (.inl rfl) h1 h2 h3 s _ n h8 ha (by enough_fuel)).bind
        fun a s1 a1 => ?_
      refine (runs_eatP_no a1.1 h9).bind ?_
      rintro _ s1 ⟨rfl, rfl⟩
      refine (inits_reads h4 a1.1 (by enough_fuel)).bind fun d s2 ⟨_, a2⟩ => ?_
      rw [typedef_eq a1.2]
      refine a2.bind ?_
      rintro as s3 ⟨a3, a4, a5⟩
      exact .pure ⟨a3, by rw [Decl.tree, a1.2, a4, a5]; rfl⟩

/-! ## Whether a declaration begins -/

/-- The second token of specifiers, or of what follows a single one, is no colon. -/
theorem specs_second {t : Tree} {Γ Γ' : Names} (h : Is .declarationSpecifiers t Γ Γ') {q : List Token}
    (hq : q.head? ≠ some (.punct ":")) : (t.yield ++ q)[1]? ≠ some (.punct ":") := by
  obtain ⟨ss, ts, rfl, h1, h2, h3⟩ := h.parts rfl (by decide) (by decide)
  obtain ⟨y, hy, hss, -⟩ := specs_prods (.inl rfl) h1
  -- a specifier: its second token, if it has one
  have one : ∀ {u : Tree} {Γ₁ : Names}, Is y u Γ Γ₁ → (∃ k, u.yield = [k]) ∨ ∃ k k' q, u.yield = k :: k' :: q ∧
      k' ≠ .punct ":" := by
    intro u Γ₁ h
    have hy : y = .storageClassSpecifier ∨ y = .typeSpecifier ∨ y = .typeQualifier ∨ y = .functionSpecifier ∨
      y = .alignmentSpecifier := by revert hy; cases y <;> decide
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
      obtain ⟨k, rfl⟩ : ∃ k, ss = [.t (.kw k)] := by
        have : ∀ ss ∈ prods .storageClassSpecifier, ∃ k ∈ storageKws, ss = [.t (.kw k)] := by decide
        obtain ⟨k, -, e⟩ := this ss h1; exact ⟨k, e⟩
      obtain ⟨rfl, -⟩ := h2.shape
      exact .inl ⟨_, by simp [yield_node, yields_cons, yields_nil]; rfl⟩
    · obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
      have h4 : (∃ k ∈ primKws, ss = [.t (.kw k)]) ∨ ss = [.n .atomicTypeSpecifier] ∨ ss = [.n .structOrUnionSpecifier] ∨
          ss = [.n .enumSpecifier] ∨ ss = [.n .typedefName] := by
        have : ∀ ss ∈ prods .typeSpecifier, (∃ k ∈ primKws, ss = [.t (.kw k)]) ∨ ss = [.n .atomicTypeSpecifier] ∨
          ss = [.n .structOrUnionSpecifier] ∨ ss = [.n .enumSpecifier] ∨ ss = [.n .typedefName] := by decide
        exact this ss h1
      rcases h4 with ⟨k, -, rfl⟩ | rfl | rfl | rfl | rfl
      · obtain ⟨rfl, -⟩ := h2.shape
        exact .inl ⟨_, by simp [yield_node, yields_cons, yields_nil]; rfl⟩
      · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
        obtain ⟨_, _, rfl, -, -, h6⟩ := h5.parts rfl (by decide) (by decide)
        cases h6
      · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
        obtain ⟨ss, ts, rfl, h6, h7, -⟩ := h5.parts rfl (by decide) (by decide)
        rw [show prods .structOrUnionSpecifier = [[.n .structOrUnion, .t .ident, .t (.punct "{"), .n .structDeclarationList,
          .t (.punct "}")], [.n .structOrUnion, .t (.punct "{"), .n .structDeclarationList, .t (.punct "}")],
          [.n .structOrUnion, .t .ident]] from rfl] at h6
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
        have key : ∀ {k : Tree} {Γ₀ : Names}, Is .structOrUnion k Γ Γ₀ → ∃ k', k.yield = [k'] := by
          intro k Γ₀ h
          obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
          rw [show prods .structOrUnion = [[.t (.kw "struct")], [.t (.kw "union")]] from rfl] at h1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> obtain ⟨rfl, -⟩ := h2.shape <;>
            exact ⟨_, by simp [yield_node, yields_cons, yields_nil]; rfl⟩
        rcases h6 with rfl | rfl | rfl
        · obtain ⟨k, _, h8, x, l, _, _, rfl, -⟩ := h7.shape
          obtain ⟨k', e⟩ := key h8
          exact .inr ⟨k', .ident x, _, by simp only [yield_node, yields_cons, yields_nil, e, yield_idt, List.append_nil,
            List.cons_append, List.nil_append]; rfl, by simp⟩
        · obtain ⟨k, _, h8, l, _, _, rfl, -⟩ := h7.shape
          obtain ⟨k', e⟩ := key h8
          exact .inr ⟨k', .punct "{", _, by simp only [yield_node, yields_cons, yields_nil, e, yield_pt, List.append_nil,
            List.cons_append, List.nil_append]; rfl, by simp⟩
        · obtain ⟨k, _, h8, x, rfl, -⟩ := h7.shape
          obtain ⟨k', e⟩ := key h8
          exact .inr ⟨k', .ident x, [], by simp [yield_node, yields_cons, yields_nil, e], by simp⟩
      · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
        obtain ⟨ss, ts, rfl, h6, h7, -⟩ := h5.parts rfl (by decide) (by decide)
        have h8 : ∃ ss', ss = .t (.kw "enum") :: .t .ident :: ss' ∨ ss = .t (.kw "enum") :: .t (.punct "{") :: ss' := by
          have : ∀ ss ∈ prods .enumSpecifier, ss = .t (.kw "enum") :: .t .ident :: ss.tail.tail ∨
            ss = .t (.kw "enum") :: .t (.punct "{") :: ss.tail.tail := by decide
          exact ⟨_, this ss h6⟩
        obtain ⟨ss', rfl | rfl⟩ := h8
        · obtain ⟨_, rfl, h9⟩ := h7.key
          obtain ⟨x, _, rfl, -⟩ := h9.id
          exact .inr ⟨.kw "enum", .ident x, _, by simp only [yield_node, yields_cons, yields_nil, yield_kw, yield_idt,
            List.append_nil, List.cons_append, List.nil_append]; rfl, by simp⟩
        · obtain ⟨_, rfl, h9⟩ := h7.key
          obtain ⟨_, rfl, -⟩ := h9.pu
          exact .inr ⟨.kw "enum", .punct "{", _, by simp only [yield_node, yields_cons, yields_nil, yield_kw, yield_pt,
            List.append_nil, List.cons_append, List.nil_append]; rfl, by simp⟩
      · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
        obtain ⟨_, us, rfl, h6, h7, -⟩ := h5.parts rfl (by decide) (by decide)
        cases List.mem_singleton.1 h6
        obtain ⟨x, rfl, rfl⟩ := h7.shape
        exact .inl ⟨.ident x, by simp [yield_node, yields_cons, yields_nil]⟩
    · rcases (qual_cases h).2 with ⟨k, -, rfl⟩ | ⟨x, rfl⟩
      · exact .inl ⟨.kw k, by simp [yield_node, yields_cons, yields_nil]⟩
      · exact .inr ⟨.kw "__counted_by", .punct "(", [.ident x, .punct ")"],
          by simp [yield_node, yields_cons, yields_nil], by simp⟩
    · obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
      obtain ⟨k, rfl⟩ : ∃ k, ss = [.t (.kw k)] := by
        have : ∀ ss ∈ prods .functionSpecifier, ∃ k ∈ funcKws, ss = [.t (.kw k)] := by decide
        obtain ⟨k, -, e⟩ := this ss h1; exact ⟨k, e⟩
      obtain ⟨rfl, -⟩ := h2.shape
      exact .inl ⟨.kw k, by simp [yield_node, yields_cons, yields_nil]⟩
    · obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
      have h8 : ∃ ss', ss = .t (.kw "_Alignas") :: .t (.punct "(") :: ss' := by
        have : ∀ ss ∈ prods .alignmentSpecifier, ss = .t (.kw "_Alignas") :: .t (.punct "(") :: ss.tail.tail := by decide
        exact ⟨_, this ss h1⟩
      obtain ⟨ss', rfl⟩ := h8
      obtain ⟨_, rfl, h9⟩ := h2.key
      obtain ⟨_, rfl, -⟩ := h9.pu
      exact .inr ⟨.kw "_Alignas", .punct "(", _, by
        simp only [yield_node, yields_cons, yield_kw, yield_pt, List.cons_append, List.nil_append]; rfl, by simp⟩
  -- with what is behind it
  have two : ∀ {u : Tree} {Γ₁ : Names} {q : List Token}, Is y u Γ Γ₁ → q.head? ≠ some (.punct ":") →
      (u.yield ++ q)[1]? ≠ some (.punct ":") := by
    intro u Γ₁ q h hq
    rcases one h with ⟨k, e⟩ | ⟨k, k', q', e, hk⟩
    · rw [e]; simpa [List.head?_eq_getElem?] using hq
    · rw [e]; simpa using hk
  rcases hss with rfl | rfl
  · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
    rw [yield_node, yields_cons, yields_nil, List.append_nil]
    exact two h4 hq
  · obtain ⟨u, _, h4, v, _, h5, rfl, rfl⟩ := h2.shape
    rw [yield_node, yields_cons, yields_cons, yields_nil, List.append_nil, List.append_assoc]
    exact two h4 (first_punct (h5.first q) (by decide) (by decide) (by decide))

theorem declNext_eq {s : PState} {Γ : Names} {r : List Token} (ha : At s Γ r) (h1 : r.head? ≠ some (.kw "_Static_assert")) :
    declNext s = if r[1]? = some (.punct ":") then .ok (false, s) else typeAt 0 s := by
  show (isK "_Static_assert" >>= fun a => if a = true then pure true else peekAt 1 >>= fun b =>
    if (b == some (.punct ":")) = true then pure false else typeAt 0) s = _
  rw [bind_eq (isK_eq ha _), show (r.head? == some (.kw "_Static_assert")) = false by simpa using h1]
  show (peekAt 1 >>= fun b => if (b == some (.punct ":")) = true then pure false else typeAt 0) s = _
  rw [bind_eq (peekAt_eq ha 1)]
  by_cases h : r[1]? = some (.punct ":")
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

theorem typeNext_mono {Γ Δ : Names} (h : ∀ x, Δ.typedef x = true → Γ.typedef x = true) {r : List Token}
    (ht : typeNext Δ r = true) : typeNext Γ r = true := by
  cases r with
  | nil => exact ht
  | cons t r =>
    cases t with
    | ident x =>
      simp only [typeNext, look] at ht ⊢
      split at ht
      · rw [h x ‹_›]; rfl
      · cases ht
    | _ => exact ht

/-- A declaration begins here. The names that are visible may have more typedef names than those that it is
read with, as before the name of a function is declared. -/
theorem declNext_yes' {t : Tree} {Γ Δ Γ' : Names} (h : Is .declaration t Δ Γ')
    (hd : ∀ x, Δ.typedef x = true → Γ.typedef x = true) {s : PState} {r : List Token}
    (ha : At s Γ (t.yield ++ r)) : declNext s = .ok (true, s) := by
  have go : ∀ {u : Tree} {Γ₁ : Names} {q : List Token}, Is .declarationSpecifiers u Δ Γ₁ → At s Γ (u.yield ++ q) →
      q.head? ≠ some (.punct ":") → declNext s = .ok (true, s) := by
    intro u Γ₁ q h ha hq
    have h1 := h.first q
    rw [declNext_eq ha (first_kw h1 (by decide)), ite_eq_right (specs_second h hq),
      typeAt0_eq ha (specs_counted (.inr rfl) h q), typeNext_mono hd (typeNext_of h1 (by decide) (by decide))]
  rcases decl_parts h with ⟨u, rfl, h1⟩ | ⟨u, Γ₁, h1, h2, h3, h4⟩
  · obtain ⟨ss, ts, rfl, h2, h3, -⟩ := h1.parts rfl (by decide) (by decide)
    cases List.mem_singleton.1 (show ss ∈ [[.t (.kw "_Static_assert"), .t (.punct "("), .n .constantExpression,
      .t (.punct ","), .t .string, .t (.punct ")"), .t (.punct ";")]] from h2)
    obtain ⟨us, rfl, -⟩ := h3.key
    rw [yield_node, yields_cons, yields_nil, List.append_nil, yield_node, yields_cons, yield_kw] at ha
    show (isK "_Static_assert" >>= fun a => if a = true then pure true else _) s = _
    rw [bind_eq (isK_eq ha _)]; rfl
  · rcases h4 with ⟨rfl, rfl⟩ | ⟨l, rfl, h4⟩
    · rw [yield_node, yields_cons, List.append_assoc] at ha
      exact go h1 ha (by simp [yields_cons])
    · rw [yield_node, yields_cons, yields_cons, List.append_assoc, List.append_assoc] at ha
      exact go h1 ha (first_punct (first_inits l h4.root h4.wf h4.rule _) (by decide) (by decide) (by decide))

/-- A declaration begins here. -/
theorem declNext_yes {t : Tree} {Γ Γ' : Names} (h : Is .declaration t Γ Γ') {s : PState} {r : List Token}
    (ha : At s Γ (t.yield ++ r)) : declNext s = .ok (true, s) := declNext_yes' h (fun _ h => h) ha

end safecc.Front.Parse
