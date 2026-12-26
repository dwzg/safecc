-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Declarators

/-!
# The parser reads the parameters of a function declarator
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

/-! ## What the parser finds in a syntax tree and `Scoped` in its derivation tree -/

theorem nameOf_direct {t : Tree} {ts us : List Tree} (h : t = .node .directDeclarator us) :
    nameOf (.node .directDeclarator (t :: ts)) = nameOf t := by
  subst h; rw [nameOf] <;> simp

theorem direct_root (d : DirectDecl) : ∃ us, d.tree = .node .directDeclarator us := by
  cases d <;> (rw [DirectDecl.tree.eq_def]; exact ⟨_, rfl⟩)

theorem nameLast_pointers (ps : List (List String)) (t : Tree) : nameLast (pointerOpt ps ++ [t]) = nameOf t := by
  unfold pointerOpt
  split
  · rfl
  · rfl

mutual
/-- The name that a declarator declares. -/
theorem declName_tree (d : Declarator) : nameOf d.tree = declName d := by
  cases d with
  | mk ps d => rw [Declarator.tree, nameOf, nameLast_pointers, directName_tree, declName]

theorem directName_tree (d : DirectDecl) : nameOf d.tree = directName d := by
  cases d with
  | none => rw [DirectDecl.tree, directName]; rfl
  | ident x => rw [DirectDecl.tree, directName]; rfl
  | paren d =>
    rw [DirectDecl.tree, directName, ← declName_tree d, pt]
    rw [nameOf]
  | array d q e =>
    obtain ⟨us, h⟩ := direct_root d
    rw [DirectDecl.tree.eq_def, directName, ← directName_tree d]; exact nameOf_direct h
  | func d ps v =>
    obtain ⟨us, h⟩ := direct_root d
    rw [DirectDecl.tree.eq_def, directName, ← directName_tree d]; exact nameOf_direct h
end

mutual
theorem hasName_eq (d : Declarator) : d.hasName = (declName d).isSome := by
  cases d with
  | mk ps d => rw [Declarator.hasName, declName, hasNameD_eq]

theorem hasNameD_eq (d : DirectDecl) : d.hasName = (directName d).isSome := by
  cases d with
  | none => rw [DirectDecl.hasName, directName]; rfl
  | ident x => rw [DirectDecl.hasName, directName]; rfl
  | paren d => rw [DirectDecl.hasName, directName, hasName_eq]
  | array d q e => rw [DirectDecl.hasName, directName, hasNameD_eq]
  | func d ps v => rw [DirectDecl.hasName, directName, hasNameD_eq]
end

/-! ## Identifier lists -/

/-- The identifiers of an identifier list. -/
theorem ident_items {t : Tree} {Γ Γ' : Names} (h : Is .identifierList t Γ Γ') : Γ' = Γ ∧ ∃ x xs,
    t = leftList .identifierList [pt ","] (single ((x :: xs).map idt)) ∧
    t.yield = .ident x :: xs.flatMap (fun y => [.punct ",", .ident y]) ∧
    ∀ y ∈ x :: xs, Γ.typedef y = false ∧ (y == "__func__") = false := by
  obtain ⟨ss, ts, rfl, h1, h2, h3, h4, h5, h6⟩ := h.node
  rw [show prods .identifierList = [[.t .ident], [.n .identifierList, .t (.punct ","), .t .ident]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  have h7 : (∀ x, .leaf (.ident x) ∈ ts → Γ.typedef x = false) ∧ ScopedList Γ ts Γ' := by
    cases h6 with
    | plain hp => cases hp
    | identifiers a b => exact ⟨a, b⟩
  have h8 : ∀ x, .leaf (.ident x) ∈ ts → (x == "__func__") = false := by
    intro x hx
    simp only [refused, List.any_eq_false] at h5
    simpa using h5 _ hx
  rcases h1 with rfl | rfl
  · obtain ⟨x, rfl, rfl⟩ := (Part.mk h2 h3 h4 h7.2).shape
    refine ⟨rfl, x, [], rfl, by simp [yield_node, yields_cons, yields_nil], ?_⟩
    intro y hy; cases List.mem_singleton.1 hy
    exact ⟨h7.1 _ (by simp [idt]), h8 _ (by simp [idt])⟩
  · obtain ⟨u, _, h9, y, rfl, rfl⟩ := (Part.mk h2 h3 h4 h7.2).shape
    obtain ⟨rfl, x, xs, a1, a2, a3⟩ := ident_items h9
    refine ⟨rfl, x, xs ++ [y], ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_append]
      show _ = leftList _ _ (single (idt x :: (xs.map idt ++ [idt y])))
      rw [leftList_snoc]
      rw [show idt x :: xs.map idt = (x :: xs).map idt from rfl, ← a1]; rfl
    · rw [yield_node, yields_cons, a2]; simp [yields_cons, yields_nil]
    · intro z hz
      rw [← List.cons_append] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact a3 z hz
      · cases List.mem_singleton.1 hz
        exact ⟨h7.1 _ (by simp [idt]), h8 _ (by simp [idt])⟩
termination_by sizeOf t

theorem identList_reads : ∀ (xs : List String) {x : String} {acc : List String} {Γ : Names} {s : PState}
    {r : List Token} {n : Nat}, (∀ y ∈ x :: xs, Γ.typedef y = false ∧ (y == "__func__") = false) →
    At s Γ (.ident x :: (xs.flatMap (fun y => [.punct ",", .ident y]) ++ .punct ")" :: r)) → xs.length + 1 ≤ n →
    Runs (identList n acc) s fun a s' => At s' Γ r ∧ s'.params = s.params ∧ a = acc ++ x :: xs
  | xs, x, acc, Γ, s, r, n, hx, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold identList
    refine .step (peek_eq ha) (get_bind (.no (by rw [ha.names.typedef]; exact (hx x (by simp)).1) ?_))
    refine .step (notFunc_eq (hx x (by simp)).2 s) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    cases xs with
    | nil =>
      have a2 : At s1 Γ (.punct ")" :: r) := a1.1
      refine (runs_eatP_no a2 (by simp)).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact (runs_expectP a2).bind fun _ s2 a3 => .pure ⟨a3.1, a3.2.trans a1.2, rfl⟩
    | cons y xs =>
      have a2 : At s1 Γ (.punct "," :: .ident y :: (xs.flatMap (fun y => [.punct ",", .ident y]) ++ .punct ")" :: r)) := a1.1
      refine (runs_eatP a2).bind ?_
      rintro _ s2 ⟨rfl, a3⟩
      refine (identList_reads xs (fun z hz => hx z (by simp [List.mem_cons.1 hz])) a3.1 (by simp at hn; omega)).mono ?_
      rintro _ s3 ⟨a4, a5, rfl⟩
      exact ⟨a4, a5.trans (a3.2.trans a1.2), by simp⟩

/-! ## Parameters -/

theorem param_trees (as : List Param) : Param.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [Param.trees]; rfl
  | cons e es ih => rw [Param.trees, ih]; rfl

/-- Where no direct declarator follows. -/
theorem noDirect {s : PState} {Γ : Names} {r : List Token} {n : Nat} {m : DMode} (ha : At s Γ r) (hm : m ≠ .concrete)
    (hr : next r ∉ absCont) (hn : 2 ≤ n) {Q : DirectDecl → PState → Prop} (hq : Q .none s) :
    Runs (directDecl n m) s Q := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : ∀ p, p ≠ "," → .punct p ∈ absCont → r.head? ≠ some (.punct p) := fun p a b => head_punct hr a b
  unfold directDecl
  refine .step (peek_eq ha) ?_
  split
  · rename_i x hx
    exfalso
    cases r with
    | nil => cases hx
    | cons t r =>
      cases hx
      have : next (.ident x :: r) = .name := by
        unfold next; rw [looks_cons]; simp only [reduceCtorEq, false_and, ite_false, look]; split <;> rfl
      rw [this] at hr; exact hr (by decide)
  · exact absurd ‹_› (h1 _ (by decide) (by decide))
  · refine .no (by cases m <;> first | rfl | exact absurd rfl hm) ?_
    unfold declSuffix
    refine (runs_eatP_no ha (h1 _ (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (runs_eatP_no ha (h1 _ (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure hq

/-- Where no declarator follows. -/
theorem noDeclarator {s : PState} {Γ : Names} {r : List Token} {n : Nat} {m : DMode} (ha : At s Γ r) (hm : m ≠ .concrete)
    (hr : next r ∉ absCont) (hn : 3 ≤ n) {Q : Declarator → PState → Prop} (hq : Q (.mk [] .none) s) :
    Runs (declarator n m) s Q := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold declarator
  have hps : Runs (pointers (n + 2) []) s fun a s' => a = [] ∧ s' = s := by
    unfold pointers
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨rfl, rfl⟩
  refine hps.bind ?_
  rintro _ s ⟨rfl, rfl⟩
  exact Runs.bind (Q := fun a s' => a = .none ∧ s' = s) (noDirect ha hm hr (by omega) ⟨rfl, rfl⟩)
    (by rintro _ _ ⟨rfl, rfl⟩; exact .pure hq)

/-- A declarator that is not abstract has a name. -/
theorem declarator_name {t : Tree} {x : NT} (hx : x = .declarator ∨ x = .directDeclarator) (hr : t.root (.n x) = true)
    (hw : t.wf = true) : ∃ y, nameOf t = some y := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, h1, h2, h3⟩ := wf_node hw
  have hsz : ∀ u ∈ ts, sizeOf u < sizeOf (Tree.node x ts) := fun u hu => by
    have := List.sizeOf_lt_of_mem hu; simp; omega
  rcases hx with rfl | rfl
  · rw [show prods .declarator = [[.n .pointer, .n .directDeclarator], [.n .directDeclarator]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · obtain ⟨p, _, rfl, -, a2⟩ := roots_cons h2
      obtain ⟨d, _, rfl, h4, a3⟩ := roots_cons a2
      cases roots_nil a3
      have := hsz d (by simp)
      obtain ⟨y, hy⟩ := declarator_name (.inr rfl) h4 (wfList_cons (wfList_cons h3).2).1
      exact ⟨y, hy⟩
    · obtain ⟨d, _, rfl, h4, a3⟩ := roots_cons h2
      cases roots_nil a3
      have := hsz d (by simp)
      obtain ⟨y, hy⟩ := declarator_name (.inr rfl) h4 (wfList_cons h3).1
      exact ⟨y, hy⟩
  · have h4 : ss = [.t .ident] ∨ ss = [.t (.punct "("), .n .declarator, .t (.punct ")")] ∨
        ∃ ss', ss = .n .directDeclarator :: ss' := by
      have : ∀ ss ∈ prods .directDeclarator, ss = [.t .ident] ∨ ss = [.t (.punct "("), .n .declarator, .t (.punct ")")] ∨
        ss = .n .directDeclarator :: ss.tail := by decide
      exact (this ss h1).imp id (.imp id fun h => ⟨_, h⟩)
    rcases h4 with rfl | rfl | ⟨ss', rfl⟩
    · obtain ⟨u, _, rfl, h5, a3⟩ := roots_cons h2
      cases roots_nil a3
      obtain ⟨k, rfl, hk⟩ := root_t h5
      cases k <;> simp [Term.matches] at hk
      exact ⟨_, rfl⟩
    · obtain ⟨u, _, rfl, h5, a2⟩ := roots_cons h2
      obtain ⟨k, rfl, hk⟩ := root_t h5
      obtain ⟨d, _, rfl, h6, a3⟩ := roots_cons a2
      have := hsz d (by simp)
      rw [nameOf]
      exact declarator_name (.inl rfl) h6 (wfList_cons (wfList_cons h3).2).1
    · obtain ⟨u, ts, rfl, h5, h2⟩ := roots_cons h2
      have := hsz u (by simp)
      obtain ⟨us, h6⟩ := root_n h5
      rw [nameOf_direct h6]
      exact declarator_name (.inr rfl) h5 (wfList_cons h3).1
termination_by sizeOf t

theorem abstract_noName {t : Tree} (h : t.root (.n .abstractDeclarator) = true) : nameOf t = none := by
  obtain ⟨ts, rfl⟩ := root_n h
  rw [nameOf] <;> simp

/-- One parameter: its specifiers and its declarator, and the declaration of its name. -/
theorem param_then (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N) (h : Is .parameterDeclaration t Γ Γ')
    {s : PState} {r : List Token} {n : Nat} (hr : next r ∉ absCont ++ declCont) (ha : At s Γ (t.yield ++ r))
    (hn : 32 * (t.yield ++ r).length + 21 ≤ n) {β : Type} {f : Param → P β} {Q : β → PState → Prop}
    (q : ∀ p s', p.tree = t → p.ident? = none → At s' Γ' r → Runs (f p) s' Q) :
    Runs (specs n true false [] >>= fun ss => declarator n .either >>= fun d => match declName d with
      | some x => declare x false >>= fun _ => f (.mk ss d)
      | none => f (.mk ss d)) s Q := by
  have hr1 : next r ∉ absCont := fun h => hr (List.mem_append_left _ h)
  have hr2 : next r ∉ declCont := fun h => hr (List.mem_append_right _ h)
  obtain ⟨ss, ts, rfl, h1, h2, h3, h4, h5, h6⟩ := h.node
  rw [show prods .parameterDeclaration = [[.n .declarationSpecifiers, .n .declarator],
    [.n .declarationSpecifiers, .n .abstractDeclarator], [.n .declarationSpecifiers]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  -- no identifier of an identifier list
  have hid : ∀ {ss : List Spec} {d : Declarator} {t : Tree}, Spec.list .declarationSpecifiers ss = t → t.wf = true →
      (Param.mk ss d).ident? = none := by
    intro ss d t e hw
    cases ss with
    | nil => subst e; rw [Spec.list] at hw; exact absurd hw (by decide)
    | cons => rfl
  -- the specifiers
  have sp : ∀ {u : Tree} {us : List Tree} {Γ₁ : Names} {q : List Token}, ts = u :: us → Is .declarationSpecifiers u Γ Γ₁ →
      oneType u = true → next q ∉ declCont → At s Γ (u.yield ++ q) → 32 * (u.yield ++ q).length + 21 ≤ n →
      Runs (specs n true false []) s fun a s' => At s' Γ₁ q ∧ Spec.list .declarationSpecifiers a = u := by
    intro u us Γ₁ q' e h7 h8 hq ha' hn'
    subst e
    exact g.specs (part_lt (by simp) hs) (.inl rfl) h7 h8 h5 s q' n hq ha' hn'
  have dn : ∀ {x : NT} {d : Tree} {Γ₁ Γ₂ : Names}, x = .declarator ∨ x = .abstractDeclarator → Is x d Γ₁ Γ₂ →
      next (d.yield ++ r) ∉ declCont := by
    intro x d Γ₁ Γ₂ hx h h7
    have : raw _ ∈ (Scoping.first x).map raw := List.mem_map.2 ⟨_, h.first r, rfl⟩
    rw [raw_looks] at this
    rcases hx with rfl | rfl
    · exact disj_mem (a := declCont) (b := (Scoping.first .declarator).map raw) (by decide) h7 this
    · exact disj_mem (a := declCont) (b := (Scoping.first .abstractDeclarator).map raw) (by decide) h7 this
  -- a declarator with the name `x`
  have named : ∀ {u d : Tree} {Γ₁ Γ₂ : Names} {x : String}, ts = [u, d] → Is .declarationSpecifiers u Γ Γ₁ →
      oneType u = true → Is .declarator d Γ₁ Γ₂ → nameOf d = some x →
      (Γ₁.typedef x = true → behindParen false d = false) → Γ' = Γ₂.declare x false →
      Runs (specs n true false [] >>= fun ss => declarator n .either >>= fun d => match declName d with
        | some x => declare x false >>= fun _ => f (.mk ss d)
        | none => f (.mk ss d)) s Q := by
    intro u d Γ₁ Γ₂ x e h7 h8 h9 h10 h11 e'
    subst e e'
    tokens_at ha hn
    refine (sp rfl h7 h8 (dn (.inl rfl) h9) ha (by enough_fuel)).bind fun a s1 a1 => ?_
    refine (g.conc (part_lt (by simp) hs) h9 (by decide) (fun _ y h h' => h11 (by rw [h10] at h; cases h; exact h')) s1 r n
      (fun h => hr1 (sub_mem (a := dclCont) (by decide) h)) a1.1 (by enough_fuel)).bind fun d' s2 a2 => ?_
    have h12 : declName d' = some x := by rw [← declName_tree, a2.2.1, h10]
    simp only [h12]
    refine (runs_declare a2.1 x false).bind fun _ s3 a3 => ?_
    refine q _ s3 ?_ (hid a1.2 h7.wf) a3.1
    rw [Param.tree, hasName_eq, h12, a1.2, a2.2.1]; rfl
  -- one without a name
  have unnamed : ∀ {u : Tree} {us : List Tree} {Γ₁ : Names} {a : List Spec} {d : Declarator} {s1 : PState}, ts = u :: us →
      Is .declarationSpecifiers u Γ Γ₁ → Spec.list .declarationSpecifiers a = u →
      (if d.isEmpty then [] else [d.absTree]) = us → d.hasName = false → At s1 Γ' r →
      Runs (match declName d with
        | some x => declare x false >>= fun _ => f (.mk a d)
        | none => f (.mk a d)) s1 Q := by
    intro u us Γ₁ a d s1 e h7 h8 h9 h10 a1
    have h12 : declName d = none := by rw [hasName_eq] at h10; simpa using h10
    simp only [h12]
    refine q _ _ ?_ (hid h8 h7.wf) a1
    rw [Param.tree, h10, h8, e, ← h9]; rfl
  rcases h1 with rfl | rfl | rfl
  · obtain ⟨u, _, rfl, b1, x2⟩ := roots_cons h2
    obtain ⟨d, _, rfl, b2, x3⟩ := roots_cons x2
    cases roots_nil x3
    simp only [takenList, Bool.and_eq_true] at h4
    obtain ⟨y, hy⟩ := declarator_name (.inl rfl) b2 (wfList_cons (wfList_cons h3).2).1
    cases h6 with
    | plain hp => cases hp
    | parameter c1 c2 c3 c4 c5 =>
      exact named rfl ⟨b1, (wfList_cons h3).1, h4.1, c2⟩ c1 ⟨b2, (wfList_cons (wfList_cons h3).2).1, h4.2.1, c5⟩ c3 c4 rfl
    | unnamed _ c2 => rw [c2 d (by simp)] at hy; cases hy
  · obtain ⟨u, _, rfl, b1, x2⟩ := roots_cons h2
    obtain ⟨d, _, rfl, b2, x3⟩ := roots_cons x2
    cases roots_nil x3
    simp only [takenList, Bool.and_eq_true] at h4
    have hd := abstract_noName b2
    cases h6 with
    | plain hp => cases hp
    | parameter _ _ c3 => rw [hd] at c3; cases c3
    | unnamed c1 _ c3 =>
      cases c3 with
      | cons c2 c3 =>
      cases c3 with
      | cons c4 c5 =>
      cases c5
      have b3 : Is .declarationSpecifiers u Γ _ := ⟨b1, (wfList_cons h3).1, h4.1, c2⟩
      have b4 : Is .abstractDeclarator d _ Γ' := ⟨b2, (wfList_cons (wfList_cons h3).2).1, h4.2.1, c4⟩
      tokens_at ha hn
      refine (sp rfl b3 c1 (dn (.inr rfl) b4) ha (by enough_fuel)).bind fun a s1 a1 => ?_
      refine (g.abs (part_lt (by simp) hs) b4 (by decide) s1 r n hr1 a1.1 (by enough_fuel)).bind fun d' s2 a2 => ?_
      exact unnamed rfl b3 a1.2 (by rw [a2.2.2.1, a2.2.1]; rfl) a2.2.2.2 a2.1
  · obtain ⟨u, _, rfl, b1, x3⟩ := roots_cons h2
    cases roots_nil x3
    simp only [takenList, Bool.and_eq_true] at h4
    cases h6 with
    | plain hp => cases hp
    | unnamed c1 _ c3 =>
      cases c3 with
      | cons c2 c3 =>
      cases c3
      have b3 : Is .declarationSpecifiers u Γ Γ' := ⟨b1, (wfList_cons h3).1, h4.1, c2⟩
      tokens_at ha hn
      refine (sp rfl b3 c1 hr2 ha (by enough_fuel)).bind fun a s1 a1 => ?_
      refine Runs.bind (Q := fun d s' => d = .mk [] .none ∧ s' = s1) (noDeclarator a1.1 (by decide) hr1 (by omega) ⟨rfl, rfl⟩) ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact unnamed (d := .mk [] .none) rfl b3 a1.2 rfl (by rw [hasName_eq, declName, directName]; rfl) a1.1

/-- What follows a parameter. -/
theorem next_params (is : List Tree) (v : Bool) (r : List Token) :
    next (sepYield [","] is ++ ((if v then [.punct ",", .punct "..."] else []) ++ .punct ")" :: r)) ∉ absCont ++ declCont := by
  have h4 : ∀ q, next (.punct "," :: q) ∉ absCont ++ declCont := fun q => by
    rcases next_comma q with e | e <;> rw [e] <;> decide
  cases is with
  | cons j is => rw [sepYield_cons]; exact h4 _
  | nil =>
    cases v with
    | false => show next (.punct ")" :: r) ∉ _; ends_here
    | true => exact h4 _

theorem params_loop (g : Good N) (v : Bool) : ∀ (is : List Tree) {i : Tree} {acc : List Param} {Γ Γ' : Names}
    {s : PState} {r : List Token} {n : Nat}, Items .parameterDeclaration (i :: is) Γ Γ' → (∀ u ∈ i :: is, sizeOf u < N) →
    At s Γ (i.yield ++ (sepYield [","] is ++ ((if v then [.punct ",", .punct "..."] else []) ++ .punct ")" :: r))) →
    32 * (i.yield ++ (sepYield [","] is ++ ((if v then [Token.punct ",", .punct "..."] else []) ++ .punct ")" :: r))).length +
      22 ≤ n → Runs (params n acc) s fun a s' => At s' Γ' r ∧ a.2 = v ∧
        ∃ as, a.1 = acc ++ as ∧ Param.trees as = i :: is ∧ ∀ p ∈ as, p.ident? = none
  | is, i, acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    unfold params
    refine param_then g (hz i (by simp)) h1 (next_params is v r) ha (Nat.le_of_succ_le_succ hn) (f := fun p => do
      if ← eatP "," then
        if ← eatP "..." then
          expectP ")"
          return (acc ++ [p], true)
        else params n (acc ++ [p])
      else
        expectP ")"
        return (acc ++ [p], false)) fun p s1 e e' a1 => ?_
    cases is with
    | nil =>
      cases h2
      cases v with
      | false =>
        have a3 : At s1 _ (.punct ")" :: r) := a1
        refine (runs_eatP_no a3 (by simp)).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact (runs_expectP a3).bind fun _ s3 a4 => .pure ⟨a4.1, rfl, [p], rfl, by rw [param_trees]; simp [e], by simp [e']⟩
      | true =>
        have a3 : At s1 _ (.punct "," :: .punct "..." :: .punct ")" :: r) := a1
        refine (runs_eatP a3).bind ?_
        rintro _ s3 ⟨rfl, a4⟩
        refine (runs_eatP a4.1).bind ?_
        rintro _ s4 ⟨rfl, a5⟩
        exact (runs_expectP a5.1).bind fun _ s5 a6 => .pure ⟨a6.1, rfl, [p], rfl, by rw [param_trees]; simp [e], by simp [e']⟩
    | cons j is =>
      rw [sepYield_cons] at a1 hn
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.length_append,
        List.length_cons] at a1 hn
      refine (runs_eatP a1).bind ?_
      rintro _ s3 ⟨rfl, a3⟩
      obtain ⟨_, h3, -⟩ := h2.inv
      refine (runs_eatP_no a3.1 (first_punct (h3.first _) (by decide) (by decide) (by decide))).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine (params_loop g v is h2 (fun u hu => hz u (by simp [List.mem_cons.1 hu])) a3.1
        (by enough_fuel)).mono ?_
      rintro a s4 ⟨a4, a5, as, a6, a7, a8⟩
      refine ⟨a4, a5, p :: as, by rw [a6]; simp, by rw [param_trees] at a7 ⊢; simp [a7, e], ?_⟩
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact e'
      · exact a8 q hq

end safecc.Front.Parse
