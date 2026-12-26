-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Statements

/-!
# The parser reads function definitions and translation units
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

/-! ## The identifier list of a function definition -/

mutual
theorem name_noParams (d : DirectDecl) (h : isJustName d = true) : directParams d = [] := by
  cases d with
  | none => rw [directParams]
  | ident x => rw [directParams]
  | paren d => rw [isJustName] at h; rw [directParams]; exact nameD_noParams d h
  | array d q e => rw [isJustName] at h; cases h
  | func d ps v => rw [isJustName] at h; cases h

theorem nameD_noParams (d : Declarator) (h : isJustNameD d = true) : declParams d = [] := by
  cases d with
  | mk ps d =>
    cases ps with
    | nil => rw [isJustNameD] at h; rw [declParams]; exact name_noParams d h
    | cons p ps => rw [isJustNameD] at h; cases h
end

theorem leftList_node (x : NT) (sep : List Tree) (l : List (List Tree)) : ∃ us, leftList x sep l = .node x us := by
  cases l with
  | nil => exact ⟨_, rfl⟩
  | cons i is =>
    unfold leftList
    have go : ∀ (is : List (List Tree)) (t : Tree), (∃ us, t = .node x us) →
        ∃ us, is.foldl (fun acc i => .node x (acc :: sep ++ i)) t = .node x us := by
      intro is
      induction is with
      | nil => intro t h; exact h
      | cons j is ih => intro t _; exact ih _ ⟨_, rfl⟩
    exact go is _ ⟨_, rfl⟩

theorem hasIdents_other {t : Tree} {us : List Tree} (h : t = .node .directDeclarator us) (p : String) (ts : List Tree)
    (hp : p ≠ "(") : hasIdents (.node .directDeclarator (t :: pt p :: ts)) = hasIdents t := by
  subst h
  conv => lhs; unfold hasIdents
  split
  · rename_i e; cases e
  · rename_i e; cases e
  · rename_i e; simp only [Tree.node.injEq, List.cons.injEq, pt, Tree.leaf.injEq, Token.punct.injEq] at e
    exact absurd e.2.2.1 hp
  · rename_i e; cases e
  · rename_i e; cases e; rfl
  · rename_i h e
    cases e; exact (h _ _ rfl rfl).elim

theorem hasIdentsLast_pointers (ps : List (List String)) (t : Tree) : hasIdentsLast (pointerOpt ps ++ [t]) = hasIdents t := by
  unfold pointerOpt
  split <;> rfl

mutual
/-- The parser finds the identifier list where `taken` does. -/
theorem hasIdents_direct (d : DirectDecl) : hasIdents d.tree = (identList? (directParams d)).isSome := by
  cases d with
  | none => rw [DirectDecl.tree, directParams]; rfl
  | ident x => rw [DirectDecl.tree, directParams]; rfl
  | paren d =>
    rw [DirectDecl.tree, directParams, ← hasIdents_decl d, pt]
    obtain ⟨us, h⟩ : ∃ us, d.tree = .node .declarator us := by cases d; rw [Declarator.tree]; exact ⟨_, rfl⟩
    rw [h]; rfl
  | array d q e =>
    obtain ⟨us, h⟩ := direct_root d
    rw [DirectDecl.tree.eq_def, directParams, ← hasIdents_direct d]
    exact hasIdents_other h _ _ (by simp)
  | func d ps v =>
    obtain ⟨us, h⟩ := direct_root d
    have ih := hasIdents_direct d
    have h1 := isName_tree d
    rw [directParams, DirectDecl.tree.eq_def]
    rw [h] at ih h1
    simp only [h]
    have h2 : ∀ {m : Tree}, (∀ vs, m ≠ .node .identifierList vs) →
        hasIdents (.node .directDeclarator (.node .directDeclarator us :: pt "(" :: [m] ++ [pt ")"])) =
          hasIdents (.node .directDeclarator us) := by
      intro m hm
      show hasIdents (.node .directDeclarator [_, pt "(", m, pt ")"]) = _
      rw [hasIdents] <;> simp_all [pt]
    have h3 : ∀ {vs : List Tree}, hasIdents (.node .directDeclarator (.node .directDeclarator us :: pt "(" ::
        [.node .identifierList vs] ++ [pt ")"])) = (isJustName d || hasIdents (.node .directDeclarator us)) := by
      intro vs
      show hasIdents (.node .directDeclarator [_, .leaf (.punct "("), .node .identifierList vs, pt ")"]) = _
      rw [hasIdents, h1]
    have h4 : hasIdents (.node .directDeclarator (.node .directDeclarator us :: pt "(" :: [] ++ [pt ")"])) =
        hasIdents (.node .directDeclarator us) := by
      show hasIdents (.node .directDeclarator [_, pt "(", pt ")"]) = _
      rw [hasIdents] <;> simp [pt]
    -- of a name, there is none so far
    have h5 : isJustName d = true → hasIdents (.node .directDeclarator us) = false := by
      intro hj; rw [ih, name_noParams d hj]; rfl
    cases he : ps.isEmpty with
    | true =>
      have : ps = [] := by simpa using he
      subst this
      rw [ite_eq_left rfl, h4]
      split
      · rename_i hj; rw [h5 hj]; rfl
      · exact ih
    | false =>
      rw [ite_eq_right (by simp)]
      cases hi : identList? ps with
      | some ids =>
        obtain ⟨vs, e⟩ := leftList_node .identifierList [pt ","] (single (ids.map idt))
        simp only [e]
        rw [h3]
        split
        · rename_i hj; rw [hj, hi]; rfl
        · rename_i hj; rw [Bool.eq_false_iff.2 hj, Bool.false_or]; exact ih
      | none =>
        simp only []
        rw [h2 (by intro vs h; rw [Param.list] at h; cases h)]
        split
        · rename_i hj; rw [h5 hj, hi]; rfl
        · exact ih

theorem hasIdents_decl (d : Declarator) : hasIdents d.tree = (identList? (declParams d)).isSome := by
  cases d with
  | mk ps d => rw [Declarator.tree, hasIdents, hasIdentsLast_pointers, declParams, hasIdents_direct]
end

/-! ## Function definitions (§6.9.1) -/

theorem typedef_declare {Γ : Names} {x y : String} (h : (Γ.declare x false).typedef y = true) : Γ.typedef y = true := by
  have go : ∀ (s : Scope) (Γ : Names), Names.typedef (((x, false) :: s) :: Γ) y = true → Names.typedef (s :: Γ) y = true := by
    intro s Γ h
    rw [typedef_cons, List.lookup_cons] at h
    rw [typedef_cons]
    split at h
    · cases h
    · exact h
  cases Γ with
  | nil =>
    have := go [] [] h
    rw [typedef_cons] at this; exact this
  | cons s Γ => exact go s Γ h

theorem name_noIdents : ∀ (t : Tree), isName t = true → hasIdents t = false
  | .leaf _, h => by cases h
  | .node x ts, h => by
    unfold isName at h
    split at h
    · cases h
    · rename_i d e; cases e
      exact name_noIdents d h
    · rename_i e; cases e; rfl
    · rename_i k d r e; cases e
      have := name_noIdents d h
      rw [hasIdents]
      · exact this
      · intro _ _ _ h; cases h
    · cases h
termination_by t => sizeOf t

/-- A function with an identifier list has no parameter type list whose scope goes on in its body. -/
theorem ident_params (t : Tree) {Γ : Names} {ps : Scope} (h : Params Γ t ps) (hi : hasIdents t = true) : ps = [] := by
  cases h with
  | leaf => rfl
  | @here _ _ d _ _ _ h1 _ =>
    exfalso
    have := name_noIdents _ h1
    cases d with
    | leaf => cases h1
    | node y us =>
      unfold hasIdents at hi
      split at hi <;> simp_all
  | none => rfl
  | @outer _ _ d ts h1 h2 h3 =>
    cases d with
    | leaf => cases h3; rfl
    | node y us =>
      refine ident_params _ h3 ?_
      unfold hasIdents at hi
      split at hi <;> simp_all
  | @paren _ _ d r h =>
    refine ident_params d h ?_
    rw [hasIdents] at hi
    · exact hi
    · intro _ _ _ h; cases h
  | @declarator _ _ d h => exact ident_params d h (by rw [hasIdents] at hi; exact hi)
  | @pointer _ _ p d h => exact ident_params d h (by rw [hasIdents] at hi; exact hi)
termination_by sizeOf t

theorem declNext_ok (s : PState) : ∃ b, declNext s = .ok (b, s) := by
  have h1 : ∃ a, isK "_Static_assert" s = .ok (a, s) := ⟨_, rfl⟩
  have h2 : ∃ a, peekAt 1 s = .ok (a, s) := ⟨_, rfl⟩
  have h3 : ∃ a, typeAt 0 s = .ok (a, s) := ⟨_, rfl⟩
  obtain ⟨a, h1⟩ := h1
  obtain ⟨b, h2⟩ := h2
  obtain ⟨c, h3⟩ := h3
  show ∃ b, (isK "_Static_assert" >>= fun a => if a = true then pure true else peekAt 1 >>= fun b =>
    if (b == some (.punct ":")) = true then pure false else typeAt 0) s = .ok (b, s)
  rw [bind_eq h1]
  cases a with
  | true => exact ⟨true, rfl⟩
  | false =>
    show ∃ b, (peekAt 1 >>= fun b => if (b == some (.punct ":")) = true then pure false else typeAt 0) s = .ok (b, s)
    rw [bind_eq h2]
    split
    · exact ⟨false, rfl⟩
    · exact ⟨c, h3⟩

/-- The declarations of the parameters before the body (§6.9.1p6). -/
theorem krDecls_loop : ∀ (is : List Tree) {acc : List Decl} {Γ Γ' : Names} {s : PState} {r : List Token} {n : Nat},
    Items .declaration is Γ Γ' → At s Γ (sepYield [] is ++ .punct "{" :: r) →
    32 * (sepYield [] is ++ Token.punct "{" :: r).length + 22 ≤ n →
    Runs (krDecls n acc) s fun a s' => At s' Γ' (.punct "{" :: r) ∧ ∃ as, a = acc ++ as ∧ as.map Decl.tree = is
  | [], acc, Γ, Γ', s, r, n, hi, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hi
    have ha : At s Γ (.punct "{" :: r) := ha
    unfold krDecls
    refine .step (isP_eq ha "{") ?_
    exact .pure ⟨ha, [], by simp, rfl⟩
  | i :: is, acc, Γ, Γ', s, r, n, hi, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc] at ha hn
    have h0 := h1.first (sepYield [] is ++ .punct "{" :: r)
    have hpos : 1 ≤ i.yield.length := by
      cases h : i.yield with
      | nil => have := h1.first []; rw [h] at this; exact absurd this (none_first _)
      | cons => simp
    unfold krDecls
    refine .step (isP_eq ha "{") ?_
    rw [show ((i.yield ++ (sepYield [] is ++ .punct "{" :: r)).head? == some (.punct "{")) = false by
      rw [beq_eq_false_iff_ne]; exact first_punct h0 (by decide) (by decide) (by decide)]
    refine .step (declNext_yes h1 ha) ?_
    refine (decl_reads h1 ha (n := n) (by omega)).bind fun d s1 a1 => ?_
    refine (krDecls_loop is h2 a1.1 (by simp only [List.length_append] at hn ⊢; omega)).mono ?_
    rintro _ s2 ⟨a2, as, rfl, a3⟩
    exact ⟨a2, d :: as, by simp, by simp [a3, a1.2]⟩

/-- `external-declaration` (§6.9). -/
theorem external_reads {t : Tree} {Γ Γ' : Names} (h : Is .externalDeclaration t Γ Γ') {s : PState} {r : List Token} {n : Nat}
    (ha : At s Γ (t.yield ++ r)) (hn : 32 * (t.yield ++ r).length + 24 ≤ n) :
    Runs (external n) s fun d s' => At s' Γ' r ∧ d.tree = t := by
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  rw [show prods .externalDeclaration = [[.n .functionDefinition], [.n .declaration]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  unfold external
  obtain ⟨l, hl⟩ := line_eq s
  refine .step hl ?_
  rcases h1 with rfl | rfl
  · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
    obtain ⟨ss, ts, rfl, h4, h5, h6, h7, h8, h9⟩ := h3.node
    rw [yield_node, yields_cons, yields_nil, List.append_nil, yield_node] at ha hn
    cases h9 with
    | plain hp => cases hp
    | @function _ Γ₁ Γ₂ Γ₃ ps sp d x body c1 c2 c3 c4 c5 c6 =>
    -- the specifiers, the declarator, the declarations of the parameters and the block
    have x1 : ∃ rs, ss = .n .declarationSpecifiers :: .n .declarator :: rs ∧
        (rs = [.n .declarationList, .n .compoundStatement] ∨ rs = [.n .compoundStatement]) := by
      have : ∀ ss ∈ prods .functionDefinition, ss = [.n .declarationSpecifiers, .n .declarator, .n .declarationList, .n .compoundStatement] ∨
        ss = [.n .declarationSpecifiers, .n .declarator, .n .compoundStatement] := by decide
      rcases this ss h4 with rfl | rfl
      · exact ⟨_, rfl, .inl rfl⟩
      · exact ⟨_, rfl, .inr rfl⟩
    obtain ⟨rs, rfl, hrs⟩ := x1
    simp only [Tree.roots, Bool.and_eq_true] at h5
    have w1 := wfList_cons h6
    have w2 := wfList_cons w1.2
    simp only [takenList, Bool.and_eq_true] at h7
    have i1 : Is .declarationSpecifiers sp Γ Γ₁ := ⟨h5.1, w1.1, h7.1, c2⟩
    have i2 : Is .declarator d Γ₁ Γ₂ := ⟨h5.2.1, w2.1, h7.2.1, c3⟩
    have i3 : Part rs body (ps :: Γ₂.declare x false) Γ₃ := ⟨h5.2.2, w2.2, h7.2.2, c6⟩
    have hr0 : badRestrict sp = false ∧ (rs = [.n .declarationList, .n .compoundStatement] → hasIdents d = true) := by
      rcases hrs with rfl | rfl
      · obtain ⟨a, _, _, b, _, _, rfl, -⟩ := i3.shape
        simp only [refused, Bool.or_eq_false_iff, Bool.not_eq_false'] at h8
        exact ⟨h8.1, fun _ => h8.2⟩
      · obtain ⟨b, _, _, rfl, -⟩ := i3.shape
        exact ⟨h8, fun h => by cases h⟩
    -- the block, behind the declarations
    obtain ⟨ds, b, bs, Γ₄, e1, i4, i5, e2⟩ : ∃ ds b bs Γ₄, body = (if ds.isEmpty then [] else
        [leftList .declarationList [] (single ds)]) ++ [b] ∧ Items .declaration ds (ps :: Γ₂.declare x false) Γ₄ ∧
          Is .compoundStatement b Γ₄ Γ₃ ∧ (b = .node .compoundStatement bs ∧ yields body = sepYield [] ds ++ b.yield ∧
            (ds ≠ [] → hasIdents d = true)) := by
      rcases hrs with rfl | rfl
      · obtain ⟨a, Γ₄, i6, b, _, i5, rfl, rfl⟩ := i3.shape
        obtain ⟨i, is, e, d1, d2, -⟩ := i6.items [] (y := .declaration) (by decide) rfl (by decide) (by decide)
        obtain ⟨bs, rfl⟩ := root_n i5.root
        exact ⟨i :: is, _, bs, Γ₄, by rw [e]; rfl, d1, i5, rfl, by
          rw [yields_cons, d2, yields_cons, yields_nil, sepYield_cons]; simp, fun _ => hr0.2 rfl⟩
      · obtain ⟨b, _, i5, rfl, rfl⟩ := i3.shape
        obtain ⟨bs, rfl⟩ := root_n i5.root
        exact ⟨[], _, bs, _, rfl, .nil, i5, rfl, by rw [yields_cons, yields_nil]; simp [sepYield], fun h => absurd rfl h⟩
    obtain ⟨rfl, e2, e3⟩ := e2
    obtain ⟨ss', _, e4, j1, j2, j3, j4, -, j5⟩ := i5.node
    cases e4
    cases j5 with
    | plain hp => cases hp
    | @compound _ Γ₅ _ j5 =>
    obtain ⟨q, e5, j6⟩ := block_reads (stmts _) rfl (Nat.lt_succ_self _) j1 ⟨j2, j3, j4, j5⟩
    have hhead := i1.first (yields (d :: body) ++ r)
    rw [yields_cons, yields_cons, e2, e5] at ha hn
    simp only [List.append_assoc, List.cons_append, List.length_append, List.length_cons] at ha hn
    rw [yields_cons, e2, e5] at hhead
    simp only [List.append_assoc, List.cons_append] at hhead
    refine .step (isK_eq ha _) ?_
    rw [show ((sp.yield ++ (d.yield ++ (sepYield [] ds ++ .punct "{" :: (q ++ r)))).head? == some (.kw "_Static_assert")) =
      false by rw [beq_eq_false_iff_ne]; exact first_kw hhead (by decide)]
    obtain ⟨k1, k2⟩ := next_declarator (.inl rfl) (i2.first (sepYield [] ds ++ .punct "{" :: (q ++ r)))
    refine ((good _).specs (Nat.lt_succ_self _) (.inl rfl) i1 c1 hr0.1 s _ n k1 ha (by enough_fuel)).bind fun sps s1 a1 => ?_
    refine (runs_eatP_no a1.1 k2).bind ?_
    rintro _ s1 ⟨rfl, rfl⟩
    refine modify_bind ?_
    -- what follows the declarator begins a declaration, or the block
    have hnx : next (sepYield [] ds ++ .punct "{" :: (q ++ r)) ∉ dclCont := by
      cases i4 with
      | nil => show next (.punct "{" :: _) ∉ _; rw [next_punct (by decide)]; decide
      | @cons _ ts _ _ _ i6 _ =>
        rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc]
        intro h
        have : raw _ ∈ (Scoping.first .declaration).map raw := List.mem_map.2 ⟨_, i6.first (sepYield [] ts ++ .punct "{" :: (q ++ r)), rfl⟩
        rw [raw_looks] at this
        exact disj_mem (a := dclCont) (b := (Scoping.first .declaration).map raw) (by decide) h this
    refine ((good _).conc (Nat.lt_succ_self _) i2 (by decide) (by intro h; cases h) _ _ n hnx (a1.1.params [])
      (by enough_fuel)).bind ?_
    rintro d' s2 ⟨a2, a3, a4⟩
    refine get_bind ?_
    have hp : s2.params = ps := (PStep.params (d := d') (by rw [a3]; exact a4) |>.unique (by rw [a3]; exact c5))
    have hid : (identList? (declParams d')).isSome = hasIdents d := by rw [← hasIdents_decl, a3]
    have hx : declName d' = some x := by rw [← declName_tree, a3, c4]
    -- it is a function definition
    have hcond : Runs (isP "{" >>= fun a => declNext >>= fun b => pure (a || ((identList? (declParams d')).isSome && b))) s2
        fun c s' => c = true ∧ s' = s2 := by
      refine .step (isP_eq a2 "{") ?_
      cases i4 with
      | nil =>
        obtain ⟨b, hb⟩ := declNext_ok s2
        refine .step hb (.pure ⟨?_, rfl⟩)
        show ((some (Token.punct "{") == some (.punct "{")) || _) = true
        simp
      | cons i6 _ =>
        rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc] at a2
        have hps : ps = [] := ident_params d c5 (e3 (by simp))
        refine .step (declNext_yes' i6 (fun y hy => ?_) a2) (.pure ⟨?_, rfl⟩)
        · rw [hps, typedef_cons] at hy
          exact typedef_declare hy
        · rw [hid, e3 (by simp)]; simp
    obtain ⟨c, s2', hc1, rfl, rfl⟩ := hcond
    have key : ∀ {β : Type} {f : Bool → Bool → P β} {R : β → PState → Prop}, (∀ a b,
        (a || ((identList? (declParams d')).isSome && b)) = true → Runs (f a b) s2' R) →
        Runs (isP "{" >>= fun a => declNext >>= fun b => f a b) s2' R := by
      intro β f R k
      obtain ⟨b, hb⟩ := declNext_ok s2'
      refine .step (isP_eq a2 "{") (.step hb (k _ _ ?_))
      rw [bind_eq (isP_eq a2 "{"), bind_eq hb] at hc1
      exact (Prod.mk.inj (Except.ok.inj hc1)).1
    refine key fun a b hab => ?_
    rw [ite_eq_left hab]
    simp only [hx]
    refine (runs_declare a2 x false).bind fun _ s3 a5 => ?_
    refine Runs.bind (Q := fun k s' => At s' (Γ₂.declare x false) r ∧ k.1.map Decl.tree = ds ∧
      BlockItem.block k.2 = .node .compoundStatement bs) ?_ ?_
    · rw [hp]
      refine runs_inScope (q := ps) a5.1 fun s4 a6 _ => ?_
      refine Runs.bind (Q := fun k s' => At s' Γ₃ (.punct "{" :: (q ++ r)) ∧ k.map Decl.tree = ds) ?_ ?_
      · split
        · refine (krDecls_loop ds (acc := []) i4 a6 (by enough_fuel)).mono ?_
          rintro k s5 ⟨a7, as, e, a8⟩
          obtain rfl : k = as := e
          exact ⟨a7, a8⟩
        · rename_i ho
          have : ds = [] := by
            rcases Classical.em (ds = []) with h | h
            · exact h
            · rw [hid, e3 h] at ho; exact absurd rfl ho
          subst this
          cases i4
          exact .pure ⟨a6, rfl⟩
      · rintro kr s5 ⟨a7, a8⟩
        refine (runs_expectP a7).bind fun _ s6 a9 => ?_
        refine Runs.bind (Q := fun b s' => At s' Γ₃ r ∧ BlockItem.block b = .node .compoundStatement bs) ?_ ?_
        · refine runs_inScope (q := []) a9.1 fun s7 a10 _ => ?_
          exact (j6 s7 r n a10 (by enough_fuel)).mono fun b s8 a11 => ⟨_, _, a11.1, fun s9 a12 _ => ⟨a12, a11.2⟩⟩
        · intro body s7 a10
          exact .pure ⟨_, _, a10.1, fun s8 a11 _ => ⟨a11, a8, a10.2⟩⟩
    · rintro ⟨kr, body⟩ s4 ⟨a6, a7, a8⟩
      refine .pure ⟨a6, ?_⟩
      show ExtDecl.tree (.fn l sps d' kr body) = _
      rw [ExtDecl.tree, a1.2, a3, a8, e1, ← a7]
      cases kr <;> rfl
  · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
    rw [yield_node, yields_cons, yields_nil, List.append_nil] at ha hn
    rcases decl_parts h3 with ⟨v, rfl, h4⟩ | ⟨v, Γ₁, h4, h5, h6, h7⟩
    · have h5 := h4.first r
      have h6 : (((Tree.node .declaration [v]).yield ++ r).head? == some (.kw "_Static_assert")) = true := by
        obtain ⟨ss, ts, rfl, h7, h8, -⟩ := h4.parts rfl (by decide) (by decide)
        cases List.mem_singleton.1 (show ss ∈ [[.t (.kw "_Static_assert"), .t (.punct "("), .n .constantExpression,
          .t (.punct ","), .t .string, .t (.punct ")"), .t (.punct ";")]] from h7)
        obtain ⟨us, rfl, -⟩ := h8.key
        simp [yield_node, yields_cons, yields_nil]
      refine .step (isK_eq ha _) ?_
      rw [h6]
      exact (decl_reads h3 ha (n := n) (by omega)).bind fun d s1 a1 => .pure ⟨a1.1, by rw [ExtDecl.tree, a1.2]⟩
    · have hk : ∀ {q}, u.yield ++ r = v.yield ++ q → ((u.yield ++ r).head? == some (.kw "_Static_assert")) = false := by
        intro q e
        rw [e, beq_eq_false_iff_ne]; exact first_kw (h4.first q) (by decide)
      refine .step (isK_eq ha _) ?_
      rcases h7 with ⟨rfl, rfl⟩ | ⟨l, rfl, h7⟩
      · have e : (Tree.node .declaration [v, pt ";"]).yield ++ r = v.yield ++ .punct ";" :: r := by
          simp [yield_node, yields_cons, yields_nil]
        rw [hk e]
        rw [e] at ha hn
        refine ((good _).specs (Nat.lt_succ_self _) (.inl rfl) h4 h5 h6 s _ n (by ends_here) ha (by enough_fuel)).bind
          fun a s1 a1 => ?_
        refine (runs_eatP a1.1).bind ?_
        rintro _ s2 ⟨rfl, a2⟩
        exact .pure ⟨a2.1, by rw [ExtDecl.tree, Decl.tree, a1.2]; rfl⟩
      · have e : (Tree.node .declaration [v, l, pt ";"]).yield ++ r = v.yield ++ (l.yield ++ .punct ";" :: r) := by
          simp [yield_node, yields_cons, yields_nil]
        rw [hk e]
        rw [e] at ha hn
        simp only [List.length_append, List.length_cons] at hn
        have h8 : looks Γ₁ (l.yield ++ .punct ";" :: r) ∈ Scoping.first .initDeclaratorList :=
          first_inits l h7.root h7.wf h7.rule _
        obtain ⟨h9, h10⟩ := next_declarator (.inr rfl) h8
        refine ((good _).specs (Nat.lt_succ_self _) (.inl rfl) h4 h5 h6 s _ n h9 ha (by enough_fuel)).bind
          fun a s1 a1 => ?_
        refine (runs_eatP_no a1.1 h10).bind ?_
        rintro _ s1 ⟨rfl, rfl⟩
        refine modify_bind ?_
        refine (inits_reads h7 (a1.1.params []) (by enough_fuel)).bind ?_
        rintro d s2 ⟨⟨Γ₂, p, q, a2, hp⟩, a3⟩
        refine get_bind ?_
        -- it is no function definition
        have hp1 : ∀ p ∈ ["=", ",", ";"], p ≠ "{" ∧ typeNext Γ₂ (.punct p :: q) = false := by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
        obtain ⟨hp2, hp3⟩ := hp1 p hp
        have hd : declNext s2 = .ok (false, s2) := by
          rw [declNext_eq a2 (by simp)]
          split
          · rfl
          · rw [typeAt0_eq a2 (by simp), hp3]
        refine .step (isP_eq a2 "{") (.step hd (.no ?_ ?_))
        · simpa using hp2
        rw [typedef_eq a1.2]
        refine a3.bind ?_
        rintro as s3 ⟨a4, a5, a6⟩
        exact .pure ⟨a4, by rw [ExtDecl.tree, Decl.tree, a1.2, a5, a6]; rfl⟩

/-- `translation-unit` (§6.9), behind the declarations `acc`. -/
theorem units_loop (n : Nat) : ∀ (is : List Tree) {acc : List ExtDecl} {Γ Γ' : Names} {s : PState} {k : Nat},
    Items .externalDeclaration is Γ Γ' → At s Γ (sepYield [] is) → 32 * (sepYield [] is).length + 24 ≤ n →
    is.length + 1 ≤ k → (acc ≠ [] ∨ is ≠ []) → Runs (transUnit k n acc) s fun a _ => a.map (·.tree) =
      acc.reverse.map (·.tree) ++ is
  | [], acc, Γ, Γ', s, k, hi, ha, hn, hk, hne => by
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have ha : At s Γ [] := ha
    unfold transUnit
    refine .step (peek_eq ha) ?_
    have : acc.isEmpty = false := by
      cases acc with
      | nil => simp at hne
      | cons => rfl
    show Runs (if acc.isEmpty = true then _ else _) s _
    rw [this]
    exact .pure (by simp)
  | i :: is, acc, Γ, Γ', s, k, hi, ha, hn, hk, hne => by
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    rw [sepYield_cons, List.map_nil, List.nil_append] at ha hn
    unfold transUnit
    refine .step (peek_eq ha) ?_
    have h0 := h1.first (sepYield [] is)
    have : (i.yield ++ sepYield [] is).head?.isNone = false := by
      cases h : i.yield ++ sepYield [] is with
      | nil => rw [h] at h0; exact absurd h0 (none_first _)
      | cons => rfl
    rw [this]
    refine (external_reads h1 ha hn).bind fun d s1 a1 => ?_
    refine (units_loop n is h2 a1.1 (by simp only [List.length_append] at hn; omega) (by simp at hk; omega) (.inl (by simp))).mono ?_
    intro a s2 a2
    rw [a2]; simp [a1.2]

end safecc.Front.Parse
