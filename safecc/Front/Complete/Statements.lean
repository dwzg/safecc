-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Declarations
import safecc.Front.Scope.Labels

/-!
# The parser reads statements
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

/-- `Shape` for the parts of a selection or iteration statement (`Scoping.Parts`): a substatement is in a scope
of its own. -/
def PShape : List Sym → (List Tree → Names → Prop) → Names → Prop
  | [], k, Γ => k [] Γ
  | .t (.punct p) :: ss, k, Γ => PShape ss (fun ts => k (pt p :: ts)) Γ
  | .t (.kw p) :: ss, k, Γ => PShape ss (fun ts => k (kw p :: ts)) Γ
  | .t c :: ss, k, Γ => ∃ t, c.matches t = true ∧ PShape ss (fun ts => k (.leaf t :: ts)) Γ
  | .n .statement :: ss, k, Γ => ∃ t Γ₁, Is .statement t ([] :: Γ) Γ₁ ∧ PShape ss (fun ts => k (t :: ts)) Γ
  | .n x :: ss, k, Γ => ∃ t Γ₁, Is x t Γ Γ₁ ∧ PShape ss (fun ts => k (t :: ts)) Γ₁

theorem isStmt_leaf (t : Token) : isStmt (.leaf t) = false := rfl

theorem isStmt_node {x : NT} {us : List Tree} (h : isStmt (.node x us) = true) : x = .statement := by
  unfold isStmt at h
  split at h
  · rename_i e; cases e; rfl
  · cases h

theorem parts_shape {Γ' : Names} {k : List Tree → Names → Prop} : ∀ {ss : List Sym} {ts : List Tree} {Γ : Names},
    Tree.roots ss ts = true → Tree.wfList ts = true → takenList ts = true → Parts Γ ts Γ' → k ts Γ' → PShape ss k Γ := by
  intro ss
  induction ss generalizing k with
  | nil => intro ts Γ h1 h2 h3 h hk; cases roots_nil h1; cases h; exact hk
  | cons a ss ih =>
    intro ts Γ h1 h2 h3 h hk
    obtain ⟨t, ts, rfl, a1, a2⟩ := roots_cons h1
    obtain ⟨b1, b2⟩ := wfList_cons h2
    simp only [takenList, Bool.and_eq_true] at h3
    -- a token
    have tok : ∀ {c : Term}, a = .t c → ∃ k', t = .leaf k' ∧ c.matches k' = true ∧ Parts Γ ts Γ' := by
      rintro c rfl
      obtain ⟨k', rfl, hk'⟩ := root_t a1
      cases h with
      | block h => cases h
      | part _ h h' => cases h; exact ⟨k', rfl, hk', h'⟩
    unfold PShape
    split
    · cases ‹a :: ss = _›
    · rename_i e; cases e
      obtain ⟨k', rfl, hk', h'⟩ := tok rfl
      cases k' <;> simp [Term.matches] at hk'
      subst hk'; exact ih a2 b2 h3.2 h' hk
    · rename_i e; cases e
      obtain ⟨k', rfl, hk', h'⟩ := tok rfl
      cases k' <;> simp [Term.matches] at hk'
      subst hk'; exact ih a2 b2 h3.2 h' hk
    · rename_i e; cases e
      obtain ⟨k', rfl, hk', h'⟩ := tok rfl
      exact ⟨k', hk', ih a2 b2 h3.2 h' hk⟩
    · rename_i e; cases e
      obtain ⟨us, rfl⟩ := root_n a1
      cases h with
      | block _ h h' => exact ⟨_, _, ⟨a1, b1, h3.1, h⟩, ih a2 b2 h3.2 h' hk⟩
      | part h => cases h
    · rename_i x _ _ _ _ hne e; cases e
      obtain ⟨us, rfl⟩ := root_n a1
      cases h with
      | block h => exact (hne (isStmt_node h)).elim
      | part _ h h' => exact ⟨_, _, ⟨a1, b1, h3.1, h⟩, ih a2 b2 h3.2 h' hk⟩

/-- An expression before `p`, if there is one. -/
theorem exprOpt_yes {t : Tree} {Γ Γ' : Names} (h : Is .expression t Γ Γ') {p : String} (hp : p ∈ [")", ";"]) {s : PState}
    {r : List Token} {n : Nat} (ha : At s Γ (t.yield ++ .punct p :: r))
    (hn : 32 * (t.yield ++ Token.punct p :: r).length + 20 ≤ n) :
    Runs (exprOpt n p) s fun e s' => At s' Γ' (.punct p :: r) ∧ Expr.opt e = [t] := by
  unfold exprOpt
  have h1 : ∀ p ∈ [")", ";"], p ≠ "," ∧ p ≠ "(" ∧ p ≠ "*" ∧ .punct p ∉ Scoping.first .expression ∧ .punct p ∉ contE 0 := by
    decide
  obtain ⟨b1, b2, b3, b4, b5⟩ := h1 p hp
  refine .step (isP_eq ha p) ?_
  rw [show ((t.yield ++ .punct p :: r).head? == some (.punct p)) = false by
    rw [beq_eq_false_iff_ne]; exact first_punct (h.first _) b4 b2 ⟨b1, b3⟩]
  refine ((good _).expr (j := 0) (k := 0) (Nat.lt_succ_self _) (by omega) (by omega) (by omega) h s _ n
    (by rw [next_punct b1]; exact b5) ha hn).bind fun e s1 a1 => .pure ⟨a1.1, ?_⟩
  rw [Expr.opt, a1.2.2]

theorem exprOpt_no {p : String} {s : PState} {Γ : Names} {r : List Token} {n : Nat} (ha : At s Γ (.punct p :: r)) :
    Runs (exprOpt n p) s fun e s' => At s' Γ (.punct p :: r) ∧ Expr.opt e = [] := by
  unfold exprOpt
  refine .step (isP_eq ha p) ?_
  rw [show ((Token.punct p :: r).head? == some (.punct p)) = true by simp]
  exact .pure ⟨ha, rfl⟩

/-- An expression in full, before a token that ends it. -/
theorem expr_full {t : Tree} {Γ Γ' : Names} (h : Is .expression t Γ Γ') {p : String} (hp : p ∈ [")", ";", ":"]) {s : PState}
    {r : List Token} {n : Nat} (ha : At s Γ (t.yield ++ .punct p :: r))
    (hn : 32 * (t.yield ++ Token.punct p :: r).length + 20 ≤ n) :
    Runs (expr n) s fun e s' => At s' Γ' (.punct p :: r) ∧ e.at 0 = t := by
  have h1 : ∀ p ∈ [")", ";", ":"], p ≠ "," ∧ .punct p ∉ contE 0 := by decide
  obtain ⟨b1, b5⟩ := h1 p hp
  exact ((good _).expr (j := 0) (k := 0) (Nat.lt_succ_self _) (by omega) (by omega) (by omega) h s _ n
    (by rw [next_punct b1]; exact b5) ha hn).mono fun e s1 a1 => ⟨a1.1, a1.2.2⟩

/-- No declaration begins where an expression does, before `;`. -/
theorem declNext_expr {t : Tree} {Γ Γ' : Names} (h : Is .expression t Γ Γ') {s : PState} {r : List Token}
    (ha : At s Γ (t.yield ++ r)) : declNext s = .ok (false, s) := by
  have h1 := h.first r
  rw [declNext_eq ha (first_kw h1 (by decide))]
  split
  · rfl
  · rw [typeAt0_eq ha (first_kw h1 (by decide)), typeNext_no h1 (by decide)]

/-- An expression that begins with an identifier has another token than `:` behind it. -/
theorem expr_second {t : Tree} {Γ Γ' : Names} (h : Is .expression t Γ Γ') {x : String} {q r : List Token}
    (he : t.yield ++ .punct ";" :: r = .ident x :: q) : q.head? ≠ some (.punct ":") := by
  obtain ⟨q', e, h1⟩ := expr_colon t (x := .expression) (by decide) h.root h.wf h.rule he
  rw [e] at he
  simp only [List.cons_append, List.cons.injEq, true_and] at he
  subst he
  rcases h1 with rfl | ⟨k, q', rfl, h1⟩
  · simp
  · simpa using h1

theorem block_trees (as : List BlockItem) : BlockItem.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [BlockItem.trees]; rfl
  | cons e es ih => rw [BlockItem.trees, ih]; rfl

/-- The parser reads the statements that are smaller than `N`. -/
def Stmts (N : Nat) : Prop := ∀ {t : Tree} {Γ Γ' : Names}, sizeOf t < N → Is .statement t Γ Γ' →
  ∀ (s : PState) (r : List Token) (n : Nat), (openIf t = true → next r ≠ .kw "else") → At s Γ (t.yield ++ r) →
    32 * (t.yield ++ r).length + 23 ≤ n → Runs (stmt n) s fun a s' => At s' Γ' r ∧ a.tree = t

/-- A statement does not begin as a declaration. -/
theorem declNext_no {t : Tree} {Γ Γ' : Names} (h : Is .statement t Γ Γ') {s : PState} {r : List Token}
    (ha : At s Γ (t.yield ++ r)) : declNext s = .ok (false, s) := by
  have h1 := h.first r
  rw [declNext_eq ha (first_kw h1 (by decide))]
  split
  · rfl
  · rename_i h2
    rw [typeAt0_eq ha (first_kw h1 (by decide))]
    -- a typedef name begins a statement only as a label
    obtain ⟨ss, ts, rfl, h3, h4, -⟩ := h.parts rfl (by decide) (by decide)
    by_cases h5 : ss = [.n .labeledStatement]
    · subst h5
      obtain ⟨u, _, h6, rfl, rfl⟩ := h4.shape
      obtain ⟨ss, ts, rfl, h7, h8, -⟩ := h6.parts rfl (by decide) (by decide)
      rw [show prods .labeledStatement = [[.t .ident, .t (.punct ":"), .n .statement],
        [.t (.kw "case"), .n .constantExpression, .t (.punct ":"), .n .statement],
        [.t (.kw "default"), .t (.punct ":"), .n .statement]] from rfl] at h7
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
      rcases h7 with rfl | rfl | rfl
      · obtain ⟨x, _, _, _, rfl, -⟩ := h8.shape
        exact absurd (by simp [yield_node, yields_cons]) h2
      · obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h8.shape
        simp only [yield_node, yields_cons, yield_kw, List.cons_append]; rfl
      · obtain ⟨_, _, _, rfl, -⟩ := h8.shape
        simp only [yield_node, yields_cons, yield_kw, List.cons_append]; rfl
    · have h6 : ∀ ss ∈ prods .statement, ss = [.n .labeledStatement] ∨ firstSeq ss ≠ [] ∧
          ∀ l ∈ firstSeq ss, beginsType l = false := by decide
      obtain ⟨-, h7⟩ := (h6 ss h3).resolve_left h5
      have h8 := looks_seq (S := Scoped) (fun _ _ _ => leaf_scoped) (fun _ _ _ => operator_scoped)
        (fun t _ x Γ Γ' r a b c => first_ok t a b c r) h4.roots h4.wf h4.rule.kids
        (by rintro rfl; revert h3; decide) r
      rw [yield_node, typeNext_no h8 h7]

/-- The items of a block and the brace behind them. -/
theorem blocks_loop {N : Nat} (hN : Stmts N) : ∀ (is : List Tree) {acc : List BlockItem} {Γ Γ' : Names} {s : PState}
    {r : List Token} {n : Nat}, Items .blockItem is Γ Γ' → (∀ u ∈ is, sizeOf u < N) →
    At s Γ (sepYield [] is ++ .punct "}" :: r) → 32 * (sepYield [] is ++ Token.punct "}" :: r).length + 24 ≤ n →
    Runs (blockItems n acc) s fun a s' => At s' Γ' r ∧ ∃ as, a = acc.reverse ++ as ∧ BlockItem.trees as = is
  | [], acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hi
    have ha : At s Γ (.punct "}" :: r) := ha
    unfold blockItems
    refine (runs_eatP ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    exact .pure ⟨a1.1, [], by simp, by rw [block_trees]; rfl⟩
  | i :: is, acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    have hi := hz i (by simp)
    rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc] at ha hn
    have h0 := h1.first (sepYield [] is ++ .punct "}" :: r)
    have hpos : 1 ≤ i.yield.length := by
      cases h : i.yield with
      | nil => have := h1.first []; rw [h] at this; exact absurd this (none_first _)
      | cons => simp
    have rest : ∀ {a : BlockItem} {s1 : PState}, a.tree = i → At s1 Γ₁ (sepYield [] is ++ .punct "}" :: r) →
        Runs (blockItems n (a :: acc)) s1 fun a s' =>
          At s' Γ' r ∧ ∃ as, a = acc.reverse ++ as ∧ BlockItem.trees as = i :: is := by
      intro a s1 e a1
      refine (blocks_loop hN is h2 (fun u hu => hz u (by simp [hu])) a1 (by
        simp only [List.length_append] at hn ⊢; omega)).mono ?_
      rintro _ s2 ⟨a2, as, rfl, a3⟩
      exact ⟨a2, a :: as, by simp, by rw [block_trees] at a3 ⊢; simp [a3, e]⟩
    unfold blockItems
    refine (runs_eatP_no ha (first_punct h0 (by decide) (by decide) (by decide))).bind ?_
    rintro _ s ⟨rfl, rfl⟩
    obtain ⟨l, hl⟩ := line_eq s
    refine .step hl ?_
    obtain ⟨ss, ts, rfl, h3, h4, -⟩ := h1.parts rfl (by decide) (by decide)
    rw [show prods .blockItem = [[.n .declaration], [.n .statement]] from rfl] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl
    · obtain ⟨u, _, h5, rfl, rfl⟩ := h4.shape
      rw [yield_node, yields_cons, yields_nil, List.append_nil] at ha hn
      refine .step (declNext_yes h5 ha) ?_
      refine (decl_reads h5 ha (n := n) (by omega)).bind fun d s1 a1 => rest ?_ a1.1
      rw [BlockItem.tree, a1.2]
    · obtain ⟨u, _, h5, rfl, rfl⟩ := h4.shape
      rw [yield_node, yields_cons, yields_nil, List.append_nil] at ha hn
      refine .step (declNext_no h5 ha) ?_
      refine (hN (by simp at hi; omega) h5 s _ n (fun _ => ?_) ha (by omega)).bind fun d s1 a1 => rest ?_ a1.1
      · cases is with
        | nil => show next (.punct "}" :: r) ≠ _; rw [next_punct (by decide)]; simp
        | cons j is =>
          obtain ⟨_, h6, -⟩ := h2.inv
          rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc]
          have : raw _ ∈ (Scoping.first .blockItem).map raw := List.mem_map.2 ⟨_, h6.first (sepYield [] is ++ .punct "}" :: r), rfl⟩
          rw [raw_looks] at this
          intro h; rw [h] at this; exact absurd this (by decide)
      · rw [BlockItem.tree, a1.2]

/-- A compound statement (§6.8.2), behind its brace. -/
theorem block_reads {N : Nat} (hN : Stmts N) {t : Tree} {ts : List Tree} {ss : List Sym} {Γ Γ' : Names}
    (ht : t = .node .compoundStatement ts) (hs : sizeOf t < N) (h1 : ss ∈ prods .compoundStatement) (h : Part ss ts Γ Γ') :
    ∃ q, t.yield = .punct "{" :: q ∧ ∀ (s : PState) (r : List Token) (n : Nat), At s Γ (q ++ r) →
      32 * (q ++ r).length + 24 ≤ n → Runs (blockItems n []) s fun a s' => At s' Γ' r ∧ BlockItem.block a = t := by
  subst ht
  rw [show prods .compoundStatement = [[.t (.punct "{"), .n .blockItemList, .t (.punct "}")], [.t (.punct "{"), .t (.punct "}")]]
    from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl
  · obtain ⟨l, _, h2, rfl, rfl⟩ := h.shape
    obtain ⟨i, is, e, h3, h4, h5⟩ := h2.items [] (y := .blockItem) (by decide) rfl (by decide) (by decide)
    have hl : sizeOf l < N := by simp at hs; omega
    have e1 : l.yield = sepYield [] (i :: is) := by rw [h4, sepYield_cons]; rfl
    refine ⟨l.yield ++ [.punct "}"], by simp [yield_node, yields_cons, yields_nil], fun s r n ha hn => ?_⟩
    rw [e1, List.append_assoc] at ha hn
    refine (blocks_loop hN (i :: is) (acc := []) h3 (fun u hu => by have := h5 u hu; omega) ha hn).mono ?_
    rintro a s1 ⟨a1, as, e2, a2⟩
    obtain rfl : a = as := e2
    refine ⟨a1, ?_⟩
    have : a.isEmpty = false := by
      cases a with
      | nil => rw [block_trees] at a2; cases a2
      | cons => rfl
    rw [BlockItem.block, this, a2, e]; rfl
  · obtain ⟨rfl, rfl⟩ := h.shape
    refine ⟨[.punct "}"], by simp [yield_node, yields_cons, yields_nil], fun s r n ha hn => ?_⟩
    refine (blocks_loop hN [] (acc := []) .nil (by simp) ha hn).mono ?_
    rintro a s1 ⟨a1, as, e2, a2⟩
    obtain rfl : a = as := e2
    refine ⟨a1, ?_⟩
    cases a with
    | nil => rw [BlockItem.block]; rfl
    | cons => rw [block_trees] at a2; cases a2

/-! ## Selection and iteration statements (§6.8.4, §6.8.5) -/

/-- An expression, or none. -/
def Opt (us : List Tree) (Γ Γ' : Names) : Prop := us = [] ∧ Γ' = Γ ∨ ∃ t, us = [t] ∧ Is .expression t Γ Γ'

theorem exprOpt_reads {us : List Tree} {Γ Γ' : Names} (h : Opt us Γ Γ') {p : String} (hp : p ∈ [")", ";"]) {s : PState}
    {r : List Token} {n : Nat} (ha : At s Γ (yields us ++ .punct p :: r))
    (hn : 32 * (yields us ++ Token.punct p :: r).length + 20 ≤ n) :
    Runs (exprOpt n p) s fun e s' => At s' Γ' (.punct p :: r) ∧ Expr.opt e = us := by
  rcases h with ⟨rfl, rfl⟩ | ⟨t, rfl, h⟩
  · exact exprOpt_no ha
  · rw [yields_cons, yields_nil, List.append_nil] at ha hn
    exact exprOpt_yes h hp ha hn

/-- A substatement, which is a scope of its own. -/
theorem sub_reads {N : Nat} (hN : Stmts N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N) (h : Is .statement t ([] :: Γ) Γ')
    {s : PState} {r : List Token} {n : Nat} (hr : openIf t = true → next r ≠ .kw "else") (ha : At s Γ (t.yield ++ r))
    (hn : 32 * (t.yield ++ r).length + 23 ≤ n) :
    Runs (inScope (stmt n)) s fun a s' => At s' Γ r ∧ a.tree = t := by
  refine runs_inScope (q := []) ha fun s1 a1 _ => ?_
  exact (hN hs h s1 r n hr a1 hn).mono fun a s2 a2 => ⟨_, _, a2.1, fun s3 a3 _ => ⟨a3, a2.2⟩⟩

theorem declNext_semi {s : PState} {Γ : Names} {r : List Token} (ha : At s Γ (.punct ";" :: r)) :
    declNext s = .ok (false, s) := by
  rw [declNext_eq ha (by simp)]
  split
  · rfl
  · rw [typeAt0_eq ha (by simp)]; rfl

theorem select_reads {N : Nat} (hN : Stmts N) {ts : List Tree} {Γ Γ' : Names} (hs : sizeOf (Tree.node .selectionStatement ts) < N)
    (h : Is .selectionStatement (.node .selectionStatement ts) Γ Γ') {s : PState} {r : List Token} {n : Nat}
    (hr : openIf (.node .selectionStatement ts) = true → next r ≠ .kw "else") (ha : At s Γ (yields ts ++ r))
    (hn : 32 * (yields ts ++ r).length + 23 ≤ n + 1) :
    Runs (stmt (n + 1)) s fun a s' => At s' Γ' r ∧ a.tree = .node .statement [.node .selectionStatement ts] := by
  obtain ⟨ss, _, e, h1, h2, h3, h4, -, h6⟩ := h.node
  cases e
  have hsz : ∀ u ∈ ts, sizeOf u < N := fun u hu => part_lt hu hs
  cases h6 with
  | plain hp => cases hp
  | selection hd h6 =>
  have h7 := parts_shape (k := fun us Δ => ts = us ∧ Δ = _) h2 h3 h4 h6 ⟨rfl, rfl⟩
  rw [show prods .selectionStatement = [[.t (.kw "if"), .t (.punct "("), .n .expression, .t (.punct ")"), .n .statement],
    [.t (.kw "if"), .t (.punct "("), .n .expression, .t (.punct ")"), .n .statement, .t (.kw "else"), .n .statement],
    [.t (.kw "switch"), .t (.punct "("), .n .expression, .t (.punct ")"), .n .statement]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  unfold stmt
  rcases h1 with rfl | rfl | rfl
  · obtain ⟨c, Γ₁, h8, t, _, h9, rfl, -⟩ := h7
    have hz : sizeOf t < N := hsz t (by simp)
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine runs_inScope (q := []) a1.1 fun s1 a1 _ => ?_
    refine (runs_expectP a1).bind fun _ s2 a2 => ?_
    refine (expr_full h8 (by decide) a2.1 (by enough_fuel)).bind fun e s3 a3 => ?_
    refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
    refine (sub_reads hN hz h9 (fun _ => hr rfl) a4.1 (by enough_fuel)).bind fun a s5 a5 => ?_
    refine (runs_eatK_no a5.1 (head_kw (C := [.kw "else"]) (by simpa using hr rfl) (by simp))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine .pure ⟨_, _, a5.1, fun s6 a6 _ => ⟨a6, ?_⟩⟩
    rw [Stmt.tree, a3.2, a5.2]
  · obtain ⟨c, Γ₁, h8, t, _, h9, t', _, h10, rfl, -⟩ := h7
    have hz : sizeOf t < N ∧ sizeOf t' < N := ⟨hsz t (by simp), hsz t' (by simp)⟩
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine runs_inScope (q := []) a1.1 fun s1 a1 _ => ?_
    refine (runs_expectP a1).bind fun _ s2 a2 => ?_
    refine (expr_full h8 (by decide) a2.1 (by enough_fuel)).bind fun e s3 a3 => ?_
    refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
    have hd' : openIf t = false := hd
    refine (sub_reads hN hz.1 h9 (fun h => by rw [hd'] at h; cases h) a4.1 (by enough_fuel)).bind fun a s5 a5 => ?_
    refine (runs_eatK a5.1).bind ?_
    rintro _ s6 ⟨rfl, a6⟩
    refine (sub_reads hN hz.2 h10 (fun h => hr h) a6.1 (by enough_fuel)).bind fun b s7 a7 => ?_
    refine .pure ⟨_, _, a7.1, fun s8 a8 _ => ⟨a8, ?_⟩⟩
    rw [Stmt.tree, a3.2, a5.2, a7.2]
  · obtain ⟨c, Γ₁, h8, t, _, h9, rfl, -⟩ := h7
    have hz : sizeOf t < N := hsz t (by simp)
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine runs_inScope (q := []) a1.1 fun s1 a1 _ => ?_
    refine (runs_expectP a1).bind fun _ s2 a2 => ?_
    refine (expr_full h8 (by decide) a2.1 (by enough_fuel)).bind fun e s3 a3 => ?_
    refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
    refine (sub_reads hN hz h9 (fun h => hr h) a4.1 (by enough_fuel)).bind fun a s5 a5 => ?_
    refine .pure ⟨_, _, a5.1, fun s6 a6 _ => ⟨a6, ?_⟩⟩
    rw [Stmt.tree, a3.2, a5.2]

/-- The parts of a `for` statement (§6.8.5.3), behind its parenthesis. -/
theorem iteration_cases {ts : List Tree} {Γ Γ' : Names} (h : Is .iterationStatement (.node .iterationStatement ts) Γ Γ') : Γ' = Γ ∧
    ((∃ c Γ₁ t Γ₂, ts = [kw "while", pt "(", c, pt ")", t] ∧ Is .expression c ([] :: Γ) Γ₁ ∧ Is .statement t ([] :: Γ₁) Γ₂) ∨
    (∃ t Γ₂ c Γ₁, ts = [kw "do", t, kw "while", pt "(", c, pt ")", pt ";"] ∧ Is .statement t ([] :: [] :: Γ) Γ₂ ∧
      Is .expression c ([] :: Γ) Γ₁) ∨
    (∃ us Γa vs Γb ws Γc t Γ₂, ts = kw "for" :: pt "(" :: us ++ pt ";" :: vs ++ pt ";" :: ws ++ [pt ")", t] ∧
      Opt us ([] :: Γ) Γa ∧ Opt vs Γa Γb ∧ Opt ws Γb Γc ∧ Is .statement t ([] :: Γc) Γ₂) ∨
    ∃ d Γa vs Γb ws Γc t Γ₂, ts = kw "for" :: pt "(" :: d :: vs ++ pt ";" :: ws ++ [pt ")", t] ∧
      Is .declaration d ([] :: Γ) Γa ∧ Opt vs Γa Γb ∧ Opt ws Γb Γc ∧ Is .statement t ([] :: Γc) Γ₂) := by
  obtain ⟨ss, _, e, h1, h2, h3, h4, -, h6⟩ := h.node
  cases e
  cases h6 with
  | plain hp => cases hp
  | iteration h6 =>
  refine ⟨rfl, ?_⟩
  have h7 := parts_shape (k := fun us Δ => ts = us ∧ Δ = _) h2 h3 h4 h6 ⟨rfl, rfl⟩
  let F : Sym := .t (.kw "for")
  let L : Sym := .t (.punct "(")
  let S : Sym := .t (.punct ";")
  let R : Sym := .t (.punct ")")
  let E : Sym := .n .expression
  let T : Sym := .n .statement
  let D : Sym := .n .declaration
  have h8 : ss = [.t (.kw "while"), L, E, R, T] ∨ ss = [.t (.kw "do"), T, .t (.kw "while"), L, E, R, S] ∨
      ss = [F, L, E, S, E, S, E, R, T] ∨ ss = [F, L, E, S, E, S, R, T] ∨ ss = [F, L, E, S, S, E, R, T] ∨
      ss = [F, L, E, S, S, R, T] ∨ ss = [F, L, S, E, S, E, R, T] ∨ ss = [F, L, S, E, S, R, T] ∨
      ss = [F, L, S, S, E, R, T] ∨ ss = [F, L, S, S, R, T] ∨ ss = [F, L, D, E, S, E, R, T] ∨
      ss = [F, L, D, E, S, R, T] ∨ ss = [F, L, D, S, E, R, T] ∨ ss = [F, L, D, S, R, T] := by
    rw [show prods .iterationStatement = [[.t (.kw "while"), L, E, R, T], [.t (.kw "do"), T, .t (.kw "while"), L, E, R, S],
      [F, L, E, S, E, S, E, R, T], [F, L, E, S, E, S, R, T], [F, L, E, S, S, E, R, T], [F, L, E, S, S, R, T],
      [F, L, S, E, S, E, R, T], [F, L, S, E, S, R, T], [F, L, S, S, E, R, T], [F, L, S, S, R, T],
      [F, L, D, E, S, E, R, T], [F, L, D, E, S, R, T], [F, L, D, S, E, R, T], [F, L, D, S, R, T]] from rfl] at h1
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h1
  have yes : ∀ {t : Tree} {Γ Γ' : Names}, Is .expression t Γ Γ' → Opt [t] Γ Γ' := fun h => .inr ⟨_, rfl, h⟩
  have no : ∀ {Γ : Names}, Opt [] Γ Γ := .inl ⟨rfl, rfl⟩
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, _, a1, t, _, a2, rfl, -⟩ := h7; exact .inl ⟨c, _, t, _, rfl, a1, a2⟩
  · obtain ⟨t, _, a1, c, _, a2, rfl, -⟩ := h7; exact .inr (.inl ⟨t, _, c, _, rfl, a1, a2⟩)
  · obtain ⟨a, _, a1, b, _, a2, c, _, a3, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[a], _, [b], _, [c], _, t, _, rfl, yes a1, yes a2, yes a3, a4⟩))
  · obtain ⟨a, _, a1, b, _, a2, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[a], _, [b], _, [], _, t, _, rfl, yes a1, yes a2, no, a4⟩))
  · obtain ⟨a, _, a1, c, _, a3, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[a], _, [], _, [c], _, t, _, rfl, yes a1, no, yes a3, a4⟩))
  · obtain ⟨a, _, a1, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[a], _, [], _, [], _, t, _, rfl, yes a1, no, no, a4⟩))
  · obtain ⟨b, _, a2, c, _, a3, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[], _, [b], _, [c], _, t, _, rfl, no, yes a2, yes a3, a4⟩))
  · obtain ⟨b, _, a2, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[], _, [b], _, [], _, t, _, rfl, no, yes a2, no, a4⟩))
  · obtain ⟨c, _, a3, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[], _, [], _, [c], _, t, _, rfl, no, no, yes a3, a4⟩))
  · obtain ⟨t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inl ⟨[], _, [], _, [], _, t, _, rfl, no, no, no, a4⟩))
  · obtain ⟨d, _, a1, b, _, a2, c, _, a3, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inr ⟨d, _, [b], _, [c], _, t, _, rfl, a1, yes a2, yes a3, a4⟩))
  · obtain ⟨d, _, a1, b, _, a2, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inr ⟨d, _, [b], _, [], _, t, _, rfl, a1, yes a2, no, a4⟩))
  · obtain ⟨d, _, a1, c, _, a3, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inr ⟨d, _, [], _, [c], _, t, _, rfl, a1, no, yes a3, a4⟩))
  · obtain ⟨d, _, a1, t, _, a4, rfl, -⟩ := h7
    exact .inr (.inr (.inr ⟨d, _, [], _, [], _, t, _, rfl, a1, no, no, a4⟩))

theorem last_openIf {l : List Tree} {t u : Tree} : openIfLast (l ++ [t, u]) = openIf u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact ih

theorem iteration_reads {N : Nat} (hN : Stmts N) {ts : List Tree} {Γ Γ' : Names}
    (hs : sizeOf (Tree.node .iterationStatement ts) < N)
    (h : Is .iterationStatement (.node .iterationStatement ts) Γ Γ') {s : PState} {r : List Token} {n : Nat}
    (hr : openIfLast ts = true → next r ≠ .kw "else") (ha : At s Γ (yields ts ++ r))
    (hn : 32 * (yields ts ++ r).length + 23 ≤ n + 1) :
    Runs (stmt (n + 1)) s fun a s' => At s' Γ' r ∧ a.tree = .node .statement [.node .iterationStatement ts] := by
  have hsz : ∀ u ∈ ts, sizeOf u < N := fun u hu => part_lt hu hs
  unfold stmt
  obtain ⟨rfl, ⟨c, Γ₁, t, Γ₂, rfl, h1, h2⟩ | ⟨t, Γ₂, c, Γ₁, rfl, h1, h2⟩ |
    ⟨us, Γa, vs, Γb, ws, Γc, t, Γ₂, rfl, h1, h2, h3, h4⟩ | ⟨d, Γa, vs, Γb, ws, Γc, t, Γ₂, rfl, h1, h2, h3, h4⟩⟩ :=
    iteration_cases h
  · have hz : sizeOf t < N := hsz t (by simp)
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine runs_inScope (q := []) a1.1 fun s1 a1 _ => ?_
    refine (runs_expectP a1).bind fun _ s2 a2 => ?_
    refine (expr_full h1 (by decide) a2.1 (by enough_fuel)).bind fun e s3 a3 => ?_
    refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
    refine (sub_reads hN hz h2 (fun h => hr h) a4.1 (by enough_fuel)).bind fun a s5 a5 => ?_
    refine .pure ⟨_, _, a5.1, fun s6 a6 _ => ⟨a6, ?_⟩⟩
    rw [Stmt.tree, a3.2, a5.2]
  · have hz : sizeOf t < N := hsz t (by simp)
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine runs_inScope (q := []) a1.1 fun s1 a1 _ => ?_
    refine (sub_reads hN hz h1 (fun _ => by rw [next_kw]; simp) a1 (by enough_fuel)).bind fun a s2 a2 => ?_
    refine (runs_expectK a2.1).bind fun _ s3 a3 => ?_
    refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
    refine (expr_full h2 (by decide) a4.1 (by enough_fuel)).bind fun e s5 a5 => ?_
    refine (runs_expectP a5.1).bind fun _ s6 a6 => ?_
    refine (runs_expectP a6.1).bind fun _ s7 a7 => ?_
    refine .pure ⟨_, _, a7.1, fun s8 a8 _ => ⟨a8, ?_⟩⟩
    rw [Stmt.tree, a5.2, a2.2]
  · have hz : sizeOf t < N := hsz t (by simp)
    have hr' : openIf t = true → next r ≠ .kw "else" := fun h => hr (by
      rw [show kw "for" :: pt "(" :: us ++ pt ";" :: vs ++ pt ";" :: ws ++ [pt ")", t] =
        (kw "for" :: pt "(" :: us ++ pt ";" :: vs ++ pt ";" :: ws) ++ [pt ")", t] from by simp, last_openIf]; exact h)
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine runs_inScope (q := []) a1.1 fun s1 a1 _ => ?_
    refine (runs_expectP a1).bind fun _ s2 a2 => ?_
    have hd : declNext s2 = .ok (false, s2) := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨e, rfl, h1⟩
      · exact declNext_semi a2.1
      · have := a2.1; rw [yields_cons, yields_nil, List.append_nil] at this
        exact declNext_expr h1 this
    refine .step hd ?_
    refine (exprOpt_reads h1 (by decide) a2.1 (by enough_fuel)).bind fun e1 s3 a3 => ?_
    refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
    refine (exprOpt_reads h2 (by decide) a4.1 (by enough_fuel)).bind fun e2 s5 a5 => ?_
    refine (runs_expectP a5.1).bind fun _ s6 a6 => ?_
    refine (exprOpt_reads h3 (by decide) a6.1 (by enough_fuel)).bind fun e3 s7 a7 => ?_
    refine (runs_expectP a7.1).bind fun _ s8 a8 => ?_
    refine (sub_reads hN hz h4 hr' a8.1 (by enough_fuel)).bind fun a s9 a9 => ?_
    refine .pure ⟨_, _, a9.1, fun s10 a10 _ => ⟨a10, ?_⟩⟩
    rw [Stmt.tree, a3.2, a5.2, a7.2, a9.2]
  · have hz : sizeOf t < N := hsz t (by simp)
    have hr' : openIf t = true → next r ≠ .kw "else" := fun h => hr (by
      rw [show kw "for" :: pt "(" :: d :: vs ++ pt ";" :: ws ++ [pt ")", t] =
        (kw "for" :: pt "(" :: d :: vs ++ pt ";" :: ws) ++ [pt ")", t] from by simp, last_openIf]; exact h)
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine runs_inScope (q := []) a1.1 fun s1 a1 _ => ?_
    refine (runs_expectP a1).bind fun _ s2 a2 => ?_
    refine .step (declNext_yes h1 a2.1) ?_
    refine (decl_reads h1 a2.1 (by enough_fuel)).bind fun e1 s4 a4 => ?_
    refine (exprOpt_reads h2 (by decide) a4.1 (by enough_fuel)).bind fun e2 s5 a5 => ?_
    refine (runs_expectP a5.1).bind fun _ s6 a6 => ?_
    refine (exprOpt_reads h3 (by decide) a6.1 (by enough_fuel)).bind fun e3 s7 a7 => ?_
    refine (runs_expectP a7.1).bind fun _ s8 a8 => ?_
    refine (sub_reads hN hz h4 hr' a8.1 (by enough_fuel)).bind fun a s9 a9 => ?_
    refine .pure ⟨_, _, a9.1, fun s10 a10 _ => ⟨a10, ?_⟩⟩
    rw [Stmt.tree, a4.2, a5.2, a7.2, a9.2]

/-! ## The other statements -/

theorem exprStmt_reads {us : List Tree} {ss : List Sym} {Γ Γ' : Names} (h1 : ss ∈ prods .expressionStatement)
    (h : Part ss us Γ Γ') {s : PState} {r : List Token} {n : Nat} (ha : At s Γ (yields us ++ r))
    (hn : 32 * (yields us ++ r).length + 23 ≤ n + 1) :
    Runs (stmt (n + 1)) s fun a s' => At s' Γ' r ∧ a.tree = .node .statement [.node .expressionStatement us] := by
  rw [show prods .expressionStatement = [[.n .expression, .t (.punct ";")], [.t (.punct ";")]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl
  · obtain ⟨e, _, h2, rfl, rfl⟩ := h.shape
    tokens_at ha hn
    have h3 := h2.first (.punct ";" :: r)
    -- the last case
    have go : Runs (exprStmt n) s fun a s' => At s' Γ' r ∧
        a.tree = .node .statement [.node .expressionStatement [e, pt ";"]] := by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      unfold exprStmt
      refine (expr_full h2 (by decide) ha (by enough_fuel)).bind fun e' s1 a1 => ?_
      refine (runs_expectP a1.1).bind fun _ s2 a2 => .pure ⟨a2.1, ?_⟩
      rw [Stmt.tree, Expr.opt, a1.2]; rfl
    have hp : ∀ p, p ≠ "(" → p ≠ "," ∧ p ≠ "*" → .punct p ∉ Scoping.first .expression →
        (e.yield ++ .punct ";" :: r).head? ≠ some (.punct p) := fun p a b c => first_punct h3 c a b
    have hk : ∀ p, .kw p ∉ Scoping.first .expression → (e.yield ++ .punct ";" :: r).head? ≠ some (.kw p) :=
      fun p c => first_kw h3 c
    unfold stmt
    refine .step (peek_eq ha) ?_
    split
    · rename_i x hx
      have hq : ∃ q, e.yield ++ .punct ";" :: r = .ident x :: q := by
        cases h4 : e.yield ++ .punct ";" :: r with
        | nil => rw [h4] at hx; cases hx
        | cons t q => rw [h4] at hx; cases hx; exact ⟨q, rfl⟩
      obtain ⟨q, hq⟩ := hq
      refine .step (peekAt_eq ha 1) (.no ?_ go)
      rw [hq, List.getElem?_cons_succ, ← List.head?_eq_getElem?, beq_eq_false_iff_ne]
      exact expr_second h2 hq
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hp _ (by decide) (by decide) (by decide))
    · exact absurd ‹_› (hp _ (by decide) (by decide) (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact absurd ‹_› (hk _ (by decide))
    · exact go
  · obtain ⟨rfl, rfl⟩ := h.shape
    tokens_at ha hn
    unfold stmt
    refine .step (peek_eq ha) ?_
    exact (runs_advance ha).bind fun _ s1 a1 => .pure ⟨a1.1, by rw [Stmt.tree]; rfl⟩

theorem jump_reads {us : List Tree} {ss : List Sym} {Γ Γ' : Names} (h1 : ss ∈ prods .jumpStatement)
    (h : Part ss us Γ Γ') {s : PState} {r : List Token} {n : Nat} (ha : At s Γ (yields us ++ r))
    (hn : 32 * (yields us ++ r).length + 23 ≤ n + 1) :
    Runs (stmt (n + 1)) s fun a s' => At s' Γ' r ∧ a.tree = .node .statement [.node .jumpStatement us] := by
  rw [show prods .jumpStatement = [[.t (.kw "goto"), .t .ident, .t (.punct ";")], [.t (.kw "continue"), .t (.punct ";")],
    [.t (.kw "break"), .t (.punct ";")], [.t (.kw "return"), .n .expression, .t (.punct ";")],
    [.t (.kw "return"), .t (.punct ";")]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  unfold stmt
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x, rfl, rfl⟩ := h.shape
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine (runs_expectIdent a1.1).bind ?_
    rintro _ s2 ⟨rfl, a2⟩
    exact (runs_expectP a2.1).bind fun _ s3 a3 => .pure ⟨a3.1, by rw [Stmt.tree]⟩
  · obtain ⟨rfl, rfl⟩ := h.shape
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    exact (runs_expectP a1.1).bind fun _ s3 a3 => .pure ⟨a3.1, by rw [Stmt.tree]⟩
  · obtain ⟨rfl, rfl⟩ := h.shape
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    exact (runs_expectP a1.1).bind fun _ s3 a3 => .pure ⟨a3.1, by rw [Stmt.tree]⟩
  · obtain ⟨e, _, h2, rfl, rfl⟩ := h.shape
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine (exprOpt_yes h2 (by decide) a1.1 (by enough_fuel)).bind fun e' s2 a2 => ?_
    exact (runs_expectP a2.1).bind fun _ s3 a3 => .pure ⟨a3.1, by rw [Stmt.tree, a2.2]; rfl⟩
  · obtain ⟨rfl, rfl⟩ := h.shape
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine (exprOpt_no (n := n) a1.1).bind fun e' s2 a2 => ?_
    exact (runs_expectP a2.1).bind fun _ s3 a3 => .pure ⟨a3.1, by rw [Stmt.tree, a2.2]; rfl⟩

theorem stmts (N : Nat) : Stmts N := by
  induction N with
  | zero => intro t Γ Γ' h; omega
  | succ N hN =>
    intro t Γ Γ' hs h s r n hr ha hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    rw [show prods .statement = [[.n .labeledStatement], [.n .compoundStatement], [.n .expressionStatement],
      [.n .selectionStatement], [.n .iterationStatement], [.n .jumpStatement]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
      have hu : sizeOf u < N := by simp at hs; omega
      obtain ⟨ss, ts, rfl, h4, h5, -⟩ := h3.parts rfl (by decide) (by decide)
      rw [show prods .labeledStatement = [[.t .ident, .t (.punct ":"), .n .statement],
        [.t (.kw "case"), .n .constantExpression, .t (.punct ":"), .n .statement],
        [.t (.kw "default"), .t (.punct ":"), .n .statement]] from rfl] at h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      unfold stmt
      rcases h4 with rfl | rfl | rfl
      · obtain ⟨x, t, _, h6, rfl, rfl⟩ := h5.shape
        tokens_at ha hn
        refine .step (peek_eq ha) (.step (peekAt_eq ha 1) ?_)
        refine (runs_advance ha).bind fun _ s1 a1 => ?_
        refine (runs_advance a1.1).bind fun _ s2 a2 => ?_
        refine (hN (part_lt (by simp) hu) h6 s2 r n (fun h => hr h) a2.1 (by enough_fuel)).bind fun a s3 a3 => .pure ⟨a3.1, ?_⟩
        rw [Stmt.tree, a3.2]
      · obtain ⟨c, _, h6, t, _, h7, rfl, rfl⟩ := h5.shape
        tokens_at ha hn
        refine .step (peek_eq ha) ?_
        refine (runs_advance ha).bind fun _ s1 a1 => ?_
        refine (const_reads (good _) (Nat.lt_succ_self _) h6 s1 _ n (by ends_here) a1.1 (by enough_fuel)).bind fun e s2 a2 => ?_
        refine (runs_expectP a2.1).bind fun _ s3 a3 => ?_
        refine (hN (part_lt (by simp) hu) h7 s3 r n (fun h => hr h) a3.1 (by enough_fuel)).bind fun a s4 a4 => .pure ⟨a4.1, ?_⟩
        rw [Stmt.tree, a4.2, ← a2.2]; rfl
      · obtain ⟨t, _, h7, rfl, rfl⟩ := h5.shape
        tokens_at ha hn
        refine .step (peek_eq ha) ?_
        refine (runs_advance ha).bind fun _ s1 a1 => ?_
        refine (runs_expectP a1.1).bind fun _ s3 a3 => ?_
        refine (hN (part_lt (by simp) hu) h7 s3 r n (fun h => hr h) a3.1 (by enough_fuel)).bind fun a s4 a4 => .pure ⟨a4.1, ?_⟩
        rw [Stmt.tree, a4.2]
    · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
      have hu : sizeOf u < N := by simp at hs; omega
      obtain ⟨ss, ts, rfl, h4, h5, h6, h7, -, h8⟩ := h3.node
      cases h8 with
      | plain hp => cases hp
      | compound h8 =>
      obtain ⟨q, e, h9⟩ := block_reads hN rfl hu h4 ⟨h5, h6, h7, h8⟩
      rw [yield_node, yields_cons, yields_nil, List.append_nil, e, List.cons_append] at ha hn
      unfold stmt
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine Runs.bind (Q := fun a s' => At s' Γ r ∧ BlockItem.block a = .node .compoundStatement ts) ?_ ?_
      · refine runs_inScope (q := []) a1.1 fun s2 a2 _ => ?_
        exact (h9 s2 r n a2 (by simp only [List.length_cons] at hn; omega)).mono fun a s3 a3 => ⟨_, _, a3.1, fun s4 a4 _ => ⟨a4, a3.2⟩⟩
      · intro a s2 a2
        exact .pure ⟨a2.1, by rw [Stmt.tree, a2.2]⟩
    · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
      obtain ⟨ss, ts, rfl, h4, h5, -⟩ := h3.parts rfl (by decide) (by decide)
      rw [yield_node, yields_cons, yields_nil, List.append_nil, yield_node] at ha hn
      exact exprStmt_reads h4 h5 ha hn
    · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
      obtain ⟨ts, rfl⟩ := root_n h3.root
      rw [yield_node, yields_cons, yields_nil, List.append_nil, yield_node] at ha hn
      exact select_reads hN (by simp at hs ⊢; omega) h3 (fun h => hr h) ha hn
    · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
      obtain ⟨ts, rfl⟩ := root_n h3.root
      rw [yield_node, yields_cons, yields_nil, List.append_nil, yield_node] at ha hn
      exact iteration_reads hN (by simp at hs ⊢; omega) h3 (fun h => hr h) ha hn
    · obtain ⟨u, _, h3, rfl, rfl⟩ := h2.shape
      obtain ⟨ss, ts, rfl, h4, h5, -⟩ := h3.parts rfl (by decide) (by decide)
      rw [yield_node, yields_cons, yields_nil, List.append_nil, yield_node] at ha hn
      exact jump_reads h4 h5 ha hn

end safecc.Front.Parse
