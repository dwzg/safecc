-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.Lists

/-!
# Expressions for the same tokens

`same_node`: the nodes that the tables tell apart, which are most of them. By hand: a type name in
parentheses begins a cast, a compound literal or an operand of `sizeof` (`paren_unary`), and an
expression goes on with an assignment operator only if it is a unary expression (`left_unary`).
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- Two trees of a symbol for the same tokens are the same, if one of them is smaller than `n`. -/
def Same (S : Names → Tree → Names → Prop) (n : Nat) : Prop :=
  ∀ {s t t' Γ Γ₁ Γ₂ r r'}, sizeOf t < n ∨ sizeOf t' < n → isSpecs s = false → t.root s = true →
    t'.root s = true → t.wf = true → t'.wf = true → S Γ t Γ₁ → S Γ t' Γ₂ → t.yield ++ r = t'.yield ++ r' →
    End s t r → End s t' r' → t = t'

theorem known {n : Nat} (h : Same Scoped n) : Known Scoped n where
  leaf := leaf_scoped
  operator := operator_scoped
  unique := Scoped.unique
  first h1 h2 h3 r := first_ok _ h1 h2 h3 r
  same := h

theorem known_inits {n : Nat} {td : Bool} (h : Same (Inits td) n) : Known (Inits td) n where
  leaf h := by cases h; rfl
  operator h := by cases h
  unique := Inits.unique
  first h1 h2 h3 r := first_inits _ h1 h2 h3 r
  same := h

theorem InitsList.kids {td : Bool} {Γ Γ' : Names} {ts : List Tree} (h : InitsList td Γ ts Γ') :
    Kids (Inits td) Γ ts Γ' := by
  induction ts generalizing Γ with
  | nil => cases h; exact .nil
  | cons t ts ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)

/-- A part of a selection or iteration statement. -/
def PartStep (Γ : Names) (t : Tree) (Γ' : Names) : Prop :=
  if isStmt t = true then (∃ Γ₁, Scoped ([] :: Γ) t Γ₁) ∧ Γ' = Γ else Scoped Γ t Γ'

theorem Parts.kids {Γ Γ' : Names} {ts : List Tree} (h : Parts Γ ts Γ') : Kids PartStep Γ ts Γ' := by
  induction ts generalizing Γ with
  | nil => cases h; exact .nil
  | cons t ts ih =>
    cases h with
    | block hs h1 h2 => exact .cons (by rw [PartStep, ite_eq_left hs]; exact ⟨⟨_, h1⟩, rfl⟩) (ih h2)
    | part hs h1 h2 => exact .cons (by rw [PartStep, ite_eq_right (by simp [hs])]; exact h1) (ih h2)

theorem isStmt_root {s : Sym} {t t' : Tree} (h : t.root s = true) (h' : t'.root s = true) :
    isStmt t = isStmt t' := by
  cases s with
  | t => obtain ⟨_, rfl, -⟩ := root_t h; obtain ⟨_, rfl, -⟩ := root_t h'; rfl
  | n x => obtain ⟨_, rfl⟩ := root_n h; obtain ⟨_, rfl⟩ := root_n h'; cases x <;> rfl

theorem known_parts {n : Nat} (h : Same Scoped n) : Known PartStep n where
  leaf h := by rw [PartStep, ite_eq_right (by simp [isStmt])] at h; exact leaf_scoped h
  operator h := by rw [PartStep, ite_eq_right (by simp [isStmt])] at h; exact operator_scoped h
  unique h h' := by
    unfold PartStep at h h'
    split at h
    · rw [ite_eq_left ‹_›] at h'; rw [h.2, h'.2]
    · rw [ite_eq_right ‹_›] at h'; exact h.unique h'
  first h1 h2 h3 r := by
    unfold PartStep at h3
    split at h3
    · obtain ⟨⟨_, h3⟩, -⟩ := h3; rw [← looks_scope]; exact first_ok _ h1 h2 h3 r
    · exact first_ok _ h1 h2 h3 r
  same hs hq h1 h2 h3 h4 h5 h6 h7 h8 h9 := by
    unfold PartStep at h5 h6
    rw [← isStmt_root h1 h2] at h6
    split at h5
    · rw [ite_eq_left ‹_›] at h6
      obtain ⟨⟨_, h5⟩, -⟩ := h5; obtain ⟨⟨_, h6⟩, -⟩ := h6
      exact h hs hq h1 h2 h3 h4 h5 h6 h7 h8 h9
    · rw [ite_eq_right ‹_›] at h6
      exact h hs hq h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- The nodes whose parts are not one after the other by `Scoped`. -/
def special : NT → Bool
  | .enumerator | .declaration | .parameterDeclaration | .selectionStatement | .iterationStatement
  | .functionDefinition | .structDeclaration | .typeName => true
  | _ => false

/-- The nonterminals for which the tables are not enough. -/
def hard : NT → Bool
  | .unaryExpression | .castExpression | .assignmentExpression | .statement | .blockItem
  | .externalDeclaration | .declarationSpecifiers | .specifierQualifierList => true
  | x => special x

def inside (x : NT) (Γ : Names) : Names :=
  match x with
  | .parameterTypeList | .compoundStatement => [] :: Γ
  | _ => Γ

theorem scoped_kids {x : NT} {ts : List Tree} {Γ Γ' : Names} (hx : special x = false)
    (h : Scoped Γ (.node x ts) Γ') : ∃ Γ'', Kids Scoped (inside x Γ) ts Γ'' ∧
      (x ≠ .parameterTypeList → x ≠ .compoundStatement → Γ'' = Γ') := by
  cases h with
  | plain hp h =>
    refine ⟨_, ?_, fun _ _ => rfl⟩
    have : inside x Γ = Γ := by unfold inside; split <;> first | rfl | cases hp
    rw [this]; exact h.kids
  | typedefName => exact ⟨_, .cons .leaf .nil, fun _ _ => rfl⟩
  | name => exact ⟨_, .cons .leaf .nil, fun _ _ => rfl⟩
  | identifiers _ h => exact ⟨_, h.kids, fun _ _ => rfl⟩
  | parameters h => exact ⟨_, h.kids, fun h => absurd rfl h⟩
  | compound h => exact ⟨_, h.kids, fun _ h => absurd rfl h⟩
  | _ => cases hx

theorem tables_ok {x : NT} (h : hard x = false) :
    if sufs x = [] then nodeOk x = true else listOk x = true := by
  have h1 : (nts.all fun x => hard x || if sufs x = [] then nodeOk x else listOk x) = true := by
    decide +kernel
  have := List.all_eq_true.1 h1 x (mem_nts x)
  rw [h, Bool.false_or] at this
  split <;> simp_all

theorem kids_size {x : NT} {ts : List Tree} {n : Nat} (h : sizeOf (Tree.node x ts) < n + 1) :
    ∀ t ∈ ts, sizeOf t < n := by
  intro t ht; have := List.sizeOf_lt_of_mem ht; simp at h; omega

/-- The nodes that the tables tell apart. -/
theorem same_node {n : Nat} (hk : Same Scoped n) {x : NT} (hx : hard x = false) {t t' : Tree}
    {Γ Γ₁ Γ₂ : Names} {r r' : List Token} (hs : sizeOf t < n + 1 ∨ sizeOf t' < n + 1)
    (hr : t.root (.n x) = true) (hr' : t'.root (.n x) = true) (hw : t.wf = true) (hw' : t'.wf = true)
    (h : Scoped Γ t Γ₁) (h' : Scoped Γ t' Γ₂) (hy : t.yield ++ r = t'.yield ++ r')
    (he : End (.n x) t r) (he' : End (.n x) t' r') : t = t' := by
  have hx' : special x = false := by cases x <;> first | rfl | cases hx
  have ho := tables_ok hx
  split at ho
  · obtain ⟨ts, rfl⟩ := root_n hr
    obtain ⟨ts', rfl⟩ := root_n hr'
    obtain ⟨_, a, -⟩ := scoped_kids hx' h
    obtain ⟨_, b, -⟩ := scoped_kids hx' h'
    rw [yield_node, yield_node] at hy
    rw [(known hk).node ho hw hw' a b (hs.imp kids_size kids_size) hy he he']
  · rename_i hsuf
    have h1 : x ≠ .parameterTypeList := by rintro rfl; exact hsuf (by decide)
    have h2 : x ≠ .compoundStatement := by rintro rfl; exact hsuf (by decide)
    have hf : fam x = false := by
      cases x <;> first | rfl | exact absurd (by decide) hsuf
    refine (known hk).list ho hf (fun h => ?_) (hs.imp (by omega) (by omega)) hr hr' hw hw' h h' hy he he'
    obtain ⟨_, a, b⟩ := scoped_kids hx' h
    rw [← b h1 h2]
    have : ∀ Γ, inside x Γ = Γ := by
      intro Γ; unfold inside; split <;> first | rfl | (exact absurd rfl h1) | (exact absurd rfl h2)
    rw [this] at a; exact a

/-- The productions of a nonterminal, one by one. -/
macro "productions" " at " h:ident : tactic => `(tactic| simp only [prods, rules, Rule.N, Rule.O, Rule.P,
  Rule.K, Rule.T, Rule.OId, Rule.oneOfK, Rule.oneOfP, alternatives, List.flatMap_cons, List.flatMap_nil,
  List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
  List.not_mem_nil, or_false] at $h:ident)

theorem next_ok {ss : List Sym} {ts : List Tree} {Γ Γ' : Names} (hr : Tree.roots ss ts = true)
    (hw : Tree.wfList ts = true) (h : Kids Scoped Γ ts Γ') (hne : ss ≠ []) (r : List Token) :
    looks Γ (yields ts ++ r) ∈ firstSeq ss :=
  looks_seq (fun _ _ _ => leaf_scoped) (fun _ _ _ => operator_scoped)
    (fun _ _ _ _ _ r h1 h2 h3 => first_ok _ h1 h2 h3 r) hr hw h hne r

theorem leaf_punct {s : String} {t : Tree} (h : t.root (.t (.punct s)) = true) : t = .leaf (.punct s) := by
  obtain ⟨k, rfl, h⟩ := root_t h
  cases k <;> simp_all [Term.matches]

theorem leaf_kw {s : String} {t : Tree} (h : t.root (.t (.kw s)) = true) : t = .leaf (.kw s) := by
  obtain ⟨k, rfl, h⟩ := root_t h
  cases k <;> simp_all [Term.matches]

/-- `(` before a type name. -/
theorem paren_type {tn : Tree} {Γ Γ' : Names} (hr : tn.root (.n .typeName) = true) (hw : tn.wf = true)
    (h : Scoped Γ tn Γ') (q : List Token) : looks Γ (.punct "(" :: (tn.yield ++ q)) = .parenType := by
  have h1 := first_ok tn hr hw h q
  cases h2 : tn.yield ++ q with
  | nil => rw [h2] at h1; exact absurd h1 (none_first _)
  | cons k r' =>
    rw [h2] at h1
    rw [pair_ok (base_looks Γ k r')]
    have : ∀ m ∈ first .typeName, pair (.punct "(") m = .parenType := by decide
    exact this _ h1

/-- An expression up to `cast-expression` that begins with a type name in parentheses goes on with `{`, or it
is a cast. -/
theorem paren_unary {n : Nat} (hk : Same Scoped n) {tn : Tree} {Γ Γt : Names}
    (t1 : tn.root (.n .typeName) = true) (t2 : tn.wf = true) (t3 : Scoped Γ tn Γt) (u : Tree) {x : NT}
    {Γ₁ : Names} {r q : List Token}
    (hx : x = .primaryExpression ∨ x = .postfixExpression ∨ x = .unaryExpression ∨ x = .castExpression)
    (hs : sizeOf u < n ∨ sizeOf tn < n) (hr : u.root (.n x) = true) (hw : u.wf = true)
    (h : Scoped Γ u Γ₁) (hy : u.yield ++ r = .punct "(" :: (tn.yield ++ .punct ")" :: q)) :
    (∃ q', q = .punct "{" :: q') ∨ x = .castExpression ∧ ∃ c Δ Δ', c.root (.n .castExpression) = true ∧
      c.wf = true ∧ Scoped Δ c Δ' ∧ q = c.yield ++ r := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  have hsp : special x = false := by rcases hx with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨Γ₂, hl, -⟩ := scoped_kids hsp h
  have hin : inside x Γ = Γ := by rcases hx with rfl | rfl | rfl | rfl <;> rfl
  rw [hin] at hl
  rw [yield_node] at hy
  have hne : ss ≠ [] := by
    rintro rfl; cases roots_nil a2
    have := paren_type t1 t2 t3 (.punct ")" :: q)
    rcases hx with rfl | rfl | rfl | rfl <;> exact absurd a1 (by decide)
  have hm := next_ok a2 a3 hl hne r
  rw [hy, paren_type t1 t2 t3] at hm
  have hsz : ∀ t ∈ ts, sizeOf t < sizeOf (Tree.node x ts) := by
    intro t ht; have := List.sizeOf_lt_of_mem ht; simp; omega
  -- the first part
  have down : ∀ {y ss'}, ss = .n y :: ss' →
      (y = .primaryExpression ∨ y = .postfixExpression ∨ y = .unaryExpression) →
      (∃ q', q = .punct "{" :: q') := by
    intro y ss' e hy'
    subst e
    obtain ⟨t, ts, rfl, b1, b2⟩ := roots_cons a2
    cases hl with
    | cons c1 c2 =>
      have := hsz t (by simp)
      rw [yields_cons, List.append_assoc] at hy
      have := paren_unary hk t1 t2 t3 t (x := y) (by rcases hy' with h | h | h <;> simp [h]) (hs.imp (by omega) id) b1
        (wfList_cons a3).1 c1 hy
      rcases this with h | ⟨rfl, -⟩
      · exact h
      · simp at hy'
  -- the type name
  have ty : ∀ {ss'}, ss = .t (.punct "(") :: .n .typeName :: .t (.punct ")") :: ss' →
      ∃ us Δ Δ', Tree.roots ss' us = true ∧ Tree.wfList us = true ∧ Kids Scoped Δ us Δ' ∧ q = yields us ++ r := by
    intro ss' e
    subst e
    obtain ⟨t, ts, rfl, b1, b2⟩ := roots_cons a2
    obtain ⟨t', ts, rfl, b3, b4⟩ := roots_cons b2
    obtain ⟨t'', ts, rfl, b5, b6⟩ := roots_cons b4
    cases leaf_punct b1; cases leaf_punct b5
    obtain ⟨-, w1⟩ := wfList_cons a3
    obtain ⟨w2, w3⟩ := wfList_cons w1
    obtain ⟨-, w4⟩ := wfList_cons w3
    cases hl with
    | cons c1 c2 =>
      cases leaf_scoped c1
      cases c2 with
      | cons c3 c4 =>
        cases c4 with
        | cons c5 c6 =>
          simp only [yields_cons, yield_leaf, List.append_assoc, List.cons_append, List.nil_append,
            List.cons.injEq, true_and] at hy
          have e : t' = tn := by
            refine hk (s := .n .typeName) (hs.imp (fun h => ?_) id) rfl b3 t1 w2 t2 c3 t3 hy ?_ ?_
            · have := hsz t' (by simp); omega
            · rw [end_n]; simp [fam, next, looks_cons, look, raw]; decide
            · rw [end_n]; simp [fam, next, looks_cons, look, raw]; decide
          subst e
          exact ⟨ts, _, _, b6, w4, c6, by simpa using (List.append_cancel_left hy).symm⟩
  have brace : ∀ {ss'}, ss = .t (.punct "(") :: .n .typeName :: .t (.punct ")") :: .t (.punct "{") :: ss' →
      ∃ q', q = .punct "{" :: q' := by
    intro ss' e
    obtain ⟨us, _, _, r1, -, -, e⟩ := ty e
    obtain ⟨t, us, rfl, b, -⟩ := roots_cons r1
    cases leaf_punct b
    exact ⟨_, by rw [e, yields_cons, yield_leaf]; rfl⟩
  rcases hx with rfl | rfl | rfl | rfl
  · productions at a1
    rcases a1 with rfl | rfl | rfl | rfl | rfl <;> exact absurd hm (by decide)
  · productions at a1
    rcases a1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hm (by decide)
      | exact .inl (down rfl (by simp))
      | exact .inl (brace rfl)
  · productions at a1
    rcases a1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hm (by decide)
      | exact .inl (down rfl (by simp))
  · productions at a1
    rcases a1 with rfl | rfl
    · exact .inl (down rfl (by simp))
    · obtain ⟨us, _, _, r1, w1, k1, e⟩ := ty rfl
      obtain ⟨c, us, rfl, b, b'⟩ := roots_cons r1
      cases roots_nil b'
      cases k1 with
      | cons k1 k2 =>
        exact .inr ⟨rfl, c, _, _, b, (wfList_cons w1).1, k1, by rw [e, yields_cons, yields_nil, List.append_nil]⟩
termination_by sizeOf u

theorem next_punct {o : String} (h : o ≠ ",") (r : List Token) : next (.punct o :: r) = .punct o := by
  unfold next; rw [looks_cons]
  split
  · rename_i h; cases h.1; rfl
  · split
    · rename_i h'; cases h'.1; exact absurd rfl h
    · split
      · rename_i h; cases h.1; rfl
      · rfl

/-- The operators between expressions, other than assignment and the comma. -/
def binOps : List Look :=
  ["?", "||", "&&", "|", "^", "&", "==", "!=", "<", ">", "<=", ">=", "<<", ">>", "+", "-", "*", "/", "%"].map .punct

def chainL : List NT :=
  [.conditionalExpression, .logicalOrExpression, .logicalAndExpression, .inclusiveOrExpression,
    .exclusiveOrExpression, .andExpression, .equalityExpression, .relationalExpression, .shiftExpression,
    .additiveExpression, .multiplicativeExpression, .castExpression]

/-- What an expression up to `conditional-expression` begins with: a unary expression, or a cast. -/
theorem left_unary (c : Tree) {x : NT} {Γ Γ₁ : Names} (hx : x ∈ chainL) (hr : c.root (.n x) = true)
    (hw : c.wf = true) (h : Scoped Γ c Γ₁) :
    (∃ u q Γu, u.root (.n .unaryExpression) = true ∧ u.wf = true ∧ Scoped Γ u Γu ∧ sizeOf u < sizeOf c ∧
      c.yield = u.yield ++ q ∧ (q = [] ∨ ∃ o q', q = .punct o :: q' ∧ .punct o ∈ binOps)) ∨
    ∃ tn Γt c' Δ Δ' q, tn.root (.n .typeName) = true ∧ tn.wf = true ∧ Scoped Γ tn Γt ∧
      sizeOf tn < sizeOf c ∧ c'.root (.n .castExpression) = true ∧ c'.wf = true ∧ Scoped Δ c' Δ' ∧
      c.yield = .punct "(" :: (tn.yield ++ .punct ")" :: (c'.yield ++ q)) := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  have hsp : special x = false := by
    have : chainL.all (fun x => !special x) = true := by decide
    simpa using List.all_eq_true.1 this x hx
  have hin : inside x Γ = Γ := by
    unfold inside; split <;> first | rfl | (exact absurd hx (by decide))
  obtain ⟨Γ₂, hl, -⟩ := scoped_kids hsp h
  rw [hin] at hl
  have hsz : ∀ t ∈ ts, sizeOf t < sizeOf (Tree.node x ts) := by
    intro t ht; have := List.sizeOf_lt_of_mem ht; simp; omega
  by_cases hc : x = .castExpression
  · subst hc
    productions at a1
    rcases a1 with rfl | rfl
    · obtain ⟨u, ts, rfl, b1, b2⟩ := roots_cons a2
      cases roots_nil b2
      cases hl with
      | cons c1 _ =>
        exact .inl ⟨u, [], _, b1, (wfList_cons a3).1, c1, hsz u (by simp),
          by rw [yield_node, yields_cons, yields_nil], .inl rfl⟩
    · obtain ⟨t, ts, rfl, b1, b2⟩ := roots_cons a2
      obtain ⟨t', ts, rfl, b3, b4⟩ := roots_cons b2
      obtain ⟨t'', ts, rfl, b5, b6⟩ := roots_cons b4
      obtain ⟨c, ts, rfl, b7, b8⟩ := roots_cons b6
      cases roots_nil b8
      cases leaf_punct b1; cases leaf_punct b5
      obtain ⟨-, w1⟩ := wfList_cons a3
      obtain ⟨w2, w3⟩ := wfList_cons w1
      obtain ⟨-, w4⟩ := wfList_cons w3
      cases hl with
      | cons c1 c2 =>
        cases leaf_scoped c1
        cases c2 with
        | cons c3 c4 =>
          cases c4 with
          | cons c5 c6 =>
            cases c6 with
            | cons c7 _ =>
              exact .inr ⟨t', _, c, _, _, [], b3, w2, c3, hsz t' (by simp), b7, (wfList_cons w4).1, c7,
                by simp [yield_node, yields_cons, yields_nil, yield_leaf]⟩
  · have hp : chainL.all (fun x => x == .castExpression || (prods x).all fun ss => match ss with
        | [.n y] => chainL.contains y
        | .n y :: .t (.punct o) :: _ => chainL.contains y && binOps.contains (.punct o)
        | _ => false) = true := by decide +kernel
    have := List.all_eq_true.1 hp x hx
    rw [show (x == NT.castExpression) = false by simpa using hc, Bool.false_or] at this
    have := List.all_eq_true.1 this ss a1
    have key : ∃ y ss', ss = .n y :: ss' ∧ y ∈ chainL ∧ (ss' = [] ∨ ∃ o r, ss' = .t (.punct o) :: r ∧ .punct o ∈ binOps) := by
      split at this
      · exact ⟨_, _, rfl, List.contains_iff_mem.1 this, .inl rfl⟩
      · simp only [Bool.and_eq_true] at this
        exact ⟨_, _, rfl, List.contains_iff_mem.1 this.1, .inr ⟨_, _, rfl, List.contains_iff_mem.1 this.2⟩⟩
      · cases this
    obtain ⟨y, ss', rfl, hy, he⟩ := key
    obtain ⟨t, ts, rfl, b1, b2⟩ := roots_cons a2
    cases hl with
    | cons c1 _ =>
      have := hsz t (by simp)
      have tail : yields ts = [] ∨ ∃ o q', yields ts = .punct o :: q' ∧ .punct o ∈ binOps := by
        rcases he with rfl | ⟨o, r, rfl, ho⟩
        · cases roots_nil b2; exact .inl yields_nil
        · obtain ⟨t', ts, rfl, b3, -⟩ := roots_cons b2
          cases leaf_punct b3
          exact .inr ⟨o, _, by rw [yields_cons, yield_leaf]; rfl, ho⟩
      rcases left_unary t hy b1 (wfList_cons a3).1 c1 with
        ⟨u, q, Γu, d1, d2, d3, d4, d5, d6⟩ | ⟨tn, Γt, c', Δ, Δ', q, d1, d2, d3, d4, d5, d6, d7, d8⟩
      · refine .inl ⟨u, q ++ yields ts, Γu, d1, d2, d3, by omega, by rw [yield_node, yields_cons, d5, List.append_assoc], ?_⟩
        rcases d6 with rfl | ⟨o, q', rfl, ho⟩
        · simpa using tail
        · exact .inr ⟨o, _, rfl, ho⟩
      · exact .inr ⟨tn, Γt, c', Δ, Δ', q ++ yields ts, d1, d2, d3, by omega, d5, d6, d7,
          by rw [yield_node, yields_cons, d8]; simp⟩
termination_by sizeOf c

/-- `sizeof` with an expression, and with a type name. -/
theorem clash_sizeof {n : Nat} (hk : Same Scoped n) {u tn : Tree} {Γ Γu Γt : Names} {r r' : List Token}
    (hs : sizeOf u < n ∨ sizeOf tn < n) (u1 : u.root (.n .unaryExpression) = true) (u2 : u.wf = true)
    (u3 : Scoped Γ u Γu) (t1 : tn.root (.n .typeName) = true) (t2 : tn.wf = true) (t3 : Scoped Γ tn Γt)
    (hy : u.yield ++ r = .punct "(" :: (tn.yield ++ .punct ")" :: r')) (he : next r' ∉ unaryCont) : False := by
  rcases paren_unary hk t1 t2 t3 u (.inr (.inr (.inl rfl))) hs u1 u2 u3 hy with ⟨q, rfl⟩ | ⟨h, -⟩
  · rw [next_punct (by decide)] at he; exact he (by decide)
  · cases h

/-- A unary expression, and a cast. -/
theorem clash_cast {n : Nat} (hk : Same Scoped n) {u tn c : Tree} {Γ Γu Γt Δ Δ' : Names} {r q : List Token}
    (hs : sizeOf u < n ∨ sizeOf tn < n) (u1 : u.root (.n .unaryExpression) = true) (u2 : u.wf = true)
    (u3 : Scoped Γ u Γu) (t1 : tn.root (.n .typeName) = true) (t2 : tn.wf = true) (t3 : Scoped Γ tn Γt)
    (c1 : c.root (.n .castExpression) = true) (c2 : c.wf = true) (c3 : Scoped Δ c Δ')
    (hy : u.yield ++ r = .punct "(" :: (tn.yield ++ .punct ")" :: (c.yield ++ q))) : False := by
  rcases paren_unary hk t1 t2 t3 u (.inr (.inr (.inl rfl))) hs u1 u2 u3 hy with ⟨q', h⟩ | ⟨h, -⟩
  · have := first_ok c c1 c2 c3 q
    rw [h] at this
    exact absurd this (by simp [looks_cons, look]; decide)
  · cases h

/-- An assignment, and an expression without one. -/
theorem clash_assign {n : Nat} (hk : Same Scoped n) {c u : Tree} {Γ Γc Γu : Names} {o : String}
    {r r' : List Token} (hs : sizeOf c < n ∨ sizeOf u < n) (c1 : c.root (.n .conditionalExpression) = true)
    (c2 : c.wf = true) (c3 : Scoped Γ c Γc) (u1 : u.root (.n .unaryExpression) = true) (u2 : u.wf = true)
    (u3 : Scoped Γ u Γu) (ho : .punct o ∈ first .assignmentOperator)
    (hy : c.yield ++ r = u.yield ++ .punct o :: r') (he : next r ∉ assignCont) : False := by
  have hco : o ≠ "," := by rintro rfl; revert ho; decide
  have ho1 : .punct o ∉ unaryCont := by
    have : ∀ l ∈ first .assignmentOperator, l ∉ unaryCont := by decide
    exact this _ ho
  rcases left_unary c (by decide) c1 c2 c3 with
    ⟨v, q, Γv, d1, d2, d3, d4, d5, d6⟩ | ⟨tn, Γt, c', Δ, Δ', q, d1, d2, d3, d4, d5, d6, d7, d8⟩
  · rw [d5, List.append_assoc] at hy
    have e : v = u := by
      refine hk (s := .n .unaryExpression) (hs.imp (by omega) id) rfl d1 u1 d2 u2 d3 u3 hy ?_ ?_
      · rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]
        rcases d6 with rfl | ⟨o', q', rfl, h⟩
        · intro h; exact he (sub_mem (a := unaryCont) (by decide) h)
        · have : ∀ l ∈ binOps, l ∉ cont .unaryExpression := by decide
          rw [List.cons_append, next_punct]
          · exact this _ h
          · rintro rfl; revert h; decide
      · rw [end_n]; simp only [fam, Bool.false_eq_true, ite_false]
        rw [next_punct hco]; exact ho1
    subst e
    have hy := List.append_cancel_left hy
    rcases d6 with rfl | ⟨o', q', rfl, h⟩
    · rw [List.nil_append] at hy
      rw [hy, next_punct hco] at he
      exact he (List.mem_append_left _ ho)
    · simp only [List.cons_append, List.cons.injEq, Token.punct.injEq] at hy
      rw [hy.1] at h
      have : ∀ l ∈ first .assignmentOperator, l ∉ binOps := by decide
      exact this _ ho h
  · rw [d8] at hy
    refine clash_cast hk (hs.symm.imp id (by omega)) u1 u2 u3 d1 d2 d3 d5 d6 d7 (q := q ++ r) (r := .punct o :: r') ?_
    rw [← hy]; simp

end safecc.Front.Scoping
