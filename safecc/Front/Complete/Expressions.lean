-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Parts

/-!
# The parser reads the expressions
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

@[simp] theorem yield_pt (p : String) : (pt p).yield = [.punct p] := yield_leaf _
@[simp] theorem yield_kw (p : String) : (kw p).yield = [.kw p] := yield_leaf _
@[simp] theorem yield_idt (p : String) : (idt p).yield = [.ident p] := yield_leaf _

/-- The tokens of the parts of a node that is known. -/
macro "tokens_at" h:ident g:ident : tactic => `(tactic|
  simp only [yield_node, yields_cons, yields_nil, yields_append, yield_pt, yield_kw, yield_idt, yield_leaf, List.append_nil,
    List.cons_append, List.nil_append, List.append_assoc, List.length_cons, List.length_append] at $h:ident $g:ident)

/-- The fuel is enough. -/
macro "enough_fuel" : tactic => `(tactic| first | omega | (simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil]; omega))

/-- This token ends what is before it. -/
macro "ends_here" : tactic => `(tactic| (rw [next_punct (by decide)]; decide))

theorem ExprIs.of {k : Nat} {t : Tree} {e : Expr} (h : e.level = k) (h1 : e.raw = t) : ExprIs k t e :=
  ⟨by omega, by rw [Expr.at_of h]; exact h1⟩

theorem parenType_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N) (h : Is .typeName t Γ Γ')
    {s : PState} {r : List Token} {n : Nat} (ha : At s Γ (.punct "(" :: (t.yield ++ .punct ")" :: r)))
    (hn : 32 * (t.yield ++ .punct ")" :: r).length + 32 ≤ n) :
    Runs (parenType n) s fun a s' => At s' Γ' r ∧ a.tree = t := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold parenType
  refine (runs_expectP ha).bind fun _ s1 h1 => ?_
  refine (g.type hs h s1 _ n (by rw [next_punct (by decide)]; decide) h1.1 (by omega)).bind fun a s2 h2 => ?_
  exact (runs_expectP h2.1).bind fun _ s3 h3 => .pure ⟨h3.1, h2.2⟩

/-- The postfix operators behind an expression. -/
theorem postfixRest_loop (g : Good N) : ∀ (l : List (List Tree)) {Γ Γ' : Names} {e : Expr} {b : Tree} {s : PState}
    {r : List Token} {n : Nat}, Steps .postfixExpression l Γ Γ' → (∀ us ∈ l, ∀ u ∈ us, sizeOf u < N) →
    ExprIs 15 b e → At s Γ (yieldss l ++ r) → next r ∉ postCont → 32 * (yieldss l ++ r).length + 1 ≤ n →
    Runs (postfixRest n e) s fun e' s' => At s' Γ' r ∧
      ExprIs 15 (l.foldl (fun t us => .node .postfixExpression (t :: us)) b) e'
  | [], Γ, _, e, b, s, r, n, hl, _, he, ha, hr, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hl
    have ha : At s Γ r := by simpa [yieldss] using ha
    unfold postfixRest
    refine .step (peek_eq ha) ?_
    have q := fun p hp hc => head_punct (p := p) hr hp hc
    split
    · exact absurd ‹_› (q _ (by decide) (by decide))
    · exact absurd ‹_› (q _ (by decide) (by decide))
    · exact absurd ‹_› (q _ (by decide) (by decide))
    · exact absurd ‹_› (q _ (by decide) (by decide))
    · exact absurd ‹_› (q _ (by decide) (by decide))
    · exact absurd ‹_› (q _ (by decide) (by decide))
    · exact .pure ⟨ha, he⟩
  | us :: l, Γ, Γ', e, b, s, r, n, hl, hz, he, ha, hr, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hl with
    | cons h1 _ h2 h3 =>
    have hz' : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N := fun v hv => hz v (by simp [hv])
    have hz0 : ∀ u ∈ us, sizeOf u < N := hz us (by simp)
    rw [show sufs .postfixExpression = [[.t (.punct "["), .n .expression, .t (.punct "]")],
      [.t (.punct "("), .n .argumentExpressionList, .t (.punct ")")], [.t (.punct "("), .t (.punct ")")],
      [.t (.punct "."), .t .ident], [.t (.punct "->"), .t .ident], [.t (.punct "++")], [.t (.punct "--")]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    have e1 : yieldss (us :: l) ++ r = yields us ++ (yieldss l ++ r) := by simp [yieldss]
    rw [e1] at ha hn
    unfold postfixRest
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨t, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (g.expr (j := 0) (k := 0) (hz0 _ (by simp)) (by omega) (by omega) (by omega) h4 s1 _ n
        (by ends_here) a1.1 (by enough_fuel)).bind fun i s2 a2 => ?_
      refine (runs_expectP a2.1).bind fun _ s3 a3 => ?_
      refine postfixRest_loop g l h3 hz' (.of rfl ?_) a3.1 hr (by enough_fuel)
      rw [← a2.2.2, ← he.2]; unfold Expr.raw; rfl
    · obtain ⟨t, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      have h5 := h4.first (.punct ")" :: (yieldss l ++ r))
      refine (runs_eatP_no a1.1 (first_punct h5 (by decide) (by decide) (by decide))).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine (g.args (hz0 _ (by simp)) h4 _ _ n (by simp) (by simpa using a1.1) (by enough_fuel)).bind fun i s2 a2 => ?_
      refine postfixRest_loop g l h3 hz' (.of rfl ?_) a2.1 hr (by enough_fuel)
      rw [← a2.2.2, ← he.2]; unfold Expr.raw; rw [ite_eq_right (by simp [a2.2.1])]; rfl
    · obtain ⟨rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (runs_eatP a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      refine postfixRest_loop g l h3 hz' (.of rfl ?_) a2.1 hr (by enough_fuel)
      rw [← he.2]; unfold Expr.raw; rfl
    · obtain ⟨y, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (runs_expectIdent a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      refine postfixRest_loop g l h3 hz' (.of rfl ?_) a2.1 hr (by enough_fuel)
      rw [← he.2]; unfold Expr.raw; rfl
    · obtain ⟨y, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (runs_expectIdent a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      refine postfixRest_loop g l h3 hz' (.of rfl ?_) a2.1 hr (by enough_fuel)
      rw [← he.2]; unfold Expr.raw; rfl
    · obtain ⟨rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine postfixRest_loop g l h3 hz' (.of rfl ?_) a1.1 hr (by enough_fuel)
      rw [← he.2]; unfold Expr.raw; rfl
    · obtain ⟨rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine postfixRest_loop g l h3 hz' (.of rfl ?_) a1.1 hr (by enough_fuel)
      rw [← he.2]; unfold Expr.raw; rfl

/-- `( )` around a type name and a list of initializers, behind the parentheses. -/
theorem compoundLit_reads (g : Good N) {t : Tree} {b : Bool} {T : TypeName} {Γ Γ' : Names} (hs : sizeOf t < N)
    (h : Is .initializerList t Γ Γ') {s : PState} {r : List Token} {n : Nat}
    (ha : At s Γ (.punct "{" :: (t.yield ++ (if b then [.punct ","] else []) ++ .punct "}" :: r)))
    (hn : 32 * (t.yield ++ (if b then [Token.punct ","] else []) ++ .punct "}" :: r).length + 32 ≤ n) :
    Runs (compoundLit n T) s fun e s' => At s' Γ' r ∧
      ExprIs 15 (.node .postfixExpression ([pt "(", T.tree, pt ")", pt "{", t] ++ optIf b (pt ",") ++ [pt "}"])) e := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold compoundLit
  refine (runs_expectP ha).bind fun _ s1 a1 => ?_
  refine (g.items hs h b _ r n (by simp) (by simpa using a1.1) (by
      simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at hn ⊢; omega)).bind ?_
  rintro ⟨is, c⟩ s2 ⟨a2, rfl, a3⟩
  exact .pure ⟨a2, .of rfl (by rw [← a3]; unfold Expr.raw; rfl)⟩

/-- `primary-expression` (§6.5.1). -/
theorem primary_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (h : Is .primaryExpression t Γ Γ') : Reads [] 5 primary t.yield Γ Γ' (ExprIs 16 t) := by
  intro s r n _ ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 := h.first r
  obtain ⟨ss, ts, rfl, h1, h2, h3⟩ := h.parts rfl (by decide) (by decide)
  rw [show prods .primaryExpression = [[.t .ident], [.n .constant], [.t .string],
    [.t (.punct "("), .n .expression, .t (.punct ")")], [.n .genericSelection]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  unfold primary
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨y, rfl, rfl⟩ := h2.shape
    have ht : Γ'.typedef y = false := by
      cases h.rule with
      | plain hp => cases hp
      | name ht => exact ht
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine get_bind ?_
    rw [ha.names.typedef, ht]
    refine (runs_advance ha).bind fun _ s1 a1 => .pure ⟨a1.1, .of rfl ?_⟩
    unfold Expr.raw; rfl
  · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
    obtain ⟨ss, ts, rfl, h5, h6, -⟩ := h4.parts rfl (by decide) (by decide)
    rw [show prods .constant = [[.t .intConst], [.t .floatConst], [.n .enumerationConstant], [.t .charConst]]
      from rfl] at h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with rfl | rfl | rfl | rfl
    · obtain ⟨k, hk, rfl, rfl⟩ := h6.shape
      cases k <;> simp [Term.matches] at hk
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => .pure ⟨a1.1, .of rfl ?_⟩
      unfold Expr.raw; rfl
    · obtain ⟨k, hk, rfl, rfl⟩ := h6.shape
      cases k <;> simp [Term.matches] at hk
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => .pure ⟨a1.1, .of rfl ?_⟩
      unfold Expr.raw; rfl
    · obtain ⟨v, _, h7, rfl, rfl⟩ := h6.shape
      obtain ⟨vs, rfl⟩ := root_n h7.root
      cases h4.rule with
      | plain hp => cases hp
    · obtain ⟨k, hk, rfl, rfl⟩ := h6.shape
      cases k <;> simp [Term.matches] at hk
      tokens_at ha hn
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => .pure ⟨a1.1, .of rfl ?_⟩
      unfold Expr.raw; rfl
  · obtain ⟨k, hk, rfl, rfl⟩ := h2.shape
    cases k <;> simp [Term.matches] at hk
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => .pure ⟨a1.1, .of rfl ?_⟩
    unfold Expr.raw; rfl
  · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
    have hz : sizeOf u < N := by simp at hs; omega
    tokens_at ha hn
    tokens_at h0 hs
    refine .step (peek_eq ha) ?_
    have h5 := h4.first (.punct ")" :: r)
    refine .step (typeAt1_eq ha (first_kw h5 (by decide))) ?_
    have h6 : typeNext Γ (u.yield ++ .punct ")" :: r) = false := by
      cases h7 : typeNext Γ (u.yield ++ .punct ")" :: r) with
      | false => rfl
      | true => rw [looks_cons, ite_eq_left ⟨rfl, h7⟩] at h0; revert h0; decide
    rw [h6]
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine (g.expr (j := 0) (k := 0) hz (by omega) (by omega) (by omega) h4 s1 _ n
      (by ends_here) a1.1 (by enough_fuel)).bind fun i s2 a2 => ?_
    refine (runs_expectP a2.1).bind fun _ s3 a3 => .pure ⟨a3.1, .of rfl ?_⟩
    rw [← a2.2.2]; unfold Expr.raw; rfl
  · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
    obtain ⟨ss, ts, rfl, h5, h6, -⟩ := h4.parts rfl (by decide) (by decide)
    rw [show prods .genericSelection = [[.t (.kw "_Generic"), .t (.punct "("), .n .assignmentExpression,
      .t (.punct ","), .n .genericAssocList, .t (.punct ")")]] from rfl] at h5
    cases List.mem_singleton.1 h5
    obtain ⟨c, _, h7, l, _, h8, rfl, rfl⟩ := h6.shape
    have hz : sizeOf c < N ∧ sizeOf l < N := by simp at hs; omega
    tokens_at ha hn
    refine .step (peek_eq ha) ?_
    refine (runs_advance ha).bind fun _ s1 a1 => ?_
    refine (runs_expectP a1.1).bind fun _ s2 a2 => ?_
    refine (g.expr (j := 1) (k := 1) hz.1 (by omega) (by omega) (by omega) h7 s2 _ n
      (by rcases next_comma (l.yield ++ .punct ")" :: r) with e | e <;> rw [e] <;> decide) a2.1 (by enough_fuel)).bind fun i s3 a3 => ?_
    refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
    refine (g.generic hz.2 h8 s4 _ n (by ends_here) a4.1 (by enough_fuel)).bind fun as s5 a5 => ?_
    refine (runs_expectP a5.1).bind fun _ s6 a6 => .pure ⟨a6.1, .of rfl ?_⟩
    rw [← a3.2.2, ← a5.2]; unfold Expr.raw; rfl

/-! ## From `postfix-expression` to `cast-expression` -/

/-- What is behind the parentheses around a type name: the braces of a compound literal and its postfix operators. -/
theorem compound_reads (g : Good N) {t b : Tree} {T : TypeName} {c : Bool} {l : List (List Tree)} {Γ Γ₁ Γ' : Names}
    (hs : sizeOf t < N) (h : Is .initializerList t Γ Γ₁) (hl : Steps .postfixExpression l Γ₁ Γ')
    (hz : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N)
    (hb : b = .node .postfixExpression ([pt "(", T.tree, pt ")", pt "{", t] ++ optIf c (pt ",") ++ [pt "}"]))
    {s : PState} {r : List Token} {n : Nat} (hr : next r ∉ postCont)
    (ha : At s Γ (.punct "{" :: (t.yield ++ (if c then [.punct ","] else []) ++ .punct "}" :: (yieldss l ++ r))))
    (hn : 32 * (t.yield ++ (if c then [Token.punct ","] else []) ++ .punct "}" :: (yieldss l ++ r)).length + 32 ≤ n) :
    Runs (compoundLit n T >>= postfixRest n) s fun e s' => At s' Γ' r ∧
      ExprIs 15 (l.foldl (fun t us => .node .postfixExpression (t :: us)) b) e := by
  subst hb
  refine (compoundLit_reads g hs h ha hn).bind fun e s1 a1 => ?_
  exact postfixRest_loop g l hl hz a1.2 a1.1 hr (by
    simp only [List.append_assoc, List.length_append, List.length_cons] at hn ⊢; omega)

/-- The two ways in which a postfix expression begins: with a primary expression, or with a compound literal. -/
theorem postfix_cases {t : Tree} {Γ Γ' : Names} (h : Is .postfixExpression t Γ Γ') :
    ∃ b l Γ₀, t = rebuild .postfixExpression b l ∧ Steps .postfixExpression l Γ₀ Γ' ∧
      t.yield = yields b ++ yieldss l ∧ (∀ u ∈ b, sizeOf u < sizeOf t) ∧ (∀ us ∈ l, ∀ u ∈ us, sizeOf u < sizeOf t) ∧
      ((∃ p, b = [p] ∧ Is .primaryExpression p Γ Γ₀) ∨
        ∃ T i c Γ₁, b = [pt "(", T, pt ")", pt "{", i] ++ optIf c (pt ",") ++ [pt "}"] ∧ Is .typeName T Γ Γ₁ ∧
          Is .initializerList i Γ₁ Γ₀) := by
  obtain ⟨sb, b, l, Γ₀, h1, h2, h3, -, h5, h6, h7, h8⟩ := h.steps rfl (by decide) (by decide)
  refine ⟨b, l, Γ₀, h1, h5, h6, h7, h8, ?_⟩
  rw [show bases .postfixExpression = [[.n .primaryExpression],
    [.t (.punct "("), .n .typeName, .t (.punct ")"), .t (.punct "{"), .n .initializerList, .t (.punct "}")],
    [.t (.punct "("), .n .typeName, .t (.punct ")"), .t (.punct "{"), .n .initializerList, .t (.punct ","),
      .t (.punct "}")]] from rfl] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rcases h2 with rfl | rfl | rfl
  · obtain ⟨p, _, h4, rfl, rfl⟩ := h3.shape; exact .inl ⟨p, rfl, h4⟩
  · obtain ⟨T, _, h4, i, _, h9, rfl, rfl⟩ := h3.shape; exact .inr ⟨T, i, false, _, rfl, h4, h9⟩
  · obtain ⟨T, _, h4, i, _, h9, rfl, rfl⟩ := h3.shape; exact .inr ⟨T, i, true, _, rfl, h4, h9⟩

/-- The tokens of a compound literal. -/
theorem yields_compound (T i : Tree) (c : Bool) :
    yields ([pt "(", T, pt ")", pt "{", i] ++ optIf c (pt ",") ++ [pt "}"]) = .punct "(" :: (T.yield ++
      .punct ")" :: .punct "{" :: (i.yield ++ (if c then [.punct ","] else []) ++ [.punct "}"])) := by
  cases c <;> simp [optIf, yields_cons, yields_nil]

theorem typeNext_of {Γ : Names} {r : List Token} {L : List Look} (h : looks Γ r ∈ L) (hn : .none ∉ L)
    (hl : ∀ l ∈ L, beginsType l = true) : typeNext Γ r = true := by
  cases r with
  | nil => exact absurd h hn
  | cons t r => rw [typeNext, ← base_looks Γ t r, beginsType_base]; exact hl _ h

/-- Specifiers do not begin with `__counted_by`, which is refused there. -/
theorem specs_counted {x : NT} (hx : x = .specifierQualifierList ∨ x = .declarationSpecifiers) {t : Tree}
    {Γ Γ' : Names} (h : Is x t Γ Γ') (r : List Token) : (t.yield ++ r).head? ≠ some (.kw "__counted_by") := by
  obtain ⟨ss, ts, rfl, h1, h2, h3⟩ := h.parts (by rcases hx with rfl | rfl <;> rfl)
    (by rcases hx with rfl | rfl <;> decide) (by rcases hx with rfl | rfl <;> decide)
  obtain ⟨y, ss, rfl, hy⟩ : ∃ y ss', ss = .n y :: ss' ∧ (y = .typeQualifier ∨ .kw "__counted_by" ∉ first y) := by
    rcases hx with rfl | rfl
    · rw [show prods .specifierQualifierList = [[.n .typeSpecifier, .n .specifierQualifierList], [.n .typeSpecifier],
        [.n .typeQualifier, .n .specifierQualifierList], [.n .typeQualifier],
        [.n .alignmentSpecifier, .n .specifierQualifierList], [.n .alignmentSpecifier]] from rfl] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩
    · rw [show prods .declarationSpecifiers = [[.n .storageClassSpecifier, .n .declarationSpecifiers],
        [.n .storageClassSpecifier], [.n .typeSpecifier, .n .declarationSpecifiers], [.n .typeSpecifier],
        [.n .typeQualifier, .n .declarationSpecifiers], [.n .typeQualifier],
        [.n .functionSpecifier, .n .declarationSpecifiers], [.n .functionSpecifier],
        [.n .alignmentSpecifier, .n .declarationSpecifiers], [.n .alignmentSpecifier]] from rfl] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩
  obtain ⟨u, ts, _, rfl, h4, h5⟩ := h2.one
  rw [yield_node, yields_cons, List.append_assoc]
  rcases hy with rfl | hy
  · obtain ⟨ss', us, rfl, h6, h7, -⟩ := h4.parts rfl (by decide) (by decide)
    rw [show prods .typeQualifier = [[.t (.kw "const")], [.t (.kw "restrict")], [.t (.kw "volatile")], [.t (.kw "_Atomic")],
      [.t (.kw "__counted_by"), .t (.punct "("), .t .ident, .t (.punct ")")]] from rfl] at h6
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
    rcases h6 with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨rfl, -⟩ := h7.shape; simp [yield_node, yields_cons]
    · obtain ⟨rfl, -⟩ := h7.shape; simp [yield_node, yields_cons]
    · obtain ⟨rfl, -⟩ := h7.shape; simp [yield_node, yields_cons]
    · obtain ⟨rfl, -⟩ := h7.shape; simp [yield_node, yields_cons]
    · obtain ⟨n, rfl, -⟩ := h7.shape
      rcases hx with rfl | rfl <;> cases h3
  · exact first_kw (h4.first _) hy

/-- A type begins with a type name, and the parser sees it. -/
theorem type_next {T : Tree} {Γ Γ' : Names} (h : Is .typeName T Γ Γ') (r : List Token) :
    typeNext Γ (T.yield ++ r) = true ∧ (T.yield ++ r).head? ≠ some (.kw "__counted_by") := by
  refine ⟨typeNext_of (h.first r) (by decide) (by decide), ?_⟩
  obtain ⟨ss, ts, rfl, h1, h2, h3, h4, -, h5⟩ := h.node
  rw [show prods .typeName = [[.n .specifierQualifierList, .n .abstractDeclarator], [.n .specifierQualifierList]]
    from rfl] at h1
  have h6 : ∃ ss', ss = .n .specifierQualifierList :: ss' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨ss', rfl⟩ := h6
  obtain ⟨u, ts, rfl, -, -⟩ := roots_cons h2
  cases h5 with
  | plain hp => cases hp
  | typeName _ h7 =>
    obtain ⟨v, vs, _, e, h8, -⟩ := (Part.mk h2 h3 h4 h7).one
    cases e
    rw [yield_node, yields_cons, List.append_assoc]
    exact specs_counted (.inl rfl) h8 _

theorem paren_no_type {Γ : Names} {t : Token} {r : List Token} {L : List Look} (h : looks Γ (t :: r) ∈ L)
    (hl : .parenType ∉ L) (ht : t = .punct "(") : typeNext Γ r = false := by
  cases h1 : typeNext Γ r with
  | false => rfl
  | true => rw [looks_cons, ite_eq_left ⟨ht, h1⟩] at h; exact absurd h hl

/-- A compound literal where a primary expression is read. -/
theorem primary_compound (g : Good N) {T i : Tree} {c : Bool} {Γ Γ₁ Γ' : Names} (hT : sizeOf T < N)
    (hi : sizeOf i < N) (h1 : Is .typeName T Γ Γ₁) (h2 : Is .initializerList i Γ₁ Γ')
    {s : PState} {r : List Token} {n : Nat}
    (ha : At s Γ (yields ([pt "(", T, pt ")", pt "{", i] ++ optIf c (pt ",") ++ [pt "}"]) ++ r))
    (hn : 32 * (yields ([pt "(", T, pt ")", pt "{", i] ++ optIf c (pt ",") ++ [pt "}"]) ++ r).length + 1 ≤ n) :
    Runs (primary n) s fun e s' => At s' Γ' r ∧
      ExprIs 15 (.node .postfixExpression ([pt "(", T, pt ")", pt "{", i] ++ optIf c (pt ",") ++ [pt "}"])) e := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [yields_compound] at ha hn
  simp only [List.cons_append, List.append_assoc, List.nil_append, List.length_cons, List.length_append] at ha hn
  unfold primary
  refine .step (peek_eq ha) ?_
  obtain ⟨h3, h4⟩ := type_next h1 (.punct ")" :: .punct "{" :: (i.yield ++ ((if c = true then [.punct ","] else []) ++ .punct "}" :: r)))
  refine .step (typeAt1_eq ha h4) ?_
  rw [h3]
  refine (parenType_reads g hT h1 ha (by enough_fuel)).bind ?_
  rintro T s1 ⟨a1, rfl⟩
  refine .step (isP_eq a1 "{") ?_
  exact compoundLit_reads g hi h2 (by simpa using a1) (by enough_fuel)

/-- A postfix expression where a unary expression is read. -/
theorem primary_postfix (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (h : Is .postfixExpression t Γ Γ') {s : PState} {r : List Token} {n : Nat} (hr : next r ∉ postCont)
    (ha : At s Γ (t.yield ++ r)) (hn : 32 * (t.yield ++ r).length + 5 ≤ n) :
    Runs (primary n >>= postfixRest n) s fun e s' => At s' Γ' r ∧ ExprIs 15 t e := by
  obtain ⟨b, l, Γ₀, rfl, h1, h2, h3, h4, h5⟩ := postfix_cases h
  rw [h2, List.append_assoc] at ha hn
  have hz : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N := fun us hu u hv => by have := h4 us hu u hv; omega
  rcases h5 with ⟨p, rfl, h6⟩ | ⟨T, i, c, Γ₁, rfl, h6, h7⟩
  · tokens_at ha hn
    refine (primary_reads g (by have := h3 p (by simp); omega) h6 s _ n (by simp) ha (by enough_fuel)).bind fun e s1 a1 => ?_
    exact postfixRest_loop g l h1 hz a1.2.up a1.1 hr (by enough_fuel)
  · have hT : sizeOf T < N := by have := h3 T (by simp); omega
    have hi : sizeOf i < N := by have := h3 i (by simp); omega
    refine (primary_compound g hT hi h6 h7 ha (by omega)).bind fun e s1 a1 => ?_
    exact postfixRest_loop g l h1 hz a1.2 a1.1 hr (by simp only [List.length_append] at hn ⊢; omega)

theorem postfixRest_stop {s : PState} {Γ : Names} {r : List Token} {n : Nat} {e : Expr} (ha : At s Γ r)
    (hr : next r ∉ postCont) (hn : 1 ≤ n) {Q : Expr → PState → Prop} (hq : Q e s) : Runs (postfixRest n e) s Q := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold postfixRest
  refine .step (peek_eq ha) ?_
  have q := fun p hp hc => head_punct (p := p) hr hp hc
  split
  · exact absurd ‹_› (q _ (by decide) (by decide))
  · exact absurd ‹_› (q _ (by decide) (by decide))
  · exact absurd ‹_› (q _ (by decide) (by decide))
  · exact absurd ‹_› (q _ (by decide) (by decide))
  · exact absurd ‹_› (q _ (by decide) (by decide))
  · exact absurd ‹_› (q _ (by decide) (by decide))
  · exact .pure hq

/-- Where a postfix expression begins, `unary` reads one. -/
theorem unary_postfix {s : PState} {Γ : Names} {r : List Token} {n : Nat} (ha : At s Γ r)
    (h : looks Γ r ∈ first .postfixExpression) {Q : Expr → PState → Prop} (k : Runs (primary n >>= postfixRest n) s Q) :
    Runs (unary (n + 1)) s Q := by
  unfold unary
  refine .step (peek_eq ha) ?_
  have q := fun p hp h1 h2 => first_punct (p := p) h hp h1 h2
  have q' := fun p hp => first_kw (k := p) h hp
  split
  · exact absurd ‹_› (q _ (by decide) (by decide) (by decide))
  · exact absurd ‹_› (q _ (by decide) (by decide) (by decide))
  · exact absurd ‹_› (q' _ (by decide))
  · exact absurd ‹_› (q' _ (by decide))
  · rename_i p _ _ hp
    split
    · rename_i hm
      have h1 : p = "(" := by
        cases r with
        | nil => cases hp
        | cons t r =>
          cases hp
          have h2 : base (looks Γ (.punct p :: r)) ∈ (first .postfixExpression).map base := List.mem_map.2 ⟨_, h, rfl⟩
          rw [base_looks] at h2
          simpa [look, first, base] using h2
      subst h1; exact absurd hm (by decide)
    · exact k
  · exact k

/-- Where a unary expression begins with a type name in parentheses, it is a compound literal with its postfix
operators. -/
theorem paren_literal (g : Good N) {t : Tree} {k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hk : 14 ≤ k)
    (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') {s : PState} {r : List Token} {n : Nat} (hr : next r ∉ postCont)
    (hp : looks Γ (t.yield ++ r) = .parenType) (ha : At s Γ (t.yield ++ r)) (hn : 32 * (t.yield ++ r).length + 1 ≤ n) :
    (∃ q, t.yield ++ r = .punct "(" :: q ∧ typeNext Γ q = true ∧ q.head? ≠ some (.kw "__counted_by")) ∧
    Runs (parenType n) s fun T s1 => (∃ Γ₁ r₁, At s1 Γ₁ (.punct "{" :: r₁)) ∧
      Runs (compoundLit n T >>= postfixRest n) s1 fun e s' => At s' Γ' r ∧ ExprIs k t e := by
  -- a postfix expression
  have post : ∀ {t : Tree}, sizeOf t < N + 1 → Is .postfixExpression t Γ Γ' → looks Γ (t.yield ++ r) = .parenType →
      At s Γ (t.yield ++ r) → 32 * (t.yield ++ r).length + 1 ≤ n →
        (∃ q, t.yield ++ r = .punct "(" :: q ∧ typeNext Γ q = true ∧ q.head? ≠ some (.kw "__counted_by")) ∧
        Runs (parenType n) s fun T s1 =>
        (∃ Γ₁ r₁, At s1 Γ₁ (.punct "{" :: r₁)) ∧
          Runs (compoundLit n T >>= postfixRest n) s1 fun e s' => At s' Γ' r ∧ ExprIs 15 t e := by
    intro t hs h hp ha hn
    obtain ⟨b, l, Γ₀, rfl, h1, h2, h3, h4, h5⟩ := postfix_cases h
    rw [h2, List.append_assoc] at ha hn hp
    have hz : ∀ us ∈ l, ∀ u ∈ us, sizeOf u < N := fun us hu u hv => by have := h4 us hu u hv; omega
    rcases h5 with ⟨p, rfl, h6⟩ | ⟨T, i, c, Γ₁, rfl, h6, h7⟩
    · rw [yields_cons, yields_nil, List.append_nil] at hp
      have := h6.first (yieldss l ++ r)
      rw [hp] at this; exact absurd this (by decide)
    · have hT : sizeOf T < N := by have := h3 T (by simp); omega
      have hi : sizeOf i < N := by have := h3 i (by simp); omega
      rw [yields_compound] at ha hn
      simp only [List.cons_append, List.append_assoc, List.nil_append, List.length_cons, List.length_append] at ha hn
      refine ⟨⟨_, by rw [h2, List.append_assoc, yields_compound, List.cons_append, List.append_assoc], type_next h6 _⟩, ?_⟩
      refine (parenType_reads g hT h6 ha (by enough_fuel)).mono ?_
      rintro T s1 ⟨a1, rfl⟩
      exact ⟨⟨_, _, a1⟩, compound_reads g hi h7 h1 hz rfl hr (by simpa using a1) (by enough_fuel)⟩
  obtain rfl | rfl | rfl : k = 14 ∨ k = 15 ∨ k = 16 := by omega
  · obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    have h0 : ∀ ss ∈ prods .unaryExpression, ss ≠ [] ∧ (ss = [.n .postfixExpression] ∨ .parenType ∉ firstSeq ss) := by
      decide
    obtain ⟨hne, hy⟩ := h0 ss h1
    rcases hy with hy | hy
    · cases hy
      obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      rw [yield_node, yields_cons, yields_nil, List.append_nil] at hp
      obtain ⟨a0, a1⟩ := post (by simp at hs; omega) h4 hp ha (by enough_fuel)
      refine ⟨by simpa [yield_node, yields_cons, yields_nil] using a0, a1.mono ?_⟩
      rintro T s1 ⟨a1, a2⟩
      exact ⟨a1, a2.mono fun e s' a3 => ⟨a3.1, a3.2.up⟩⟩
    · have := looks_seq (fun _ _ _ => leaf_scoped) (fun _ _ _ => operator_scoped)
        (fun t _ x Γ Γ' r a b c => first_ok t a b c r) h2.roots h2.wf h2.rule.kids hne r
      rw [← yield_node .unaryExpression, show looks Γ ((Tree.node .unaryExpression ts).yield ++ r) = _ from hp] at this
      exact absurd this hy
  · exact post hs h hp ha hn
  · have := h.first r
    rw [hp] at this; exact absurd this (by decide)

/-- `unary-expression` (§6.5.3), and what is one by the chain productions. -/
theorem unary_reads (g : Good N) {t : Tree} {k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hk : 14 ≤ k)
    (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') : Reads unaryCont 6 unary t.yield Γ Γ' (ExprIs k t) := by
  intro s r n hr' ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : next r ∉ postCont := fun h => hr' (List.mem_cons_of_mem _ h)
  obtain rfl | rfl | rfl : k = 14 ∨ k = 15 ∨ k = 16 := by omega
  · obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    rw [show prods (levelNT 14) = [[.n .postfixExpression], [.t (.punct "++"), .n .unaryExpression],
      [.t (.punct "--"), .n .unaryExpression], [.n .unaryOperator, .n .castExpression],
      [.t (.kw "sizeof"), .n .unaryExpression], [.t (.kw "sizeof"), .t (.punct "("), .n .typeName, .t (.punct ")")],
      [.t (.kw "_Alignof"), .t (.punct "("), .n .typeName, .t (.punct ")")]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      have h5 := h4.first r
      refine unary_postfix ha h5 ((primary_postfix g (by simp at hs; omega) h4 hr ha (by enough_fuel)).mono ?_)
      exact fun e s' a => ⟨a.1, a.2.up⟩
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      unfold unary
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (g.expr (j := 14) (k := 14) (by simp at hs; omega) (by omega) (by omega) (by omega) h4 s1 _ n hr' a1.1
        (by enough_fuel)).bind fun e s2 a2 => .pure ⟨a2.1, .of rfl ?_⟩
      rw [← a2.2.2]; unfold Expr.raw; rfl
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      unfold unary
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (g.expr (j := 14) (k := 14) (by simp at hs; omega) (by omega) (by omega) (by omega) h4 s1 _ n hr' a1.1
        (by enough_fuel)).bind fun e s2 a2 => .pure ⟨a2.1, .of rfl ?_⟩
      rw [← a2.2.2]; unfold Expr.raw; rfl
    · obtain ⟨o, _, h4, u, _, h5, rfl, rfl⟩ := h2.shape
      obtain ⟨ss, ts, rfl, h6, h7, -⟩ := h4.parts rfl (by decide) (by decide)
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ unaryOps, ss = [.t (.punct p)] := by
        have : ∀ ss ∈ prods .unaryOperator, ∃ p ∈ unaryOps, ss = [.t (.punct p)] := by decide
        exact this ss h6
      obtain ⟨rfl, rfl⟩ := h7.shape
      tokens_at ha hn
      have hu : sizeOf u < N := by simp at hs; omega
      have key : Runs (do advance; return .unary p (← cast n)) s fun e s' =>
          At s' Γ' r ∧ ExprIs 14 (.node .unaryExpression [.node .unaryOperator [pt p], u]) e := by
        refine (runs_advance ha).bind fun _ s1 a1 => ?_
        refine (g.expr (j := 13) (k := 13) hu (by omega) (by omega) (by omega) h5 s1 _ n hr' a1.1
          (by enough_fuel)).bind fun e s2 a2 => .pure ⟨a2.1, .of rfl ?_⟩
        rw [← a2.2.2]; unfold Expr.raw; rfl
      unfold unary
      refine .step (peek_eq ha) ?_
      simp only [unaryOps, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact key
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      have hu : sizeOf u < N := by simp at hs; omega
      unfold unary
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      by_cases hp : looks Γ (u.yield ++ r) = .parenType
      · obtain ⟨⟨q, hq, hq'⟩, a2⟩ :=
          paren_literal g (k := 14) (by omega) (by omega) (by omega) h4 hr hp a1.1 (n := n) (by enough_fuel)
        rw [hq] at a1
        refine isParen a1.1 hq' ?_
        refine a2.bind ?_
        rintro T s2 ⟨⟨Γ₁, r₁, a2⟩, a3⟩
        refine .step (isP_eq a2 "{") ?_
        refine a3.bind_inv.bind fun e s3 a4 => ?_
        exact a4.bind fun e s4 a5 => .pure ⟨a5.1, .of rfl (by rw [← a5.2.2]; unfold Expr.raw; rfl)⟩
      · refine noParen a1.1 hp fun a b hb => ?_
        rw [hb]
        exact (g.expr (j := 14) (k := 14) hu (by omega) (by omega) (by omega) h4 s1 _ n hr' a1.1
            (by enough_fuel)).bind fun e s2 a2 => .pure ⟨a2.1, .of rfl (by rw [← a2.2.2]; unfold Expr.raw; rfl)⟩
    · obtain ⟨T, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      unfold unary
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine isParen a1.1 (type_next h4 (.punct ")" :: r)) ?_
      refine (parenType_reads g (by simp at hs; omega) h4 a1.1 (by enough_fuel)).bind ?_
      rintro T s2 ⟨a2, rfl⟩
      refine .step (isP_eq a2 "{") ?_
      rw [show (r.head? == some (.punct "{")) = false by simpa using head_punct hr' (by decide) (by decide)]
      exact .pure ⟨a2, .of rfl (by unfold Expr.raw; rfl)⟩
    · obtain ⟨T, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      unfold unary
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (parenType_reads g (by simp at hs; omega) h4 a1.1 (by enough_fuel)).bind ?_
      rintro T s2 ⟨a2, rfl⟩
      exact .pure ⟨a2, .of rfl (by unfold Expr.raw; rfl)⟩
  · exact unary_postfix ha (h.first r) (primary_postfix g hs h hr ha (by omega))
  · have h0 : looks Γ (t.yield ++ r) ∈ first .postfixExpression :=
      sub_mem (a := first .primaryExpression) (by decide) (h.first r)
    refine unary_postfix ha h0 ?_
    refine (primary_reads g hs h s r n (by simp) ha (by omega)).bind fun e s1 a1 => ?_
    exact postfixRest_stop a1.1 hr (by omega) a1

/-- `cast-expression` (§6.5.4), and what is one by the chain productions. -/
theorem cast_reads (g : Good N) {t : Tree} {k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hk : 13 ≤ k)
    (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') : Reads unaryCont 7 cast t.yield Γ Γ' (ExprIs k t) := by
  intro s r n hr' ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : next r ∉ postCont := fun h => hr' (List.mem_cons_of_mem _ h)
  -- a unary expression
  have un : ∀ {t : Tree} {k : Nat}, sizeOf t < N + 1 → 14 ≤ k → k ≤ 16 → Is (levelNT k) t Γ Γ' →
      At s Γ (t.yield ++ r) → 32 * (t.yield ++ r).length + 7 ≤ n + 1 →
      Runs (cast (n + 1)) s fun e s' => At s' Γ' r ∧ ExprIs k t e := by
    intro t k hs hk hk' h ha hn
    unfold cast
    by_cases hp : looks Γ (t.yield ++ r) = .parenType
    · obtain ⟨⟨q, hq, hq'⟩, a2⟩ := paren_literal g hs hk hk' h hr hp ha (n := n) (by omega)
      rw [hq] at ha
      refine isParen ha hq' (a2.bind ?_)
      rintro T s2 ⟨⟨Γ₁, r₁, a2⟩, a3⟩
      exact .step (isP_eq a2 "{") a3
    · refine noParen ha hp fun a b hb => ?_
      rw [hb]
      exact unary_reads g hs hk hk' h s r n hr' ha (by omega)
  by_cases hk1 : k = 13
  · subst hk1
    obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    rw [show prods (levelNT 13) = [[.n .unaryExpression],
      [.t (.punct "("), .n .typeName, .t (.punct ")"), .n .castExpression]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      exact (un (k := 14) (by simp at hs; omega) (by omega) (by omega) h4 ha (by enough_fuel)).mono
        fun e s' a => ⟨a.1, a.2.up⟩
    · obtain ⟨T, _, h4, u, _, h5, rfl, rfl⟩ := h2.shape
      have hu : sizeOf T < N ∧ sizeOf u < N := by simp at hs; omega
      tokens_at ha hn
      unfold cast
      refine isParen ha (type_next h4 _) ?_
      refine (parenType_reads g hu.1 h4 ha (by enough_fuel)).bind ?_
      rintro T s1 ⟨a1, rfl⟩
      refine .step (isP_eq a1 "{") ?_
      have h6 : (u.yield ++ r).head? ≠ some (.punct "{") :=
        first_punct (h5.first r) (by decide) (by decide) (by decide)
      rw [show ((u.yield ++ r).head? == some (.punct "{")) = false by simpa using h6]
      refine (g.expr (j := 13) (k := 13) hu.2 (by omega) (by omega) (by omega) h5 s1 _ n hr' a1
        (by enough_fuel)).bind fun e s2 a2 => .pure ⟨a2.1, .of rfl ?_⟩
      rw [← a2.2.2]; unfold Expr.raw; rfl
  · exact un hs (by omega) hk' h ha hn

/-! ## Binary operators (§6.5.5 to §6.5.14) -/

/-- What can go on with an expression whose last operand is one of level `k`, but for the operators of the level. -/
def opCont (k : Nat) : List Look := cont (levelNT (min (k + 1) 13))

theorem prods_binary {k : Nat} (h : 3 ≤ k) (h' : k ≤ 12) {ss : List Sym} (hs : ss ∈ prods (levelNT k)) :
    ss = [.n (levelNT (k + 1))] ∨
      ∃ op ∈ BinOp.all, op.level = k ∧ ss = [.n (levelNT k), .t (.punct op.sym), .n (levelNT (k + 1))] := by
  have : ∀ k ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], ∀ ss ∈ prods (levelNT k), ss = [.n (levelNT (k + 1))] ∨
      ∃ op ∈ BinOp.all, op.level = k ∧ ss = [.n (levelNT k), .t (.punct op.sym), .n (levelNT (k + 1))] := by
    decide +kernel
  exact this k (by simp; omega) ss hs

theorem find_op {op : BinOp} (h : op ∈ BinOp.all) : BinOp.all.find? (·.sym == op.sym) = some op := by
  revert op; decide

/-- The loop stops where no operator of its levels follows. -/
theorem binaryRest_stop {s : PState} {Γ : Names} {r : List Token} {n lvl : Nat} {e : Expr} (ha : At s Γ r)
    (hl : 3 ≤ lvl) (hl' : lvl ≤ 13) (hr : next r ∉ cont (levelNT lvl)) (hn : 1 ≤ n) {Q : Expr → PState → Prop}
    (hq : Q e s) : Runs (binaryRest n lvl e) s Q := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold binaryRest
  refine .step (peek_eq ha) ?_
  split
  · rename_i p hp
    split
    · rename_i op ho
      have h1 : op.sym = p := by simpa using List.find?_some ho
      have h2 := List.mem_of_find?_eq_some ho
      split
      · rename_i hle
        have h3 : ∀ lvl ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], ∀ op ∈ BinOp.all, op.level ≥ lvl →
            op.sym ≠ "," ∧ .punct op.sym ∈ cont (levelNT lvl) := by decide +kernel
        obtain ⟨h4, h5⟩ := h3 lvl (by simp; omega) op h2 hle
        exact absurd hp (head_punct hr (h1 ▸ h4) (h1 ▸ h5))
      · exact .pure hq
    · exact .pure hq
  · exact .pure hq

/-- An expression of level `k`, and then the loop of the level `lvl` goes on. -/
theorem binary_then (g : Good N) {t : Tree} {k lvl : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hl : 3 ≤ lvl)
    (hl' : lvl ≤ 13) (hk : lvl ≤ k) (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') {s : PState} {r : List Token} {n : Nat}
    {Q : Expr → PState → Prop} (hr : next r ∉ opCont k) (ha : At s Γ (t.yield ++ r))
    (hn : 32 * (t.yield ++ r).length + 8 ≤ n)
    (q : ∀ e s' m, At s' Γ' r → ExprIs k t e → 32 * r.length + 1 ≤ m → Runs (binaryRest m lvl e) s' Q) :
    Runs (binary n lvl) s Q := by
  by_cases hk1 : 13 ≤ k
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold binary
    have h1 : opCont k = unaryCont := by unfold opCont; rw [Nat.min_eq_right (by omega)]; rfl
    refine (cast_reads g hs hk1 hk' h s r n (h1 ▸ hr) ha (by omega)).bind fun e s1 a1 => ?_
    exact q e s1 n a1.1 a1.2 (by simp only [List.length_append] at hn; omega)
  · have h1 : opCont k = cont (levelNT (k + 1)) := by unfold opCont; rw [Nat.min_eq_left (by omega)]
    obtain ⟨ss, ts, rfl, h2, h3, -⟩ := h.parts (by
        have : ∀ k ∈ List.range 17, special (levelNT k) = false := by decide
        exact this k (by simp; omega))
      (by have : ∀ k ∈ List.range 17, levelNT k ≠ .parameterTypeList := by decide
          exact this k (by simp; omega))
      (by have : ∀ k ∈ List.range 17, levelNT k ≠ .compoundStatement := by decide
          exact this k (by simp; omega))
    rcases prods_binary (by omega) (by omega) h2 with rfl | ⟨op, ho, hlv, rfl⟩
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h3.shape
      tokens_at ha hn
      have h5 : sizeOf u < sizeOf (Tree.node (levelNT k) [u]) := by simp; omega
      have h6 : ∀ k ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], sub (opCont (k + 1)) (opCont k) = true := by decide +kernel
      refine binary_then g (by omega) hl hl' (by omega) (by omega) h4
        (fun h => hr (sub_mem (h6 k (by simp; omega)) h)) ha (by enough_fuel) fun e s1 m a1 a2 a3 => ?_
      exact q e s1 m a1 a2.up a3
    · obtain ⟨a, _, h4, b, _, h5, rfl, rfl⟩ := h3.shape
      tokens_at ha hn
      have hz : sizeOf a < sizeOf (Tree.node (levelNT k) [a, pt op.sym, b]) ∧
        sizeOf b < sizeOf (Tree.node (levelNT k) [a, pt op.sym, b]) := by simp; omega
      have h6 : ∀ op ∈ BinOp.all, op.sym ≠ "," ∧ .punct op.sym ∉ opCont op.level := by decide +kernel
      obtain ⟨h7, h8⟩ := h6 op ho
      refine binary_then g (by omega) hl hl' hk hk' h4 (by rw [next_punct h7, ← hlv]; exact h8) ha (by enough_fuel)
        fun e s1 m a1 a2 a3 => ?_
      simp only [List.length_append, List.length_cons] at a3
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      unfold binaryRest
      refine .step (peek_eq a1) ?_
      simp only [List.head?_cons, find_op ho]
      rw [ite_eq_left (show op.level ≥ lvl by omega)]
      refine (runs_advance a1).bind fun _ s2 b1 => ?_
      have h9 : ∀ k ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], sub (opCont (k + 1)) (opCont k) = true := by decide +kernel
      have h10 : Runs (binary m (op.level + 1)) s2 fun e s' => At s' Γ' r ∧ ExprIs (k + 1) b e := by
        rw [hlv]
        refine binary_then g (by omega) (by omega) (by omega) (by omega) (by omega) h5
          (fun h => hr (sub_mem (h9 k (by simp; omega)) h)) b1.1 (by enough_fuel) fun e s3 m c1 c2 c3 => ?_
        exact binaryRest_stop c1 (by omega) (by omega) (h1 ▸ hr) (by omega) ⟨c1, c2⟩
      refine h10.bind fun e' s3 b2 => ?_
      refine q _ s3 m b2.1 (.of hlv ?_) (by omega)
      rw [← a2.2, ← b2.2.2, ← hlv]; unfold Expr.raw; rfl
termination_by sizeOf t

/-- `logical-OR-expression` and the ones with operators that bind tighter. -/
theorem binary_reads (g : Good N) {t : Tree} {k lvl : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hl : 3 ≤ lvl)
    (hl' : lvl ≤ 12) (hk : lvl ≤ k) (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') :
    Reads (cont (levelNT lvl)) 8 (binary · lvl) t.yield Γ Γ' (ExprIs k t) := by
  intro s r n hr ha hn
  have h1 : ∀ lvl ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], ∀ k ∈ List.range 17, lvl ≤ k →
      sub (opCont k) (cont (levelNT lvl)) = true := by decide +kernel
  refine binary_then g hs hl (by omega) hk hk' h
    (fun h => hr (sub_mem (h1 lvl (by simp; omega) k (by simp; omega) hk) h)) ha hn fun e s1 m a1 a2 a3 => ?_
  exact binaryRest_stop a1 hl (by omega) hr (by omega) ⟨a1, a2⟩

/-! ## From `conditional-expression` to `expression` -/

/-- `conditional-expression` (§6.5.15), and what is one by the chain productions. -/
theorem cond_reads (g : Good N) {t : Tree} {k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hk : 2 ≤ k)
    (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') : Reads condCont 18 cond t.yield Γ Γ' (ExprIs k t) := by
  intro s r n hr ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr' : next r ∉ lorCont := fun h => hr (List.mem_cons_of_mem _ h)
  have or : ∀ {t : Tree} {k : Nat}, sizeOf t < N + 1 → 3 ≤ k → k ≤ 16 → Is (levelNT k) t Γ Γ' →
      At s Γ (t.yield ++ r) → 32 * (t.yield ++ r).length + 18 ≤ n + 1 →
      Runs (cond (n + 1)) s fun e s' => At s' Γ' r ∧ ExprIs k t e := by
    intro t k hs hk hk' h ha hn
    unfold cond
    refine (binary_reads g hs (by omega) (by omega) hk hk' h s r n hr' ha (by omega)).bind fun e s1 a1 => ?_
    refine (runs_eatP_no a1.1 (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure a1
  by_cases hk1 : k = 2
  · subst hk1
    obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    rw [show prods (levelNT 2) = [[.n .logicalOrExpression],
      [.n .logicalOrExpression, .t (.punct "?"), .n .expression, .t (.punct ":"), .n .conditionalExpression]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      exact (or (k := 3) (by simp at hs; omega) (by omega) (by omega) h4 ha (by enough_fuel)).mono
        fun e s' a => ⟨a.1, a.2.up⟩
    · obtain ⟨c, _, h4, a, _, h5, b, _, h6, rfl, rfl⟩ := h2.shape
      have hz : sizeOf c < N ∧ sizeOf a < N ∧ sizeOf b < N := by simp at hs; omega
      tokens_at ha hn
      unfold cond
      refine (binary_reads g (k := 3) (lvl := 3) (by omega) (by omega) (by omega) (by omega) (by omega) h4 s _ n (by ends_here) ha
        (by enough_fuel)).bind fun e s1 a1 => ?_
      refine (runs_eatP a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      refine (g.expr (j := 0) (k := 0) hz.2.1 (by omega) (by omega) (by omega) h5 s2 _ n (by ends_here) a2.1
        (by enough_fuel)).bind fun e2 s3 a3 => ?_
      refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
      refine (g.expr (j := 2) (k := 2) hz.2.2 (by omega) (by omega) (by omega) h6 s4 _ n hr a4.1
        (by enough_fuel)).bind fun e3 s5 a5 => .pure ⟨a5.1, .of rfl ?_⟩
      rw [← a1.2.2, ← a3.2.2, ← a5.2.2]; unfold Expr.raw; rfl
  · exact or hs (by omega) hk' h ha hn

/-- `assignment-expression` (§6.5.16), and what is one by the chain productions. -/
theorem assign_reads (g : Good N) {t : Tree} {k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hk : 1 ≤ k)
    (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') : Reads assignCont 19 assign t.yield Γ Γ' (ExprIs k t) := by
  intro s r n hr ha hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr' : next r ∉ condCont := fun h => hr (List.mem_append_right _ h)
  have con : ∀ {t : Tree} {k : Nat}, sizeOf t < N + 1 → 2 ≤ k → k ≤ 16 → Is (levelNT k) t Γ Γ' →
      At s Γ (t.yield ++ r) → 32 * (t.yield ++ r).length + 19 ≤ n + 1 →
      Runs (assign (n + 1)) s fun e s' => At s' Γ' r ∧ ExprIs k t e := by
    intro t k hs hk hk' h ha hn
    unfold assign
    refine (cond_reads g hs hk hk' h s r n hr' ha (by omega)).bind fun e s1 a1 => ?_
    refine .step (peek_eq a1.1) ?_
    split
    · rename_i p hp
      split
      · rename_i hm
        have : ∀ p ∈ assignOps, p ≠ "," ∧ .punct p ∈ assignCont := by decide +kernel
        exact absurd hp (head_punct hr (this p hm).1 (this p hm).2)
      · exact .pure a1
    · exact .pure a1
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    rw [show prods (levelNT 1) = [[.n .conditionalExpression],
      [.n .unaryExpression, .n .assignmentOperator, .n .assignmentExpression]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      exact (con (k := 2) (by simp at hs; omega) (by omega) (by omega) h4 ha (by enough_fuel)).mono
        fun e s' a => ⟨a.1, a.2.up⟩
    · obtain ⟨c, _, h4, o, _, h5, b, _, h6, rfl, rfl⟩ := h2.shape
      obtain ⟨ss, ts, rfl, h7, h8, -⟩ := h5.parts rfl (by decide) (by decide)
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ assignOps, ss = [.t (.punct p)] := by
        have : ∀ ss ∈ prods .assignmentOperator, ∃ p ∈ assignOps, ss = [.t (.punct p)] := by decide
        exact this ss h7
      obtain ⟨rfl, rfl⟩ := h8.shape
      have hz : sizeOf c < N ∧ sizeOf b < N := by simp at hs; omega
      tokens_at ha hn
      have hp' : ∀ p ∈ assignOps, p ≠ "," ∧ .punct p ∉ condCont := by decide +kernel
      unfold assign
      refine (cond_reads g (k := 14) (by omega) (by omega) (by omega) h4 s _ n
        (by rw [next_punct (hp' p hp).1]; exact (hp' p hp).2) ha (by enough_fuel)).bind fun e s1 a1 => ?_
      refine .step (peek_eq a1.1) ?_
      simp only [List.head?_cons]
      rw [ite_eq_left hp, ite_eq_right (show ¬ e.level < 14 by have := a1.2.1; omega)]
      refine (runs_advance a1.1).bind fun _ s2 a2 => ?_
      refine (g.expr (j := 1) (k := 1) hz.2 (by omega) (by omega) (by omega) h6 s2 _ n hr a2.1
        (by enough_fuel)).bind fun e2 s3 a3 => .pure ⟨a3.1, .of rfl ?_⟩
      rw [← a1.2.2, ← a3.2.2]; unfold Expr.raw; rfl
  · exact con hs (by omega) hk' h ha hn

/-- An expression, and then the loop goes on. -/
theorem expr_then (g : Good N) {t : Tree} {k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hk' : k ≤ 16)
    (h : Is (levelNT k) t Γ Γ') {s : PState} {r : List Token} {n : Nat} {Q : Expr → PState → Prop}
    (hr : next r ∉ assignCont) (ha : At s Γ (t.yield ++ r)) (hn : 32 * (t.yield ++ r).length + 20 ≤ n)
    (q : ∀ e s' m, At s' Γ' r → ExprIs k t e → 32 * r.length + 1 ≤ m → Runs (exprRest m e) s' Q) :
    Runs (expr n) s Q := by
  by_cases hk1 : k = 0
  · subst hk1
    obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    rw [show prods (levelNT 0) = [[.n .assignmentExpression],
      [.n .expression, .t (.punct ","), .n .assignmentExpression]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · obtain ⟨u, _, h4, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      have h5 : sizeOf u < sizeOf (Tree.node (levelNT 0) [u]) := by simp; omega
      exact expr_then g (k := 1) (by omega) (by omega) h4 hr ha (by enough_fuel) fun e s1 m a1 a2 a3 =>
        q e s1 m a1 a2.up a3
    · obtain ⟨a, _, h4, b, _, h5, rfl, rfl⟩ := h2.shape
      tokens_at ha hn
      have h6 : sizeOf a < sizeOf (Tree.node (levelNT 0) [a, pt ",", b]) ∧
        sizeOf b < sizeOf (Tree.node (levelNT 0) [a, pt ",", b]) := by simp; omega
      refine expr_then g (k := 0) (by omega) (by omega) h4
        (by rcases next_comma (b.yield ++ r) with e | e <;> rw [e] <;> decide) ha (by enough_fuel) fun e s1 m a1 a2 a3 => ?_
      simp only [List.length_append, List.length_cons] at a3
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      unfold exprRest
      refine (runs_eatP a1).bind ?_
      rintro _ s2 ⟨rfl, b1⟩
      refine (g.expr (j := 1) (k := 1) (by omega) (by omega) (by omega) (by omega) h5 s2 _ m hr b1.1
        (by enough_fuel)).bind fun e2 s3 b2 => ?_
      refine q _ s3 m b2.1 (.of rfl ?_) (by omega)
      rw [← a2.2, ← b2.2.2]; unfold Expr.raw; rfl
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold expr
    refine (assign_reads g hs (by omega) hk' h s r n hr ha (by omega)).bind fun e s1 a1 => ?_
    exact q e s1 n a1.1 a1.2 (by simp only [List.length_append] at hn; omega)
termination_by sizeOf t

/-- `expression` (§6.5.17), and what is one by the chain productions. -/
theorem expr_reads (g : Good N) {t : Tree} {k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hk' : k ≤ 16)
    (h : Is (levelNT k) t Γ Γ') : Reads (.commaEnd :: .punct "," :: assignCont) 20 expr t.yield Γ Γ' (ExprIs k t) := by
  intro s r n hr ha hn
  refine expr_then g hs hk' h (fun h => hr (by simp [h])) ha hn fun e s1 m a1 a2 a3 => ?_
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  unfold exprRest
  refine (runs_eatP_no a1 (head_comma hr (by simp) (by simp))).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact .pure ⟨a1, a2⟩

/-- Every expression that is not larger than `N`. -/
theorem all_exprs (g : Good N) {t : Tree} {j k : Nat} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (hj : j ≤ 14)
    (hk : j ≤ k) (hk' : k ≤ 16) (h : Is (levelNT k) t Γ Γ') :
    Reads (contE j) (20 - j) (exprFn j) t.yield Γ Γ' (ExprIs k t) := by
  match j, hj, hk with
  | 0, _, _ => exact expr_reads g hs hk' h
  | 1, _, hk => exact assign_reads g hs hk hk' h
  | 2, _, hk => exact cond_reads g hs hk hk' h
  | 13, _, hk => exact cast_reads g hs hk hk' h
  | 14, _, hk => exact unary_reads g hs hk hk' h
  | 3, _, hk | 4, _, hk | 5, _, hk | 6, _, hk | 7, _, hk | 8, _, hk | 9, _, hk | 10, _, hk | 11, _, hk | 12, _, hk =>
    intro s r n hr ha hn
    exact binary_reads g hs (by omega) (by omega) hk hk' h s r n hr ha (by omega)

end safecc.Front.Parse
