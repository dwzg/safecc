-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Initializers

/-!
# The parser reads the specifiers of a declaration
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

/-- `oneType` for the list of the specifiers. -/
def oneTypeL (l : List Tree) : Bool :=
  match l.filter isType with
  | [] => false
  | [_] => true
  | ss => !ss.any standsAlone

def badRestrictL (l : List Tree) : Bool := l.any isRestrict && !l.any isTypedefName

theorem isType_tree (a : Spec) : isType a.tree = match a with
    | .prim _ | .su .. | .suRef .. | .enum .. | .enumRef _ | .typedefName _ => true
    | _ => false := by
  cases a <;> (rw [Spec.tree]; rfl)

theorem isTypedefName_tree (a : Spec) : isTypedefName a.tree = match a with
    | .typedefName _ => true
    | _ => false := by
  cases a <;> (rw [Spec.tree]; rfl)

theorem isRestrict_tree (a : Spec) : isRestrict a.tree = match a with
    | .qual k => k == "restrict"
    | _ => false := by
  cases a with
  | qual k =>
    rw [Spec.tree]
    by_cases h : k = "restrict"
    · subst h; rfl
    · unfold isRestrict kw
      split
      · rename_i e; cases e; exact absurd rfl h
      · simpa using h
  | _ => rw [Spec.tree]; rfl

/-- Where a type specifier comes behind others, there is no typedef name among them. -/
theorem oneType_first {pre l : List Tree} {s : Tree} (h : oneTypeL (pre ++ s :: l) = true) (hs : isType s = true) :
    pre.any isTypedefName = false ∧ (isTypedefName s = true → pre.any isType = false) := by
  have ht : ∀ t, isTypedefName t = true → isType t = true ∧ standsAlone t = true := by
    intro t h; unfold isTypedefName at h; split at h
    · exact ⟨rfl, rfl⟩
    · cases h
  unfold oneTypeL at h
  rw [List.filter_append, List.filter_cons, ite_eq_left hs] at h
  cases h1 : pre.filter isType with
  | nil =>
    have h2 : ∀ t ∈ pre, isType t = false := by
      intro t ht; have := List.filter_eq_nil_iff.1 h1 t ht; simpa using this
    refine ⟨?_, fun _ => by simpa using h2⟩
    simp only [List.any_eq_false]
    intro t h3 h4; exact absurd (ht t h4).1 (by rw [h2 t h3]; decide)
  | cons a as =>
    rw [h1] at h
    have h2 : ((a :: as) ++ s :: l.filter isType).any standsAlone = false := by
      revert h
      cases as <;> simp
    simp only [List.any_eq_false] at h2
    refine ⟨?_, fun h3 => absurd (ht s h3).2 (h2 s (by simp))⟩
    simp only [List.any_eq_false]
    intro t h3 h4
    refine h2 t (List.mem_append_left _ ?_) (ht t h4).2
    rw [← h1]; exact List.mem_filter.2 ⟨h3, (ht t h4).1⟩

theorem oneType_seen {l : List Tree} (h : oneTypeL l = true) : l.any isType = true := by
  unfold oneTypeL at h
  cases h1 : l.filter isType with
  | nil => rw [h1] at h; cases h
  | cons a as =>
    have : a ∈ l.filter isType := by rw [h1]; simp
    exact List.any_eq_true.2 ⟨a, (List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩

/-- The end of the specifiers. -/
theorem specs_stop {s : PState} {Γ : Names} {r : List Token} {n : Nat} {decl : Bool} {acc : List Spec}
    (ha : At s Γ r) (hr : next r ∉ declCont) (hn : 1 ≤ n) (h1 : oneTypeL (acc.map (·.tree)) = true)
    (h2 : badRestrictL (acc.map (·.tree)) = false) {Q : List Spec → PState → Prop} (hq : Q acc s) :
    Runs (specs n decl true acc) s Q := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hne : acc.isEmpty = false := by
    cases acc with
    | nil => cases h1
    | cons => rfl
  have h3 : (acc.any (fun | .qual k => k == "restrict" | _ => false) &&
      !acc.any (fun | .typedefName _ => true | _ => false)) = false := by
    unfold badRestrictL at h2
    rw [List.any_map, List.any_map] at h2
    have e1 : (isRestrict ∘ fun x : Spec => x.tree) = (fun | .qual k => k == "restrict" | _ => false) := by
      funext a; rw [Function.comp, isRestrict_tree]
    have e2 : (isTypedefName ∘ fun x : Spec => x.tree) = (fun | .typedefName _ => true | _ => false) := by
      funext a; rw [Function.comp, isTypedefName_tree]
    rw [e1, e2] at h2; exact h2
  unfold specs
  refine .step (peek_eq ha) ?_
  split
  · rename_i k hk
    have h4 : ∀ {l : List String}, (∀ k ∈ l, Look.kw k ∈ declCont) → k ∉ l := fun h h5 =>
      head_kw hr (h k h5) hk
    have h5 : k ∉ ["struct", "union", "enum", "_Alignas"] := h4 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h5
    rw [ite_eq_right (h4 (by decide)), ite_eq_right (h4 (by decide)), ite_eq_right (h4 (by decide)),
      ite_eq_right (h4 (by decide)), ite_eq_right (by simp [h5]), ite_eq_right (by simp [h5]), ite_eq_right (by simp [h5])]
    exact .no hne (.no rfl (.no h3 (.pure hq)))
  · refine get_bind (.no rfl ?_)
    exact .no hne (.no rfl (.no h3 (.pure hq)))
  · exact .no hne (.no rfl (.no h3 (.pure hq)))

/-! ## Static assertions, structures and unions, enumerations -/

/-- `static_assert-declaration` (§6.7.10), behind its keyword. -/
theorem assert_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (h : Is .staticAssertDeclaration t Γ Γ') {s : PState} {r : List Token} {n : Nat} (ha : At s Γ (t.yield ++ r))
    (hn : 32 * (t.yield ++ r).length ≤ n + 1) : Runs (eatK "_Static_assert") s fun b s1 => b = true ∧
      Runs (assertRest n) s1 fun a s' => At s' Γ' r ∧ .node .staticAssertDeclaration [kw "_Static_assert", pt "(",
        .node .constantExpression [lift 2 a.1.level a.1.raw], pt ",", .leaf a.2, pt ")", pt ";"] = t := by
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  cases List.mem_singleton.1 (show ss ∈ [[.t (.kw "_Static_assert"), .t (.punct "("), .n .constantExpression,
    .t (.punct ","), .t .string, .t (.punct ")"), .t (.punct ";")]] from h1)
  obtain ⟨c, _, h3, k, hk, rfl, rfl⟩ := h2.shape
  cases k <;> simp [Term.matches] at hk
  rename_i ek vs
  have hc : sizeOf c < N := by simp at hs; omega
  tokens_at ha hn
  refine (runs_eatK ha).mono ?_
  rintro _ s1 ⟨rfl, a1⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold assertRest
  refine (runs_expectP a1.1).bind fun _ s2 a2 => ?_
  refine (const_reads g hc h3 s2 _ n (by rcases next_comma (.str ek vs :: .punct ")" :: .punct ";" :: r) with e | e <;>
    rw [e] <;> decide) a2.1 (by enough_fuel)).bind fun e s3 a3 => ?_
  refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
  refine .step (peek_eq a4.1) ?_
  refine (runs_advance a4.1).bind fun _ s5 a5 => ?_
  refine (runs_expectP a5.1).bind fun _ s6 a6 => ?_
  refine (runs_expectP a6.1).bind fun _ s7 a7 => .pure ⟨a7.1, ?_⟩
  rw [a3.2]

/-- What follows an item of a list in braces. -/
theorem next_list {C : List Look} (h1 : .punct "," ∉ C) (h2 : .commaEnd ∉ C) (h3 : .punct "}" ∉ C) (is : List Tree)
    (b : Bool) (r : List Token) :
    next (sepYield [","] is ++ ((if b then [.punct ","] else []) ++ .punct "}" :: r)) ∉ C := by
  have h4 : ∀ q, next (.punct "," :: q) ∉ C := fun q => by rcases next_comma q with e | e <;> rw [e] <;> assumption
  cases is with
  | cons j is => rw [sepYield_cons]; exact h4 _
  | nil =>
    cases b with
    | false => show next (.punct "}" :: r) ∉ C; rw [next_punct (by decide)]; exact h3
    | true => exact h4 _

/-- A constant expression behind `p`, if there is one. -/
theorem runs_none {s : PState} {Γ : Names} {r : List Token} {p : String} {q : P Expr} (ha : At s Γ r)
    (hr : r.head? ≠ some (.punct p)) :
    Runs (do if ← eatP p then return some (← q) else return none : P (Option Expr)) s fun v s' => v = none ∧ s' = s := by
  refine (runs_eatP_no ha hr).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact .pure ⟨rfl, rfl⟩

theorem runs_some {s : PState} {Γ : Names} {r : List Token} {p : String} {q : P Expr} {Q : Expr → PState → Prop}
    (ha : At s Γ (.punct p :: r)) (hq : ∀ s1, At s1 Γ r → s1.params = s.params → Runs q s1 Q) :
    Runs (do if ← eatP p then return some (← q) else return none : P (Option Expr)) s
      fun v s' => ∃ e, v = some e ∧ Q e s' := by
  refine (runs_eatP ha).bind ?_
  rintro _ s1 ⟨rfl, a1⟩
  exact (hq s1 a1.1 a1.2).bind fun e s2 a2 => .pure ⟨e, rfl, a2⟩

theorem enumerator_trees (as : List Enumerator) : Enumerator.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [Enumerator.trees]; rfl
  | cons e es ih => rw [Enumerator.trees, ih]; rfl

theorem enumerators_loop (g : Good N) (b : Bool) : ∀ (is : List Tree) {i : Tree} {acc : List Enumerator}
    {Γ Γ' : Names} {s : PState} {r : List Token} {n : Nat}, Items .enumerator (i :: is) Γ Γ' →
    (∀ u ∈ i :: is, sizeOf u < N) →
    At s Γ (i.yield ++ (sepYield [","] is ++ ((if b then [.punct ","] else []) ++ .punct "}" :: r))) →
    32 * (i.yield ++ (sepYield [","] is ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r))).length ≤ n →
    Runs (enumerators n acc) s fun a s' => At s' Γ' r ∧ a.2 = b ∧
      ∃ as, a.1 = acc.reverse ++ as ∧ Enumerator.trees as = i :: is
  | is, i, acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    have hi := hz i (by simp)
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_append, List.length_cons] at hn; omega⟩
    -- the rest, behind an enumerator
    have rest : ∀ {x : String} {v : Option Expr} {s1 : PState} {Γ₀ : Names}, (Enumerator.mk x v).tree = i →
        Γ₀.declare x false = Γ₁ →
        At s1 Γ₀ (sepYield [","] is ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r)) →
        32 * (sepYield [","] is ++ ((if b then [Token.punct ","] else []) ++ .punct "}" :: r)).length ≤ n →
        Runs (do
          declare x false
          let acc := Enumerator.mk x v :: acc
          if ← eatP "," then
            if ← eatP "}" then return (acc.reverse, true) else enumerators n acc
          else
            expectP "}"
            return (acc.reverse, false)) s1 fun a s' => At s' Γ' r ∧ a.2 = b ∧
              ∃ as, a.1 = acc.reverse ++ as ∧ Enumerator.trees as = i :: is := by
      intro x v s1 Γ₀ e e' a1 hn
      refine (runs_declare a1 x false).bind fun _ s2 a2 => ?_
      rw [e'] at a2
      cases is with
      | nil =>
        cases h2
        cases b with
        | false =>
          have a3 : At s2 _ (.punct "}" :: r) := a2.1
          refine (runs_eatP_no a3 (by simp)).bind ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine (runs_expectP a3).bind fun _ s3 a4 => .pure ⟨a4.1, rfl, [_], List.reverse_cons, ?_⟩
          rw [enumerator_trees]; simp [e]
        | true =>
          have a3 : At s2 _ (.punct "," :: .punct "}" :: r) := a2.1
          refine (runs_eatP a3).bind ?_
          rintro _ s3 ⟨rfl, a4⟩
          refine (runs_eatP a4.1).bind ?_
          rintro _ s4 ⟨rfl, a5⟩
          refine .pure ⟨a5.1, rfl, [_], List.reverse_cons, ?_⟩
          rw [enumerator_trees]; simp [e]
      | cons j is =>
        rw [sepYield_cons] at a2 hn
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.length_append,
          List.length_cons] at a2 hn
        refine (runs_eatP a2.1).bind ?_
        rintro _ s3 ⟨rfl, a3⟩
        obtain ⟨_, h3, -⟩ := h2.inv
        refine (runs_eatP_no a3.1 (first_punct (h3.first _) (by decide) (by decide) (by decide))).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine (enumerators_loop g b is h2 (fun u hu => hz u (by simp [List.mem_cons.1 hu])) a3.1
          (by enough_fuel)).mono ?_
        rintro a s4 ⟨a4, a5, as, a6, a7⟩
        refine ⟨a4, a5, .mk x v :: as, by rw [a6]; simp, ?_⟩
        rw [enumerator_trees] at a7 ⊢; simp [a7, e]
    obtain ⟨ss, ts, rfl, h3, h4, h5, h6, h7, h8⟩ := h1.node
    cases h8 with
    | plain hp => cases hp
    | @enumerator _ Γ₀ x val h8 =>
    rw [show prods .enumerator = [[.n .enumerationConstant],
      [.n .enumerationConstant, .t (.punct "="), .n .constantExpression]] from rfl] at h3
    have hx : (x == "__func__") = false := by
      simp only [takenList, taken, refused, Bool.and_eq_true, Bool.not_eq_true'] at h6
      exact h6.1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    unfold enumerators
    rcases h3 with rfl | rfl
    · obtain ⟨_, _, e, -, h4⟩ := roots_cons h4
      cases e
      cases roots_nil h4
      cases h8
      tokens_at ha hn
      refine (runs_expectIdent ha).bind ?_
      rintro _ s1 ⟨rfl, a1⟩
      refine .step (notFunc_eq hx s1) ?_
      refine (runs_none a1.1 (head_punct (C := [.punct "="]) (next_list (by decide) (by decide) (by decide) is b r)
        (by decide) (by decide))).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact rest (by rw [Enumerator.tree]; rfl) rfl a1.1 (by enough_fuel)
    · obtain ⟨_, _, e, -, h4⟩ := roots_cons h4
      cases e
      obtain ⟨-, h5⟩ := wfList_cons h5
      simp only [takenList, Bool.and_eq_true] at h6
      obtain ⟨c, _, h9, rfl, e⟩ := (Part.mk h4 h5 h6.2 h8).shape
      cases e
      have hc : sizeOf c < N := by simp at hi; omega
      tokens_at ha hn
      refine (runs_expectIdent ha).bind ?_
      rintro _ s1 ⟨rfl, a1⟩
      refine .step (notFunc_eq hx s1) ?_
      refine (runs_some a1.1 fun s2 a2 _ => const_reads g hc h9 s2 _ n
        (next_list (by decide) (by decide) (by decide) is b r) a2 (by enough_fuel)).bind ?_
      rintro _ s3 ⟨e, rfl, a3⟩
      exact rest (by rw [Enumerator.tree, a3.2]; rfl) rfl a3.1 (by enough_fuel)

/-- An optional tag. -/
def tagP : P (Option String) := do
  match ← peek with
  | some (.ident x) => advance; return some x
  | _ => return none

theorem runs_tag {s : PState} {Γ : Names} {r : List Token} {x : String} (ha : At s Γ (.ident x :: r)) :
    Runs tagP s fun v s' => v = some x ∧ At s' Γ r := by
  refine .step (peek_eq ha) ?_
  exact (runs_advance ha).bind fun _ s1 a1 => .pure ⟨rfl, a1.1⟩

theorem runs_noTag {s : PState} {Γ : Names} {r : List Token} {p : String} (ha : At s Γ (.punct p :: r)) :
    Runs tagP s fun v s' => v = none ∧ s' = s := by
  refine .step (peek_eq ha) ?_
  exact .pure ⟨rfl, rfl⟩

/-- `enumerator-list` (§6.7.2.2), a comma if there is one, and the brace. -/
theorem enumerators_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (h : Is .enumeratorList t Γ Γ')
    (b : Bool) : Reads [] 0 (enumerators · []) (t.yield ++ (if b then [.punct ","] else []) ++ [.punct "}"]) Γ Γ'
      (fun a => a.2 = b ∧ leftList .enumeratorList [pt ","] (single (Enumerator.trees a.1)) = t) := by
  intro s r n _ ha hn
  obtain ⟨i, is, h1, h2, h3, h4⟩ := h.items [","] (y := .enumerator) (by decide) rfl (by decide) (by decide)
  rw [h3] at ha hn
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ha hn
  refine (enumerators_loop g b is h2 (fun u hu => by have := h4 u hu; omega) ha (by omega)).mono ?_
  rintro a s1 ⟨a1, a2, as, a3, a4⟩
  refine ⟨a1, a2, ?_⟩
  rw [a3, List.reverse_nil, List.nil_append, a4, h1]; rfl

/-- `enum-specifier` (§6.7.2.2), behind its keyword. -/
theorem enumSpec_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1) (h : Is .enumSpecifier t Γ Γ')
    {r : List Token} (hr : next r ≠ .punct "{") : ∃ q, t.yield = .kw "enum" :: q ∧ ∀ s n, At s Γ (q ++ r) →
      32 * (q ++ r).length + 1 ≤ n → Runs (enumSpec n) s fun a s' => At s' Γ' r ∧ a.tree = .node .typeSpecifier [t] := by
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  -- the braces, behind the tag
  have braces : ∀ {l : Tree} {b : Bool} {tag : Option String} {s : PState} {n : Nat}, sizeOf l < N →
      Is .enumeratorList l Γ Γ' → ts = kw "enum" :: idOpt tag ++ [pt "{", l] ++ optIf b (pt ",") ++ [pt "}"] →
      At s Γ (.punct "{" :: (l.yield ++ (if b then [.punct ","] else []) ++ [.punct "}"] ++ r)) →
      32 * (l.yield ++ (if b then [Token.punct ","] else []) ++ [Token.punct "}"] ++ r).length ≤ n →
      Runs (do
        if ← eatP "{" then
          let (items, comma) ← enumerators n []
          return .enum tag items comma
        else
          match tag with
          | some x => return .enumRef x
          | none => fail "expected a tag or '{'" : P Spec) s
        fun a s' => At s' Γ' r ∧ a.tree = .node .typeSpecifier [.node .enumSpecifier ts] := by
    intro l b tag s n hl h3 e ha hn
    refine (runs_eatP ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine (enumerators_reads g (by omega) h3 b s1 r n (by simp) a1.1 hn).bind ?_
    rintro ⟨is, c⟩ s2 ⟨a2, rfl, a3⟩
    refine .pure ⟨a2, ?_⟩
    rw [Spec.tree, a3, e]
  rw [show prods .enumSpecifier = [[.t (.kw "enum"), .t .ident, .t (.punct "{"), .n .enumeratorList, .t (.punct "}")],
    [.t (.kw "enum"), .t (.punct "{"), .n .enumeratorList, .t (.punct "}")],
    [.t (.kw "enum"), .t .ident, .t (.punct "{"), .n .enumeratorList, .t (.punct ","), .t (.punct "}")],
    [.t (.kw "enum"), .t (.punct "{"), .n .enumeratorList, .t (.punct ","), .t (.punct "}")],
    [.t (.kw "enum"), .t .ident]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨x, l, _, h3, rfl, rfl⟩ := h2.shape
    refine ⟨.ident x :: .punct "{" :: (l.yield ++ [.punct "}"]), by simp [yield_node, yields_cons, yields_nil],
      fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold enumSpec
    refine (runs_tag ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    exact braces (b := false) (by simp at hs; omega) h3 rfl (by simpa using a1)
      (by simp only [Bool.false_eq_true, ite_false]; enough_fuel)
  · obtain ⟨l, _, h3, rfl, rfl⟩ := h2.shape
    refine ⟨.punct "{" :: (l.yield ++ [.punct "}"]), by simp [yield_node, yields_cons, yields_nil],
      fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold enumSpec
    refine (runs_noTag ha).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact braces (b := false) (by simp at hs; omega) h3 rfl (by simpa using ha)
      (by simp only [Bool.false_eq_true, ite_false]; enough_fuel)
  · obtain ⟨x, l, _, h3, rfl, rfl⟩ := h2.shape
    refine ⟨.ident x :: .punct "{" :: (l.yield ++ [.punct ",", .punct "}"]), by simp [yield_node, yields_cons, yields_nil],
      fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold enumSpec
    refine (runs_tag ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    exact braces (b := true) (by simp at hs; omega) h3 rfl (by simpa using a1)
      (by simp only [ite_true]; enough_fuel)
  · obtain ⟨l, _, h3, rfl, rfl⟩ := h2.shape
    refine ⟨.punct "{" :: (l.yield ++ [.punct ",", .punct "}"]), by simp [yield_node, yields_cons, yields_nil],
      fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold enumSpec
    refine (runs_noTag ha).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact braces (b := true) (by simp at hs; omega) h3 rfl (by simpa using ha)
      (by simp only [ite_true]; enough_fuel)
  · obtain ⟨x, rfl, rfl⟩ := h2.shape
    refine ⟨[.ident x], by simp [yield_node, yields_cons, yields_nil],
      fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold enumSpec
    refine (runs_tag ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine (runs_eatP_no a1 (head_punct (C := [.punct "{"]) (by simpa using hr) (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨a1, by rw [Spec.tree]⟩

theorem declarator_nonempty {d : Declarator} {t : Tree} (h : d.tree = t) (hw : t.wf = true) : d.isEmpty = false := by
  subst h
  cases d with
  | mk ps d =>
  cases h1 : (Declarator.mk ps d).isEmpty with
  | false => rfl
  | true =>
    unfold Declarator.isEmpty at h1
    cases ps <;> cases d <;> simp [DirectDecl.isNone] at h1
    rw [Declarator.tree, DirectDecl.tree] at hw
    revert hw; decide

theorem sdtor_trees (as : List StructDeclarator) : StructDeclarator.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [StructDeclarator.trees]; rfl
  | cons e es ih => rw [StructDeclarator.trees, ih]; rfl

theorem sdtors_loop (g : Good N) : ∀ (is : List Tree) {i : Tree} {acc : List StructDeclarator} {Γ Γ' : Names}
    {s : PState} {r : List Token} {n : Nat}, Items .structDeclarator (i :: is) Γ Γ' → (∀ u ∈ i :: is, sizeOf u < N) →
    At s Γ (i.yield ++ (sepYield [","] is ++ .punct ";" :: r)) →
    32 * (i.yield ++ (sepYield [","] is ++ Token.punct ";" :: r)).length + 21 ≤ n →
    Runs (structDeclarators n acc) s fun a s' => At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ StructDeclarator.trees as = i :: is
  | is, i, acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    have hi := hz i (by simp)
    -- what follows an item is a comma or the semicolon
    have hnx : ∀ {C : List Look}, .punct "," ∉ C → .commaEnd ∉ C → .punct ";" ∉ C →
        next (sepYield [","] is ++ .punct ";" :: r) ∉ C := by
      intro C h1 h2' h3
      cases is with
      | nil => show next (.punct ";" :: r) ∉ C; rw [next_punct (by decide)]; exact h3
      | cons j is =>
        rw [sepYield_cons]
        rcases next_comma (j.yield ++ sepYield [","] is ++ .punct ";" :: r) with e | e
        · exact fun h => h1 (e ▸ h)
        · exact fun h => h2' (e ▸ h)
    -- the rest, behind an item
    have rest : ∀ {a : StructDeclarator} {s1 : PState}, a.tree = i → At s1 Γ₁ (sepYield [","] is ++ .punct ";" :: r) →
        Runs (do
          if ← eatP "," then structDeclarators n (acc ++ [a])
          else
            expectP ";"
            return acc ++ [a]) s1 fun a s' =>
          At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ StructDeclarator.trees as = i :: is := by
      intro a s1 e a1
      cases is with
      | nil =>
        cases h2
        have a1 : At s1 _ (.punct ";" :: r) := a1
        refine (runs_eatP_no a1 (by simp)).bind ?_
        rintro _ _ ⟨rfl, rfl⟩
        exact (runs_expectP a1).bind fun _ s2 a2 => .pure ⟨a2.1, [a], rfl, by rw [sdtor_trees]; simp [e]⟩
      | cons j is =>
        rw [sepYield_cons] at a1 hn
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.length_append,
          List.length_cons] at a1 hn
        refine (runs_eatP a1).bind ?_
        rintro _ s2 ⟨rfl, a2⟩
        refine (sdtors_loop g is (acc := acc ++ [a]) h2 (fun u hu => hz u (by simp [List.mem_cons.1 hu])) a2.1
          (by enough_fuel)).mono ?_
        rintro _ s3 ⟨a3, as, rfl, a4⟩
        exact ⟨a3, a :: as, by simp, by rw [sdtor_trees] at a4 ⊢; simp [a4, e]⟩
    unfold structDeclarators
    obtain ⟨ss, ts, rfl, h3, h4, -⟩ := h1.parts rfl (by decide) (by decide)
    rw [show prods .structDeclarator = [[.n .declarator], [.n .declarator, .t (.punct ":"), .n .constantExpression],
      [.t (.punct ":"), .n .constantExpression]] from rfl] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    -- a declarator, and what is behind it
    have dcl : ∀ {d : Tree} {Γ₀ : Names} {q : List Token} {β : Type} {f : Declarator → P β} {Q : β → PState → Prop},
        sizeOf d < N → Is .declarator d Γ Γ₀ → next q ∉ dclCont → At s Γ (d.yield ++ q) →
        32 * (d.yield ++ q).length + 21 ≤ n + 1 → (∀ d' s1, d'.tree = d → At s1 Γ₀ q → Runs (f d') s1 Q) →
        Runs ((do if ← isP ":" then return .mk [] .none else declarator n .concrete : P Declarator) >>= f) s Q := by
      intro d Γ₀ q β f Q hd h5 hq ha hn k
      refine Runs.bind (Q := fun d' s1 => d'.tree = d ∧ At s1 Γ₀ q) ?_ fun d' s1 h => k d' s1 h.1 h.2
      refine .step (isP_eq ha ":") ?_
      rw [show ((d.yield ++ q).head? == some (.punct ":")) = false by
        simpa using first_punct (h5.first q) (by decide) (by decide) (by decide)]
      exact (g.conc hd h5 (by decide) (by intro h; cases h) s q n hq ha (by omega)).mono fun d' s1 a => ⟨a.2.1, a.1⟩
    rcases h3 with rfl | rfl | rfl
    · obtain ⟨d, _, h5, rfl, rfl⟩ := h4.shape
      tokens_at ha hn
      refine dcl (by simp at hi; omega) h5 (hnx (by decide) (by decide) (by decide)) ha (by enough_fuel) fun d' s1 e a1 => ?_
      refine (runs_none a1 (head_punct (C := [.punct ":"]) (hnx (by decide) (by decide) (by decide)) (by decide)
        (by decide))).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      exact rest (by rw [StructDeclarator.tree, e]) a1
    · obtain ⟨d, _, h5, c, _, h6, rfl, rfl⟩ := h4.shape
      tokens_at ha hn
      have hz2 : sizeOf d < N ∧ sizeOf c < N := by simp at hi; omega
      refine dcl hz2.1 h5 (by ends_here) ha (by enough_fuel) fun d' s1 e a1 => ?_
      refine (runs_some a1 fun s2 a2 _ => const_reads g hz2.2 h6 s2 _ n (hnx (by decide) (by decide) (by decide)) a2
        (by enough_fuel)).bind ?_
      rintro _ s3 ⟨w, rfl, a3⟩
      refine rest ?_ a3.1
      rw [StructDeclarator.tree, declarator_nonempty e h5.wf, e, a3.2]; rfl
    · obtain ⟨c, _, h6, rfl, rfl⟩ := h4.shape
      tokens_at ha hn
      have hz2 : sizeOf c < N := by simp at hi; omega
      refine Runs.bind (Q := fun d s' => d = .mk [] .none ∧ s' = s) (.step (isP_eq ha ":") (.pure ⟨rfl, rfl⟩)) ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine (runs_some ha fun s2 a2 _ => const_reads g hz2 h6 s2 _ n (hnx (by decide) (by decide) (by decide)) a2
        (by enough_fuel)).bind ?_
      rintro _ s3 ⟨w, rfl, a3⟩
      refine rest ?_ a3.1
      rw [StructDeclarator.tree, a3.2]; rfl

theorem sdecl_trees (as : List StructDecl) : StructDecl.trees as = as.map (·.tree) := by
  induction as with
  | nil => rw [StructDecl.trees]; rfl
  | cons e es ih => rw [StructDecl.trees, ih]; rfl

theorem roots_length : ∀ {ss : List Sym} {ts : List Tree}, Tree.roots ss ts = true → ts.length = ss.length
  | [], ts, h => by rw [roots_nil h]; rfl
  | s :: ss, ts, h => by
    obtain ⟨t, ts, rfl, -, h⟩ := roots_cons h
    rw [List.length_cons, List.length_cons, roots_length h]

/-- A static assertion is no list of specifiers. -/
theorem assert_noType {us : List Tree} (h : Tree.wfList [.node .staticAssertDeclaration us] = true) :
    oneType (.node .staticAssertDeclaration us) = false := by
  obtain ⟨ss, h1, h2, -⟩ := wf_node (wfList_cons h).1
  cases List.mem_singleton.1 (show ss ∈ [[.t (.kw "_Static_assert"), .t (.punct "("), .n .constantExpression,
    .t (.punct ","), .t .string, .t (.punct ")"), .t (.punct ";")]] from h1)
  have := roots_length h2
  match us, this with
  | [_, _, _, _, _, _, _], _ => rfl

theorem sdecls_loop (g : Good N) : ∀ (is : List Tree) {acc : List StructDecl} {Γ Γ' : Names}
    {s : PState} {r : List Token} {n : Nat}, Items .structDeclaration is Γ Γ' → (∀ u ∈ is, sizeOf u < N) →
    At s Γ (sepYield [] is ++ .punct "}" :: r) → 32 * (sepYield [] is ++ Token.punct "}" :: r).length + 22 ≤ n →
    Runs (structDecls n acc) s fun a s' => At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ StructDecl.trees as = is
  | [], acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hi
    have ha : At s Γ (.punct "}" :: r) := ha
    unfold structDecls
    refine (runs_eatP ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    exact .pure ⟨a1.1, [], by simp, by rw [sdecl_trees]; rfl⟩
  | i :: is, acc, Γ, Γ', s, r, n, hi, hz, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    have hi := hz i (by simp)
    rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc] at ha hn
    have rest : ∀ {a : StructDecl} {s1 : PState}, a.tree = i → At s1 Γ₁ (sepYield [] is ++ .punct "}" :: r) →
        32 * (sepYield [] is ++ Token.punct "}" :: r).length + 22 ≤ n →
        Runs (structDecls n (acc ++ [a])) s1 fun a s' =>
          At s' Γ' r ∧ ∃ as, a = acc ++ as ∧ StructDecl.trees as = i :: is := by
      intro a s1 e a1 hn
      refine (sdecls_loop g is h2 (fun u hu => hz u (by simp [hu])) a1 hn).mono ?_
      rintro _ s2 ⟨a2, as, rfl, a3⟩
      exact ⟨a2, a :: as, by simp, by rw [sdecl_trees] at a3 ⊢; simp [a3, e]⟩
    unfold structDecls
    refine (runs_eatP_no ha (first_punct (h1.first _) (by decide) (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨ss, ts, rfl, h3, h4, h5, h6, h7, h8⟩ := h1.node
    rw [show prods .structDeclaration = [[.n .specifierQualifierList, .n .structDeclaratorList, .t (.punct ";")],
      [.n .specifierQualifierList, .t (.punct ";")], [.n .staticAssertDeclaration]] from rfl] at h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    by_cases ha' : ss = [.n .staticAssertDeclaration]
    · subst ha'
      obtain ⟨u, _, e, h9, h4⟩ := roots_cons h4
      cases roots_nil h4; cases e
      obtain ⟨us, rfl⟩ := root_n h9
      have h10 : ScopedList Γ [.node .staticAssertDeclaration us] Γ₁ := by
        cases h8 with
        | plain _ h => exact h
        | members h => rw [assert_noType h5] at h; cases h
      obtain ⟨u, _, h11, e, e'⟩ := (Part.mk (ss := [.n .staticAssertDeclaration]) (by simpa [Tree.roots] using h9) h5 h6 h10).shape
      cases e; cases e'
      rw [yield_node, yields_cons, yields_nil, List.append_nil] at ha hn
      refine (assert_reads g (Nat.lt_succ_of_lt (part_lt (List.mem_singleton.2 rfl) hi)) h11 (r := sepYield [] is ++ .punct "}" :: r) (n := n) ha (by omega)).bind ?_
      rintro _ s1 ⟨rfl, a1⟩
      refine a1.bind ?_
      rintro ⟨e, m⟩ s2 ⟨a2, a3⟩
      refine rest (by rw [StructDecl.tree, a3]) a2 ?_
      have := List.length_pos_iff.2 (show (Tree.node .staticAssertDeclaration us).yield ≠ [] by
        intro h; have := h11.first []; rw [h] at this; exact none_first _ this)
      simp only [List.length_append, List.length_cons] at hn ⊢; omega
    -- specifiers, and the declarators
    have h9 : (ss = [.n .specifierQualifierList, .n .structDeclaratorList, .t (.punct ";")] ∨
        ss = [.n .specifierQualifierList, .t (.punct ";")]) := by
      rcases h3 with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h ha'
    obtain ⟨sp, ds, rfl, h10⟩ : ∃ sp ds, ts = sp :: ds ∧ sp.root (.n .specifierQualifierList) = true := by
      rcases h9 with rfl | rfl <;> obtain ⟨sp, ds, rfl, h, -⟩ := roots_cons h4 <;> exact ⟨sp, ds, rfl, h⟩
    have h11 : oneType sp = true ∧ ScopedList Γ (sp :: ds) Γ₁ := by
      cases h8 with
      | plain hp h =>
        obtain ⟨us, rfl⟩ := root_n h10
        exact absurd hp (by simp [plain])
      | members h h' => exact ⟨h, h'⟩
    obtain ⟨sp', _, Γ₂, e, h12, h13⟩ : ∃ sp' ts' Γ₂, sp :: ds = sp' :: ts' ∧ Is .specifierQualifierList sp' Γ Γ₂ ∧
        (Part [.n .structDeclaratorList, .t (.punct ";")] ts' Γ₂ Γ₁ ∨ Part [.t (.punct ";")] ts' Γ₂ Γ₁) := by
      rcases h9 with rfl | rfl <;> obtain ⟨sp', ts', Γ₂, e, a, b⟩ := (Part.mk h4 h5 h6 h11.2).one
      · exact ⟨sp', ts', Γ₂, e, a, .inl b⟩
      · exact ⟨sp', ts', Γ₂, e, a, .inr b⟩
    cases e
    have hsp : sizeOf sp < N := by simp at hi; omega
    rw [yield_node, yields_cons, List.append_assoc] at ha hn
    refine (runs_eatK_no ha (first_kw (h12.first _) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    rcases h13 with h13 | h13
    · obtain ⟨l, _, h14, rfl, rfl⟩ := h13.shape
      tokens_at ha hn
      have h15 := h14.first (.punct ";" :: (sepYield [] is ++ .punct "}" :: r))
      refine (g.specs hsp (.inr rfl) h12 h11.1 h7 _ _ n ?_ ha (by enough_fuel)).bind fun a s1 a1 => ?_
      · rw [← raw_looks Γ₂]
        exact disj_mem (a := (first .structDeclaratorList).map raw) (by decide) (List.mem_map.2 ⟨_, h15, rfl⟩)
      refine (runs_eatP_no a1.1 (first_punct h15 (by decide) (by decide) (by decide))).bind ?_
      rintro _ _ ⟨rfl, rfl⟩
      obtain ⟨j, js, e, b1, b2, b3⟩ := h14.items [","] (y := .structDeclarator) (by decide) rfl (by decide) (by decide)
      have hl : sizeOf l < N := by simp at hi; omega
      rw [b2] at a1 hn
      simp only [List.append_assoc, List.length_append] at a1 hn
      refine (sdtors_loop g js b1 (fun u hu => by have := b3 u hu; omega) a1.1 (by enough_fuel)).bind ?_
      rintro as s2 ⟨a2, as', e', a3⟩
      obtain rfl : as = as' := e'
      refine rest ?_ a2 (by enough_fuel)
      have : as.isEmpty = false := by
        cases as with
        | nil => rw [sdtor_trees] at a3; cases a3
        | cons => rfl
      rw [StructDecl.tree, a1.2, this, a3, e]; rfl
    · obtain ⟨rfl, rfl⟩ := h13.shape
      tokens_at ha hn
      refine (g.specs hsp (.inr rfl) h12 h11.1 h7 _ _ n (by ends_here) ha (by enough_fuel)).bind fun a s1 a1 => ?_
      refine (runs_eatP a1.1).bind ?_
      rintro _ s2 ⟨rfl, a2⟩
      refine rest ?_ a2.1 (by enough_fuel)
      rw [StructDecl.tree, a1.2]; rfl

/-- `struct-or-union-specifier` (§6.7.2.1), behind its keyword. -/
theorem structSpec_reads (g : Good N) {t : Tree} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (h : Is .structOrUnionSpecifier t Γ Γ') {r : List Token} (hr : next r ≠ .punct "{") :
    ∃ u q, t.yield = .kw (if u then "union" else "struct") :: q ∧ ∀ s n, At s Γ (q ++ r) →
      32 * (q ++ r).length + 23 ≤ n → Runs (structSpec n u) s fun a s' => At s' Γ' r ∧ a.tree = .node .typeSpecifier [t] := by
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  rw [show prods .structOrUnionSpecifier = [[.n .structOrUnion, .t .ident, .t (.punct "{"), .n .structDeclarationList,
    .t (.punct "}")], [.n .structOrUnion, .t (.punct "{"), .n .structDeclarationList, .t (.punct "}")],
    [.n .structOrUnion, .t .ident]] from rfl] at h1
  -- the keyword
  have key : ∀ {k : Tree} {Γ₀ : Names}, Is .structOrUnion k Γ Γ₀ → Γ₀ = Γ ∧ ∃ u : Bool,
      k = .node .structOrUnion [kw (if u then "union" else "struct")] := by
    intro k Γ₀ h
    obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
    rw [show prods .structOrUnion = [[.t (.kw "struct")], [.t (.kw "union")]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := h2.shape
    · exact ⟨rfl, false, rfl⟩
    · exact ⟨rfl, true, rfl⟩
  -- the braces, behind the tag
  have braces : ∀ {l : Tree} {u : Bool} {tag : Option String} {s : PState} {n : Nat}, sizeOf l < N →
      Is .structDeclarationList l Γ Γ' → ts = .node .structOrUnion [kw (if u then "union" else "struct")] ::
        idOpt tag ++ [pt "{", l, pt "}"] →
      At s Γ (.punct "{" :: (l.yield ++ .punct "}" :: r)) → 32 * (l.yield ++ Token.punct "}" :: r).length + 22 ≤ n →
      Runs (do
        if ← eatP "{" then
          if ← isP "}" then fail "a structure or union without members (C17 6.7.2.1)"
          return .su u tag (← structDecls n [])
        else
          match tag with
          | some x => return .suRef u x
          | none => fail "expected a tag or '{'" : P Spec) s
        fun a s' => At s' Γ' r ∧ a.tree = .node .typeSpecifier [.node .structOrUnionSpecifier ts] := by
    intro l u tag s n hl h3 e ha hn
    refine (runs_eatP ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    obtain ⟨i, is, e1, b1, b2, b3⟩ := h3.items [] (y := .structDeclaration) (by decide) rfl (by decide) (by decide)
    have e2 : l.yield = sepYield [] (i :: is) := by rw [b2, sepYield_cons]; rfl
    refine .step (isP_eq a1.1 "}") ?_
    rw [show ((l.yield ++ .punct "}" :: r).head? == some (.punct "}")) = false by
      simpa using first_punct (h3.first (.punct "}" :: r)) (by decide) (by decide) (by decide)]
    rw [e2] at a1 hn
    refine (sdecls_loop g (i :: is) (acc := []) b1 (fun u hu => by have := b3 u hu; omega) a1.1 hn).bind ?_
    rintro as s2 ⟨a2, as', e', a3⟩
    obtain rfl : as = as' := e'
    refine .pure ⟨a2, ?_⟩
    rw [Spec.tree, a3, e, e1]; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl
  · obtain ⟨k, _, h4, x, l, _, h3, rfl, rfl⟩ := h2.shape
    obtain ⟨rfl, u, rfl⟩ := key h4
    refine ⟨u, .ident x :: .punct "{" :: (l.yield ++ [.punct "}"]), by simp [yield_node, yields_cons, yields_nil],
      fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold structSpec
    refine (runs_tag ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    exact braces (by simp at hs; omega) h3 rfl a1 (by enough_fuel)
  · obtain ⟨k, _, h4, l, _, h3, rfl, rfl⟩ := h2.shape
    obtain ⟨rfl, u, rfl⟩ := key h4
    refine ⟨u, .punct "{" :: (l.yield ++ [.punct "}"]), by simp [yield_node, yields_cons, yields_nil],
      fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold structSpec
    refine (runs_noTag ha).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact braces (by simp at hs; omega) h3 rfl ha (by enough_fuel)
  · obtain ⟨k, _, h4, x, rfl, rfl⟩ := h2.shape
    obtain ⟨rfl, u, rfl⟩ := key h4
    refine ⟨u, [.ident x], by simp [yield_node, yields_cons, yields_nil], fun s n ha hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    tokens_at ha hn
    unfold structSpec
    refine (runs_tag ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine (runs_eatP_no a1 (head_punct (C := [.punct "{"]) (by simpa using hr) (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨a1, by rw [Spec.tree]⟩

end safecc.Front.Parse
