-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Lists
import safecc.Front.Scope.Declarators

/-!
# The parser reads declarators
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

/-! ## Qualifiers and pointers -/

theorem countedBy_eq (x : String) : countedBy? (countedQual x) = some x := by
  unfold countedBy? countedQual
  rw [show ("__counted_by " ++ x).startsWith "__counted_by " = true by simp [String.startsWith_string_iff],
    show "__counted_by ".length = 13 from by decide +kernel]
  simp

theorem qual_cases {t : Tree} {Γ Γ' : Names} (h : Is .typeQualifier t Γ Γ') : Γ' = Γ ∧
    ((∃ k ∈ qualKws, t = .node .typeQualifier [kw k]) ∨
      ∃ x, t = .node .typeQualifier [kw "__counted_by", pt "(", idt x, pt ")"]) := by
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  have h4 : (∃ k ∈ qualKws, ss = [.t (.kw k)]) ∨
      ss = [.t (.kw "__counted_by"), .t (.punct "("), .t .ident, .t (.punct ")")] := by
    have : ∀ ss ∈ prods .typeQualifier, (∃ k ∈ qualKws, ss = [.t (.kw k)]) ∨
      ss = [.t (.kw "__counted_by"), .t (.punct "("), .t .ident, .t (.punct ")")] := by decide
    exact this ss h1
  rcases h4 with ⟨k, hk, rfl⟩ | rfl
  · obtain ⟨rfl, rfl⟩ := h2.shape; exact ⟨rfl, .inl ⟨k, hk, rfl⟩⟩
  · obtain ⟨x, rfl, rfl⟩ := h2.shape; exact ⟨rfl, .inr ⟨x, rfl⟩⟩

theorem quals_loop : ∀ (is : List Tree) {acc : List String} {Γ Γ' : Names} {s : PState} {r : List Token} {n : Nat},
    Items .typeQualifier is Γ Γ' → next r ∉ qualStart → At s Γ (sepYield [] is ++ r) →
    32 * (sepYield [] is ++ r).length + 1 ≤ n → Runs (quals n acc) s fun a s' => At s' Γ' r ∧ s'.params = s.params ∧
      ∃ as, a = acc ++ as ∧ as.map qualTree = is ∧ "static" ∉ as
  | [], acc, Γ, Γ', s, r, n, hi, hr, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases hi
    have ha : At s Γ r := ha
    unfold quals
    refine .step (peek_eq ha) ?_
    split
    · rename_i k hk
      have h4 : ∀ {l : List String}, (∀ k ∈ l, Look.kw k ∈ qualStart) → k ∉ l := fun h h5 =>
        head_kw hr (h k h5) hk
      have h5 : k ∉ ["__counted_by"] := h4 (by decide)
      rw [ite_eq_right (h4 (by decide)), ite_eq_right (by simpa using h5)]
      exact .pure ⟨ha, rfl, [], by simp, rfl, by simp⟩
    · exact .pure ⟨ha, rfl, [], by simp, rfl, by simp⟩
  | i :: is, acc, Γ, Γ', s, r, n, hi, hr, ha, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Γ₁, h1, h2⟩ := hi.inv
    obtain ⟨rfl, h3⟩ := qual_cases h1
    rw [sepYield_cons, List.map_nil, List.nil_append, List.append_assoc] at ha hn
    have rest : ∀ {a : String} {s1 : PState}, qualTree a = i → a ≠ "static" → At s1 Γ₁ (sepYield [] is ++ r) →
        s1.params = s.params → 32 * (sepYield [] is ++ r).length + 1 ≤ n → Runs (quals n (acc ++ [a])) s1 fun a s' =>
          At s' Γ' r ∧ s'.params = s.params ∧ ∃ as, a = acc ++ as ∧ as.map qualTree = i :: is ∧ "static" ∉ as := by
      intro a s1 e e' a1 hp hn
      refine (quals_loop is h2 hr a1 hn).mono ?_
      rintro _ s2 ⟨a2, a3, as, rfl, a4, a5⟩
      exact ⟨a2, a3.trans hp, a :: as, by simp, by simp [a4, e], by simp [a5, Ne.symm e']⟩
    unfold quals
    rcases h3 with ⟨k, hk, rfl⟩ | ⟨x, rfl⟩
    · tokens_at ha hn
      refine .step (peek_eq ha) ?_
      simp only [List.head?_cons]
      rw [ite_eq_left hk]
      refine .step (peekAt_eq ha 1) (.no ?_ ?_)
      · rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]
        by_cases h5 : k = "_Atomic"
        · subst h5; simpa using atomic_next ha.atomic
        · simp [h5]
      · refine (runs_advance ha).bind fun _ s1 a1 => rest ?_ ?_ a1.1 a1.2 (by enough_fuel)
        · have : ∀ k ∈ qualKws, countedBy? k = none := by decide +kernel
          unfold qualTree; rw [this k hk]
        · rintro rfl; revert hk; decide
    · tokens_at ha hn
      refine .step (peek_eq ha) ?_
      simp only [List.head?_cons]
      rw [ite_eq_right (by decide), ite_eq_left trivial]
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (runs_expectP a1.1).bind fun _ s2 a2 => ?_
      refine (runs_expectIdent a2.1).bind ?_
      rintro _ s3 ⟨rfl, a3⟩
      refine (runs_expectP a3.1).bind fun _ s4 a4 => ?_
      refine rest ?_ ?_ a4.1 (by rw [a4.2, a3.2, a2.2, a1.2]) (by enough_fuel)
      · unfold qualTree; rw [countedBy_eq]
      · intro h
        have := congrArg countedBy? h
        rw [countedBy_eq] at this
        rw [show countedBy? "static" = none by decide +kernel] at this; cases this

/-- `type-qualifier-list` (§6.7.6), if there is one. -/
theorem quals_reads {us : List Tree} {ss : List Sym} {Γ Γ' : Names} (hq : ss = [.n .typeQualifierList] ∨ ss = [])
    (h : Part ss us Γ Γ') {s : PState} {r : List Token} {n : Nat} (hr : next r ∉ qualStart) (ha : At s Γ (yields us ++ r))
    (hn : 32 * (yields us ++ r).length + 1 ≤ n) : Runs (quals n []) s fun a s' => At s' Γ' r ∧ s'.params = s.params ∧
      qualList a = us ∧ "static" ∉ a := by
  rcases hq with rfl | rfl
  · obtain ⟨u, _, h1, rfl, rfl⟩ := h.shape
    obtain ⟨i, is, e, h5, h6, h7⟩ := h1.items [] (y := .typeQualifier) (by decide) rfl (by decide) (by decide)
    have e1 : yields [u] = sepYield [] (i :: is) := by rw [yields_cons, h6, sepYield_cons, yields_nil]; simp
    rw [e1] at ha hn
    refine (quals_loop (i :: is) h5 hr ha hn).mono ?_
    rintro a s1 ⟨a1, a2, as, h8, a3, a4⟩
    obtain rfl : a = as := h8
    refine ⟨a1, a2, ?_, a4⟩
    have h9 : a.isEmpty = false := by
      cases a with
      | nil => cases a3
      | cons => rfl
    unfold qualList; rw [h9, a3, e]; rfl
  · obtain ⟨rfl, rfl⟩ := h.shape
    refine (quals_loop [] (acc := []) .nil hr ha hn).mono ?_
    rintro a s1 ⟨a1, a2, as, h8, a3, a4⟩
    obtain rfl : a = as := h8
    refine ⟨a1, a2, ?_, a4⟩
    cases a with
    | nil => rfl
    | cons => cases a3

/-- `pointer` (§6.7.6), behind the pointers `acc`. -/
theorem pointers_loop {t : Tree} {Γ Γ' : Names} (h : Is .pointer t Γ Γ') {acc : List (List String)} {s : PState}
    {r : List Token} {n : Nat} (hr : next r ∉ cont .pointer) (ha : At s Γ (t.yield ++ r))
    (hn : 32 * (t.yield ++ r).length + 1 ≤ n) : Runs (pointers n acc) s fun a s' => At s' Γ' r ∧ s'.params = s.params ∧
      ∃ a' as, a = acc ++ a' :: as ∧ pointerTree (a' :: as) = t := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts rfl (by decide) (by decide)
  have hst : r.head? ≠ some (.punct "*") := head_punct hr (by decide) (by decide)
  have hq : next r ∉ qualStart := fun h => hr (List.mem_cons_of_mem _ h)
  -- the qualifiers behind the `*`, and what follows them
  have go : ∀ {ss us vs Γ₁ q}, (ss = [Sym.n .typeQualifierList] ∨ ss = []) → Part ss us Γ Γ₁ → next q ∉ qualStart →
      yields ts ++ r = .punct "*" :: (yields us ++ q) → ts = pt "*" :: us ++ vs →
      (∀ a s', qualList a = us → At s' Γ₁ q → s'.params = s.params → 32 * q.length + 1 ≤ n →
        Runs (pointers n (acc ++ [a])) s' fun a s' => At s' Γ' r ∧ s'.params = s.params ∧
          ∃ a' as, a = acc ++ a' :: as ∧ pointerTree (a' :: as) = .node .pointer ts) →
      Runs (pointers (n + 1) acc) s fun a s' => At s' Γ' r ∧ s'.params = s.params ∧
        ∃ a' as, a = acc ++ a' :: as ∧ pointerTree (a' :: as) = .node .pointer ts := by
    intro ss us vs Γ₁ q hss h3 hq e e' k
    rw [yield_node, e] at ha hn
    simp only [List.length_cons, List.length_append] at hn
    unfold pointers
    refine (runs_eatP ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine (quals_reads hss h3 hq a1.1 (by enough_fuel)).bind fun a s2 a2 => ?_
    exact k a s2 a2.2.2.1 a2.1 (a2.2.1.trans a1.2) (by omega)
  -- the end
  have stop : ∀ {a us s'}, qualList a = us → ts = pt "*" :: us → At s' Γ' r → s'.params = s.params → 32 * r.length + 1 ≤ n →
      Runs (pointers n (acc ++ [a])) s' fun a s' => At s' Γ' r ∧ s'.params = s.params ∧
        ∃ a' as, a = acc ++ a' :: as ∧ pointerTree (a' :: as) = .node .pointer ts := by
    intro a us s' e e' a1 a2 hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold pointers
    refine (runs_eatP_no a1 hst).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨a1, a2, a, [], by simp, by rw [pointerTree, e, e']⟩
  have more : ∀ {a us p s' Γ₁}, sizeOf p < sizeOf (Tree.node .pointer ts) → Is .pointer p Γ₁ Γ' → qualList a = us →
      ts = pt "*" :: us ++ [p] → At s' Γ₁ (p.yield ++ r) → s'.params = s.params → 32 * (p.yield ++ r).length + 1 ≤ n →
      Runs (pointers n (acc ++ [a])) s' fun a s' => At s' Γ' r ∧ s'.params = s.params ∧
        ∃ a' as, a = acc ++ a' :: as ∧ pointerTree (a' :: as) = .node .pointer ts := by
    intro a us p s' Γ₁ hz h3 e e' a1 a2 hn
    refine (pointers_loop h3 hr a1 hn).mono ?_
    rintro _ s2 ⟨a3, a4, a', as, rfl, a5⟩
    exact ⟨a3, a4.trans a2, a, a' :: as, by simp, by rw [pointerTree, e, a5, e']; simp⟩
  rw [show prods .pointer = [[.t (.punct "*"), .n .typeQualifierList], [.t (.punct "*")],
    [.t (.punct "*"), .n .typeQualifierList, .n .pointer], [.t (.punct "*"), .n .pointer]] from rfl] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl | rfl | rfl
  · obtain ⟨_, rfl, h3⟩ := h2.pu
    exact go (vs := []) (.inl rfl) h3 hq (by simp [yields_cons]) (by simp) fun a s' e a1 a2 a3 => stop e rfl a1 a2 a3
  · obtain ⟨_, rfl, h3⟩ := h2.pu
    exact go (vs := []) (.inr rfl) h3 hq (by simp [yields_cons]) (by simp) fun a s' e a1 a2 a3 => stop e rfl a1 a2 a3
  · obtain ⟨u, _, h3, p, _, h4, rfl, rfl⟩ := h2.shape
    refine go (us := [u]) (vs := [p]) (q := p.yield ++ r) (.inl rfl) ⟨by simp [Tree.roots, h3.root], by simp [Tree.wfList, h3.wf],
      by simp [takenList, h3.taken], .cons h3.rule .nil⟩ ?_ (by simp [yields_cons, yields_nil]) (by simp)
      fun a s' e a1 a2 a3 => more (by simp; omega) h4 e rfl a1 a2 a3
    intro h
    have : raw _ ∈ (first .pointer).map raw := List.mem_map.2 ⟨_, h4.first r, rfl⟩
    rw [raw_looks] at this
    exact disj_mem (a := qualStart) (b := (first .pointer).map raw) (by decide) h this
  · obtain ⟨p, _, h4, rfl, rfl⟩ := h2.shape
    refine go (us := []) (vs := [p]) (q := p.yield ++ r) (.inr rfl) ⟨rfl, rfl, rfl, .nil⟩ ?_
      (by simp [yields_cons, yields_nil]) (by simp) fun a s' e a1 a2 a3 => more (by simp; omega) h4 e rfl a1 a2 a3
    intro h
    have : raw _ ∈ (first .pointer).map raw := List.mem_map.2 ⟨_, h4.first r, rfl⟩
    rw [raw_looks] at this
    exact disj_mem (a := qualStart) (b := (first .pointer).map raw) (by decide) h this
termination_by sizeOf t

/-- `pointer`, if there is one. -/
theorem pointers_reads {us : List Tree} {ss : List Sym} {Γ Γ' : Names} (hq : ss = [.n .pointer] ∨ ss = [])
    (h : Part ss us Γ Γ') {s : PState} {r : List Token} {n : Nat} (hr : next r ∉ cont .pointer)
    (ha : At s Γ (yields us ++ r)) (hn : 32 * (yields us ++ r).length + 1 ≤ n) :
    Runs (pointers n []) s fun a s' => At s' Γ' r ∧ s'.params = s.params ∧ pointerOpt a = us := by
  rcases hq with rfl | rfl
  · obtain ⟨u, _, h1, rfl, rfl⟩ := h.shape
    simp only [yields_cons, yields_nil, List.append_nil] at ha hn
    refine (pointers_loop h1 hr ha hn).mono ?_
    rintro _ s1 ⟨a1, a2, a', as, rfl, a3⟩
    exact ⟨a1, a2, by rw [← a3]; rfl⟩
  · obtain ⟨rfl, rfl⟩ := h.shape
    have ha : At s Γ' r := ha
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold pointers
    refine (runs_eatP_no ha (head_punct hr (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .pure ⟨ha, rfl, rfl⟩

/-! ## Array declarators (§6.7.6.2) -/

/-- What stands in the brackets of an array declarator that is taken. -/
def arrayForms : List (List Sym) :=
  let e : Sym := .n .assignmentExpression
  let q : Sym := .n .typeQualifierList
  let c : Sym := .t (.punct "]")
  [[q, e, c], [q, c], [e, c], [c], [.t (.kw "static"), q, e, c], [.t (.kw "static"), e, c], [q, .t (.kw "static"), e, c]]

theorem arrayQuals_no {qs : List String} (h : "static" ∉ qs) : arrayQuals qs = qualList qs := by
  unfold arrayQuals
  split
  · simp at h
  · rw [ite_eq_right]
    intro h1
    have : qs.getLast? = some "static" := by simpa using h1
    exact h (List.mem_of_getLast? this)

theorem arrayQuals_last {qs : List String} (h : "static" ∉ qs) (hn : qs ≠ []) :
    arrayQuals (qs ++ ["static"]) = qualList qs ++ [kw "static"] := by
  unfold arrayQuals
  split
  · rename_i e
    cases qs with
    | nil => exact absurd rfl hn
    | cons a qs => simp at e; exact absurd e.1.symm (by simp at h; exact h.1)
  · rw [ite_eq_left (by simp)]; simp

/-- The qualifiers of an array declarator, with `static` before or behind them or without it. -/
theorem arrayQuals_then {β : Type} {us : List Tree} {ss : List Sym} {Γ Γ' : Names} (b1 b2 : Bool)
    (hss : ss = [.n .typeQualifierList] ∨ ss = [] ∧ b2 = false) (hb : b1 = true → b2 = false) (h : Part ss us Γ Γ') {s : PState}
    {q : List Token} {n : Nat} (hq : next q ∉ .kw "static" :: qualStart)
    (ha : At s Γ ((if b1 then [.kw "static"] else []) ++ (yields us ++ ((if b2 then [.kw "static"] else []) ++ q))))
    (hn : 32 * ((if b1 then [Token.kw "static"] else []) ++ (yields us ++ ((if b2 then [Token.kw "static"] else []) ++ q))).length + 1 ≤ n)
    {f : List String → P β} {R : β → PState → Prop}
    (k : ∀ qs s', arrayQuals qs = (if b1 then [kw "static"] else []) ++ us ++ (if b2 then [kw "static"] else []) →
      (b1 = false → b2 = false → "static" ∉ qs) → At s' Γ' q → s'.params = s.params → Runs (f qs) s' R) :
    Runs (eatK "static" >>= fun st => quals n [] >>= fun q => (if st = true then pure ("static" :: q)
      else eatK "static" >>= fun b => if b = true then pure (q ++ ["static"]) else pure q) >>= f) s R := by
  have hss' : ss = [.n .typeQualifierList] ∨ ss = [] := hss.imp id And.left
  have hq1 : next q ∉ qualStart := fun h => hq (List.mem_cons_of_mem _ h)
  cases b1 with
  | true =>
    cases hb rfl
    have ha : At s Γ (.kw "static" :: (yields us ++ q)) := by simpa using ha
    refine (runs_eatK ha).bind ?_
    rintro _ s1 ⟨rfl, a1⟩
    refine (quals_reads hss' h hq1 a1.1 (by simp at hn ⊢; omega)).bind fun a s2 a2 => ?_
    refine (Runs.pure (Q := fun x s' => x = "static" :: a ∧ s' = s2) ⟨rfl, rfl⟩).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine k _ _ ?_ (by simp) a2.1 (a2.2.1.trans a1.2)
    rw [← a2.2.2.1]; simp [arrayQuals]
  | false =>
    have ha : At s Γ (yields us ++ ((if b2 then [.kw "static"] else []) ++ q)) := by simpa using ha
    have h1 : (yields us ++ ((if b2 then [Token.kw "static"] else []) ++ q)).head? ≠ some (.kw "static") := by
      rcases hss with rfl | ⟨rfl, rfl⟩
      · obtain ⟨u, _, h2, rfl, rfl⟩ := h.shape
        rw [yields_cons, List.append_assoc]
        exact first_kw (h2.first _) (by decide)
      · obtain ⟨rfl, rfl⟩ := h.shape
        exact head_kw hq (by simp)
    refine (runs_eatK_no ha h1).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    have h2 : next ((if b2 then [Token.kw "static"] else []) ++ q) ∉ qualStart := by
      cases b2 with
      | false => exact hq1
      | true => show next (.kw "static" :: q) ∉ _; rw [next_kw]; decide
    refine (quals_reads hss' h h2 ha (by simpa using hn)).bind fun a s2 a2 => ?_
    cases b2 with
    | false =>
      refine Runs.bind (Q := fun x s' => x = a ∧ s' = s2) ?_ ?_
      · refine (runs_eatK_no (p := "static") a2.1 (head_kw hq (by simp))).bind ?_
        rintro _ _ ⟨rfl, rfl⟩; exact .pure ⟨rfl, rfl⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact k _ _ (by rw [arrayQuals_no a2.2.2.2, a2.2.2.1]; simp) (fun _ _ => a2.2.2.2) a2.1 a2.2.1
    | true =>
      refine Runs.bind (Q := fun x s' => x = a ++ ["static"] ∧ At s' Γ' q ∧ s'.params = s2.params) ?_ ?_
      · refine (runs_eatK (p := "static") a2.1).bind ?_
        rintro _ s3 ⟨rfl, a3⟩; exact .pure ⟨rfl, a3⟩
      rintro _ s3 ⟨rfl, a3⟩
      have h3 : a ≠ [] := by
        rintro rfl
        rcases hss with rfl | ⟨-, h⟩
        · obtain ⟨u, _, _, rfl, -⟩ := h.shape
          exact absurd a2.2.2.1 (by simp [qualList])
        · cases h
      exact k _ _ (by rw [arrayQuals_last a2.2.2.2 h3, a2.2.2.1]; simp) (by simp) a3.1 (a3.2.trans a2.2.1)

/-- An array declarator, and then the loop goes on. -/
theorem array_then (g : Good N) {us : List Tree} {ss : List Sym} {d : DirectDecl} {Γ Γ' : Names} (hss : ss ∈ arrayForms)
    (h : Part ss us Γ Γ') (hz : ∀ u ∈ us, sizeOf u < N) {s : PState} {q : List Token} {n : Nat}
    (ha : At s Γ (.punct "[" :: (yields us ++ q))) (hn : 32 * (Token.punct "[" :: (yields us ++ q)).length + 1 ≤ n + 1)
    {Q : DirectDecl → PState → Prop} (k : ∀ qs size s', arrayQuals qs ++ (match size with
        | some e => [lift 1 e.level e.raw]
        | none => []) ++ [pt "]"] = us → At s' Γ' q → s'.params = s.params → 32 * q.length + 1 ≤ n →
      Runs (declSuffix n (.array d qs size)) s' Q) : Runs (declSuffix (n + 1) d) s Q := by
  unfold declSuffix
  refine (runs_eatP ha).bind ?_
  rintro _ s1 ⟨rfl, a1⟩
  simp only [List.length_cons] at hn
  -- the size and the bracket, behind the qualifiers `qs`
  have size : ∀ {e : Tree} {qs : List String} {s2 : PState} {Γ₁ : Names}, sizeOf e < N →
      Is .assignmentExpression e Γ₁ Γ' → arrayQuals qs ++ [e] ++ [pt "]"] = us → At s2 Γ₁ (e.yield ++ .punct "]" :: q) →
      s2.params = s1.params → 32 * (e.yield ++ Token.punct "]" :: q).length + 20 ≤ n →
      Runs (do
        if (← isP "*") && (← peekAt 1) == some (.punct "]") then
          fail "'*' in an array declarator: variable length arrays are not supported \
            (__STDC_NO_VLA__ is defined)"
        if ← eatP "]" then
          if qs.contains "static" then fail "expected the size of the array after 'static'"
          declSuffix n (.array d qs none)
        else
          let old := (← get).params
          let e ← assign n
          modify fun s => { s with params := old }
          expectP "]"
          declSuffix n (.array d qs (some e))) s2 Q := by
    intro e qs s2 Γ₁ hz h1 e1 a2 hp hn
    have h2 := h1.first (.punct "]" :: q)
    refine .step (isP_eq a2 "*") (.step (peekAt_eq a2 1) (.no ?_ ?_))
    · cases h3 : e.yield ++ .punct "]" :: q with
      | nil => rfl
      | cons t r =>
        rw [h3] at h2
        cases h4 : ((t :: r).head? == some (.punct "*") && (t :: r)[1]? == some (.punct "]")) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.head?_cons, Option.some.injEq, List.getElem?_cons_succ] at h4
          obtain ⟨rfl, h5⟩ := h4
          cases r with
          | nil => cases h5
          | cons t r =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h5
            subst h5
            have : looks Γ₁ (.punct "*" :: .punct "]" :: r) = .starEnd := by simp [looks_cons, punctNext]
            rw [this] at h2; exact absurd h2 (by decide)
    refine (runs_eatP_no a2 (first_punct h2 (by decide) (by decide) (by decide))).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine get_bind ?_
    refine (g.expr (j := 1) (k := 1) hz (by omega) (by omega) (by omega) h1 _ (.punct "]" :: q) n (by ends_here) a2
      (by omega)).bind fun e' s3 a3 => ?_
    refine modify_bind ?_
    refine (runs_expectP (a3.1.params _)).bind fun _ s4 a4 => ?_
    refine k qs (some e') s4 ?_ a4.1 (a4.2.trans (hp.trans a1.2)) (by
      simp only [List.length_append, List.length_cons] at hn; omega)
    rw [← e1, ← a3.2.2]; rfl
  -- no size
  have none' : ∀ {qs : List String} {s2 : PState}, "static" ∉ qs → arrayQuals qs ++ [pt "]"] = us →
      At s2 Γ' (.punct "]" :: q) → s2.params = s1.params → 32 * q.length + 1 ≤ n →
      Runs (do
        if (← isP "*") && (← peekAt 1) == some (.punct "]") then
          fail "'*' in an array declarator: variable length arrays are not supported \
            (__STDC_NO_VLA__ is defined)"
        if ← eatP "]" then
          if qs.contains "static" then fail "expected the size of the array after 'static'"
          declSuffix n (.array d qs none)
        else
          let old := (← get).params
          let e ← assign n
          modify fun s => { s with params := old }
          expectP "]"
          declSuffix n (.array d qs (some e))) s2 Q := by
    intro qs s2 h1 e1 a2 hp hn
    refine .step (isP_eq a2 "*") (.step (peekAt_eq a2 1) (.no rfl ?_))
    refine (runs_eatP a2).bind ?_
    rintro _ s3 ⟨rfl, a3⟩
    rw [ite_eq_left rfl]
    refine .no (by simpa using h1) ?_
    exact k qs none s3 (by rw [← e1]; simp) a3.1 (a3.2.trans (hp.trans a1.2)) hn
  have hc : ∀ {C : List Look}, .punct "]" ∉ C → next (.punct "]" :: q) ∉ C := fun h => by
    rw [next_punct (by decide)]; exact h
  have he : ∀ {e : Tree} {Γ₁ : Names}, Is .assignmentExpression e Γ₁ Γ' →
      next (e.yield ++ .punct "]" :: q) ∉ .kw "static" :: qualStart := by
    intro e Γ₁ h h1
    have : raw _ ∈ (first .assignmentExpression).map raw := List.mem_map.2 ⟨_, h.first (.punct "]" :: q), rfl⟩
    rw [raw_looks] at this
    exact disj_mem (a := .kw "static" :: qualStart) (b := (first .assignmentExpression).map raw) (by decide) h1 this
  have one : ∀ {x : NT} {t : Tree} {Γ₁ Γ₂ : Names}, Is x t Γ₁ Γ₂ → Part [.n x] [t] Γ₁ Γ₂ := fun h =>
    ⟨by simp [Tree.roots, h.root], by simp [Tree.wfList, h.wf], by simp [takenList, h.taken], .cons h.rule .nil⟩
  simp only [arrayForms, List.mem_cons, List.not_mem_nil, or_false] at hss
  rcases hss with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨u, _, h1, e, _, h2, rfl, rfl⟩ := h.shape
    tokens_at a1 hn
    refine arrayQuals_then false false (.inl rfl) (by simp) (one h1) (he h2) (by simpa [yields_cons, yields_nil] using a1.1)
      (by simp [yields_cons, yields_nil]; omega) fun qs s2 b1 b2 b3 b4 => ?_
    exact size (hz e (by simp)) h2 (by rw [b1]; simp) b3 b4 (by enough_fuel)
  · obtain ⟨u, _, h1, rfl, rfl⟩ := h.shape
    tokens_at a1 hn
    refine arrayQuals_then false false (.inl rfl) (by simp) (one h1) (hc (by decide)) (by simpa [yields_cons, yields_nil] using a1.1)
      (by simp [yields_cons, yields_nil]; omega) fun qs s2 b1 b2 b3 b4 => ?_
    exact none' (b2 rfl rfl) (by rw [b1]; simp) b3 b4 (by enough_fuel)
  · obtain ⟨e, _, h2, rfl, rfl⟩ := h.shape
    tokens_at a1 hn
    refine arrayQuals_then false false (.inr ⟨rfl, rfl⟩) (by simp) ⟨rfl, rfl, rfl, .nil⟩ (he h2)
      (by simpa [yields_cons, yields_nil] using a1.1)
      (by simp [yields_nil]; omega) fun qs s2 b1 b2 b3 b4 => ?_
    exact size (hz e (by simp)) h2 (by rw [b1]; simp) b3 b4 (by enough_fuel)
  · obtain ⟨rfl, rfl⟩ := h.shape
    tokens_at a1 hn
    refine arrayQuals_then false false (.inr ⟨rfl, rfl⟩) (by simp) ⟨rfl, rfl, rfl, .nil⟩ (hc (by decide))
      (by simpa [yields_cons, yields_nil] using a1.1)
      (by simp [yields_nil]; omega) fun qs s2 b1 b2 b3 b4 => ?_
    exact none' (b2 rfl rfl) (by rw [b1]; simp) b3 b4 (by enough_fuel)
  · obtain ⟨u, _, h1, e, _, h2, rfl, rfl⟩ := h.shape
    tokens_at a1 hn
    refine arrayQuals_then true false (.inl rfl) (by simp) (one h1) (he h2) (by simpa [yields_cons, yields_nil] using a1.1)
      (by simp [yields_cons, yields_nil]; omega) fun qs s2 b1 b2 b3 b4 => ?_
    exact size (hz e (by simp)) h2 (by rw [b1]; simp) b3 b4 (by enough_fuel)
  · obtain ⟨e, _, h2, rfl, rfl⟩ := h.shape
    tokens_at a1 hn
    refine arrayQuals_then true false (.inr ⟨rfl, rfl⟩) (by simp) ⟨rfl, rfl, rfl, .nil⟩ (he h2)
      (by simpa [yields_cons, yields_nil] using a1.1)
      (by simp [yields_nil]; omega) fun qs s2 b1 b2 b3 b4 => ?_
    exact size (hz e (by simp)) h2 (by rw [b1]; simp) b3 b4 (by enough_fuel)
  · obtain ⟨u, _, h1, e, _, h2, rfl, rfl⟩ := h.shape
    tokens_at a1 hn
    refine arrayQuals_then false true (.inl rfl) (by simp) (one h1) (he h2) (by simpa [yields_cons, yields_nil] using a1.1)
      (by simp [yields_cons, yields_nil]; omega) fun qs s2 b1 b2 b3 b4 => ?_
    exact size (hz e (by simp)) h2 (by rw [b1]; simp) b3 b4 (by enough_fuel)

end safecc.Front.Parse
