-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Specifiers

/-!
# The parser reads a list of specifiers, and type names
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

variable {N : Nat}

/-- The nonterminals of one specifier. -/
def isSpec (y : NT) : Bool :=
  [NT.storageClassSpecifier, .typeSpecifier, .typeQualifier, .functionSpecifier, .alignmentSpecifier].contains y

theorem atomic_next {r : List Token} (h : noAtomic (.kw "_Atomic" :: r) = true) : r.head? ≠ some (.punct "(") := by
  intro h1
  cases r with
  | nil => cases h1
  | cons t r => cases h1; cases h

theorem typeNext_no {Γ : Names} {r : List Token} {L : List Look} (h : looks Γ r ∈ L)
    (hl : ∀ l ∈ L, beginsType l = false) : typeNext Γ r = false := by
  cases r with
  | nil => rfl
  | cons t r => rw [typeNext, ← base_looks Γ t r, beginsType_base]; exact hl _ h

/-- One specifier, and then the loop goes on. -/
theorem spec_then (g : Good N) {t : Tree} {y : NT} {Γ Γ' : Names} (hs : sizeOf t < N) (hy : isSpec y = true)
    (h : Is y t Γ Γ') {decl seen : Bool} {acc : List Spec} {s : PState} {r : List Token} {n : Nat}
    (hd : y = .storageClassSpecifier ∨ y = .functionSpecifier → decl = true)
    (hq : ∀ a b ts, y = .typeQualifier → t ≠ .node y (a :: b :: ts))
    (ho : isType t = true → acc.any (fun | .typedefName _ => true | _ => false) = false)
    (hn : isTypedefName t = true → seen = false) (hr : next r ≠ .punct "{") (ha : At s Γ (t.yield ++ r))
    (hf : 32 * (t.yield ++ r).length + 21 ≤ n + 1) {Q : List Spec → PState → Prop}
    (q : ∀ a s1, a.tree = t → At s1 Γ' r → 32 * r.length + 21 ≤ n → Runs (specs n decl (seen || isType t) (acc ++ [a])) s1 Q) :
    Runs (specs (n + 1) decl seen acc) s Q := by
  obtain ⟨ss, ts, rfl, h1, h2, h3⟩ := h.parts (by revert hy; cases y <;> decide) (by rintro rfl; cases hy)
    (by rintro rfl; cases hy)
  have hno : isType (.node y ts) = false → (seen || isType (.node y ts)) = seen := by intro h; rw [h, Bool.or_false]
  have hyes : isType (.node y ts) = true → (seen || isType (.node y ts)) = true := by intro h; rw [h, Bool.or_true]
  -- a keyword that is a specifier
  have key : ∀ {k : String} {a : Spec}, ts = [kw k] → At s Γ (.kw k :: r) → Γ' = Γ →
      a.tree = .node y [kw k] → Runs (do advance; specs n decl (seen || isType (.node y ts)) (acc ++ [a])) s Q := by
    intro k a e ha e' ht
    subst e e'
    refine (runs_advance ha).bind fun _ s1 a1 => q a s1 ht a1.1 ?_
    simp only [yield_node, yields_cons, yield_kw, yields_nil, List.length_append, List.length_cons, List.length_nil] at hf; omega
  have hy : y = .storageClassSpecifier ∨ y = .typeSpecifier ∨ y = .typeQualifier ∨ y = .functionSpecifier ∨
      y = .alignmentSpecifier := by revert hy; cases y <;> decide
  unfold specs
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k, hk, rfl⟩ : ∃ k ∈ storageKws, ss = [.t (.kw k)] := by
      have : ∀ ss ∈ prods .storageClassSpecifier, ∃ k ∈ storageKws, ss = [.t (.kw k)] := by decide
      exact this ss h1
    obtain ⟨rfl, rfl⟩ := h2.shape
    have ha : At s Γ' (.kw k :: r) := by simpa [yield_node, yields_cons, yields_nil] using ha
    refine .step (peek_eq ha) ?_
    simp only [List.head?_cons]
    rw [ite_eq_left hk]
    cases hd (.inl rfl)
    have k1 := key (a := .storage k) rfl ha rfl (by rw [Spec.tree])
    rw [hno rfl] at k1
    exact .no rfl k1
  · have h4 : (∃ k ∈ primKws, ss = [.t (.kw k)]) ∨ ss = [.n .atomicTypeSpecifier] ∨ ss = [.n .structOrUnionSpecifier] ∨
        ss = [.n .enumSpecifier] ∨ ss = [.n .typedefName] := by
      have : ∀ ss ∈ prods .typeSpecifier, (∃ k ∈ primKws, ss = [.t (.kw k)]) ∨ ss = [.n .atomicTypeSpecifier] ∨
        ss = [.n .structOrUnionSpecifier] ∨ ss = [.n .enumSpecifier] ∨ ss = [.n .typedefName] := by decide
      exact this ss h1
    rcases h4 with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
    · obtain ⟨rfl, rfl⟩ := h2.shape
      have ha : At s Γ' (.kw k :: r) := by simpa [yield_node, yields_cons, yields_nil] using ha
      refine .step (peek_eq ha) ?_
      have h4 : ∀ k ∈ primKws, k ∉ storageKws ∧ k ∉ funcKws := by decide
      simp only [List.head?_cons]
      rw [ite_eq_right (h4 k hk).1, ite_eq_right (h4 k hk).2, ite_eq_left hk]
      have k1 := key (a := .prim k) rfl ha rfl (by rw [Spec.tree])
      rw [hyes rfl] at k1
      exact .guard (ho rfl) k1
    · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
      obtain ⟨_, _, rfl, -, -, h6⟩ := h5.parts rfl (by decide) (by decide)
      cases h6
    · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
      obtain ⟨b, q', h6, h7⟩ := structSpec_reads g (Nat.lt_succ_of_lt (part_lt (by simp) hs)) h5 hr
      simp only [yield_node, yields_cons, yields_nil, List.append_nil, h6, List.cons_append] at ha hf
      refine .step (peek_eq ha) ?_
      rw [hyes rfl] at q
      have go : ∀ {k : String}, k = (if b then "union" else "struct") → (k == "union") = b →
          Runs (do advance; let s ← structSpec n (k == "union"); specs n decl true (acc ++ [s])) s Q := by
        intro k e e'
        rw [e']
        refine (runs_advance ha).bind fun _ s1 a1 => ?_
        refine (h7 s1 n a1.1 (by simp only [List.length_cons] at hf; omega)).bind fun a s2 a2 => ?_
        exact q a s2 a2.2 a2.1 (by simp only [List.length_append, List.length_cons] at hf; omega)
      cases b with
      | false => exact .guard (ho rfl) (go (k := "struct") rfl rfl)
      | true => exact .guard (ho rfl) (go (k := "union") rfl rfl)
    · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
      obtain ⟨q', h6, h7⟩ := enumSpec_reads g (Nat.lt_succ_of_lt (part_lt (by simp) hs)) h5 hr
      simp only [yield_node, yields_cons, yields_nil, List.append_nil, h6, List.cons_append] at ha hf
      refine .step (peek_eq ha) ?_
      rw [hyes rfl] at q
      refine .guard (ho rfl) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (h7 s1 n a1.1 (by simp only [List.length_cons] at hf; omega)).bind fun a s2 a2 => ?_
      exact q a s2 a2.2 a2.1 (by simp only [List.length_append, List.length_cons] at hf; omega)
    · obtain ⟨u, _, h5, rfl, rfl⟩ := h2.shape
      obtain ⟨_, us, rfl, h6, h7, -⟩ := h5.parts rfl (by decide) (by decide)
      cases List.mem_singleton.1 h6
      obtain ⟨x, rfl, rfl⟩ := h7.shape
      have ht : Γ'.typedef x = true := by
        cases h5.rule with
        | plain hp => cases hp
        | typedefName ht => exact ht
      have ha : At s Γ' (.ident x :: r) := by simpa [yield_node, yields_cons, yields_nil] using ha
      refine .step (peek_eq ha) ?_
      refine get_bind ?_
      cases hn rfl
      rw [show (!false && s.names.typedef x) = true by rw [ha.names.typedef, ht]; rfl]
      refine (runs_advance ha).bind fun _ s1 a1 => q (.typedefName x) s1 (by rw [Spec.tree]) a1.1 ?_
      simp only [yield_node, yields_cons, yield_idt, yields_nil, List.length_append, List.length_cons, List.length_nil] at hf
      omega
  · have h4 : (∃ k ∈ qualKws, ss = [.t (.kw k)]) ∨
        ss = [.t (.kw "__counted_by"), .t (.punct "("), .t .ident, .t (.punct ")")] := by
      have : ∀ ss ∈ prods .typeQualifier, (∃ k ∈ qualKws, ss = [.t (.kw k)]) ∨
        ss = [.t (.kw "__counted_by"), .t (.punct "("), .t .ident, .t (.punct ")")] := by decide
      exact this ss h1
    rcases h4 with ⟨k, hk, rfl⟩ | rfl
    · obtain ⟨rfl, rfl⟩ := h2.shape
      have ha : At s Γ' (.kw k :: r) := by simpa [yield_node, yields_cons, yields_nil] using ha
      refine .step (peek_eq ha) ?_
      have h4 : ∀ k ∈ qualKws, k ∉ storageKws ∧ k ∉ funcKws ∧ k ∉ primKws := by decide
      simp only [List.head?_cons]
      rw [ite_eq_right (h4 k hk).1, ite_eq_right (h4 k hk).2.1, ite_eq_right (h4 k hk).2.2, ite_eq_left hk]
      have k1 := key (a := .qual k) rfl ha rfl (by rw [Spec.tree])
      rw [hno rfl] at k1
      refine .step (peekAt_eq ha 1) ?_
      refine .no ?_ k1
      rw [List.getElem?_cons_succ, ← List.head?_eq_getElem?]
      by_cases h5 : k = "_Atomic"
      · subst h5
        simpa using atomic_next ha.atomic
      · simp [h5]
    · obtain ⟨x, rfl, rfl⟩ := h2.shape
      exact absurd rfl (hq _ _ _ rfl)
  · obtain ⟨k, hk, rfl⟩ : ∃ k ∈ funcKws, ss = [.t (.kw k)] := by
      have : ∀ ss ∈ prods .functionSpecifier, ∃ k ∈ funcKws, ss = [.t (.kw k)] := by decide
      exact this ss h1
    obtain ⟨rfl, rfl⟩ := h2.shape
    have ha : At s Γ' (.kw k :: r) := by simpa [yield_node, yields_cons, yields_nil] using ha
    refine .step (peek_eq ha) ?_
    have h4 : ∀ k ∈ funcKws, k ∉ storageKws := by decide
    simp only [List.head?_cons]
    rw [ite_eq_right (h4 k hk), ite_eq_left hk]
    cases hd (.inr rfl)
    have k1 := key (a := .func k) rfl ha rfl (by rw [Spec.tree])
    rw [hno rfl] at k1
    exact .no rfl k1
  · rw [show prods .alignmentSpecifier = [[.t (.kw "_Alignas"), .t (.punct "("), .n .typeName, .t (.punct ")")],
      [.t (.kw "_Alignas"), .t (.punct "("), .n .constantExpression, .t (.punct ")")]] from rfl] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rw [hno rfl] at q
    rcases h1 with rfl | rfl
    · obtain ⟨T, _, h5, rfl, rfl⟩ := h2.shape
      have hT : sizeOf T < N := part_lt (by simp) hs
      tokens_at ha hf
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (runs_expectP a1.1).bind fun _ s2 a2 => ?_
      obtain ⟨h6, h7⟩ := type_next h5 (.punct ")" :: r)
      refine Runs.bind (Q := fun a s' => At s' Γ' (.punct ")" :: r) ∧ a.tree = .node .alignmentSpecifier
          [kw "_Alignas", pt "(", T, pt ")"]) ?_ fun a s3 a3 => ?_
      · refine .step (typeAt0_eq a2.1 h7) ?_
        rw [h6]
        refine (g.type hT h5 s2 _ n (by ends_here) a2.1 (by enough_fuel)).bind fun a s3 a3 => .pure ⟨a3.1, ?_⟩
        rw [Spec.tree, a3.2]
      · exact (runs_expectP a3.1).bind fun _ s4 a4 => q a s4 a3.2 a4.1 (by enough_fuel)
    · obtain ⟨c, _, h5, rfl, rfl⟩ := h2.shape
      have hc : sizeOf c < N := part_lt (by simp) hs
      tokens_at ha hf
      refine .step (peek_eq ha) ?_
      refine (runs_advance ha).bind fun _ s1 a1 => ?_
      refine (runs_expectP a1.1).bind fun _ s2 a2 => ?_
      refine Runs.bind (Q := fun a s' => At s' Γ' (.punct ")" :: r) ∧ a.tree = .node .alignmentSpecifier
          [kw "_Alignas", pt "(", c, pt ")"]) ?_ fun a s3 a3 => ?_
      · have h6 := h5.first (.punct ")" :: r)
        refine .step (typeAt0_eq a2.1 (first_kw h6 (by decide))) ?_
        rw [typeNext_no h6 (by decide)]
        refine (const_reads g hc h5 s2 _ n (by ends_here) a2.1 (by enough_fuel)).bind fun a s3 a3 => .pure ⟨a3.1, ?_⟩
        rw [Spec.tree, a3.2]
      · exact (runs_expectP a3.1).bind fun _ s4 a4 => q a s4 a3.2 a4.1 (by enough_fuel)

theorem specs_prods {x : NT} (hx : x = .declarationSpecifiers ∨ x = .specifierQualifierList) {ss : List Sym}
    (h : ss ∈ prods x) : ∃ y, isSpec y = true ∧ (ss = [.n y] ∨ ss = [.n y, .n x]) ∧
      (y = .storageClassSpecifier ∨ y = .functionSpecifier → (x == .declarationSpecifiers) = true) := by
  rcases hx with rfl | rfl
  · have : ∀ ss ∈ prods .declarationSpecifiers, ∃ y ∈ NT.all, isSpec y = true ∧
        (ss = [.n y] ∨ ss = [.n y, .n .declarationSpecifiers]) := by decide +kernel
    obtain ⟨y, -, h1, h2⟩ := this ss h
    exact ⟨y, h1, h2, fun _ => rfl⟩
  · have : ∀ ss ∈ prods .specifierQualifierList, ∃ y ∈ NT.all, isSpec y = true ∧
        (ss = [.n y] ∨ ss = [.n y, .n .specifierQualifierList]) ∧ y ≠ .storageClassSpecifier ∧ y ≠ .functionSpecifier := by
      decide +kernel
    obtain ⟨y, -, h1, h2, h3, h4⟩ := this ss h
    exact ⟨y, h1, h2, fun h => absurd h (by simp [h3, h4])⟩

/-- `declaration-specifiers` (§6.7) and `specifier-qualifier-list` (§6.7.2.1), behind the specifiers `acc`. -/
theorem specs_loop (g : Good N) {x : NT} (hx : x = .declarationSpecifiers ∨ x = .specifierQualifierList) {t : Tree}
    {Γ Γ' : Names} (hs : sizeOf t < N + 1) (h : Is x t Γ Γ') {acc : List Spec} {seen : Bool}
    (h1 : oneTypeL (acc.map (·.tree) ++ Scoping.specs t) = true)
    (h2 : badRestrictL (acc.map (·.tree) ++ Scoping.specs t) = false) (h3 : seen = (acc.map (·.tree)).any isType)
    {s : PState} {r : List Token} {n : Nat} (hr : next r ∉ declCont) (ha : At s Γ (t.yield ++ r))
    (hn : 32 * (t.yield ++ r).length + 21 ≤ n) :
    Runs (specs n (x == .declarationSpecifiers) seen acc) s fun a s' => At s' Γ' r ∧
      ∃ a' as, a = acc ++ a' :: as ∧ Spec.list x (a' :: as) = t := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ss, ts, rfl, h4, h5, h6⟩ := h.parts (by rcases hx with rfl | rfl <;> rfl)
    (by rcases hx with rfl | rfl <;> decide) (by rcases hx with rfl | rfl <;> decide)
  obtain ⟨y, hy, hss, hd⟩ := specs_prods hx h4
  -- the first specifier
  have first : ∀ {u : Tree} {us : List Tree} {Γ₁ : Names} {q : List Token}, ts = u :: us → Is y u Γ Γ₁ →
      Scoping.specs (.node x ts) = u :: (Scoping.specs (.node x ts)).tail → next q ≠ .punct "{" →
      At s Γ (u.yield ++ q) → 32 * (u.yield ++ q).length + 21 ≤ n + 1 →
      ∀ {Q : List Spec → PState → Prop}, (∀ a s1, a.tree = u → At s1 Γ₁ q → 32 * q.length + 21 ≤ n →
        Runs (specs n (x == .declarationSpecifiers) ((acc ++ [a]).map (·.tree) |>.any isType) (acc ++ [a])) s1 Q) →
      Runs (specs (n + 1) (x == .declarationSpecifiers) seen acc) s Q := by
    intro u us Γ₁ q e h7 e' hq ha' hn' Q k
    subst e
    rw [e'] at h1
    have h8 : acc.any (fun | .typedefName _ => true | _ => false) = (acc.map (·.tree)).any isTypedefName := by
      rw [List.any_map]; congr 1; funext a; rw [Function.comp, isTypedefName_tree]; cases a <;> rfl
    refine spec_then g (by simp at hs; omega) hy h7 hd ?_ ?_ ?_ hq ha' hn' fun a s1 a1 a2 a3 => ?_
    · rintro a b ts rfl rfl
      rcases hx with rfl | rfl <;> cases h6
    · intro h9; exact h8.trans (oneType_first h1 h9).1
    · intro h9
      rw [h3]
      have : isType u = true := by
        unfold isTypedefName at h9; split at h9
        · rfl
        · cases h9
      exact (oneType_first h1 this).2 h9
    · have := k a s1 a1 a2 a3
      rw [h3]; simpa [a1] using this
  rcases hss with rfl | rfl
  · obtain ⟨u, _, h7, rfl, rfl⟩ := h5.shape
    simp only [yield_node, yields_cons, yields_nil, List.append_nil] at ha hn
    refine first rfl h7 rfl (fun h => hr (by rw [h]; decide)) ha hn fun a s1 a1 a2 a3 => ?_
    have e : (acc ++ [a]).map (·.tree) = acc.map (·.tree) ++ Scoping.specs (.node x [u]) := by
      simp [a1, Scoping.specs]
    rw [e, oneType_seen h1]
    refine specs_stop a2 hr (by omega) (by rw [e]; exact h1) (by rw [e]; exact h2) ⟨a2, a, [], rfl, ?_⟩
    rw [Spec.list, a1]
  · obtain ⟨u, _, h7, v, _, h8, rfl, rfl⟩ := h5.shape
    simp only [yield_node, yields_cons, yields_nil, List.append_nil, List.append_assoc] at ha hn
    have h9 : next (v.yield ++ r) ≠ .punct "{" := by
      intro h10
      have : raw _ ∈ (Scoping.first x).map raw := List.mem_map.2 ⟨_, h8.first r, rfl⟩
      rw [raw_looks, h10] at this
      rcases hx with rfl | rfl <;> exact absurd this (by decide)
    have hz : sizeOf v < sizeOf (Tree.node x [u, v]) := by simp; omega
    refine first rfl h7 rfl h9 ha hn fun a s1 a1 a2 a3 => ?_
    have e : (acc ++ [a]).map (·.tree) ++ Scoping.specs v = acc.map (·.tree) ++ Scoping.specs (.node x [u, v]) := by
      simp [a1, Scoping.specs]
    refine (specs_loop g hx (by omega) h8 (by rw [e]; exact h1) (by rw [e]; exact h2) rfl hr a2 a3).mono ?_
    rintro _ s2 ⟨a4, a', as, rfl, a5⟩
    refine ⟨a4, a, a' :: as, by simp, ?_⟩
    rw [Spec.list, a1, a5]; simp
termination_by sizeOf t

theorem specs_reads (g : Good N) {t : Tree} {x : NT} {Γ Γ' : Names} (hs : sizeOf t < N + 1)
    (hx : x = .declarationSpecifiers ∨ x = .specifierQualifierList) (h : Is x t Γ Γ') (h1 : oneType t = true)
    (h2 : badRestrict t = false) : Reads declCont 21 (specs · (x == .declarationSpecifiers) false []) t.yield Γ Γ'
      (fun a => Spec.list x a = t) := by
  intro s r n hr ha hn
  refine (specs_loop g hx hs h (acc := []) h1 h2 rfl hr ha hn).mono ?_
  rintro _ s1 ⟨a1, a', as, rfl, a2⟩
  exact ⟨a1, a2⟩

end safecc.Front.Parse
