-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scope.First

/-!
# Where two trees for the same tokens agree

Two trees of the same symbol, behind the same names and for the same tokens, are the same if the tables of
`safecc.Front.Scope.First` tell their productions apart and nothing goes on with either of them (`End`).
`Known.node` says so of a node whose parts are known to agree, and `Known.list` of the trees of a
left-recursive production, which are lists. `Known` is a relation between the names before and behind a part,
as `Scoped`, with what is known of it for trees smaller than `n`.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- The next tokens, without what depends on the names. -/
def next (r : List Token) : Look := raw (looks [] r)

theorem raw_looks (Γ : Names) (r : List Token) : raw (looks Γ r) = next r := by
  cases r with
  | nil => rfl
  | cons t r =>
    unfold next
    rw [looks_cons, looks_cons]
    by_cases h1 : t = .punct "("
    · subst h1
      simp only [true_and, false_and, ite_false, Token.punct.injEq, String.reduceEq]
      split <;> split <;> rfl
    · by_cases h2 : t = .punct "," ∧ punctNext ["}", "..."] r = true
      · simp [h2]
      · by_cases h3 : t = .punct "*" ∧ punctNext ["]"] r = true
        · simp [h3]
        · rw [ite_eq_right (by simp [h1]), ite_eq_right h2, ite_eq_right h3, ite_eq_right (by simp [h1]), ite_eq_right h2, ite_eq_right h3]
          unfold look
          split <;> first | rfl | (split <;> split <;> rfl)

/-- `r` does not go on with the tree `t` of the symbol `s`. For a statement this is that no `else`
follows an `if` that has none. -/
def End (s : Sym) (t : Tree) (r : List Token) : Prop :=
  match s with
  | .t _ => True
  | .n x => if fam x then openIf t = true → next r ≠ .kw "else" else next r ∉ cont x

theorem end_n (x : NT) (t : Tree) (r : List Token) : End (.n x) t r =
    if fam x then openIf t = true → next r ≠ .kw "else" else next r ∉ cont x := rfl

/-- `r` does not go on with the last of the trees `ts`, if nothing of `N` does. -/
def Tail (N : List Look) (ts : List Tree) (r : List Token) : Prop :=
  next r ∉ N ∧ (openIfLast ts = true → next r ≠ .kw "else")

/-- What is known of the trees that are smaller than `n`, for the parts of a node, each by `S`. -/
structure Known (S : Names → Tree → Names → Prop) (n : Nat) : Prop where
  leaf : ∀ {Γ t Γ'}, S Γ (.leaf t) Γ' → Γ' = Γ
  operator : ∀ {Γ t Γ'}, S Γ (.node .unaryOperator [.leaf t]) Γ' → Γ' = Γ
  unique : ∀ {Γ t Γ₁ Γ₂}, S Γ t Γ₁ → S Γ t Γ₂ → Γ₁ = Γ₂
  first : ∀ {t x Γ Γ'}, t.root (.n x) = true → t.wf = true → S Γ t Γ' → ∀ r,
    looks Γ (t.yield ++ r) ∈ first x
  same : ∀ {s t t' Γ Γ₁ Γ₂ r r'}, sizeOf t < n ∨ sizeOf t' < n → isSpecs s = false → t.root s = true → t'.root s = true → t.wf = true →
    t'.wf = true → S Γ t Γ₁ → S Γ t' Γ₂ → t.yield ++ r = t'.yield ++ r' → End s t r → End s t' r' → t = t'

theorem sub_mem {a b : List Look} (h : sub a b = true) {l : Look} (hl : l ∈ a) : l ∈ b :=
  List.contains_iff_mem.1 (List.all_eq_true.1 h l hl)

theorem disj_mem {a b : List Look} (h : disj a b = true) {l : Look} (hl : l ∈ a) : l ∉ b := by
  have := List.all_eq_true.1 h l hl
  simpa using this

theorem fam_cont {x : NT} (h : fam x = true) : .kw "else" ∈ cont x := by
  cases x <;> first | (cases h; done) | decide

section
variable {S : Names → Tree → Names → Prop} {n : Nat} {N : List Look}

theorem Known.kids_unique (hk : Known S n) {ts : List Tree} {Γ Γ₁ Γ₂ : Names} (h : Kids S Γ ts Γ₁)
    (h' : Kids S Γ ts Γ₂) : Γ₁ = Γ₂ := by
  induction ts generalizing Γ with
  | nil => cases h; cases h'; rfl
  | cons _ _ ih =>
    cases h with | cons a1 a2 => cases h' with | cons b1 b2 => cases hk.unique a1 b1; exact ih a2 b2

theorem Known.next_seq (hk : Known S n) {ss : List Sym} {ts : List Tree} {Γ Γ' : Names}
    (hr : Tree.roots ss ts = true) (hw : Tree.wfList ts = true) (h : Kids S Γ ts Γ') (hne : ss ≠ [])
    (r : List Token) : looks Γ (yields ts ++ r) ∈ firstSeq ss :=
  looks_seq (fun _ _ _ => hk.leaf) (fun _ _ _ => hk.operator)
    (fun _ _ _ _ _ r h1 h2 h3 => hk.first h1 h2 h3 r) hr hw h hne r

/-- The end of a part shows in what follows it. -/
theorem Known.end_of (hk : Known S n) {s : Sym} {ss : List Sym} {t : Tree} {ts : List Tree} {Γ Γ' : Names}
    {r : List Token} (he : endOk N s ss = true) (hr : Tree.roots ss ts = true)
    (hw : Tree.wfList ts = true) (h : Kids S Γ ts Γ') (ht : Tail N (t :: ts) r) :
    End s t (yields ts ++ r) := by
  cases s with
  | t c => trivial
  | n x =>
    rw [end_n]
    cases ss with
    | nil =>
      cases roots_nil hr
      rw [yields_nil, List.nil_append]
      simp only [endOk, Bool.and_eq_true, Bool.or_eq_true] at he
      replace he := he.2
      split
      · exact ht.2
      · rename_i hf
        rcases he with he | he
        · exact absurd he hf
        · exact fun h => ht.1 (sub_mem he h)
    | cons s' ss =>
      have h1 := hk.next_seq hr hw h (by simp) r
      have h2 : next (yields ts ++ r) ∉ cont x := by
        rw [← raw_looks Γ]
        simp only [endOk, Bool.and_eq_true] at he
        exact disj_mem he.2 (List.mem_map.2 ⟨_, h1, rfl⟩)
      split
      · rename_i hf
        intro _ h3; rw [h3] at h2; exact h2 (fam_cont hf)
      · exact h2

/-- Two sequences of parts of the same tokens are the same, where the next tokens tell the productions
apart. -/
theorem Known.seq (hk : Known S n) : ∀ {ss ss' : List Sym} {ts ts' : List Tree} {Γ Γ₁ Γ₂ : Names}
    {r r' : List Token}, seqOk N ss ss' = true → Tree.roots ss ts = true → Tree.roots ss' ts' = true →
    Tree.wfList ts = true → Tree.wfList ts' = true → Kids S Γ ts Γ₁ → Kids S Γ ts' Γ₂ →
    (∀ t ∈ ts, sizeOf t < n) ∨ (∀ t ∈ ts', sizeOf t < n) → yields ts ++ r = yields ts' ++ r' → Tail N ts r → Tail N ts' r' →
    ts = ts'
  | [], [], ts, ts', _, _, _, _, _, _, h1, h2, _, _, _, _, _, _, _, _ => by
    rw [roots_nil h1, roots_nil h2]
  | [], s :: ss, ts, ts', Γ, _, _, r, r', ho, h1, h2, _, h4, _, h6, _, h8, h9, _ => by
    cases roots_nil h1
    have := hk.next_seq h2 h4 h6 (by simp) r'
    rw [← h8, yields_nil] at this
    exact absurd (sub_mem ho (List.mem_map.2 ⟨_, this, raw_looks Γ r⟩)) h9.1
  | s :: ss, [], ts, ts', Γ, _, _, r, r', ho, h1, h2, h3, _, h5, _, _, h8, _, h9 => by
    cases roots_nil h2
    have := hk.next_seq h1 h3 h5 (by simp) r
    rw [h8, yields_nil] at this
    exact absurd (sub_mem ho (List.mem_map.2 ⟨_, this, raw_looks Γ r'⟩)) h9.1
  | s :: ss, s' :: ss', ts, ts', Γ, _, _, r, r', ho, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10 => by
    unfold seqOk at ho
    split at ho
    · rename_i he; subst he
      simp only [Bool.and_eq_true] at ho
      obtain ⟨⟨ho1, ho2⟩, ho3⟩ := ho
      obtain ⟨t, ts, rfl, a1, a2⟩ := roots_cons h1
      obtain ⟨t', ts', rfl, b1, b2⟩ := roots_cons h2
      obtain ⟨a3, a4⟩ := wfList_cons h3
      obtain ⟨b3, b4⟩ := wfList_cons h4
      cases h5 with
      | cons a5 a6 =>
        cases h6 with
        | cons b5 b6 =>
          rw [yields_cons, yields_cons, List.append_assoc, List.append_assoc] at h8
          have hsp : isSpecs s = false := by
            cases s with
            | t => rfl
            | n y => simp only [endOk, Bool.and_eq_true, Bool.not_eq_true'] at ho1; exact ho1.1
          have ht : t = t' := hk.same (h7.imp (· t (by simp)) (· t' (by simp))) hsp a1 b1 a3 b3 a5 b5 h8
            (hk.end_of ho1 a2 a4 a6 h9) (hk.end_of ho2 b2 b4 b6 h10)
          subst ht
          cases hk.unique a5 b5
          have last : ∀ {us : List Tree} {q : List Token}, Tail N (t :: us) q → Tail N us q := by
            intro us q h
            refine ⟨h.1, ?_⟩
            cases us with
            | nil => intro h'; cases h'
            | cons => exact h.2
          rw [hk.seq ho3 a2 b2 a4 b4 a6 b6 (h7.imp (fun h u hu => h u (by simp [hu])) (fun h u hu => h u (by simp [hu])))
            (List.append_cancel_left h8) (last h9) (last h10)]
    · have a := hk.next_seq h1 h3 h5 (by simp) r
      have b := hk.next_seq h2 h4 h6 (by simp) r'
      rw [h8] at a
      exact absurd b (disj_mem ho a)

end

/-! ## Lists

The left-recursive productions: a tree of `x` is a first one, `bases`, and one of `sufs` after the other.
-/

/-- What stands behind `x` in the productions of `x` that begin with it. -/
def sufs (x : NT) : List (List Sym) := (prods x).filterMap fun
  | .n y :: ss => if x = y then some ss else none
  | _ => none

/-- The other productions of `x`. -/
def bases (x : NT) : List (List Sym) := (prods x).filter fun
  | .n y :: _ => x ≠ y
  | _ => true

def rebuild (x : NT) (b : List Tree) (l : List (List Tree)) : Tree :=
  l.foldl (fun t us => .node x (t :: us)) (.node x b)

/-- `Kids` for one list of parts after the other. -/
inductive Chain (S : Names → Tree → Names → Prop) : Names → List (List Tree) → Names → Prop
  | nil {Γ : Names} : Chain S Γ [] Γ
  | cons {Γ Γ₁ Γ' : Names} {us : List Tree} {l : List (List Tree)} : Kids S Γ us Γ₁ → Chain S Γ₁ l Γ' →
      Chain S Γ (us :: l) Γ'

theorem Chain.snoc {S : Names → Tree → Names → Prop} {Γ Γ₁ Γ' : Names} {l : List (List Tree)}
    {us : List Tree} (h : Chain S Γ l Γ₁) (h' : Kids S Γ₁ us Γ') : Chain S Γ (l ++ [us]) Γ' := by
  induction l generalizing Γ with
  | nil => cases h; exact .cons h' .nil
  | cons _ _ ih => cases h with | cons h1 h2 => exact .cons h1 (ih h2)

def yieldss (l : List (List Tree)) : List Token := (l.map yields).flatten

section
variable {S : Names → Tree → Names → Prop}

/-- A tree is a first part and what follows it. -/
theorem unroll {x : NT} (hx : ∀ {Γ ts Γ'}, S Γ (.node x ts) Γ' → Kids S Γ ts Γ') (t : Tree) {Γ Γ' : Names}
    (hr : t.root (.n x) = true) (hw : t.wf = true) (h : S Γ t Γ') :
    ∃ b l sb Γ₀, t = rebuild x b l ∧ sb ∈ bases x ∧ Tree.roots sb b = true ∧ Tree.wfList b = true ∧
      (∀ us ∈ l, ∃ ss ∈ sufs x, Tree.roots ss us = true ∧ Tree.wfList us = true) ∧
      t.yield = yields b ++ yieldss l ∧ Kids S Γ b Γ₀ ∧ Chain S Γ₀ l Γ' ∧
      (∀ u ∈ b, sizeOf u < sizeOf t) ∧ ∀ us ∈ l, ∀ u ∈ us, sizeOf u < sizeOf t := by
  obtain ⟨ts, rfl⟩ := root_n hr
  obtain ⟨ss, h1, h2, h3⟩ := wf_node hw
  have hsz : ∀ u ∈ ts, sizeOf u < sizeOf (Tree.node x ts) := by
    intro u hu; have := List.sizeOf_lt_of_mem hu; simp; omega
  by_cases hs : ∃ ss', ss = .n x :: ss'
  · obtain ⟨ss', rfl⟩ := hs
    obtain ⟨t, ts, rfl, h4, h5⟩ := roots_cons h2
    obtain ⟨h6, h7⟩ := wfList_cons h3
    cases hx h with
    | cons h8 h9 =>
      obtain ⟨b, l, sb, Γ₀, e, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := unroll hx t h4 h6 h8
      have := hsz t (by simp)
      refine ⟨b, l ++ [ts], sb, Γ₀, ?_, a1, a2, a3, ?_, ?_, a6, a7.snoc h9, ?_, ?_⟩
      · unfold rebuild at e ⊢; rw [List.foldl_append, ← e]; rfl
      · intro us hu
        rcases List.mem_append.1 hu with hu | hu
        · exact a4 us hu
        · cases List.mem_singleton.1 hu
          exact ⟨ss', List.mem_filterMap.2 ⟨_, h1, by simp⟩, h5, h7⟩
      · rw [yield_node, yields_cons, a5]; simp [yieldss]
      · intro u hu; have := a8 u hu; omega
      · intro us hu u hu'
        rcases List.mem_append.1 hu with hu | hu
        · have := a9 us hu u hu'; omega
        · cases List.mem_singleton.1 hu; exact hsz u (by simp [hu'])
  · refine ⟨ts, [], ss, Γ', rfl, List.mem_filter.2 ⟨h1, ?_⟩, h2, h3, by simp, by simp [yield_node, yieldss],
      hx h, .nil, hsz, by simp⟩
    split
    · rename_i y ss'; simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro rfl; exact hs ⟨_, rfl⟩
    · rfl
termination_by sizeOf t

end

/-- Whether a production ends in a statement. -/
def lastFam (ss : List Sym) : Bool :=
  match ss.getLast? with
  | some (.n y) => fam y
  | _ => false

theorem openIf_fam {y : NT} {t : Tree} (hr : t.root (.n y) = true) (h : fam y = false) :
    openIf t = false := by
  obtain ⟨ts, rfl⟩ := root_n hr
  cases y <;> first | (cases h; done) | rw [openIf] <;> simp

theorem openIfLast_fam : ∀ {ss : List Sym} {ts : List Tree}, Tree.roots ss ts = true →
    lastFam ss = false → openIfLast ts = false
  | [], ts, h, _ => by cases roots_nil h; rfl
  | [s], ts, h, hf => by
    obtain ⟨t, ts, rfl, h1, h2⟩ := roots_cons h
    cases roots_nil h2
    rw [openIfLast]
    cases s with
    | t c => obtain ⟨k, rfl, -⟩ := root_t h1; rw [openIf]
    | n y => exact openIf_fam h1 hf
  | s :: s' :: ss, ts, h, hf => by
    obtain ⟨t, ts, rfl, h1, h2⟩ := roots_cons h
    obtain ⟨t', ts', rfl, -, -⟩ := roots_cons h2
    rw [openIfLast]
    · exact openIfLast_fam h2 (by simpa [lastFam] using hf)
    · simp

/-- What the last parts of productions can go on with. -/
def lasts (l : List (List Sym)) : List Look :=
  l.flatMap fun ss => match ss.getLast? with
    | some (.n y) => cont y
    | _ => []

/-- Whether the tables tell the trees of a left-recursive `x` apart. -/
def listOk (x : NT) : Bool :=
  let N := lasts (prods x)
  sub N (cont x) && (prods x).all (fun ss => !lastFam ss) &&
    (sufs x).all (fun ss => ss ≠ [] && disj (rawSeq ss) N && sub (rawSeq ss) (cont x)) &&
    (bases x).all (fun a => (bases x).all (seqOk N a)) && (sufs x).all fun a => (sufs x).all (seqOk N a)

/-- Whether they tell those of another `x` apart. -/
def nodeOk (x : NT) : Bool :=
  let N := if fam x then [] else cont x
  (prods x).all (fun ss => !lastFam ss || fam x || (cont x).contains (.kw "else")) &&
    (prods x).all fun a => (prods x).all (seqOk N a)

theorem openIf_last {x : NT} {ts : List Tree} (hx : fam x = true) (h : openIfLast ts = true) :
    openIf (.node x ts) = true := by
  cases x <;> first | (cases hx; done) | (unfold openIf; first | exact h | (split <;> simp_all))

section
variable {S : Names → Tree → Names → Prop} {n : Nat}

/-- Two nodes of an `x` that is not left-recursive. -/
theorem Known.node (hk : Known S n) {x : NT} (ho : nodeOk x = true) {ts ts' : List Tree}
    {Γ Γ₁ Γ₂ : Names} {r r' : List Token} (hw : (Tree.node x ts).wf = true)
    (hw' : (Tree.node x ts').wf = true) (h : Kids S Γ ts Γ₁) (h' : Kids S Γ ts' Γ₂)
    (hs : (∀ t ∈ ts, sizeOf t < n) ∨ ∀ t ∈ ts', sizeOf t < n) (hy : yields ts ++ r = yields ts' ++ r')
    (he : End (.n x) (.node x ts) r) (he' : End (.n x) (.node x ts') r') : ts = ts' := by
  obtain ⟨ss, a1, a2, a3⟩ := wf_node hw
  obtain ⟨ss', b1, b2, b3⟩ := wf_node hw'
  simp only [nodeOk, Bool.and_eq_true, List.all_eq_true] at ho
  have tail : ∀ {us : List Tree} {q : List Token} {rs : List Sym}, rs ∈ prods x → Tree.roots rs us = true →
      End (.n x) (.node x us) q → Tail (if fam x then [] else cont x) us q := by
    intro us q rs h1 h2 h3
    rw [end_n] at h3
    split at h3
    · rename_i hf
      rw [ite_eq_left hf]
      exact ⟨by simp, fun h => h3 (openIf_last hf h)⟩
    · rename_i hf
      rw [ite_eq_right hf]
      refine ⟨h3, fun h => ?_⟩
      have := ho.1 rs h1
      simp only [hf, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with hl | hl
      · rw [openIfLast_fam h2 hl] at h; cases h
      · intro h4; rw [h4] at h3; exact h3 (List.contains_iff_mem.1 hl)
  exact hk.seq (ho.2 ss a1 ss' b1) a2 b2 a3 b3 h h' hs hy (tail a1 a2 he) (tail b1 b2 he')

theorem next_yieldss (hk : Known S n) {x : NT} (ho : listOk x = true) {us : List Tree}
    {l : List (List Tree)} {Γ Γ' : Names} {r : List Token}
    (hl : ∀ us' ∈ us :: l, ∃ ss ∈ sufs x, Tree.roots ss us' = true ∧ Tree.wfList us' = true)
    (h : Chain S Γ (us :: l) Γ') : next (yieldss (us :: l) ++ r) ∉ lasts (prods x) ∧
      next (yieldss (us :: l) ++ r) ∈ cont x := by
  simp only [listOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  obtain ⟨ss, h1, h2, h3⟩ := hl us (by simp)
  have h4 := ho.1.1.2 ss h1
  cases h with
  | cons h5 _ =>
    have h6 := hk.next_seq h2 h3 h5 h4.1.1 (yieldss l ++ r)
    have h7 : yieldss (us :: l) ++ r = yields us ++ (yieldss l ++ r) := by simp [yieldss]
    rw [h7, ← raw_looks Γ]
    have : raw (looks Γ (yields us ++ (yieldss l ++ r))) ∈ rawSeq ss := List.mem_map.2 ⟨_, h6, rfl⟩
    exact ⟨disj_mem h4.1.2 this, sub_mem h4.2 this⟩

/-- Two trees of a left-recursive `x`. -/
theorem Known.list (hk : Known S n) {x : NT} (ho : listOk x = true) (hf : fam x = false)
    (hx : ∀ {Γ ts Γ'}, S Γ (.node x ts) Γ' → Kids S Γ ts Γ') {t t' : Tree}
    {Γ Γ₁ Γ₂ : Names} {r r' : List Token} (hs : sizeOf t ≤ n ∨ sizeOf t' ≤ n) (hr : t.root (.n x) = true)
    (hr' : t'.root (.n x) = true) (hw : t.wf = true) (hw' : t'.wf = true) (h : S Γ t Γ₁) (h' : S Γ t' Γ₂)
    (hy : t.yield ++ r = t'.yield ++ r') (he : End (.n x) t r) (he' : End (.n x) t' r') : t = t' := by
  obtain ⟨b, l, sb, Δ, e, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := unroll hx t hr hw h
  obtain ⟨b', l', sb', Δ', e', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := unroll hx t' hr' hw' h'
  rw [end_n, hf] at he he'
  simp only [Bool.false_eq_true, ite_false] at he he'
  have ho' := ho
  simp only [listOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ho'
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ho'
  have hsuf : ∀ {ss}, ss ∈ sufs x → lastFam ss = false := by
    intro ss hs
    obtain ⟨rs, h6, h7⟩ := List.mem_filterMap.1 hs
    split at h7
    · rename_i y ss'
      split at h7
      · cases h7
        have := h2 _ h6
        cases ss with
        | nil => rfl
        | cons => simpa [lastFam] using this
      · cases h7
    · cases h7
  -- what follows a part, `us` or the first one
  have tail : ∀ {us : List Tree} {rs : List Sym} {q : List Token} {l Γ Γ'}, Tree.roots rs us = true →
      lastFam rs = false →
      (∀ us' ∈ l, ∃ ss ∈ sufs x, Tree.roots ss us' = true ∧ Tree.wfList us' = true) → Chain S Γ l Γ' →
      next q ∉ cont x → Tail (lasts (prods x)) us (yieldss l ++ q) := by
    intro us rs q l Γ Γ' i1 i2 i3 i4 i5
    refine ⟨?_, fun h => by rw [openIfLast_fam i1 i2] at h; cases h⟩
    cases l with
    | nil => simpa [yieldss] using fun h => i5 (sub_mem h1 h)
    | cons u l => exact (next_yieldss hk ho i3 i4).1
  -- the parts behind the first one
  have go : ∀ {l l' : List (List Tree)} {Γ Γ₁ Γ₂ : Names},
      (∀ us ∈ l, ∃ ss ∈ sufs x, Tree.roots ss us = true ∧ Tree.wfList us = true) →
      (∀ us ∈ l', ∃ ss ∈ sufs x, Tree.roots ss us = true ∧ Tree.wfList us = true) →
      (∀ us ∈ l, ∀ u ∈ us, sizeOf u < n) ∨ (∀ us ∈ l', ∀ u ∈ us, sizeOf u < n) → Chain S Γ l Γ₁ → Chain S Γ l' Γ₂ →
      yieldss l ++ r = yieldss l' ++ r' → l = l' := by
    intro l
    induction l with
    | nil =>
      intro l' Γ _ _ _ i2 _ _ i4 i5
      cases l' with
      | nil => rfl
      | cons u l' =>
        have := (next_yieldss (r := r') hk ho i2 i4).2
        rw [← i5] at this; exact absurd this (by simpa [yieldss] using he)
    | cons u l ih =>
      intro l' Γ _ _ i1 i2 i3 i4 i5 i6
      cases l' with
      | nil =>
        have := (next_yieldss (r := r) hk ho i1 i4).2
        rw [i6] at this; exact absurd this (by simpa [yieldss] using he')
      | cons u' l' =>
        cases i4 with
        | cons j1 j2 =>
          cases i5 with
          | cons k1 k2 =>
            obtain ⟨ss, j3, j4, j5⟩ := i1 u (by simp)
            obtain ⟨ss', k3, k4, k5⟩ := i2 u' (by simp)
            have i7 : yields u ++ (yieldss l ++ r) = yields u' ++ (yieldss l' ++ r') := by
              simpa [yieldss] using i6
            have : u = u' := hk.seq (h5 ss j3 ss' k3) j4 k4 j5 k5 j1 k1 (i3.imp (· u (by simp)) (· u' (by simp))) i7
              (tail j4 (hsuf j3) (fun v hv => i1 v (by simp [hv])) j2 he)
              (tail k4 (hsuf k3) (fun v hv => i2 v (by simp [hv])) k2 he')
            subst this
            cases hk.kids_unique j1 k1
            rw [ih (fun v hv => i1 v (by simp [hv])) (fun v hv => i2 v (by simp [hv]))
              (i3.imp (fun h v hv => h v (by simp [hv])) (fun h v hv => h v (by simp [hv]))) j2 k2 (List.append_cancel_left i7)]
  rw [a5, b5, List.append_assoc, List.append_assoc] at hy
  have hb : ∀ {rs}, rs ∈ bases x → lastFam rs = false := fun h => h2 _ (List.mem_filter.1 h).1
  have : b = b' := hk.seq (h4 sb a1 sb' b1) a2 b2 a3 b3 a6 b6
    (hs.imp (fun h u hu => Nat.lt_of_lt_of_le (a8 u hu) h) (fun h u hu => Nat.lt_of_lt_of_le (b8 u hu) h)) hy (tail a2 (hb a1) a4 a7 he) (tail b2 (hb b1) b4 b7 he')
  subst this
  cases hk.kids_unique a6 b6
  rw [e, e', go a4 b4 (hs.imp (fun h us hu u hu' => Nat.lt_of_lt_of_le (a9 us hu u hu') h)
    (fun h us hu u hu' => Nat.lt_of_lt_of_le (b9 us hu u hu') h)) a7 b7
    (List.append_cancel_left hy)]

end

end safecc.Front.Scoping
