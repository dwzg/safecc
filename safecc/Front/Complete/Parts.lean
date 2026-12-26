-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete.Run

/-!
# The trees that the parser has to read

`Is x t Γ Γ'`: `t` is a derivation tree of the nonterminal `x` that the standard means between the names `Γ` and
`Γ'`, and the parser refuses no node of it. `Part ss ts Γ Γ'` says the same of trees for the symbols of a
production. `Reads C K p ts Γ Γ' post`: the function `p` of the parser reads the tokens `ts`, if no token of `C`
follows and the fuel is 32 for each token that remains and `K`.
-/

namespace safecc.Front.Parse

open safecc.Front safecc.Front.Ast safecc.Front.Scoping

/-- `t` is a tree of `x` that is meant and taken. -/
structure Is (x : NT) (t : Tree) (Γ Γ' : Names) : Prop where
  root : t.root (.n x) = true
  wf : t.wf = true
  taken : taken t = true
  rule : Scoped Γ t Γ'

/-- The trees `ts` are for the symbols `ss`. -/
structure Part (ss : List Sym) (ts : List Tree) (Γ Γ' : Names) : Prop where
  roots : Tree.roots ss ts = true
  wf : Tree.wfList ts = true
  taken : takenList ts = true
  rule : ScopedList Γ ts Γ'

section
variable {x : NT} {t : Tree} {ss : List Sym} {ts : List Tree} {Γ Γ' : Names} {c : Term} {k : String}

theorem Part.nil (h : Part [] ts Γ Γ') : ts = [] ∧ Γ' = Γ := by
  cases roots_nil h.roots
  cases h.rule; exact ⟨rfl, rfl⟩

theorem Part.one (h : Part (.n x :: ss) ts Γ Γ') :
    ∃ t ts' Γ₁, ts = t :: ts' ∧ Is x t Γ Γ₁ ∧ Part ss ts' Γ₁ Γ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨t, ts, rfl, a1, a2⟩ := roots_cons h1
  obtain ⟨b1, b2⟩ := wfList_cons h2
  simp only [takenList, Bool.and_eq_true] at h3
  cases h4 with
  | cons c1 c2 => exact ⟨t, ts, _, rfl, ⟨a1, b1, h3.1, c1⟩, a2, b2, h3.2, c2⟩

theorem Part.tok (h : Part (.t c :: ss) ts Γ Γ') :
    ∃ k ts', ts = .leaf k :: ts' ∧ c.matches k = true ∧ Part ss ts' Γ Γ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨t, ts, rfl, a1, a2⟩ := roots_cons h1
  obtain ⟨k, rfl, a3⟩ := root_t a1
  obtain ⟨b1, b2⟩ := wfList_cons h2
  simp only [takenList, Bool.and_eq_true] at h3
  cases h4 with
  | cons c1 c2 => cases c1; exact ⟨k, ts, rfl, a3, a2, b2, h3.2, c2⟩

theorem Part.pu (h : Part (.t (.punct k) :: ss) ts Γ Γ') : ∃ ts', ts = pt k :: ts' ∧ Part ss ts' Γ Γ' := by
  obtain ⟨t, ts, rfl, a1, a2⟩ := h.tok
  cases t <;> simp [Term.matches] at a1
  subst a1; exact ⟨ts, rfl, a2⟩

theorem Part.key (h : Part (.t (.kw k) :: ss) ts Γ Γ') : ∃ ts', ts = kw k :: ts' ∧ Part ss ts' Γ Γ' := by
  obtain ⟨t, ts, rfl, a1, a2⟩ := h.tok
  cases t <;> simp [Term.matches] at a1
  subst a1; exact ⟨ts, rfl, a2⟩

theorem Part.id (h : Part (.t .ident :: ss) ts Γ Γ') : ∃ y ts', ts = idt y :: ts' ∧ Part ss ts' Γ Γ' := by
  obtain ⟨t, ts, rfl, a1, a2⟩ := h.tok
  cases t <;> simp [Term.matches] at a1
  exact ⟨_, ts, rfl, a2⟩

/-- What trees for the symbols `ss` are, one symbol after the other: `k` gets the trees and the names behind
them. -/
def Shape : List Sym → (List Tree → Names → Prop) → Names → Prop
  | [], k, Γ => k [] Γ
  | .t (.punct p) :: ss, k, Γ => Shape ss (fun ts => k (pt p :: ts)) Γ
  | .t (.kw p) :: ss, k, Γ => Shape ss (fun ts => k (kw p :: ts)) Γ
  | .t .ident :: ss, k, Γ => ∃ y, Shape ss (fun ts => k (idt y :: ts)) Γ
  | .t c :: ss, k, Γ => ∃ t, c.matches t = true ∧ Shape ss (fun ts => k (.leaf t :: ts)) Γ
  | .n x :: ss, k, Γ => ∃ t Γ₁, Is x t Γ Γ₁ ∧ Shape ss (fun ts => k (t :: ts)) Γ₁

theorem Part.shape' {k : List Tree → Names → Prop} : ∀ {ss : List Sym} {ts : List Tree} {Γ : Names},
    Part ss ts Γ Γ' → k ts Γ' → Shape ss k Γ := by
  intro ss
  induction ss generalizing k with
  | nil => intro ts Γ h hk; obtain ⟨rfl, rfl⟩ := h.nil; exact hk
  | cons a ss ih =>
    intro ts Γ h hk
    unfold Shape
    split
    · cases ‹a :: ss = _›
    · rename_i e; cases e; obtain ⟨_, rfl, h1⟩ := h.pu; exact ih h1 hk
    · rename_i e; cases e; obtain ⟨_, rfl, h1⟩ := h.key; exact ih h1 hk
    · rename_i e; cases e; obtain ⟨y, _, rfl, h1⟩ := h.id; exact ⟨y, ih h1 hk⟩
    · rename_i e; cases e; obtain ⟨t, _, rfl, h1, h2⟩ := h.tok; exact ⟨t, h1, ih h2 hk⟩
    · rename_i e; cases e; obtain ⟨t, _, Γ₁, rfl, h1, h2⟩ := h.one; exact ⟨t, Γ₁, h1, ih h2 hk⟩

theorem Part.shape (h : Part ss ts Γ Γ') : Shape ss (fun us Δ => ts = us ∧ Γ' = Δ) Γ := h.shape' ⟨rfl, rfl⟩

/-- The production of a node, and what holds of its parts by the rules that have no exception for `x`. -/
theorem Is.node (h : Is x t Γ Γ') : ∃ ss ts, t = .node x ts ∧ ss ∈ prods x ∧ Tree.roots ss ts = true ∧
    Tree.wfList ts = true ∧ takenList ts = true ∧ refused x ts = false ∧ Scoped Γ (.node x ts) Γ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨ts, rfl⟩ := root_n h1
  obtain ⟨ss, a1, a2, a3⟩ := wf_node h2
  simp only [Scoping.taken, Bool.and_eq_true, Bool.not_eq_true'] at h3
  exact ⟨ss, ts, rfl, a1, a2, a3, h3.2, h3.1, h4⟩

/-- For the nodes whose parts come one after the other. -/
theorem Is.parts (h : Is x t Γ Γ') (hs : special x = false) (hx : x ≠ .parameterTypeList)
    (hc : x ≠ .compoundStatement) : ∃ ss ts, t = .node x ts ∧ ss ∈ prods x ∧ Part ss ts Γ Γ' ∧
      refused x ts = false := by
  obtain ⟨ss, ts, rfl, a1, a2, a3, a4, a5, a6⟩ := h.node
  refine ⟨ss, ts, rfl, a1, ⟨a2, a3, a4, ?_⟩, a5⟩
  cases a6 with
  | plain _ h => exact h
  | typedefName => exact .cons .leaf .nil
  | name => exact .cons .leaf .nil
  | identifiers _ h => exact h
  | parameters => exact absurd rfl hx
  | compound => exact absurd rfl hc
  | _ => cases hs

theorem Is.first (h : Is x t Γ Γ') (r : List Token) : looks Γ (t.yield ++ r) ∈ first x :=
  first_ok t h.root h.wf h.rule r

end

theorem part_lt {x : NT} {t : Tree} {ts : List Tree} {N : Nat} (ht : t ∈ ts) (h : sizeOf (Tree.node x ts) < N) :
    sizeOf t < N := by
  have := List.sizeOf_lt_of_mem ht; simp only [Tree.node.sizeOf_spec] at h; omega

/-! ## Lists -/

/-- Trees of `y` one after the other. -/
inductive Items (y : NT) : List Tree → Names → Names → Prop
  | nil {Γ : Names} : Items y [] Γ Γ
  | cons {t : Tree} {ts : List Tree} {Γ Γ₁ Γ' : Names} : Is y t Γ Γ₁ → Items y ts Γ₁ Γ' → Items y (t :: ts) Γ Γ'

theorem Items.inv {y : NT} {t : Tree} {ts : List Tree} {Γ Γ' : Names} (h : Items y (t :: ts) Γ Γ') :
    ∃ Γ₁, Is y t Γ Γ₁ ∧ Items y ts Γ₁ Γ' := by
  cases h with | cons h1 h2 => exact ⟨_, h1, h2⟩

theorem Items.snoc {y : NT} {t : Tree} {ts : List Tree} {Γ Γ₁ Γ' : Names} (h : Items y ts Γ Γ₁)
    (ht : Is y t Γ₁ Γ') : Items y (ts ++ [t]) Γ Γ' := by
  induction h with
  | nil => exact .cons ht .nil
  | cons h1 _ ih => exact .cons h1 (ih ht)

/-- The tokens of the trees of a list behind the first one, each behind the punctuators `sep`. -/
def sepYield (sep : List String) (ts : List Tree) : List Token :=
  ts.flatMap fun t => sep.map .punct ++ t.yield

theorem sepYield_nil (sep : List String) : sepYield sep [] = [] := rfl

theorem sepYield_cons (sep : List String) (t : Tree) (ts : List Tree) :
    sepYield sep (t :: ts) = sep.map .punct ++ t.yield ++ sepYield sep ts := by simp [sepYield]

theorem leftList_snoc (x : NT) (sep : List Tree) (i t : Tree) (is : List Tree) :
    leftList x sep (single (i :: (is ++ [t]))) = .node x (leftList x sep (single (i :: is)) :: sep ++ [t]) := by
  simp [leftList, single, List.foldl_append]

theorem Part.pus {sep : List String} {ss : List Sym} {ts : List Tree} {Γ Γ' : Names}
    (h : Part (sep.map (fun s => .t (.punct s)) ++ ss) ts Γ Γ') :
    ∃ ts', ts = sep.map pt ++ ts' ∧ Part ss ts' Γ Γ' := by
  induction sep generalizing ts with
  | nil => exact ⟨ts, rfl, h⟩
  | cons a sep ih =>
    obtain ⟨ts1, rfl, h1⟩ := Part.pu h
    obtain ⟨ts', rfl, h2⟩ := ih h1
    exact ⟨ts', rfl, h2⟩

theorem yields_append (ts us : List Tree) : yields (ts ++ us) = yields ts ++ yields us := by
  induction ts with
  | nil => simp [yields_nil]
  | cons t ts ih => simp [yields_cons, ih]

theorem yields_pt (sep : List String) : yields (sep.map pt) = sep.map .punct := by
  induction sep with
  | nil => rfl
  | cons a sep ih => simp [yields_cons, ih, pt, yield_leaf]

/-- The tree of a list is that of its items. -/
theorem Is.items {x y : NT} (sep : List String)
    (hp : ∀ ss ∈ prods x, ss = [.n y] ∨ ss = .n x :: (sep.map (fun s => Sym.t (.punct s)) ++ [.n y]))
    (hs : special x = false) (hx : x ≠ .parameterTypeList) (hc : x ≠ .compoundStatement) {t : Tree}
    {Γ Γ' : Names} (h : Is x t Γ Γ') : ∃ i is, t = leftList x (sep.map pt) (single (i :: is)) ∧
      Items y (i :: is) Γ Γ' ∧ t.yield = i.yield ++ sepYield sep is ∧ ∀ u ∈ i :: is, sizeOf u < sizeOf t := by
  obtain ⟨ss, ts, rfl, h1, h2, -⟩ := h.parts hs hx hc
  rcases hp ss h1 with rfl | rfl
  · obtain ⟨u, ts, _, rfl, h3, h4⟩ := h2.one
    obtain ⟨rfl, rfl⟩ := h4.nil
    refine ⟨u, [], rfl, .cons h3 .nil, by simp [yield_node, yields_cons, yields_nil, sepYield], ?_⟩
    intro v hv; cases List.mem_singleton.1 hv; simp; omega
  · obtain ⟨u, ts, _, rfl, h3, h4⟩ := h2.one
    obtain ⟨ts, rfl, h5⟩ := h4.pus
    obtain ⟨v, ts, _, rfl, h6, h7⟩ := h5.one
    obtain ⟨rfl, rfl⟩ := h7.nil
    have : sizeOf u < sizeOf (Tree.node x (u :: (sep.map pt ++ [v]))) := by simp; omega
    obtain ⟨i, is, e, a1, a2, a3⟩ := Is.items sep hp hs hx hc h3
    refine ⟨i, is ++ [v], ?_, a1.snoc h6, ?_, ?_⟩
    · rw [leftList_snoc, ← e]; simp
    · rw [yield_node, yields_cons, yields_append, yields_pt, a2]
      simp [yields_cons, yields_nil, sepYield]
    · intro w hw
      have e1 : sizeOf u < sizeOf (Tree.node x (u :: (sep.map pt ++ [v]))) := by simp; omega
      have e2 : sizeOf v < sizeOf (Tree.node x (u :: (sep.map pt ++ [v]))) := by
        have := List.sizeOf_lt_of_mem (show v ∈ u :: (sep.map pt ++ [v]) by simp)
        simp only [Tree.node.sizeOf_spec]; omega
      rw [← List.cons_append] at hw
      rcases List.mem_append.1 hw with hw | hw
      · exact Nat.lt_trans (a3 w hw) e1
      · cases List.mem_singleton.1 hw; exact e2
termination_by sizeOf t

/-- For a left-recursive production in general: the parts behind the first ones. -/
inductive Steps (x : NT) : List (List Tree) → Names → Names → Prop
  | nil {Γ : Names} : Steps x [] Γ Γ
  | cons {ss : List Sym} {u : Tree} {us : List Tree} {l : List (List Tree)} {Γ Γ₁ Γ' : Names} : ss ∈ sufs x →
      refused x (u :: us) = false → Part ss us Γ Γ₁ → Steps x l Γ₁ Γ' → Steps x (us :: l) Γ Γ'

theorem Steps.snoc {x : NT} {ss : List Sym} {u : Tree} {us : List Tree} {l : List (List Tree)} {Γ Γ₁ Γ' : Names}
    (h : Steps x l Γ Γ₁) (h1 : ss ∈ sufs x)
    (h0 : refused x (u :: us) = false) (h2 : Part ss us Γ₁ Γ') : Steps x (l ++ [us]) Γ Γ' := by
  induction h with
  | nil => exact .cons h1 h0 h2 .nil
  | cons h3 h5 h4 _ ih => exact .cons h3 h5 h4 (ih h2)

theorem Is.steps {x : NT} (hs : special x = false) (hx : x ≠ .parameterTypeList) (hc : x ≠ .compoundStatement)
    {t : Tree} {Γ Γ' : Names} (h : Is x t Γ Γ') : ∃ sb b l Γ₀, t = rebuild x b l ∧ sb ∈ bases x ∧
      Part sb b Γ Γ₀ ∧ refused x b = false ∧ Steps x l Γ₀ Γ' ∧ t.yield = yields b ++ yieldss l ∧
      (∀ u ∈ b, sizeOf u < sizeOf t) ∧ ∀ us ∈ l, ∀ u ∈ us, sizeOf u < sizeOf t := by
  obtain ⟨ss, ts, rfl, h1, h2, h0⟩ := h.parts hs hx hc
  have hsz : ∀ u ∈ ts, sizeOf u < sizeOf (Tree.node x ts) := by
    intro u hu; have := List.sizeOf_lt_of_mem hu; simp; omega
  by_cases hs' : ∃ ss', ss = .n x :: ss'
  · obtain ⟨ss', rfl⟩ := hs'
    obtain ⟨u, ts, _, rfl, h3, h4⟩ := h2.one
    obtain ⟨sb, b, l, Γ₀, e, a1, a2, a3, a4, a5, a6, a7⟩ := Is.steps hs hx hc h3
    have := hsz u (by simp)
    refine ⟨sb, b, l ++ [ts], Γ₀, ?_, a1, a2, a3, a4.snoc (List.mem_filterMap.2 ⟨_, h1, by simp⟩) h0 h4, ?_, ?_, ?_⟩
    · unfold rebuild at e ⊢; rw [List.foldl_append, ← e]; rfl
    · rw [yield_node, yields_cons, a5]; simp [yieldss]
    · intro v hv; have := a6 v hv; omega
    · intro us hu v hv
      rcases List.mem_append.1 hu with hu | hu
      · have := a7 us hu v hv; omega
      · cases List.mem_singleton.1 hu; exact hsz v (by simp [hv])
  · refine ⟨ss, ts, [], Γ', rfl, List.mem_filter.2 ⟨h1, ?_⟩, h2, h0, .nil, by simp [yield_node, yieldss], hsz, by simp⟩
    split
    · rename_i y ss'; simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro rfl; exact hs' ⟨_, rfl⟩
    · rfl
termination_by sizeOf t

/-! ## What follows -/

theorem next_punct {p : String} (hp : p ≠ ",") (r : List Token) : next (.punct p :: r) = .punct p := by
  unfold next
  rw [looks_cons]
  by_cases h1 : p = "("
  · subst h1; split <;> simp [raw, look]
  · by_cases h2 : p = "*"
    · subst h2; simp only [Token.punct.injEq, String.reduceEq, false_and, ite_false, true_and]; split <;> rfl
    · simp [h1, h2, hp, look, raw]

theorem next_kw (k : String) (r : List Token) : next (.kw k :: r) = .kw k := by
  unfold next; rw [looks_cons]; simp [look, raw]

theorem next_comma (r : List Token) : next (.punct "," :: r) = .punct "," ∨ next (.punct "," :: r) = .commaEnd := by
  unfold next; rw [looks_cons]; simp [look]; split <;> simp [raw]

/-- A punctuator that could go on is not the next token. -/
theorem head_punct {r : List Token} {C : List Look} (h : next r ∉ C) {p : String} (hp : p ≠ ",")
    (hc : .punct p ∈ C) : r.head? ≠ some (.punct p) := by
  intro h1
  cases r with
  | nil => cases h1
  | cons t r => cases h1; rw [next_punct hp] at h; exact h hc

theorem head_comma {r : List Token} {C : List Look} (h : next r ∉ C) (hc : .punct "," ∈ C)
    (hc' : .commaEnd ∈ C) : r.head? ≠ some (.punct ",") := by
  intro h1
  cases r with
  | nil => cases h1
  | cons t r => cases h1; rcases next_comma r with h2 | h2 <;> rw [h2] at h <;> exact h ‹_›

theorem head_kw {r : List Token} {C : List Look} (h : next r ∉ C) {k : String} (hc : .kw k ∈ C) :
    r.head? ≠ some (.kw k) := by
  intro h1
  cases r with
  | nil => cases h1
  | cons t r => cases h1; rw [next_kw] at h; exact h hc

/-- What the first token is not, by the table of what can be first. -/
theorem first_kw {Γ : Names} {r : List Token} {L : List Look} (h : looks Γ r ∈ L) {k : String} (hk : .kw k ∉ L) :
    r.head? ≠ some (.kw k) := by
  intro h1
  cases r with
  | nil => cases h1
  | cons t r => cases h1; rw [looks_cons] at h; simp [look] at h; exact hk h

theorem first_punct {Γ : Names} {r : List Token} {L : List Look} (h : looks Γ r ∈ L) {p : String}
    (hp : .punct p ∉ L) (h1 : p ≠ "(") (h2 : p ≠ "," ∧ p ≠ "*") : r.head? ≠ some (.punct p) := by
  intro h1
  cases r with
  | nil => cases h1
  | cons t r => cases h1; rw [looks_cons] at h; simp [look, *] at h

/-- The function `p` reads `ts` where no token of `C` follows. -/
def Reads {α : Type} (C : List Look) (K : Nat) (p : Nat → P α) (ts : List Token) (Γ Γ' : Names)
    (post : α → Prop) : Prop :=
  ∀ s r n, next r ∉ C → At s Γ (ts ++ r) → 32 * (ts ++ r).length + K ≤ n →
    Runs (p n) s fun a s' => At s' Γ' r ∧ post a

/-! ## Expressions at their levels -/

theorem _root_.safecc.Front.Ast.Expr.at_up {e : Expr} {k : Nat} (h : k + 1 ≤ e.level) :
    e.at k = .node (levelNT k) [e.at (k + 1)] := by
  unfold Expr.at lift
  have go : ∀ (d h : Nat) (t : Tree), d + 1 ≤ h → liftN (d + 1) h t = .node (levelNT (h - (d + 1))) [liftN d h t] := by
    intro d
    induction d with
    | zero => intro h t _; rfl
    | succ d ih =>
      intro h t hd
      rw [liftN, ih (h - 1) _ (by omega), show h - 1 - (d + 1) = h - (d + 1 + 1) by omega]; rfl
  have := go (e.level - (k + 1)) e.level e.raw (by omega)
  rw [show e.level - k = e.level - (k + 1) + 1 by omega, this]
  congr 2; omega

theorem _root_.safecc.Front.Ast.Expr.at_self (e : Expr) : e.at e.level = e.raw := by
  unfold Expr.at lift; rw [Nat.sub_self]; rfl

theorem _root_.safecc.Front.Ast.Expr.at_of {e : Expr} {k : Nat} (h : e.level = k) : e.at k = e.raw := by subst h; exact e.at_self

/-- What a function for expressions gives: an expression of the tree `t` at the level `k`. -/
def ExprIs (k : Nat) (t : Tree) (e : Expr) : Prop := k ≤ e.level ∧ e.at k = t

theorem ExprIs.up {k : Nat} {t : Tree} {e : Expr} (h : ExprIs (k + 1) t e) :
    ExprIs k (.node (levelNT k) [t]) e :=
  ⟨by have := h.1; omega, by rw [Expr.at_up h.1, h.2]⟩

/-- The function that reads an expression of level `j`, or of a higher one. -/
def exprFn (j n : Nat) : P Expr :=
  match j with
  | 0 => expr n
  | 1 => assign n
  | 2 => cond n
  | 13 => cast n
  | 14 => unary n
  | j => binary n j

/-! ## What is known of the smaller trees -/

/-- What does not follow an expression of level `j`: for a list with commas also no comma that ends another one. -/
def contE (j : Nat) : List Look := if j = 0 then .commaEnd :: cont .expression else cont (levelNT j)

/-- What a declarator `t` between the names `Γ` and `Γ'` does to the parameters that the parser keeps for the body
of a function: it puts those of its own there, or leaves them, and has none. A name leaves them. -/
def PStep (Γ Γ' : Names) (t : Tree) (q q' : Scope) : Prop :=
  isName t = true ∧ q' = q ∧ Γ' = Γ ∨ isName t = false ∧ (Params Γ t q' ∨ Params Γ t [] ∧ q' = q)

/-- The parser reads the trees that are smaller than `N`. -/
structure Good (N : Nat) : Prop where
  expr : ∀ {t j k Γ Γ'}, sizeOf t < N → j ≤ 14 → j ≤ k → k ≤ 16 → Is (levelNT k) t Γ Γ' →
    Reads (contE j) (20 - j) (exprFn j) t.yield Γ Γ' (ExprIs k t)
  type : ∀ {t Γ Γ'}, sizeOf t < N → Is .typeName t Γ Γ' →
    Reads (absCont ++ declCont) 24 typeName t.yield Γ Γ' (fun a => a.tree = t)
  generic : ∀ {t Γ Γ'}, sizeOf t < N → Is .genericAssocList t Γ Γ' →
    Reads (.commaEnd :: cont .genericAssocList) 28 (genericAssocs · []) t.yield Γ Γ'
      (fun a => leftList .genericAssocList [pt ","] (single (GenericAssoc.trees a)) = t)
  args : ∀ {t Γ Γ'}, sizeOf t < N → Is .argumentExpressionList t Γ Γ' →
    Reads [] 20 (args · []) (t.yield ++ [.punct ")"]) Γ Γ'
      (fun a => a.isEmpty = false ∧ leftList .argumentExpressionList [pt ","] (single (Expr.raws 1 a)) = t)
  items : ∀ {t Γ Γ'}, sizeOf t < N → Is .initializerList t Γ Γ' → ∀ b : Bool,
    Reads [] 24 (initItems · []) (t.yield ++ (if b then [.punct ","] else []) ++ [.punct "}"]) Γ Γ'
      (fun a => a.2 = b ∧ leftList .initializerList [pt ","] (InitItem.trees a.1) = t)

  specs : ∀ {t x Γ Γ'}, sizeOf t < N → x = .declarationSpecifiers ∨ x = .specifierQualifierList → Is x t Γ Γ' →
    oneType t = true → badRestrict t = false →
    Reads declCont 21 (specs · (x == .declarationSpecifiers) false []) t.yield Γ Γ' (fun a => Spec.list x a = t)
  conc : ∀ {t m Γ Γ'}, sizeOf t < N → Is .declarator t Γ Γ' → m ≠ .abstract →
    (m = .either → ∀ x, nameOf t = some x → Γ.typedef x = true → behindParen false t = false) →
    ∀ s r n, next r ∉ dclCont → At s Γ (t.yield ++ r) → 32 * (t.yield ++ r).length + 20 ≤ n →
      Runs (declarator n m) s fun d s' => At s' Γ' r ∧ d.tree = t ∧ PStep Γ Γ' t s.params s'.params
  abs : ∀ {t m Γ Γ'}, sizeOf t < N → Is .abstractDeclarator t Γ Γ' → m ≠ .concrete →
    Reads absCont 20 (declarator · m) t.yield Γ Γ' (fun d => d.absTree = t ∧ d.isEmpty = false ∧ d.hasName = false)

end safecc.Front.Parse
