-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.If
import safecc.Front.PP.Total
import safecc.Front.Scope.OneTree

/-!
# The preprocessor evaluates every condition that has a value

The other direction of `safecc.Front.PP.condValue_sound` (C17 §6.10.1p1 to p4). `parseIf` finds the
derivation of every expression that has a type (`parseIf_total`): its fuel, eight steps for a token, is
enough.
-/

namespace safecc.Front.PP

open safecc.C (DataModel)
open safecc.Front (Token Tree Term NT Sym Derives MaxTy PExpr IfBin IfUn parseUnary parseBin parseComma parseCommas
  parseCond parseIf liftTree lvNT binOps)

variable {dm : DataModel} {χ : Choices} {Γ : Ctx}

/-! ## Expressions that are derived -/

/-- The operands of each operator are of a level that the grammar has for them. -/
def Fits : PExpr → Prop
  | .int _ _ | .char _ _ => True
  | .paren a => Fits a
  | .un _ a => 13 ≤ a.lv ∧ Fits a
  | .bin o a b => o.lv ≤ a.lv ∧ o.lv + 1 ≤ b.lv ∧ Fits a ∧ Fits b
  | .cond c a b => 3 ≤ c.lv ∧ 2 ≤ b.lv ∧ Fits c ∧ Fits a ∧ Fits b

/-- The tokens of an expression. -/
def etoks : PExpr → List Token
  | .int v k => [.int v k]
  | .char v k => [.char v k]
  | .paren a => .punct "(" :: etoks a ++ [.punct ")"]
  | .un o a => .punct o.sym :: etoks a
  | .bin o a b => etoks a ++ .punct o.sym :: etoks b
  | .cond c a b => etoks c ++ .punct "?" :: (etoks a ++ .punct ":" :: etoks b)

theorem elv_ne (e : PExpr) : e.lv ≠ 13 ∧ e.lv ≠ 1 ∧ e.lv ≤ 17 := by
  have key : ∀ o ∈ allBins, o.lv ≠ 13 ∧ o.lv ≠ 1 ∧ o.lv ≤ 17 := by decide
  cases e with
  | bin o _ _ => exact key o (mem_allBins o)
  | _ => simp [PExpr.lv]

/-- A tree with a type that is derived from a nonterminal of expressions is that of an expression. -/
theorem derived_expr : ∀ (n : Nat) {t : Tree} {r : MaxTy}, sizeOf t < n → HasTy dm t r → ∀ {l : Nat}, l < 18 →
    ∀ {ts : List Token}, Derives (.n (lvNT l)) ts t → ∃ e : PExpr, l ≤ e.lv ∧ Fits e ∧ etoks e = ts ∧
      t = liftTree (e.lv - l) l e.core
  | 0, _, _, h, _, _, _, _, _ => by omega
  | n + 1, t, r, hn, ht, l, hl, ts, h => by
    cases derives_shape hl h ht with
    | @chain t' s h1 h2 h3 =>
      obtain ⟨e, h4, h5, h6, h7⟩ := derived_expr n (by simp at hn; omega) h3 (by omega) h2
      refine ⟨e, by omega, h5, h6, ?_⟩
      rw [show e.lv - l = (e.lv - (l + 1)) + 1 by omega, liftTree, ← h7]
    | const h1 h2 h3 =>
      subst h1
      rcases h3 with ⟨v, i, rfl⟩ | ⟨v, i, rfl⟩
      · exact ⟨.int v i, Nat.le_refl _, trivial, h2.symm, rfl⟩
      · exact ⟨.char v i, Nat.le_refl _, trivial, h2.symm, rfl⟩
    | paren h1 h2 h3 h4 =>
      subst h1
      obtain ⟨e, -, h5, h6, h7⟩ := derived_expr n (by simp at hn; omega) h4 (by omega) h3
      exact ⟨.paren e, Nat.le_refl _, h5, by simp [etoks, h6, h2], by rw [h7]; rfl⟩
    | @un o _ _ _ h1 h2 h3 h4 =>
      subst h1
      obtain ⟨e, h5, h6, h7, h8⟩ := derived_expr n (by simp at hn; omega) h4 (by omega) h3
      exact ⟨.un o e, Nat.le_refl _, ⟨h5, h6⟩, by simp [etoks, h7, h2], by rw [h8]; rfl⟩
    | @bin o _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
      subst h1
      have := lv_le o
      obtain ⟨a, a1, a2, a3, a4⟩ := derived_expr n (by simp at hn; omega) h4 (by omega) h3
      obtain ⟨b, b1, b2, b3, b4⟩ := derived_expr n (by simp at hn; omega) h6 (by omega) h5
      refine ⟨.bin o a b, Nat.le_refl _, ⟨a1, b1, a2, b2⟩, by simp [etoks, a3, b3, h2], ?_⟩
      rw [a4, b4]; simp only [PExpr.lv, Nat.sub_self, liftTree, PExpr.core]
    | cond h1 h2 h3 h4 h5 h6 h7 h8 =>
      subst h1
      obtain ⟨c, c1, c2, c3, c4⟩ := derived_expr n (by simp at hn; omega) h4 (by omega) h3
      obtain ⟨a, a1, a2, a3, a4⟩ := derived_expr n (by simp at hn; omega) h6 (by omega) h5
      obtain ⟨b, b1, b2, b3, b4⟩ := derived_expr n (by simp at hn; omega) h8 (by omega) h7
      refine ⟨.cond c a b, Nat.le_refl _, ⟨c1, b1, c2, a2, b2⟩, by simp [etoks, a3, b3, c3, h2], ?_⟩
      rw [a4, b4, c4]; rfl

/-! ## The parser on them -/

/-- The rest does not begin with a binary operator of level `l` or more. -/
def Stops (l : Nat) (rest : List Token) : Prop := ∀ o ts, o ∈ binOps → rest = .punct o.sym :: ts → o.lv < l

/-- The rest does not go on with a conditional expression. -/
def Finishes (rest : List Token) : Prop := Stops 0 rest ∧ ∀ ts, rest ≠ .punct "?" :: ts

theorem find_binOp (o : IfBin) (ho : o ∈ binOps) : (binOps.find? fun x => Token.punct o.sym = .punct x.sym) = some o := by
  have key : ∀ o ∈ binOps, (binOps.find? fun x => Token.punct o.sym = .punct x.sym) = some o := by decide
  exact key o ho

theorem mem_binOps {o : IfBin} (h : 3 ≤ o.lv) : o ∈ binOps := by
  have := mem_allBins o
  rcases List.mem_cons.1 this with rfl | h'
  · simp [IfBin.lv] at h
  · exact h'

theorem parseBin_stop {n p : Nat} {e : PExpr} {rest : List Token} (h : Stops p rest) :
    parseBin (n + 1) p e rest = .ok (e, rest) := by
  cases rest with
  | nil => rw [parseBin]
  | cons t rest =>
    rw [parseBin]
    split
    · rename_i o ho
      have h1 := List.mem_of_find?_eq_some ho
      have h2 := List.find?_some ho
      simp only [decide_eq_true_eq] at h2
      rw [ite_eq_left (h o rest h1 (by rw [h2]))]
    · rfl

theorem parseBin_step {n p : Nat} {o : IfBin} (ho : 3 ≤ o.lv) (hp : p ≤ o.lv) {e : PExpr} {rest : List Token} :
    parseBin (n + 1) p e (.punct o.sym :: rest) = (do
      let (rhs, rest) ← parseUnary n rest
      let (rhs, rest) ← parseBin n (o.lv + 1) rhs rest
      parseBin n p (.bin o e rhs) rest) := by
  rw [parseBin]
  simp only [find_binOp o (mem_binOps ho)]
  rw [ite_eq_right (by omega)]

theorem parseUnary_paren {n : Nat} {ts : List Token} : parseUnary (n + 1) (.punct "(" :: ts) = (do
      let (e, ts) ← parseComma n ts
      match ts with
      | .punct ")" :: ts => pure (.paren e, ts)
      | _ => .error "#if: missing )") := by rw [parseUnary]; rfl

theorem parseUnary_un {n : Nat} {o : IfUn} {ts : List Token} : parseUnary (n + 1) (.punct o.sym :: ts) = (do
      let (e, ts) ← parseUnary n ts
      pure (.un o e, ts)) := by
  cases o <;>
  · rw [parseUnary]
    · simp [IfUn.sym, List.find?]
    all_goals simp [IfUn.sym]

/-- How the parser reads an expression, up to what follows it. The fuel is eight steps for a token and a few more. -/
structure Parses (e : PExpr) : Prop where
  atom : 13 ≤ e.lv → ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 1 ≤ n →
    parseUnary n (etoks e ++ rest) = .ok (e, rest)
  /-- The operand that `e` begins with is read, and then `parseBin` gets to `e`. -/
  climb : 3 ≤ e.lv → ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 1 ≤ n → Stops (e.lv + 1) rest → ∃ x r,
    parseUnary n (etoks e ++ rest) = .ok (x, r) ∧ (r.length ≤ (etoks e).length + rest.length) ∧
      ∀ {p m : Nat}, p ≤ e.lv → 8 * (etoks e).length + 1 ≤ m → ∃ m', m ≤ m' + (etoks e).length ∧
        parseBin m p x r = parseBin m' p e rest
  cond : 2 ≤ e.lv → ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 2 ≤ n → Finishes rest →
    parseCond n (etoks e ++ rest) = .ok (e, rest)
  comma : ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 2 ≤ n → Finishes rest → ∃ x r,
    parseCond n (etoks e ++ rest) = .ok (x, r) ∧ ∀ {m : Nat}, 8 * (etoks e).length + 2 ≤ m →
      ∃ m', m ≤ m' + (etoks e).length ∧ parseCommas m x r = parseCommas m' e rest

theorem etoks_pos (e : PExpr) : 1 ≤ (etoks e).length := by
  cases e <;> simp only [etoks, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem finishes_comma {rest : List Token} : Finishes (.punct "," :: rest) := by
  refine ⟨fun o ts ho h => ?_, by simp⟩
  have key : ∀ o ∈ binOps, "," ≠ o.sym := by decide
  simp only [List.cons.injEq, Token.punct.injEq] at h
  exact absurd h.1 (key o ho)

theorem finishes_colon {rest : List Token} : Finishes (.punct ":" :: rest) := by
  refine ⟨fun o ts ho h => ?_, by simp⟩
  have key : ∀ o ∈ binOps, ":" ≠ o.sym := by decide
  simp only [List.cons.injEq, Token.punct.injEq] at h
  exact absurd h.1 (key o ho)

theorem finishes_close {rest : List Token} : Finishes (.punct ")" :: rest) := by
  refine ⟨fun o ts ho h => ?_, by simp⟩
  have key : ∀ o ∈ binOps, ")" ≠ o.sym := by decide
  simp only [List.cons.injEq, Token.punct.injEq] at h
  exact absurd h.1 (key o ho)

theorem finishes_nil : Finishes [] := ⟨fun _ _ _ h => (by cases h), by simp⟩

theorem Stops.mono {l l' : Nat} {rest : List Token} (h : Stops l rest) (hl : l ≤ l') : Stops l' rest :=
  fun o ts ho he => Nat.lt_of_lt_of_le (h o ts ho he) hl

theorem stops_query {rest : List Token} {l : Nat} : Stops l (.punct "?" :: rest) := by
  intro o ts ho h
  have key : ∀ o ∈ binOps, "?" ≠ o.sym := by decide
  simp only [List.cons.injEq, Token.punct.injEq] at h
  exact absurd h.1 (key o ho)

theorem stops_op {rest : List Token} {o : IfBin} {l : Nat} (h : o.lv < l) : Stops l (.punct o.sym :: rest) := by
  intro o' ts ho he
  simp only [List.cons.injEq, Token.punct.injEq] at he
  rw [← sym_inj he.1]; exact h

/-- From `climb`: a whole expression without `?` and comma. -/
theorem Parses.whole {e : PExpr} (h : Parses e) (hl : 3 ≤ e.lv) {rest : List Token} {n m p : Nat}
    (hn : 8 * (etoks e).length + 1 ≤ n) (hm : 8 * (etoks e).length + 1 ≤ m) (hp : p ≤ e.lv) (hs : Stops p rest) :
    ∃ x r, parseUnary n (etoks e ++ rest) = .ok (x, r) ∧ parseBin m p x r = .ok (e, rest) := by
  obtain ⟨x, r, h1, -, h2⟩ := h.climb hl (rest := rest) hn (hs.mono (by omega))
  obtain ⟨m', h3, h4⟩ := h2 hp hm
  obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
  exact ⟨x, r, h1, by rw [h4, parseBin_stop hs]⟩

theorem parseCond_of {n : Nat} {ts : List Token} : parseCond (n + 1) ts = (do
    let (lhs, ts) ← parseUnary n ts
    let (c, ts) ← parseBin n 3 lhs ts
    match ts with
    | .punct "?" :: ts => do
      let (a, ts) ← parseComma n ts
      match ts with
      | .punct ":" :: ts => do
        let (b, ts) ← parseCond n ts
        pure (.cond c a b, ts)
      | _ => .error "#if: missing :"
    | ts => pure (c, ts)) := by rw [parseCond]; rfl

theorem Parses.commaOf {e : PExpr} (h : Parses e) {rest : List Token} {n : Nat} (hn : 8 * (etoks e).length + 3 ≤ n)
    (hr : Finishes rest) (hc : ∀ ts, rest ≠ .punct "," :: ts) : parseComma n (etoks e ++ rest) = .ok (e, rest) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, r, h1, h2⟩ := h.comma (n := n) (by omega) hr
  obtain ⟨m', h3, h4⟩ := h2 (m := n) (by omega)
  obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
  rw [parseComma, h1]
  show parseCommas n x r = _
  rw [h4, parseCommas]
  intro ts h; exact hc ts h

/-- An expression that is one operand. -/
theorem climb_atom {e : PExpr} (h : ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 1 ≤ n →
    parseUnary n (etoks e ++ rest) = .ok (e, rest)) : ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 1 ≤ n →
    Stops (e.lv + 1) rest → ∃ x r,
    parseUnary n (etoks e ++ rest) = .ok (x, r) ∧ (r.length ≤ (etoks e).length + rest.length) ∧
      ∀ {p m : Nat}, p ≤ e.lv → 8 * (etoks e).length + 1 ≤ m → ∃ m', m ≤ m' + (etoks e).length ∧
        parseBin m p x r = parseBin m' p e rest :=
  fun hn _ => ⟨e, _, h hn, by omega, fun _ _ => ⟨_, Nat.le_add_right _ _, rfl⟩⟩

theorem parses : ∀ (e : PExpr), Fits e → Parses e := by
  -- `cond` from `climb`, and `comma` from `cond`
  have fin : ∀ (e : PExpr), (13 ≤ e.lv → ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 1 ≤ n →
        parseUnary n (etoks e ++ rest) = .ok (e, rest)) →
      (3 ≤ e.lv → ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 1 ≤ n → Stops (e.lv + 1) rest → ∃ x r,
      parseUnary n (etoks e ++ rest) = .ok (x, r) ∧ (r.length ≤ (etoks e).length + rest.length) ∧
        ∀ {p m : Nat}, p ≤ e.lv → 8 * (etoks e).length + 1 ≤ m → ∃ m', m ≤ m' + (etoks e).length ∧
          parseBin m p x r = parseBin m' p e rest) →
      (e.lv = 2 → ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 2 ≤ n → Finishes rest →
        parseCond n (etoks e ++ rest) = .ok (e, rest)) → 2 ≤ e.lv → Parses e := by
    intro e hat hcl hco h2
    have hcond : ∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 2 ≤ n → Finishes rest →
        parseCond n (etoks e ++ rest) = .ok (e, rest) := by
      intro rest n hn hr
      by_cases h3 : 3 ≤ e.lv
      · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨x, r, h4, -, h5⟩ := hcl h3 (rest := rest) (n := n) (by omega) (hr.1.mono (Nat.zero_le _))
        obtain ⟨m', h6, h7⟩ := h5 h3 (m := n) (by omega)
        obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
        rw [parseBin_stop (hr.1.mono (Nat.zero_le _))] at h7
        rw [parseCond_of, h4]
        show (parseBin n 3 x r >>= _) = _
        rw [h7]
        show (match rest with | .punct "?" :: ts => _ | ts => _) = _
        split
        · exact absurd rfl (hr.2 _)
        · rfl
      · exact hco (by omega) hn hr
    exact ⟨hat, hcl, fun _ => hcond, fun hn hr => ⟨e, _, hcond hn hr, fun _ => ⟨_, Nat.le_add_right _ _, rfl⟩⟩⟩
  have at' : ∀ (e : PExpr), (∀ {rest : List Token} {n : Nat}, 8 * (etoks e).length + 1 ≤ n →
      parseUnary n (etoks e ++ rest) = .ok (e, rest)) → 13 ≤ e.lv → Parses e :=
    fun e h hl => fin e (fun _ => h) (fun _ => climb_atom h) (fun h => by omega) (by omega)
  intro e
  induction e with
  | int v k =>
    intro _
    refine at' _ (fun {rest n} hn => ?_) (by simp [PExpr.lv])
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [etoks, List.cons_append, List.nil_append]; rw [parseUnary]
  | char v k =>
    intro _
    refine at' _ (fun {rest n} hn => ?_) (by simp [PExpr.lv])
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [etoks, List.cons_append, List.nil_append]; rw [parseUnary]
  | paren a ih =>
    intro hf
    refine at' _ (fun {rest n} hn => ?_) (by simp [PExpr.lv])
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [etoks, List.length_append, List.length_cons, List.length_nil] at hn
    have := (ih hf).commaOf (rest := .punct ")" :: rest) (n := n) (by omega) finishes_close (by simp)
    simp only [etoks, List.cons_append, List.append_assoc, List.nil_append]
    rw [parseUnary_paren, this]; rfl
  | un o a ih =>
    intro hf
    refine at' _ (fun {rest n} hn => ?_) (by simp [PExpr.lv])
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [etoks, List.length_cons] at hn
    simp only [etoks, List.cons_append]
    rw [parseUnary_un, (ih hf.2).atom hf.1 (by omega)]; rfl
  | bin o a b iha ihb =>
    intro hf
    obtain ⟨hla, hlb, hfa, hfb⟩ := hf
    have pa := iha hfa
    have pb := ihb hfb
    have hla0 := etoks_pos a
    by_cases ho : o = .comma
    · subst ho
      have hb2 : 2 ≤ b.lv := by have := elv_ne b; simp only [IfBin.lv] at hlb; omega
      refine ⟨by simp [PExpr.lv, IfBin.lv], by simp [PExpr.lv, IfBin.lv], by simp [PExpr.lv, IfBin.lv], fun {rest n} hn hr => ?_⟩
      simp only [etoks, List.length_append, List.length_cons] at hn
      obtain ⟨x, r, h1, h2⟩ := pa.comma (rest := .punct "," :: (etoks b ++ rest)) (n := n) (by omega) finishes_comma
      refine ⟨x, r, by simpa [etoks, IfBin.sym] using h1, fun {m} hm => ?_⟩
      simp only [etoks, List.length_append, List.length_cons] at hm
      obtain ⟨m', h3, h4⟩ := h2 (m := m) (by omega)
      obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
      refine ⟨m', by simp only [etoks, List.length_append, List.length_cons]; omega, ?_⟩
      rw [h4, parseCommas, pb.cond hb2 (by omega) hr]; rfl
    · have h3 : 3 ≤ o.lv := by
        have key : ∀ o ∈ binOps, 3 ≤ o.lv := by decide
        exact key o ((List.mem_cons.1 (mem_allBins o)).resolve_left ho)
      have h12 := (lv_le o).1
      refine fin _ (by simp only [PExpr.lv]; omega) (fun _ {rest n} hn hs => ?_) (by simp only [PExpr.lv]; omega) (by simp only [PExpr.lv]; omega)
      simp only [etoks, List.length_append, List.length_cons] at hn
      obtain ⟨x, r, h4, h5, h6⟩ := pa.climb (by omega) (rest := .punct o.sym :: (etoks b ++ rest)) (n := n) (by omega)
        (stops_op (by omega))
      refine ⟨x, r, by simpa [etoks] using h4, by simp only [etoks, List.length_append, List.length_cons] at h5 ⊢; omega,
        fun {p m} hp hm => ?_⟩
      simp only [etoks, List.length_append, List.length_cons] at hm
      simp only [PExpr.lv] at hp
      obtain ⟨m', h7, h8⟩ := h6 (p := p) (m := m) (by omega) (by omega)
      obtain ⟨m', rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
      obtain ⟨y, r', h9, h10⟩ := pb.whole (rest := rest) (n := m') (m := m') (p := o.lv + 1) (by omega) (by omega) (by omega)
        hlb hs
      refine ⟨m', by simp only [etoks, List.length_append, List.length_cons]; omega, ?_⟩
      rw [h8, parseBin_step h3 hp, h9]
      show (parseBin m' (o.lv + 1) y r' >>= _) = _
      rw [h10]; rfl
  | cond c a b ihc iha ihb =>
    intro hf
    obtain ⟨hlc, hlb, hfc, hfa, hfb⟩ := hf
    refine fin _ (by simp [PExpr.lv]) (by simp [PExpr.lv]) (fun _ {rest n} hn hr => ?_) (by simp [PExpr.lv])
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [etoks, List.length_append, List.length_cons] at hn
    obtain ⟨x, r, h1, h2⟩ := (ihc hfc).whole hlc (rest := .punct "?" :: (etoks a ++ .punct ":" :: (etoks b ++ rest)))
      (n := n) (m := n) (p := 3) (by omega) (by omega) hlc stops_query
    have h3 := (iha hfa).commaOf (rest := .punct ":" :: (etoks b ++ rest)) (n := n) (by omega) finishes_colon (by simp)
    have h4 := (ihb hfb).cond hlb (rest := rest) (n := n) (by omega) hr
    simp only [etoks, List.append_assoc, List.cons_append]
    rw [parseCond_of, h1]
    show (parseBin n 3 x r >>= _) = _
    rw [h2]
    show (parseComma n _ >>= _) = _
    rw [h3]
    show (parseCond n _ >>= _) = _
    rw [h4]; rfl

/-- **`parseIf` finds every expression that has a type.** -/
theorem parseIf_total {ks : List Token} {t : Tree} {s : MaxTy} (h : Derives (.n .constantExpression) ks t)
    (ht : HasTy dm t s) : ∃ e, parseIf ks = .ok e := by
  obtain ⟨a, h1, h2⟩ : ∃ a, t = .node .constantExpression [a] ∧ Derives (.n (lvNT 2)) ks a := by
    cases h with
    | @node _ rhs _ us hm hk =>
      have : ∀ rhs ∈ safecc.Front.prods .constantExpression, rhs = [.n (lvNT 2)] := by decide
      cases this _ hm
      cases hk with
      | cons h1 h2 => cases h2; exact ⟨_, rfl, by simpa using h1⟩
  subst h1
  obtain ⟨e, h3, h4, rfl, h5⟩ := derived_expr _ (Nat.lt_succ_self _) (ty_unit.1 ht) (l := 2) (by decide) h2
  have h6 := (parses e h4).cond h3 (rest := []) (n := 8 * (etoks e).length + 8) (by omega) finishes_nil
  rw [List.append_nil] at h6
  obtain ⟨a1, a2, a3⟩ := safecc.Front.Scoping.derives_wf h
  have h7 : e.tree = .node .constantExpression [a] := by rw [h5]; rfl
  refine ⟨e, ?_⟩
  unfold parseIf
  have h8 : (etoks e).isEmpty = false := by have := etoks_pos e; cases h : etoks e <;> simp_all
  rw [h8, h6]
  show (if e.tree.check _ = true ∧ _ then _ else _) = _
  rw [ite_eq_left ⟨by rw [h7]; simp [Tree.check, a1, a2], by rw [h7, a3]⟩]; rfl

/-! ## The condition -/

theorem text_tok {ts : List Tok} {u : PTok} {r : Text} (h : text ts = .tok u :: r) :
    ∃ t ts', ts = t :: ts' ∧ t.sp = false ∧ t.pp = u ∧ text ts' = r := by
  cases ts with
  | nil => cases h
  | cons t ts =>
    cases hs : t.sp with
    | true => simp [text, hs] at h
    | false =>
      simp only [text, hs, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons.injEq, Elt.tok.injEq] at h
      exact ⟨t, ts, rfl, hs, h.1, h.2⟩

/-- Every `defined` that has a meaning is found (§6.10.1p1). -/
theorem replaceDefined_total {env : Env} : ∀ {ts : List Tok} {O : Text}, Defineds (ctx env) (text ts) O →
    ∃ out, replaceDefined env ts = .ok out
  | [], _, _ => ⟨[], by rw [replaceDefined]⟩
  | t :: rest, O, h => by
    -- without the white space before the token
    obtain ⟨O', h⟩ : ∃ O', Defineds (ctx env) (.tok t.pp :: text rest) O' := by
      cases hs : t.sp with
      | false => exact ⟨O, by simpa [text, hs] using h⟩
      | true =>
        simp only [text, hs, ↓reduceIte, List.cons_append, List.nil_append] at h
        generalize hT : Elt.ws :: .tok t.pp :: text rest = T at h
        cases h with
        | nil => cases hT
        | skip _ h => cases hT; exact ⟨_, h⟩
        | name => simp at hT
        | paren => simp at hT
    have bindOk : ∀ {α β : Type} {x : Except String α} {f : α → β}, (∃ r, x = .ok r) →
        ∃ r, (x >>= fun a => pure (f a)) = .ok r := by rintro _ _ _ f ⟨r, rfl⟩; exact ⟨f r, rfl⟩
    rw [replaceDefined.eq_def]
    simp only
    generalize hT : Elt.tok t.pp :: text rest = T at h
    cases h with
    | nil => cases hT
    | skip hd h =>
      cases hT
      rw [ite_eq_right fun h => hd _ rfl ((isDefined_iff t).1 h)]
      exact bindOk (f := fun r => t :: r) (replaceDefined_total h)
    | name ht hb hx h =>
      simp only [List.cons_append, List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨a, r, rfl, rfl, rfl, -⟩ := text_blank hT hb
      rw [ite_eq_left ((isDefined_iff t).2 ht)]
      simp only
      rw [ite_eq_left (show a.kind = .ident from hx)]
      exact bindOk (f := fun r => { t with kind := .ppNumber, s := if env.defined a.s then "1" else "0" } :: r)
        (replaceDefined_total h)
    | paren ht ha hl hb hx hc hr h =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, Elt.tok.injEq] at hT
      obtain ⟨rfl, hT⟩ := hT
      obtain ⟨a, r, rfl, rfl, hT, -⟩ := text_blank hT ha
      obtain ⟨b, r, rfl, rfl, hT, -⟩ := text_blank hT hb
      obtain ⟨c, r, rfl, rfl, rfl, -⟩ := text_blank hT hc
      rw [ite_eq_left ((isDefined_iff t).2 ht)]
      simp only
      rw [ite_eq_right (show ¬ a.kind = .ident from fun h => by have := hl.1.symm.trans h; cases this),
        ite_eq_left ((isPunct_iff _ _).2 hl), ite_eq_left ⟨hx, (isPunct_iff _ _).2 hr⟩]
      exact bindOk (f := fun r => { t with kind := .ppNumber, s := if env.defined b.s then "1" else "0" } :: r)
        (replaceDefined_total h)
termination_by ts => ts.length

/-- **The condition of `#if` is found where the standard has one** (C17 §6.10.1p1 to p4), or the steps of macro
replacement are used up. -/
theorem condValue_total {env : Env} {n : Nat} {ts : List Tok} {b : Bool} (hps : ParamsOk env)
    (h : Controls .safecc dm (ctx env) (text ts) b) : Fine (condValue dm env n ts) := by
  have h0 := h
  cases h with
  | mk h1 h2 h3 h4 h5 h6 =>
    obtain ⟨ts1, h7⟩ := replaceDefined_total h1
    cases defineds_unique h1 (replaceDefined_sound h7)
    unfold condValue
    refine Fine.bind (.inl ⟨_, h7⟩) fun ts1' h7' => ?_
    cases h7.symm.trans h7'
    refine (expandAll_total hps h2).bind fun ts2 h8 => ?_
    obtain ⟨O, w, h9, h10, -⟩ := expandAll_sound h8
    cases repl_unique h2 h9
    have h11 := ifTokens_complete h10 h4
    obtain ⟨e, h12⟩ := parseIf_total h5 (val_ty h6)
    split
    · rename_i hd
      exact absurd h0 (controls_none (dm := dm) h7 h8 (.inl hd) _)
    · rename_i hd
      obtain ⟨v, h13, -⟩ := (controls_iff h7 h8 (by simpa using hd) h11 h12).1 h0
      refine .inl ⟨decide (v ≠ 0), ?_⟩
      show evalIf dm ts2 = _
      unfold evalIf
      rw [h11]
      show (parseIf _ >>= _) = _
      rw [h12]
      show (e.eval dm >>= _) = _
      rw [h13]; rfl

end safecc.Front.PP
