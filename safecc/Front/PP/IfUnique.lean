-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.IfVal

/-!
# An `#if` expression has one derivation

The grammar of expressions gives the tokens of a controlling expression one
derivation tree (`derives_unique`), as far as the tree has a type. `scan` reads
the tokens from the left and lists the binary operators outside parentheses.
An operator is a binary one if it stands behind an operand. In what a
nonterminal derives, these operators bind as tightly as the nonterminal says
(`derives_scan`), and so each production splits the tokens at one place.
-/

namespace safecc.Front.PP

open safecc.C (DataModel)
open safecc.Front (Token Tree Term NT Sym Derives DerivesList MaxTy IfBin IfUn)

variable {dm : DataModel}

/-! ## The productions with a type -/

/-- The right-hand sides of the nonterminal of level `l`, as far as they matter
here. -/
def okShape (l : Nat) (rhs : List Sym) : Bool :=
  (rhs.length = 1 || (!rhs.contains (.t .intConst) && !rhs.contains (.t .charConst))) &&
  match rhs with
  | [.n y] => (l < 17 && y == lvNT (l + 1)) || y == .genericSelection || y == .enumerationConstant
  | [.t c] => l = 17 || (c != .intConst && c != .charConst)
  | [.t (.punct "("), .n y, .t (.punct ")")] => l = 16 && y == lvNT 0
  | [.n y, .t (.punct q), .n z] =>
    match allBins.find? (·.sym == q) with
    | some o => o.lv = l && y == lvNT l && z == lvNT (l + 1)
    | none => true
  | [.n y, .n z] => y != .unaryOperator || (l = 14 && z == lvNT 13)
  | [.n c, .t (.punct "?"), .n a, .t (.punct ":"), .n b] =>
    l = 2 && c == lvNT 3 && a == lvNT 0 && b == lvNT 2
  | _ => true

theorem shapes : ∀ l ∈ List.range 18, ∀ rhs ∈ prods (lvNT l), okShape l rhs = true := by decide

theorem find_sym (o : IfBin) : allBins.find? (·.sym == o.sym) = some o := by
  have key : ∀ o ∈ allBins, allBins.find? (·.sym == o.sym) = some o := by decide
  exact key o (mem_allBins o)

/-- What a typed tree is derived from. -/
theorem typed_sym {s : Sym} {ts : List Token} {t : Tree} {r : MaxTy} (h : Derives s ts t)
    (ht : HasTy dm t r) : (∃ y ks, s = .n y ∧ t = .node y ks) ∨
      ((s = .t .intConst ∨ s = .t .charConst) ∧ ∃ k, ts = [k] ∧ t = .leaf k ∧
        ((∃ v i, k = .int v i) ∨ ∃ v i, k = .char v i)) := by
  cases h with
  | node _ _ => exact .inl ⟨_, _, rfl, rfl⟩
  | @leaf c k hm =>
    right
    cases ht with
    | int => cases c <;> simp [Term.matches] at hm; exact ⟨.inl rfl, _, rfl, rfl, .inl ⟨_, _, rfl⟩⟩
    | char => cases c <;> simp [Term.matches] at hm; exact ⟨.inr rfl, _, rfl, rfl, .inr ⟨_, _, rfl⟩⟩

theorem punct_sym {s : Sym} {ts : List Token} {q : String} (h : Derives s ts (p q)) :
    s = .t (.punct q) ∧ ts = [.punct q] := by
  cases h with
  | @leaf c k hm => cases c <;> simp [Term.matches] at hm; exact ⟨by rw [hm], rfl⟩

theorem list_nil {ss : List Sym} {ts : List Token} (h : DerivesList ss ts []) : ss = [] ∧ ts = [] := by
  cases h; exact ⟨rfl, rfl⟩

theorem list_cons {ss : List Sym} {ts : List Token} {k : Tree} {ks : List Tree} (h : DerivesList ss ts (k :: ks)) :
    ∃ s ss' ta tb, ss = s :: ss' ∧ ts = ta ++ tb ∧ Derives s ta k ∧ DerivesList ss' tb ks := by
  cases h; exact ⟨_, _, _, _, rfl, rfl, by assumption, by assumption⟩

theorem node_inv {s : Sym} {ts : List Token} {x : NT} {ks : List Tree} (h : Derives s ts (.node x ks)) :
    s = .n x ∧ ∃ rhs ∈ prods x, DerivesList rhs ts ks := by
  cases h; exact ⟨rfl, _, by assumption, by assumption⟩

/-- The ways in which the nonterminal of level `l` derives a tree with a type. -/
inductive Shape (dm : DataModel) (l : Nat) (ts : List Token) : Tree → Prop
  | chain {t : Tree} {s : MaxTy} : l < 17 → Derives (.n (lvNT (l + 1))) ts t → HasTy dm t s →
      Shape dm l ts (.node (lvNT l) [t])
  | const {k : Token} : l = 17 → ts = [k] → ((∃ v i, k = .int v i) ∨ ∃ v i, k = .char v i) →
      Shape dm l ts (.node (lvNT l) [.leaf k])
  | paren {ta : List Token} {t : Tree} {s : MaxTy} : l = 16 → ts = .punct "(" :: ta ++ [.punct ")"] →
      Derives (.n (lvNT 0)) ta t → HasTy dm t s → Shape dm l ts (.node (lvNT l) [p "(", t, p ")"])
  | un {o : IfUn} {ta : List Token} {t : Tree} {s : MaxTy} : l = 14 → ts = .punct o.sym :: ta →
      Derives (.n (lvNT 13)) ta t → HasTy dm t s → Shape dm l ts (.node (lvNT l) [u o.sym, t])
  | bin {o : IfBin} {ta tb : List Token} {a b : Tree} {s t : MaxTy} : l = o.lv →
      ts = ta ++ .punct o.sym :: tb → Derives (.n (lvNT l)) ta a → HasTy dm a s →
      Derives (.n (lvNT (l + 1))) tb b → HasTy dm b t → Shape dm l ts (.node (lvNT l) [a, p o.sym, b])
  | cond {tc ta tb : List Token} {c a b : Tree} {r s t : MaxTy} : l = 2 →
      ts = tc ++ .punct "?" :: ta ++ .punct ":" :: tb → Derives (.n (lvNT 3)) tc c → HasTy dm c r →
      Derives (.n (lvNT 0)) ta a → HasTy dm a s → Derives (.n (lvNT 2)) tb b → HasTy dm b t →
      Shape dm l ts (.node (lvNT l) [c, p "?", a, p ":", b])

theorem list_length : ∀ {ss : List Sym} {ts : List Token} {ks : List Tree}, DerivesList ss ts ks →
    ss.length = ks.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => by simp [list_length h]

theorem ty_length {x : NT} {ks : List Tree} {r : MaxTy} (h : HasTy dm (.node x ks) r) : ks.length ≤ 5 := by
  cases h <;> simp

theorem untyped {y : NT} {ts : List Token} {t : Tree} {r : MaxTy} (h : Derives (.n y) ts t)
    (hy : y = .genericSelection ∨ y = .enumerationConstant) : ¬ HasTy dm t r := by
  intro ht
  cases h with
  | @node _ rhs _ ks hm hk =>
    rcases hy with rfl | rfl
    · have key : ∀ rhs ∈ prods .genericSelection, rhs.length = 6 := by decide
      have h1 := key _ hm
      have h2 := ty_length ht
      rw [← list_length hk] at h2; omega
    · have key : ∀ rhs ∈ prods .enumerationConstant, rhs = [.t .ident] := by decide
      cases key _ hm
      cases hk with
      | cons h h' =>
        cases h'
        rcases typed_sym h (ty_unit.1 ht) with ⟨_, _, h, -⟩ | ⟨h | h, -⟩ <;> cases h

/-- A typed operand on the right-hand side of a production with other symbols is
derived from a nonterminal. -/
theorem operand_sym {l : Nat} {rhs : List Sym} {s : Sym} {ts : List Token} {t : Tree} {r : MaxTy}
    (ho : okShape l rhs = true) (hl : rhs.length ≠ 1) (hs : s ∈ rhs) (h : Derives s ts t)
    (ht : HasTy dm t r) : ∃ y, s = .n y := by
  rcases typed_sym h ht with ⟨y, _, rfl, -⟩ | ⟨h1, -⟩
  · exact ⟨y, rfl⟩
  · exfalso
    unfold okShape at ho
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hl, false_or,
      Bool.not_eq_eq_eq_not, Bool.not_true] at ho
    obtain ⟨⟨h2, h3⟩, -⟩ := ho
    rcases h1 with rfl | rfl
    · rw [List.contains_iff_mem.2 hs] at h2; cases h2
    · rw [List.contains_iff_mem.2 hs] at h3; cases h3

theorem derives_shape {l : Nat} (hl : l < 18) {ts : List Token} {t : Tree} {r : MaxTy}
    (h : Derives (.n (lvNT l)) ts t) (ht : HasTy dm t r) : Shape dm l ts t := by
  cases h with
  | @node _ rhs _ ks hm hk =>
  have ho := shapes l (List.mem_range.2 hl) rhs hm
  -- a binary operation
  have hbin : ∀ {q : String} {a b : Tree}, ks = [a, p q, b] → HasTy dm (.node (lvNT l) [a, p q, b]) r →
      Shape dm l ts (.node (lvNT l) [a, p q, b]) := by
    rintro q a b rfl ht
    obtain ⟨o, s, t, rfl, ha, hb, -⟩ := ty_bin_inv ht
    obtain ⟨s1, _, ta, _, rfl, rfl, h1, hk⟩ := list_cons hk
    obtain ⟨s2, _, _, _, rfl, rfl, h2, hk⟩ := list_cons hk
    obtain ⟨s3, _, tb, _, rfl, rfl, h3, hk⟩ := list_cons hk
    obtain ⟨rfl, rfl⟩ := list_nil hk
    obtain ⟨rfl, rfl⟩ := punct_sym h2
    obtain ⟨y, rfl⟩ := operand_sym ho (by simp) (by simp) h1 ha
    obtain ⟨z, rfl⟩ := operand_sym ho (by simp) (by simp) h3 hb
    unfold okShape at ho
    simp only [find_sym, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
    obtain ⟨-, ⟨h4, rfl⟩, rfl⟩ := ho
    exact .bin h4.symm (by simp) h1 ha h3 hb
  have hun : ∀ {q : String} {a : Tree}, ks = [u q, a] → HasTy dm (.node (lvNT l) [u q, a]) r →
      Shape dm l ts (.node (lvNT l) [u q, a]) := by
    rintro q a rfl ht
    obtain ⟨o, s, rfl, ha, -⟩ := ty_un_inv ht
    obtain ⟨s1, _, _, _, rfl, rfl, h1, hk⟩ := list_cons hk
    obtain ⟨s2, _, ta, _, rfl, rfl, h2, hk⟩ := list_cons hk
    obtain ⟨rfl, rfl⟩ := list_nil hk
    obtain ⟨rfl, rhs', hm', hk'⟩ := node_inv h1
    obtain ⟨s3, _, _, _, rfl, rfl, h3, hk'⟩ := list_cons hk'
    obtain ⟨rfl, rfl⟩ := list_nil hk'
    obtain ⟨rfl, rfl⟩ := punct_sym h3
    obtain ⟨y, rfl⟩ := operand_sym ho (by simp) (by simp) h2 ha
    unfold okShape at ho
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_self_eq_false,
      Bool.false_eq_true, false_or] at ho
    obtain ⟨-, h4, rfl⟩ := ho
    exact .un h4 (by simp) h2 ha
  have ht0 := ht
  cases ht with
  | @unit _ a _ ha =>
    obtain ⟨s1, _, ta, _, rfl, rfl, h1, hk⟩ := list_cons hk
    obtain ⟨rfl, rfl⟩ := list_nil hk
    rw [List.append_nil]
    unfold okShape at ho
    rcases typed_sym h1 ha with ⟨y, ks, rfl, rfl⟩ | ⟨h2, k, rfl, rfl, hk⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
      rcases ho with ⟨-, ((⟨h2, rfl⟩ | h2) | h2)⟩
      · exact .chain h2 h1 ha
      · exact absurd ha (untyped h1 (.inl h2))
      · exact absurd ha (untyped h1 (.inr h2))
    · refine .const ?_ rfl (by assumption)
      rcases h2 with rfl | rfl <;> simpa using ho
  | @paren _ a _ ha =>
    obtain ⟨s1, _, _, _, rfl, rfl, h1, hk⟩ := list_cons hk
    obtain ⟨s2, _, ta, _, rfl, rfl, h2, hk⟩ := list_cons hk
    obtain ⟨s3, _, _, _, rfl, rfl, h3, hk⟩ := list_cons hk
    obtain ⟨rfl, rfl⟩ := list_nil hk
    obtain ⟨rfl, rfl⟩ := punct_sym h1
    obtain ⟨rfl, rfl⟩ := punct_sym h3
    obtain ⟨y, rfl⟩ := operand_sym ho (by simp) (by simp) h2 ha
    unfold okShape at ho
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
    obtain ⟨-, h4, rfl⟩ := ho
    exact .paren h4 (by simp) h2 ha
  | sign _ _ | not _ => exact hun rfl ht0
  | arith _ _ _ | shift _ _ _ | cmp _ _ | logic _ _ _ | comma _ _ => exact hbin rfl ht0
  | @cond _ c a b _ _ _ hc ha hb =>
    obtain ⟨s1, _, tc, _, rfl, rfl, h1, hk⟩ := list_cons hk
    obtain ⟨s2, _, _, _, rfl, rfl, h2, hk⟩ := list_cons hk
    obtain ⟨s3, _, ta, _, rfl, rfl, h3, hk⟩ := list_cons hk
    obtain ⟨s4, _, _, _, rfl, rfl, h4, hk⟩ := list_cons hk
    obtain ⟨s5, _, tb, _, rfl, rfl, h5, hk⟩ := list_cons hk
    obtain ⟨rfl, rfl⟩ := list_nil hk
    obtain ⟨rfl, rfl⟩ := punct_sym h2
    obtain ⟨rfl, rfl⟩ := punct_sym h4
    obtain ⟨y, rfl⟩ := operand_sym ho (by simp) (by simp) h1 hc
    obtain ⟨y, rfl⟩ := operand_sym ho (by simp) (by simp) h3 ha
    obtain ⟨y, rfl⟩ := operand_sym ho (by simp) (by simp) h5 hb
    unfold okShape at ho
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
    obtain ⟨-, ⟨⟨h6, rfl⟩, rfl⟩, rfl⟩ := ho
    exact .cond h6 (by simp) h1 hc h3 ha h5 hb

/-! ## Operators outside parentheses -/

/-- How tightly an operator binds: `?` as the nonterminal of `?:`. -/
def symLv (q : String) : Nat :=
  if q = "?" then 2 else match allBins.find? (·.sym == q) with | some o => o.lv | none => 0

theorem symLv_sym (o : IfBin) : symLv o.sym = o.lv := by
  have key : ∀ o ∈ allBins, symLv o.sym = o.lv := by decide
  exact key o (mem_allBins o)

theorem lv_le (o : IfBin) : o.lv ≤ 12 ∧ o.lv ≠ 2 := by
  have key : ∀ o ∈ allBins, o.lv ≤ 12 ∧ o.lv ≠ 2 := by decide
  exact key o (mem_allBins o)

theorem symLv_le (q : String) : symLv q ≤ 12 := by
  unfold symLv
  split
  · decide
  · split
    · exact (lv_le _).1
    · decide

/-- Read tokens, at `d` parentheses or `?` that are open; `e` is whether an
operand ends here. The binary operators and `?` outside, and `e` and `d` after
the tokens. -/
def scan : Bool → Nat → List Token → Option (List String × Bool × Nat)
  | e, d, [] => some ([], e, d)
  | _, d, .int _ _ :: ts => scan true d ts
  | _, d, .char _ _ :: ts => scan true d ts
  | e, d, .punct q :: ts =>
    if q = "(" then scan false (d + 1) ts
    else if q = ")" then (match d with | 0 => none | d + 1 => scan true d ts)
    else if q = ":" then (match d with | 0 => none | d + 1 => scan false d ts)
    else (scan false (if q = "?" then d + 1 else d) ts).map fun (o, r) =>
      (if d = 0 ∧ e = true then q :: o else o, r)
  | _, _, _ :: _ => none

theorem scan_append : ∀ (a b : List Token) (e : Bool) (d : Nat), scan e d (a ++ b) =
    (scan e d a).bind fun (o, e', d') => (scan e' d' b).map fun (o', r) => (o ++ o', r)
  | [], b, e, d => by simp [scan]
  | .int _ _ :: a, b, e, d => by simp only [List.cons_append, scan]; exact scan_append a b _ _
  | .char _ _ :: a, b, e, d => by simp only [List.cons_append, scan]; exact scan_append a b _ _
  | .punct q :: a, b, e, d => by
    simp only [List.cons_append, scan]
    split
    · exact scan_append a b _ _
    split
    · cases d with
      | zero => rfl
      | succ d => exact scan_append a b _ _
    split
    · cases d with
      | zero => rfl
      | succ d => exact scan_append a b _ _
    · rw [scan_append a b]
      generalize scan _ _ a = x
      cases x with
      | none => rfl
      | some x =>
        obtain ⟨o, e', d'⟩ := x
        simp only [Option.bind_some, Option.map_some]
        cases scan e' d' b with
        | none => rfl
        | some y => simp only [Option.map_some]; split <;> rfl
  | .kw _ :: _, _, _, _ => rfl
  | .ident _ :: _, _, _, _ => rfl
  | .float _ :: _, _, _, _ => rfl
  | .str _ _ :: _, _, _, _ => rfl

/-- Inside of parentheses there is nothing outside. -/
theorem scan_deep : ∀ (a : List Token) {e e' : Bool} {d d' : Nat} {o : List String} (k : Nat),
    scan e d a = some (o, e', d') → scan e (d + k + 1) a = some ([], e', d' + k + 1)
  | [], e, e', d, d', o, k, h => by simp only [scan, Option.some.injEq, Prod.mk.injEq] at h ⊢; simp [← h.2.1, ← h.2.2]
  | .int _ _ :: a, _, _, _, _, _, k, h => scan_deep a k h
  | .char _ _ :: a, _, _, _, _, _, k, h => scan_deep a k h
  | .punct q :: a, e, e', d, d', o, k, h => by
    simp only [scan] at h ⊢
    split at h
    · rename_i h1; rw [ite_eq_left h1, show d + k + 1 + 1 = d + 1 + k + 1 by omega]; exact scan_deep a k h
    rename_i h1; rw [ite_eq_right h1]
    split at h
    · rename_i h2; rw [ite_eq_left h2]
      cases d with
      | zero => cases h
      | succ d => rw [show d + 1 + k = d + k + 1 by omega]; exact scan_deep a k h
    rename_i h2; rw [ite_eq_right h2]
    split at h
    · rename_i h3; rw [ite_eq_left h3]
      cases d with
      | zero => cases h
      | succ d => rw [show d + 1 + k = d + k + 1 by omega]; exact scan_deep a k h
    · rename_i h3; rw [ite_eq_right h3]
      simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨o1, e1, d1, h4, -, rfl, rfl⟩ := h
      have := scan_deep a k h4
      rw [show (if q = "?" then d + k + 1 + 1 else d + k + 1) = (if q = "?" then d + 1 else d) + k + 1 by
        split <;> omega, this]
      simp
  | .kw _ :: _, _, _, _, _, _, _, h => by cases h
  | .ident _ :: _, _, _, _, _, _, _, h => by cases h
  | .float _ :: _, _, _, _, _, _, _, h => by cases h
  | .str _ _ :: _, _, _, _, _, _, _, h => by cases h

/-- What is derived from the nonterminal of level `l`: an operand ends at its
end, and the operators outside parentheses bind as tightly as `l`. -/
def Scans (l : Nat) (ts : List Token) : Prop :=
  ∃ o, scan false 0 ts = some (o, true, 0) ∧ ∀ q ∈ o, l ≤ symLv q

theorem sym_scan (o : IfBin) (e : Bool) (d : Nat) (ts : List Token) : scan e d (.punct o.sym :: ts) =
    (scan false d ts).map fun (x, r) => (if d = 0 ∧ e = true then o.sym :: x else x, r) := by
  have key : ∀ o ∈ allBins, o.sym ≠ "(" ∧ o.sym ≠ ")" ∧ o.sym ≠ ":" ∧ o.sym ≠ "?" := by decide
  obtain ⟨h1, h2, h3, h4⟩ := key o (mem_allBins o)
  simp only [scan]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

theorem unSym_scan (o : IfUn) (ts : List Token) : scan false 0 (.punct o.sym :: ts) = scan false 0 ts := by
  cases o <;>
  · simp only [scan, IfUn.sym]
    simp only [String.reduceEq, ↓reduceIte, Bool.false_eq_true, and_false]
    cases scan false 0 ts <;> rfl

/-- `ta op tb` -/
theorem scan_bin {o : IfBin} {ta tb : List Token} {x y : List String}
    (ha : scan false 0 ta = some (x, true, 0)) (hb : scan false 0 tb = some (y, true, 0)) :
    scan false 0 (ta ++ .punct o.sym :: tb) = some (x ++ o.sym :: y, true, 0) := by
  rw [scan_append, ha]
  simp only [Option.bind_some]
  rw [sym_scan, hb]; rfl

/-- `tc ? ta : tb` -/
theorem scan_cond {tc ta tb : List Token} {x y z : List String}
    (hc : scan false 0 tc = some (x, true, 0)) (ha : scan false 0 ta = some (y, true, 0))
    (hb : scan false 0 tb = some (z, true, 0)) :
    scan false 0 (tc ++ .punct "?" :: ta ++ .punct ":" :: tb) = some (x ++ "?" :: z, true, 0) := by
  rw [List.append_assoc, scan_append, hc]
  simp only [Option.bind_some, List.cons_append, scan]
  simp only [String.reduceEq, ↓reduceIte, and_self]
  rw [scan_append, show (0 + 1) = 0 + 0 + 1 from rfl, scan_deep ta 0 ha]
  simp only [Option.bind_some, scan]
  simp only [String.reduceEq, ↓reduceIte]
  rw [hb]; rfl

theorem derives_scan {t : Tree} {r : MaxTy} (ht : HasTy dm t r) : ∀ {l : Nat}, l < 18 →
    ∀ {ts : List Token}, Derives (.n (lvNT l)) ts t → Scans l ts := by
  have main : ∀ (n : Nat) {t : Tree} {r : MaxTy}, sizeOf t < n → HasTy dm t r → ∀ {l : Nat}, l < 18 →
      ∀ {ts : List Token}, Derives (.n (lvNT l)) ts t → Scans l ts := by
    intro n
    induction n with
    | zero => intro t r h; omega
    | succ n ih =>
      intro t r hn ht l hl ts h
      cases derives_shape hl h ht with
      | chain h1 h2 h3 =>
        obtain ⟨o, h4, h5⟩ := ih (by simp at hn; omega) h3 (by omega) h2
        exact ⟨o, h4, fun q hq => Nat.le_of_succ_le (h5 q hq)⟩
      | @const k h1 h2 h3 =>
        subst h2
        refine ⟨[], ?_, by simp⟩
        rcases h3 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      | paren h1 h2 h3 h4 =>
        subst h2
        obtain ⟨o, h5, -⟩ := ih (by simp at hn; omega) h4 (by omega) h3
        refine ⟨[], ?_, by simp⟩
        simp only [List.cons_append, scan, ↓reduceIte]
        rw [scan_append, show (0 + 1) = 0 + 0 + 1 from rfl, scan_deep _ 0 h5]
        simp [scan]
      | un h1 h2 h3 h4 =>
        subst h2; subst h1
        obtain ⟨o, h5, h6⟩ := ih (by simp at hn; omega) h4 (by omega) h3
        refine ⟨o, by rw [unSym_scan]; exact h5, fun q hq => ?_⟩
        have := h6 q hq
        have := symLv_le q
        omega
      | bin h1 h2 h3 h4 h5 h6 =>
        subst h2
        obtain ⟨x, h7, h8⟩ := ih (by simp at hn; omega) h4 (by omega) h3
        obtain ⟨y, h9, h10⟩ := ih (by simp at hn; omega) h6 (by have := (lv_le ‹IfBin›).1; omega) h5
        refine ⟨_, scan_bin h7 h9, fun q hq => ?_⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact h8 q hq
        · rcases List.mem_cons.1 hq with rfl | hq
          · rw [symLv_sym, h1]; exact Nat.le_refl _
          · exact Nat.le_of_succ_le (h10 q hq)
      | cond h1 h2 h3 h4 h5 h6 h7 h8 =>
        subst h2; subst h1
        obtain ⟨x, h9, h10⟩ := ih (by simp at hn; omega) h4 (by omega) h3
        obtain ⟨y, h11, -⟩ := ih (by simp at hn; omega) h6 (by omega) h5
        obtain ⟨z, h12, h13⟩ := ih (by simp at hn; omega) h8 (by omega) h7
        refine ⟨_, scan_cond h9 h11 h12, fun q hq => ?_⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact Nat.le_of_succ_le (h10 q hq)
        · rcases List.mem_cons.1 hq with rfl | hq
          · decide
          · exact h13 q hq
  intro l hl ts h
  exact main _ (Nat.lt_succ_self _) ht hl h

/-! ## One derivation -/

/-- The first of two splits of the tokens at an operator is not before the
second, if the operators outside parentheses behind it bind more tightly. -/
theorem split_le {o o' : IfBin} {ta tb ta' tb' z : List Token} {l : Nat} (hl : o'.lv = l)
    (ha : Scans l ta) (ha' : Scans l ta') (hb : Scans (l + 1) tb) (h1 : ta' = ta ++ z)
    (h2 : .punct o.sym :: tb = z ++ .punct o'.sym :: tb') : z = [] := by
  cases z with
  | nil => rfl
  | cons k z =>
    exfalso
    simp only [List.cons_append, List.cons.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨x, h3, -⟩ := ha
    obtain ⟨x', h4, -⟩ := ha'
    obtain ⟨y, h5, h6⟩ := hb
    rw [h1, scan_append, h3] at h4
    simp only [Option.bind_some] at h4
    rw [sym_scan] at h4
    rw [scan_append] at h5
    cases h7 : scan false 0 z with
    | none => rw [h7] at h4; cases h4
    | some w =>
      obtain ⟨w, e, d⟩ := w
      rw [h7] at h4 h5
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
      obtain ⟨-, rfl, rfl⟩ := h4
      simp only [Option.bind_some] at h5
      rw [sym_scan] at h5
      simp only [Option.map_map, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq,
        Function.comp_apply, and_self, ↓reduceIte] at h5
      obtain ⟨v, e, d, -, h8, -⟩ := h5
      have := h6 o'.sym (by rw [← h8]; simp)
      rw [symLv_sym] at this; omega

theorem split_unique {o o' : IfBin} {ta tb ta' tb' : List Token} {l : Nat} (hl : o.lv = l) (hl' : o'.lv = l)
    (ha : Scans l ta) (hb : Scans (l + 1) tb) (ha' : Scans l ta') (hb' : Scans (l + 1) tb')
    (h : ta ++ .punct o.sym :: tb = ta' ++ .punct o'.sym :: tb') : ta = ta' ∧ o = o' ∧ tb = tb' := by
  have fin : ∀ {o o' : IfBin} {tb tb' : List Token}, Token.punct o.sym :: tb = .punct o'.sym :: tb' →
      o = o' ∧ tb = tb' := by
    intro o o' tb tb' h
    simp only [List.cons.injEq, Token.punct.injEq] at h
    exact ⟨sym_inj h.1, h.2⟩
  rcases List.append_eq_append_iff.1 h with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · cases split_le hl' ha ha' hb h1 h2
    exact ⟨by simpa using h1.symm, fin h2⟩
  · cases split_le hl ha' ha hb' h1 h2
    obtain ⟨h3, h4⟩ := fin h2
    exact ⟨by simpa using h1, h3.symm, h4.symm⟩

/-- `?` is outside parentheses in no `logical-OR-expression`, and `:` in no
expression. -/
theorem scans_no {l : Nat} {ta z : List Token} {q : String} (h : Scans 0 ta) (h' : Scans l (ta ++ .punct q :: z))
    (hq : q = ":" ∨ q = "?" ∧ 2 < l) : False := by
  obtain ⟨x, h1, -⟩ := h
  obtain ⟨y, h2, h3⟩ := h'
  rw [scan_append, h1] at h2
  simp only [Option.bind_some, scan] at h2
  rcases hq with rfl | ⟨rfl, hl⟩
  · simp only [String.reduceEq, ↓reduceIte, Option.map_none, reduceCtorEq] at h2
  · simp only [String.reduceEq, ↓reduceIte, and_self, Option.map_map, Option.map_eq_some_iff, Prod.exists,
      Prod.mk.injEq, Function.comp_apply] at h2
    obtain ⟨v, e, d, -, h4, -⟩ := h2
    have := h3 "?" (by rw [← h4]; simp)
    have h5 : symLv "?" = 2 := by decide
    omega

theorem scans_split {l : Nat} {ta ta' tb tb' : List Token} {q : String} (h : Scans l ta) (h' : Scans l ta')
    (hq : q = ":" ∨ q = "?" ∧ 2 < l) (he : ta ++ .punct q :: tb = ta' ++ .punct q :: tb') :
    ta = ta' ∧ tb = tb' := by
  have weak : ∀ {ts}, Scans l ts → Scans 0 ts := fun ⟨o, h, _⟩ => ⟨o, h, fun _ _ => Nat.zero_le _⟩
  rcases List.append_eq_append_iff.1 he with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
  · cases z with
    | nil => exact ⟨by simpa using h1.symm, by simpa using h2⟩
    | cons k z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1] at h'
      exact (scans_no (weak h) h' hq).elim
  · cases z with
    | nil => exact ⟨by simpa using h1, by simpa using h2.symm⟩
    | cons k z =>
      simp only [List.cons_append, List.cons.injEq] at h2
      rw [h1, ← h2.1] at h
      exact (scans_no (weak h') h hq).elim

/-- What a `postfix-expression` starts with here. -/
theorem postfix_head {l : Nat} (hl : 15 ≤ l) (hl' : l < 18) {ts : List Token} {t : Tree} {r : MaxTy}
    (h : Derives (.n (lvNT l)) ts t) (ht : HasTy dm t r) :
    ∃ k ts', ts = k :: ts' ∧ ((∃ v i, k = .int v i) ∨ (∃ v i, k = .char v i) ∨ (l < 17 ∧ k = .punct "(")) := by
  cases derives_shape hl' h ht with
  | chain h1 h2 h3 =>
    obtain ⟨k, ts', h4, h5⟩ := postfix_head (by omega) (by omega) h2 h3
    refine ⟨k, ts', h4, ?_⟩
    rcases h5 with h5 | h5 | ⟨-, h5⟩
    · exact .inl h5
    · exact .inr (.inl h5)
    · exact .inr (.inr ⟨h1, h5⟩)
  | const h1 h2 h3 =>
    refine ⟨_, _, h2, ?_⟩
    rcases h3 with h3 | h3
    · exact .inl h3
    · exact .inr (.inl h3)
  | paren h1 h2 => exact ⟨_, _, h2, .inr (.inr ⟨by omega, rfl⟩)⟩
  | un h1 => omega
  | bin h1 => have := (lv_le ‹IfBin›).1; omega
  | cond h1 => omega
termination_by 18 - l

/-- **The grammar gives the tokens one derivation**, of those that have a type. -/
theorem derives_unique {t : Tree} {r : MaxTy} (ht : HasTy dm t r) : ∀ {l : Nat}, l < 18 →
    ∀ {ts : List Token} {t' : Tree} {r' : MaxTy}, Derives (.n (lvNT l)) ts t → Derives (.n (lvNT l)) ts t' →
    HasTy dm t' r' → t = t' := by
  have main : ∀ (n : Nat) {t : Tree} {r : MaxTy}, sizeOf t < n → HasTy dm t r → ∀ {l : Nat}, l < 18 →
      ∀ {ts : List Token} {t' : Tree} {r' : MaxTy}, Derives (.n (lvNT l)) ts t → Derives (.n (lvNT l)) ts t' →
      HasTy dm t' r' → t = t' := by
    intro n
    induction n with
    | zero => intro t r h; omega
    | succ n ih =>
      intro t r hn ht l hl ts t' r' h h' ht'
      -- a chain production, and one that is none
      have hc : ∀ {a b : Tree} {s : MaxTy}, l < 17 → Derives (.n (lvNT (l + 1))) ts a → HasTy dm a s →
          Shape dm l ts b → (∀ c, b ≠ .node (lvNT l) [c]) → False := by
        intro a b s h1 h2 h3 h4 h5
        have h6 := derives_scan h3 (by omega) h2
        cases h4 with
        | chain => exact h5 _ rfl
        | const h7 => omega
        | paren h7 h8 =>
          subst h7
          obtain ⟨k, ts', h9, h10⟩ := postfix_head (by omega) (by omega) h2 h3
          rw [h8] at h9; cases h9
          rcases h10 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, -⟩
          · cases h
          · cases h
          · omega
        | @un o _ _ _ h7 h8 =>
          subst h7
          obtain ⟨k, ts', h9, h10⟩ := postfix_head (by omega) (by omega) h2 h3
          rw [h8] at h9; cases h9
          rcases h10 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, h⟩
          · cases h
          · cases h
          · cases o <;> exact absurd (Token.punct.inj h) (by decide)
        | @bin o _ _ _ _ _ _ h7 h8 h9 h10 h11 h12 =>
          obtain ⟨x, h13, -⟩ := derives_scan h10 (by omega) h9
          obtain ⟨y, h14, -⟩ := derives_scan h12 (by omega) h11
          obtain ⟨w, h15, h16⟩ := h6
          rw [h8, scan_bin h13 h14] at h15
          cases h15
          have := h16 o.sym (by simp)
          rw [symLv_sym] at this; omega
        | cond h7 h8 h9 h10 h11 h12 h13 h14 =>
          obtain ⟨x, h15, -⟩ := derives_scan h10 (by omega) h9
          obtain ⟨y, h16, -⟩ := derives_scan h12 (by omega) h11
          obtain ⟨z, h17, -⟩ := derives_scan h14 (by omega) h13
          obtain ⟨w, h18, h19⟩ := h6
          rw [h8, scan_cond h15 h16 h17] at h18
          cases h18
          have := h19 "?" (by simp)
          have h5 : symLv "?" = 2 := by decide
          omega
      have hs := derives_shape hl h ht
      have hs' := derives_shape hl h' ht'
      have hs0 := hs
      have hs0' := hs'
      cases hs with
      | chain h1 h2 h3 =>
        cases hs' with
        | chain h4 h5 h6 => rw [ih (by simp at hn; omega) h3 (by omega) h2 h5 h6]
        | const h4 => omega
        | paren => exact (hc h1 h2 h3 hs0' (by simp)).elim
        | un => exact (hc h1 h2 h3 hs0' (by simp)).elim
        | bin => exact (hc h1 h2 h3 hs0' (by simp)).elim
        | cond => exact (hc h1 h2 h3 hs0' (by simp)).elim
      | const h1 h2 h3 =>
        cases hs' with
        | chain h4 => omega
        | const h4 h5 h6 => rw [h2] at h5; cases h5; rfl
        | paren h4 => omega
        | un h4 => omega
        | bin h4 => have := (lv_le ‹IfBin›).1; omega
        | cond h4 => omega
      | paren h1 h2 h3 h4 =>
        cases hs' with
        | chain h5 h6 h7 => exact (hc h5 h6 h7 hs0 (by simp)).elim
        | const h5 => omega
        | paren h5 h6 h7 h8 =>
          rw [h2] at h6
          have := (List.append_inj' (List.cons.inj h6).2 rfl).1
          subst this
          rw [ih (by simp at hn; omega) h4 (by omega) h3 h7 h8]
        | un h4 => omega
        | bin h4 => have := (lv_le ‹IfBin›).1; omega
        | cond h4 => omega
      | un h1 h2 h3 h4 =>
        cases hs' with
        | chain h5 h6 h7 => exact (hc h5 h6 h7 hs0 (by simp)).elim
        | const h5 => omega
        | paren h5 => omega
        | un h5 h6 h7 h8 =>
          rw [h2] at h6
          simp only [List.cons.injEq, Token.punct.injEq] at h6
          obtain ⟨h6, rfl⟩ := h6
          cases unSym_inj h6
          rw [ih (by simp at hn; omega) h4 (by omega) h3 h7 h8]
        | bin h4 => have := (lv_le ‹IfBin›).1; omega
        | cond h4 => omega
      | @bin o _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
        have hlv := lv_le o
        cases hs' with
        | chain h5 h6 h7 => exact (hc h5 h6 h7 hs0 (by simp)).elim
        | const h5 => omega
        | paren h5 => omega
        | un h5 => omega
        | bin h7 h8 h9 h10 h11 h12 =>
          rw [h2] at h8
          obtain ⟨rfl, rfl, rfl⟩ := split_unique h1.symm h7.symm (derives_scan h4 hl h3)
            (derives_scan h6 (by omega) h5) (derives_scan h10 hl h9) (derives_scan h12 (by omega) h11) h8
          rw [ih (by simp at hn; omega) h4 hl h3 h9 h10, ih (by simp at hn; omega) h6 (by omega) h5 h11 h12]
        | cond h4 => omega
      | cond h1 h2 h3 h4 h5 h6 h7 h8 =>
        cases hs' with
        | chain h5 h6 h7 => exact (hc h5 h6 h7 hs0 (by simp)).elim
        | const h5 => omega
        | paren h5 => omega
        | un h5 => omega
        | bin h4 => have := (lv_le ‹IfBin›).2; omega
        | cond h9 h10 h11 h12 h13 h14 h15 h16 =>
          rw [h2, List.append_assoc, List.append_assoc] at h10
          obtain ⟨rfl, h17⟩ := scans_split (derives_scan h4 (by omega) h3) (derives_scan h12 (by omega) h11)
            (.inr ⟨rfl, by omega⟩) h10
          obtain ⟨rfl, rfl⟩ := scans_split (derives_scan h6 (by omega) h5) (derives_scan h14 (by omega) h13)
            (.inl rfl) h17
          rw [ih (by simp at hn; omega) h4 (by omega) h3 h11 h12, ih (by simp at hn; omega) h6 (by omega) h5 h13 h14,
            ih (by simp at hn; omega) h8 (by omega) h7 h15 h16]
  intro l hl ts t' r' h h' ht'
  exact main _ (Nat.lt_succ_self _) ht hl h h' ht'

/-- The same for `constant-expression` (§6.6p1). -/
theorem constant_unique {ts : List Token} {t t' : Tree} {r r' : MaxTy}
    (h : Derives (.n .constantExpression) ts t) (h' : Derives (.n .constantExpression) ts t')
    (ht : HasTy dm t r) (ht' : HasTy dm t' r') : t = t' := by
  have key : ∀ {t : Tree} {r : MaxTy}, Derives (.n .constantExpression) ts t → HasTy dm t r →
      ∃ a, t = .node .constantExpression [a] ∧ Derives (.n (lvNT 2)) ts a := by
    intro t r h ht
    cases h with
    | @node _ rhs _ ks hm hk =>
      have : ∀ rhs ∈ prods .constantExpression, rhs = [.n (lvNT 2)] := by decide
      cases this _ hm
      cases hk with
      | cons h1 h2 => cases h2; exact ⟨_, rfl, by simpa using h1⟩
  obtain ⟨a, rfl, h1⟩ := key h ht
  obtain ⟨b, rfl, h2⟩ := key h' ht'
  rw [derives_unique (ty_unit.1 ht) (by decide) h1 h2 (ty_unit.1 ht')]

end safecc.Front.PP
