-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Values

/-!
# The words of a result

The two words of the result of an operator on 64-bit integers, from the
words of its operands: the arithmetic of `loB` and `hiB`. A wide integer
`z` has the words `rep z % 2^32` and `rep z / 2^32`.
-/

namespace safecc.Front.Wide

open safecc.C

theorem pr_inj {x y : Nat} (h : pr x = pr y) : x = y := by
  simp only [pr, HV.l.injEq] at h; omega

/-- The representation of the result of an operator at a wide kind (§6.5.5 to §6.5.12). -/
theorem arith_rep {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {a b z : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : op.isShift = false → DataModel.ilp32.inRange k b)
    (h : DataModel.ilp32.arith op k a b = .ok z) :
    match op with
    | .add => rep z = (rep a + rep b) % 18446744073709551616
    | .sub => rep z = (rep a + 18446744073709551616 - rep b) % 18446744073709551616
    | .band => rep z = rep a &&& rep b
    | .bor => rep z = rep a ||| rep b
    | .bxor => rep z = rep a ^^^ rep b
    | .shl => 0 ≤ b ∧ b < 64 ∧ rep z = rep a * 2 ^ b.toNat % 18446744073709551616
    | .shr => 0 ≤ b ∧ b < 64 ∧ rep z = if DataModel.ilp32.isSigned k then rep (sgn (rep a) / 2 ^ b.toNat)
        else rep a / 2 ^ b.toNat
    | _ => True := by
  have h0 := arith_spec0 hk ha hb h
  have la := rep_lt a
  have lb := rep_lt b
  cases op <;> simp only [DataModel.ArithOp.isShift, ite_true, Bool.false_eq_true, ite_false, opName] at h0 ⊢
  case add | sub | band | bor | bxor =>
    obtain ⟨s, h1, -, -, h2⟩ := h0
    cases h1
    refine pr_inj (h2.symm.trans ?_)
    simp only [binS, pr, words_id]
  case shl =>
    obtain ⟨h3, h4, s, h1, -, -, h2⟩ := h0
    cases h1
    refine ⟨h3, h4, pr_inj (h2.symm.trans ?_)⟩
    simp only [shS, pr, words_id]
  case shr =>
    rcases hk with rfl | rfl
    all_goals
      obtain ⟨h3, h4, s, h1, -, -, h2⟩ := h0
      cases h1
      refine ⟨h3, h4, pr_inj (h2.symm.trans ?_)⟩
      simp only [shS, pr, words_id, DataModel.isSigned, ite_true, Bool.false_eq_true, ite_false]

/-! ## Shifts -/

theorem two_pow_split {c : Nat} (hc : c ≤ 32) : 2 ^ c * 2 ^ (32 - c) = 4294967296 := by
  rw [← Nat.pow_add, Nat.add_sub_cancel' hc]

/-- The high word of `x * 2^c`: the bits that leave the low word go there. -/
theorem shl_hi {l h c : Nat} (hl : l < 4294967296) (hc : c < 32) :
    (l + 4294967296 * h) * 2 ^ c % 18446744073709551616 / 4294967296 =
      (h * 2 ^ c % 4294967296) ||| (l / 2 ^ (32 - c)) := by
  have hPQ := two_pow_split (Nat.le_of_lt hc)
  have hP : 0 < 2 ^ c := Nat.two_pow_pos c
  have hQ : 0 < 2 ^ (32 - c) := Nat.two_pow_pos _
  have e1 : h * 2 ^ c % 4294967296 = 2 ^ c * (h % 2 ^ (32 - c)) := by
    rw [← hPQ, Nat.mul_comm h, Nat.mul_mod_mul_left]
  have e2 : l / 2 ^ (32 - c) < 2 ^ c := by rw [Nat.div_lt_iff_lt_mul hQ, hPQ]; exact hl
  rw [e1, ← Nat.two_pow_add_eq_or_of_lt e2, ← e1]
  have e3 : l * 2 ^ c / 4294967296 = l / 2 ^ (32 - c) := by
    rw [← hPQ, Nat.mul_comm l, Nat.mul_div_mul_left _ _ hP]
  rw [← e3, Nat.add_mul, Nat.mul_assoc]
  generalize l * 2 ^ c = u at e3 e2 ⊢
  have e4 : h * 2 ^ c % 4294967296 + u / 4294967296 < 4294967296 := by
    rw [e3, e1]
    have e5 : h % 2 ^ (32 - c) + 1 ≤ 2 ^ (32 - c) := Nat.mod_lt _ hQ
    have e6 := Nat.mul_le_mul_left (2 ^ c) e5
    rw [hPQ, Nat.mul_add] at e6
    omega
  generalize h * 2 ^ c = w at e4 ⊢
  omega

theorem shl_lo {l h c : Nat} : (l + 4294967296 * h) * 2 ^ c % 18446744073709551616 % 4294967296 =
    l * 2 ^ c % 4294967296 := by
  rw [Nat.add_mul, Nat.mul_assoc]
  generalize l * 2 ^ c = u
  generalize h * 2 ^ c = w
  omega

/-- By 32 or more, the low word goes to the high one. -/
theorem shl_big {l h c : Nat} (hc : 32 ≤ c) : (l + 4294967296 * h) * 2 ^ c % 18446744073709551616 =
    4294967296 * (l * 2 ^ (c - 32) % 4294967296) := by
  have e : 2 ^ c = 4294967296 * 2 ^ (c - 32) := by
    rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.add_mul, Nat.mul_left_comm l, Nat.mul_assoc 4294967296 h, Nat.mul_left_comm h]
  generalize l * 2 ^ (c - 32) = u
  generalize h * 2 ^ (c - 32) = w
  omega

/-- The value of the high word `h`, signed with `sg`. -/
def hiV (sg : Bool) (h : Nat) : Int := if sg then Int.bmod h 4294967296 else h

/-- The word that `shrW` gives. -/
def shrN (sg : Bool) (h c : Nat) : Nat := (hiV sg h / 2 ^ c % 4294967296).toNat

theorem hiV_mod (sg : Bool) (h : Nat) : hiV sg h % 4294967296 = (h : Int) % 4294967296 := by
  unfold hiV; split
  · exact Int.bmod_emod
  · rfl

theorem rep_words {sg : Bool} {l h : Nat} (hl : l < 4294967296) (hh : h < 4294967296) :
    (if sg then sgn (l + 4294967296 * h) else ((l + 4294967296 * h : Nat) : Int)) = l + 4294967296 * hiV sg h := by
  cases sg with
  | false => simp [hiV]
  | true =>
    simp only [ite_true, hiV, sgn]
    rw [Int.bmod_def]
    split <;> split <;> omega

theorem int_shr {l : Int} {h : Int} {c : Nat} (hc : c ≤ 32) :
    (l + 4294967296 * h) / 2 ^ c = l / 2 ^ c + 2 ^ (32 - c) * h := by
  have hPQ : (2 : Int) ^ c * 2 ^ (32 - c) = 4294967296 := by
    have := congrArg (fun n : Nat => (n : Int)) (two_pow_split hc)
    simpa using this
  have hP : (2 : Int) ^ c ≠ 0 := by have : (0 : Int) < 2 ^ c := Int.pow_pos (by decide); omega
  rw [← hPQ, Int.mul_assoc, Int.add_mul_ediv_left _ _ hP]

theorem hiV_range {sg : Bool} {h : Nat} (hh : h < 4294967296) :
    (if sg then -2147483648 ≤ hiV sg h ∧ hiV sg h < 2147483648 else 0 ≤ hiV sg h ∧ hiV sg h < 4294967296) := by
  cases sg with
  | false => simp only [hiV, Bool.false_eq_true, ite_false]; omega
  | true => simp only [hiV, ite_true]; rw [Int.bmod_def]; split <;> omega

/-- A shift to the right by less than 32. -/
theorem shrN_small {sg : Bool} {l h c : Nat} (hl : l < 4294967296) (hc : c < 32) :
    rep ((l + 4294967296 * hiV sg h) / 2 ^ c) % 4294967296 = (l / 2 ^ c) ||| (h * 2 ^ (32 - c) % 4294967296) ∧
      rep ((l + 4294967296 * hiV sg h) / 2 ^ c) / 4294967296 = shrN sg h c := by
  have hPQ := two_pow_split (Nat.le_of_lt hc)
  have hP : 0 < 2 ^ c := Nat.two_pow_pos c
  have hQ : 0 < 2 ^ (32 - c) := Nat.two_pow_pos _
  have e1 : h * 2 ^ (32 - c) % 4294967296 = 2 ^ (32 - c) * (h % 2 ^ c) := by
    rw [← hPQ, Nat.mul_comm h, Nat.mul_comm (2 ^ c), Nat.mul_mod_mul_left]
  have e2 : l / 2 ^ c < 2 ^ (32 - c) := by rw [Nat.div_lt_iff_lt_mul hP, Nat.mul_comm, hPQ]; exact hl
  have e3 : ((l / 2 ^ c : Nat) : Int) = (l : Int) / 2 ^ c := by simp
  constructor
  · rw [Nat.or_comm, e1, ← Nat.two_pow_add_eq_or_of_lt e2, ← e1, int_shr (Nat.le_of_lt hc), ← e3]
    have e4 : (2 ^ (32 - c) * hiV sg h) % 4294967296 = ((h * 2 ^ (32 - c) % 4294967296 : Nat) : Int) := by
      rw [Int.mul_emod, hiV_mod, ← Int.mul_emod, Int.mul_comm]; simp
    have e5 : h * 2 ^ (32 - c) % 4294967296 + l / 2 ^ c < 4294967296 := by
      have e5 : h % 2 ^ c + 1 ≤ 2 ^ c := Nat.mod_lt _ hP
      have e6 := Nat.mul_le_mul_left (2 ^ (32 - c)) e5
      rw [Nat.mul_comm _ (2 ^ c), hPQ, Nat.mul_add] at e6
      omega
    generalize (2 : Int) ^ (32 - c) * hiV sg h = u at e4 ⊢
    generalize h * 2 ^ (32 - c) = w at e4 e5 ⊢
    generalize l / 2 ^ c = t at e5 ⊢
    unfold rep; omega
  · have e6 : (l + 4294967296 * hiV sg h) / 2 ^ c / 4294967296 = hiV sg h / 2 ^ c := by
      rw [Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide)), Int.mul_comm (2 ^ c),
        ← Int.ediv_ediv_of_nonneg (by decide)]
      congr 1; omega
    unfold shrN
    rw [← e6]
    generalize (l + 4294967296 * hiV sg h) / 2 ^ c = u
    unfold rep; omega

/-- A shift to the right by 32 or more. -/
theorem shrN_big {sg : Bool} {l h c : Nat} (hl : l < 4294967296) (hh : h < 4294967296) (hc : 32 ≤ c) :
    rep ((l + 4294967296 * hiV sg h) / 2 ^ c) % 4294967296 = shrN sg h (c - 32) ∧
      rep ((l + 4294967296 * hiV sg h) / 2 ^ c) / 4294967296 = if sg then shrN sg h 31 else 0 := by
  have e : (2 : Int) ^ c = 4294967296 * 2 ^ (c - 32) := by
    rw [show (4294967296 : Int) = 2 ^ 32 from rfl, ← Int.pow_add]; congr 1; omega
  have e1 : (l + 4294967296 * hiV sg h) / 2 ^ c = hiV sg h / 2 ^ (c - 32) := by
    rw [e, ← Int.ediv_ediv_of_nonneg (by decide)]; congr 1; omega
  have hr := hiV_range (sg := sg) hh
  have hP : (0 : Int) < 2 ^ (c - 32) := Int.pow_pos (by decide)
  rw [e1]
  refine ⟨by unfold rep shrN; omega, ?_⟩
  cases sg with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hr ⊢
    have h1 := Int.ediv_nonneg hr.1 (Int.le_of_lt hP)
    have h2 := Int.ediv_le_self (2 ^ (c - 32)) hr.1
    unfold rep; omega
  | true =>
    simp only [ite_true] at hr ⊢
    unfold shrN
    generalize hiV true h = x at hr ⊢
    have h31 : (2 : Int) ^ 31 = 2147483648 := rfl
    rw [h31]
    by_cases h0 : 0 ≤ x
    · have h1 := Int.ediv_nonneg h0 (Int.le_of_lt hP)
      have h2 := Int.ediv_le_self (2 ^ (c - 32)) h0
      generalize x / 2 ^ (c - 32) = u at h1 h2 ⊢
      unfold rep; omega
    · have h1 : x / 2 ^ (c - 32) < 0 := Int.ediv_neg_of_neg_of_pos (by omega) hP
      have h2 : -2147483648 ≤ x / 2 ^ (c - 32) := by
        rw [Int.le_ediv_iff_mul_le hP]
        generalize (2 : Int) ^ (c - 32) = P at hP ⊢
        omega
      generalize x / 2 ^ (c - 32) = u at h1 h2 ⊢
      unfold rep; omega

end safecc.Front.Wide
