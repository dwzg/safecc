-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Ieee

/-!
# Rounding depends on little of a number

`Ieee.round` rounds `±m × 2^e` to nearest, ties to even (IEC 60559, clause
4.3.1; C17 §F.9), where `m` may have any number of digits. The functions
that compute at run time (`safecc.Front.Elab.Fp.helpers`) have 64 bits:
they keep the leading digits of a result and one last digit, the *sticky*
digit, that says whether anything other than zero was cut off below it.
That this is enough is `round_jam`: a number may be replaced by the one
`jam` gives, provided at least two digits more than the precision remain,
since then the last digit lies below the one that decides a tie. It is
the usual argument for a guard, a round and a sticky digit (Goldberg 1991;
Muller et al., Handbook of Floating-Point Arithmetic).

`jamQ` does the same for a quotient of integers, and `round_jamQ` is what
the model of a division (`Ieee.div`) and the function have in common.

## Plan of `safecc/Front/Fp`

* `Round` (this file): the arithmetic of rounding, for any format.
* `Arith`: what the steps of the functions compute, as facts on natural
  numbers and integers, against the model `safecc.C.Ieee`.
* `Helpers`: the functions as terms of the core language: what
  `elabProgram` links. `safecc_tests/FpHelpers.lean` compares them with
  what the elaborator gives for the C text of `Elab.Fp.helpers`.
* `Vc`: verification conditions for the part of the core language that
  the functions use, sound for the interpreter `safecc.C.Interp`.
* `Code`: the conditions proved for each function.
* `Correct`: the theorem about calls of the functions in a program.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-! ## Powers of two -/

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-- The position of the leading digit, from bounds. -/
theorem log2_eq {m k : Nat} (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) : m.log2 = k := by
  have h0 : m ≠ 0 := by have := two_pow_pos k; omega
  exact (Nat.log2_eq_iff h0).2 ⟨h1, h2⟩

theorem log2_bounds {m : Nat} (h : m ≠ 0) : 2 ^ m.log2 ≤ m ∧ m < 2 ^ (m.log2 + 1) :=
  (Nat.log2_eq_iff h).1 rfl

theorem log2_shift {m d : Nat} (h : m / 2 ^ d ≠ 0) : m.log2 = (m / 2 ^ d).log2 + d := by
  obtain ⟨h1, h2⟩ := log2_bounds h
  have hd := two_pow_pos d
  apply log2_eq
  · rw [Nat.pow_add]; exact (Nat.le_div_iff_mul_le hd).1 h1
  · rw [Nat.add_right_comm, Nat.pow_add]; exact (Nat.div_lt_iff_lt_mul hd).1 h2

/-! ## The number with a sticky last digit -/

/-- `m / 2^d` cut to an integer, with its last digit set if anything other
than zero was cut off. -/
def jam (m d : Nat) : Nat := m / 2 ^ d + if m % 2 ^ d ≠ 0 ∧ m / 2 ^ d % 2 = 0 then 1 else 0

theorem or_one (a : Nat) : a ||| 1 = a + (1 - a % 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · have : a = 2 * (a / 2) := by omega
    rw [h, this, Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i => simp [Nat.testBit_succ, show (2 * (a / 2) + 1) / 2 = a / 2 by omega]
  · rw [h]
    rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero, h]
    | succ i => simp [Nat.testBit_succ]

/-- `jam` as a program computes it. -/
theorem jam_or (m d : Nat) : m / 2 ^ d ||| (if m % 2 ^ d ≠ 0 then 1 else 0) = jam m d := by
  unfold jam
  split
  · rw [or_one]; split <;> omega
  · simp_all

theorem jam_exact {m d : Nat} (h : m % 2 ^ d = 0) : jam m d = m / 2 ^ d := by simp [jam, h]

theorem jam_zero (m : Nat) : jam m 0 = m := by simp [jam, Nat.mod_one]

theorem jam_mul (m d : Nat) : jam (m * 2 ^ d) d = m := by
  rw [jam_exact (Nat.mul_mod_left ..), Nat.mul_div_cancel _ (two_pow_pos d)]

theorem jam_div2 (m d : Nat) : jam m d / 2 = m / 2 ^ d / 2 := by unfold jam; split <;> omega

theorem jam_ne_zero {m d : Nat} (h : m ≠ 0) : jam m d ≠ 0 := by
  unfold jam
  split
  · omega
  · rename_i hc
    intro h0
    have := Nat.div_add_mod m (2 ^ d)
    have hq : m / 2 ^ d = 0 := by omega
    rw [hq] at this hc
    simp at this hc
    omega

/-- The sticky digit does not move the leading one. -/
theorem jam_log2 {m d : Nat} (h : m / 2 ^ d ≠ 0) : (jam m d).log2 = (m / 2 ^ d).log2 := by
  obtain ⟨h1, h2⟩ := log2_bounds h
  have : m / 2 ^ d ≤ jam m d := by unfold jam; omega
  apply log2_eq (by omega)
  unfold jam
  split
  · rename_i hc
    rw [Nat.pow_succ] at h2 ⊢
    omega
  · omega

/-! ## Rounding an integer -/

/-- `m / 2^d` rounded to the nearest integer, ties to even (`d > 0`). -/
def rne (m d : Nat) : Nat :=
  if m % 2 ^ d > 2 ^ (d - 1) ∨ (m % 2 ^ d = 2 ^ (d - 1) ∧ m / 2 ^ d % 2 = 1) then m / 2 ^ d + 1
  else m / 2 ^ d

/-- Rounding does not see what `jam` cuts off, if the sticky digit is not
the one that decides a tie. -/
theorem rne_jam {m d k : Nat} (hk : 1 ≤ k) (h : m % 2 ^ d = 0 ∨ 2 ≤ k) :
    rne m (d + k) = rne (jam m d) k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hd := two_pow_pos d
  have hj := two_pow_pos j
  -- the digits of `m`: `y`, then `z` of `j + 1` digits, then `r` of `d` digits
  generalize hx : m / 2 ^ d = x
  generalize hr : m % 2 ^ d = r
  have hrl : r < 2 ^ d := hr ▸ Nat.mod_lt _ hd
  have hK : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  have e1 : m / 2 ^ (d + (j + 1)) = x / 2 ^ (j + 1) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hx]
  have e2 : m % 2 ^ (d + (j + 1)) = r + 2 ^ d * (x % 2 ^ (j + 1)) := by
    rw [Nat.pow_add, Nat.mod_mul, hr, hx]
  have e3 : 2 ^ (d + (j + 1) - 1) = 2 ^ d * 2 ^ j := by
    rw [show d + (j + 1) - 1 = d + j by omega, Nat.pow_add]
  have hzl : x % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (two_pow_pos _)
  have hz2 : x % 2 ^ (j + 1) % 2 = x % 2 := Nat.mod_mod_of_dvd _ ⟨2 ^ j, hK⟩
  have hxe := Nat.div_add_mod x (2 ^ (j + 1))
  unfold rne
  rw [e1, e2, e3]
  unfold jam
  rw [hx, hr]
  generalize hy : x / 2 ^ (j + 1) = y at *
  generalize hz : x % 2 ^ (j + 1) = z at *
  rw [show j + 1 - 1 = j by omega]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, Nat.add_zero, Nat.zero_add, hy, hz]
    have a1 : 2 ^ d * z > 2 ^ d * 2 ^ j ↔ z > 2 ^ j := Nat.mul_lt_mul_left hd
    have a2 : 2 ^ d * z = 2 ^ d * 2 ^ j ↔ z = 2 ^ j := Nat.mul_right_inj (by omega)
    simp only [a1, a2]
  · have hj1 : 2 ≤ j + 1 := by rcases h with h | h <;> omega
    have hje : 2 ^ j % 2 = 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Nat.pow_succ]; omega
    -- the number with the sticky digit has the same high digits
    have hq : ∀ δ, z + δ < 2 ^ (j + 1) →
        (x + δ) / 2 ^ (j + 1) = y ∧ (x + δ) % 2 ^ (j + 1) = z + δ := by
      intro δ hδ
      have : x + δ = z + δ + 2 ^ (j + 1) * y := by omega
      rw [this, Nat.add_mul_div_left _ _ (two_pow_pos _), Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt hδ, Nat.mod_eq_of_lt hδ]
      simp
    have hgt : r + 2 ^ d * z > 2 ^ d * 2 ^ j ↔ 2 ^ j ≤ z := by
      constructor
      · intro hc
        apply Nat.le_of_lt_succ
        have : 2 ^ d * 2 ^ j < 2 ^ d * (z + 1) := by rw [Nat.mul_add]; omega
        exact (Nat.mul_lt_mul_left hd).1 this
      · intro hc
        have := Nat.mul_le_mul_left (2 ^ d) hc
        omega
    have hne : r + 2 ^ d * z ≠ 2 ^ d * 2 ^ j := by
      intro hc
      have := congrArg (· % 2 ^ d) hc
      simp only [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at this
      rw [Nat.mod_eq_of_lt hrl] at this
      exact hr0 this
    by_cases hx2 : x % 2 = 0
    · obtain ⟨h1, h2⟩ := hq 1 (by omega)
      simp only [ne_eq, hr0, not_false_eq_true, hx2, and_self, ite_true, h1, h2, hgt, hne,
        false_and, or_false]
      have : z + 1 > 2 ^ j ↔ 2 ^ j ≤ z := by omega
      have h3 : z + 1 ≠ 2 ^ j := by omega
      simp [this, h3]
    · obtain ⟨h1, h2⟩ := hq 0 (by omega)
      simp only [Nat.add_zero] at h1 h2
      simp only [hx2, and_false, ite_false, Nat.add_zero, h1, h2, hgt, hne, false_and, or_false]
      have : z > 2 ^ j ↔ 2 ^ j ≤ z := by omega
      have h3 : z ≠ 2 ^ j := by omega
      simp [this, h3]

/-! ## Rounding to a format -/

/-- The exponent of the last digit of `m × 2^e` rounded, plus the digits of
the fraction. -/
def topOf (f : Format) (m : Nat) (e : Int) : Int := max (e + m.log2) f.emin

/-- The digits of `m × 2^e` that are kept, rounded, if the last one has the
exponent `q`. -/
def mantOf (m : Nat) (e q : Int) : Nat :=
  if e ≥ q then m * 2 ^ (e - q).toNat else rne m (q - e).toNat

/-- The encoding of the digits `mant` with the last one at `top - mbits`. -/
def packOf (f : Format) (neg : Bool) (top : Int) (mant : Nat) : Nat :=
  if (top + f.bias - 1).toNat * 2 ^ f.mbits + mant ≥ f.emask * 2 ^ f.mbits then f.inf neg
  else f.sign neg + ((top + f.bias - 1).toNat * 2 ^ f.mbits + mant)

theorem round_zero (f : Format) (neg : Bool) (e : Int) : round f neg 0 e = f.zero neg := by
  simp [round]

theorem round_eq (f : Format) (neg : Bool) {m : Nat} (hm : m ≠ 0) (e : Int) :
    round f neg m e = packOf f neg (topOf f m e) (mantOf m e (topOf f m e - f.mbits)) := by
  unfold round packOf mantOf rne topOf
  simp [hm]

theorem round_sticky (f : Format) (neg : Bool) (m : Nat) (e : Int) (s : Bool) :
    round f neg m e s = if s then round f neg (2 * m + 1) (e - 1) else round f neg m e := by
  cases s <;> simp [round]

/-- **Rounding needs only the leading digits and a sticky one**: those cut
off may be anything if two digits more than the precision are left. -/
theorem round_jam (f : Format) (neg : Bool) {m d : Nat} (e : Int)
    (h : m % 2 ^ d = 0 ∨ 2 ^ (f.mbits + 2) ≤ m / 2 ^ d) :
    round f neg m e = round f neg (jam m d) (e + d) := by
  by_cases hm : m = 0
  · subst hm; simp [jam, round_zero]
  have hx : m / 2 ^ d ≠ 0 := by
    rcases h with h | h
    · have := Nat.div_add_mod m (2 ^ d)
      intro h0; rw [h0, h] at this; simp at this; exact hm this.symm
    · have := two_pow_pos (f.mbits + 2); omega
  have hl := log2_shift hx
  have hl' := jam_log2 hx
  rw [round_eq f neg hm, round_eq f neg (jam_ne_zero hm)]
  have ht : topOf f (jam m d) (e + d) = topOf f m e := by
    unfold topOf; rw [hl, hl']; congr 1; omega
  rw [ht]
  congr 1
  generalize hq : topOf f m e - f.mbits = q
  have hex : m % 2 ^ d = 0 → m = m / 2 ^ d * 2 ^ d := fun h => by
    have := Nat.div_add_mod m (2 ^ d); rw [h, Nat.mul_comm] at this; omega
  unfold mantOf
  by_cases h1 : e + d ≥ q
  · -- no digit is cut off by rounding, so none was by `jam`
    have hr : m % 2 ^ d = 0 := by
      rcases h with h | h
      · exact h
      · exfalso
        have : f.mbits + 2 ≤ (m / 2 ^ d).log2 := (Nat.le_log2 hx).2 h
        have : e + m.log2 ≤ topOf f m e := by unfold topOf; omega
        omega
    rw [ite_eq_left h1, jam_exact hr]
    by_cases h2 : e ≥ q
    · rw [ite_eq_left h2]
      conv => lhs; rw [hex hr]
      rw [Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    · rw [ite_eq_right h2]
      obtain ⟨k, hk⟩ : ∃ k, d = (q - e).toNat + k := ⟨d - (q - e).toNat, by omega⟩
      have hm' : m = m / 2 ^ d * 2 ^ k * 2 ^ (q - e).toNat := by
        conv => lhs; rw [hex hr]
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have hp := two_pow_pos (q - e).toNat
      have a1 : m % 2 ^ (q - e).toNat = 0 := by rw [hm']; exact Nat.mul_mod_left _ _
      have a2 : m / 2 ^ (q - e).toNat = m / 2 ^ d * 2 ^ k := by
        conv => lhs; rw [hm']
        exact Nat.mul_div_cancel _ hp
      have hh := two_pow_pos ((q - e).toNat - 1)
      unfold rne
      rw [a1, a2, ite_eq_right (by omega)]
      congr 2; omega
  · rw [ite_eq_right h1, ite_eq_right (by omega)]
    have : (q - e).toNat = d + (q - (e + d)).toNat := by omega
    rw [this]
    apply rne_jam (by omega)
    rcases h with h | h
    · exact .inl h
    · right
      have : f.mbits + 2 ≤ (m / 2 ^ d).log2 := (Nat.le_log2 hx).2 h
      have : e + m.log2 ≤ topOf f m e := by unfold topOf; omega
      omega

/-- The same number, written with `d` digits more. -/
theorem round_scale (f : Format) (neg : Bool) (m d : Nat) (e : Int) :
    round f neg (m * 2 ^ d) (e - d) = round f neg m e := by
  rw [round_jam f neg (d := d) _ (.inl (Nat.mul_mod_left ..)), jam_mul]
  congr 1; omega

/-! ## Quotients -/

/-- `2 a / b` cut to an integer, the last digit saying whether `a / b` was
cut (it is 0 before): a quotient with a sticky digit. -/
def jamQ (a b : Nat) : Nat := 2 * (a / b) + if a % b ≠ 0 then 1 else 0

theorem jamQ_scale (a b k : Nat) : jamQ (a * 2 ^ k) (b * 2 ^ k) = jamQ a b := by
  have hk := two_pow_pos k
  unfold jamQ
  rw [Nat.mul_div_mul_right _ _ hk, Nat.mul_mod_mul_right]
  have : a % b * 2 ^ k ≠ 0 ↔ a % b ≠ 0 := by
    rw [Ne, Nat.mul_eq_zero]; omega
  simp only [this]

/-- A quotient with `d` digits more, cut to those it had before, is the
quotient. -/
theorem jam_jamQ (a : Nat) {b : Nat} (hb : 0 < b) (d : Nat) :
    jam (jamQ (a * 2 ^ d) b) d = jamQ a b := by
  cases d with
  | zero => simp [jam_zero]
  | succ d =>
    have hd := two_pow_pos d
    have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    generalize hq : a / b = q
    generalize hr : a % b = r
    have hrl : r < b := hr ▸ Nat.mod_lt _ hb
    have ha : a = b * q + r := by have := Nat.div_add_mod a b; rw [hq, hr] at this; exact this.symm
    -- the quotient with more digits: those of `q`, then those of `r / b`
    have e1 : a * 2 ^ (d + 1) = r * 2 ^ (d + 1) + b * (q * 2 ^ (d + 1)) := by
      rw [ha, Nat.add_mul, Nat.mul_assoc]; omega
    have e2 : a * 2 ^ (d + 1) / b = r * 2 ^ (d + 1) / b + q * 2 ^ (d + 1) := by
      rw [e1, Nat.add_mul_div_left _ _ hb]
    have e3 : a * 2 ^ (d + 1) % b = r * 2 ^ (d + 1) % b := by
      rw [e1, Nat.add_mul_mod_self_left]
    generalize hy : r * 2 ^ (d + 1) / b = y at *
    generalize hs : r * 2 ^ (d + 1) % b = s at *
    have hyl : y < 2 ^ (d + 1) := by
      rw [← hy]; apply (Nat.div_lt_iff_lt_mul hb).2
      rw [Nat.mul_comm (2 ^ (d + 1))]; exact Nat.mul_lt_mul_of_pos_right hrl (two_pow_pos _)
    have hys := Nat.div_add_mod (r * 2 ^ (d + 1)) b
    rw [hy, hs] at hys
    -- nothing is left exactly if `r = 0`
    have h0 : (y = 0 ∧ s = 0) ↔ r = 0 := by
      constructor
      · rintro ⟨rfl, rfl⟩
        have : r * 2 ^ (d + 1) = 0 := by omega
        rcases Nat.mul_eq_zero.1 this with h | h
        · exact h
        · have := two_pow_pos (d + 1); omega
      · rintro rfl
        simp at hy hs
        exact ⟨hy.symm, hs.symm⟩
    unfold jamQ
    rw [e2, e3, hq, hr]
    generalize hδ : (if s ≠ 0 then 1 else 0) = δ
    have hδ' : δ = 0 ↔ s = 0 := by subst hδ; split <;> simp_all
    have hδ1 : δ ≤ 1 := by subst hδ; split <;> omega
    have e4 : 2 * (y + q * 2 ^ (d + 1)) + δ = 2 * y + δ + 2 ^ (d + 1) * (2 * q) := by
      have : q * 2 ^ (d + 1) = 2 ^ (d + 1) * q := Nat.mul_comm ..
      rw [this, Nat.mul_left_comm (2 ^ (d + 1)) 2 q]; omega
    rw [e4]
    unfold jam
    rw [Nat.add_mul_div_left _ _ (two_pow_pos _), Nat.add_mul_mod_self_left]
    -- the digits of `r / b` that remain are at most one, and it is cut
    by_cases hge : 2 * y + δ < 2 ^ (d + 1)
    · rw [Nat.div_eq_of_lt hge, Nat.mod_eq_of_lt hge]
      by_cases hr0 : r = 0
      · obtain ⟨rfl, rfl⟩ := h0.2 hr0
        have : δ = 0 := hδ'.2 rfl
        simp [this, hr0]
      · have : 2 * y + δ ≠ 0 := by
          intro h; apply hr0; apply h0.1
          exact ⟨by omega, hδ'.1 (by omega)⟩
        rw [ite_eq_left (by omega), ite_eq_left hr0]; omega
    · have e5 : (2 * y + δ) / 2 ^ (d + 1) = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      have hr0 : r ≠ 0 := by
        intro h; obtain ⟨rfl, rfl⟩ := h0.2 h
        have : δ = 0 := hδ'.2 rfl
        omega
      rw [e5]
      have : ¬ ((1 + 2 * q) % 2 = 0) := by omega
      rw [ite_eq_right (by omega), ite_eq_left hr0]; omega

/-- A quotient may be rounded from any number of digits that is enough:
two more than the precision, before the sticky one. -/
theorem round_jamQ (f : Format) (neg : Bool) (a : Nat) {b : Nat} (hb : 0 < b) (e : Int) (d : Nat)
    (h : 2 ^ (f.mbits + 2) ≤ jamQ a b) :
    round f neg (jamQ (a * 2 ^ d) b) (e - d) = round f neg (jamQ a b) e := by
  have hj := jam_jamQ a hb d
  by_cases hx : jamQ (a * 2 ^ d) b % 2 ^ d = 0
  · rw [round_jam f neg (d := d) _ (.inl hx), hj]; congr 1; omega
  · have h2 : 2 ^ (f.mbits + 2) ≤ jamQ (a * 2 ^ d) b / 2 ^ d := by
      rw [← hj] at h
      unfold jam at h
      split at h
      · have : 2 ^ (f.mbits + 2) = 2 * 2 ^ (f.mbits + 1) := by
          rw [show f.mbits + 2 = f.mbits + 1 + 1 by omega, Nat.pow_succ]; omega
        omega
      · omega
    rw [round_jam f neg (d := d) _ (.inr h2), hj]; congr 1; omega

/-- The model's rounding of a quotient. -/
theorem round_quot (f : Format) (neg : Bool) (a b : Nat) (e : Int) :
    round f neg (a / b) e (a % b != 0) = round f neg (jamQ a b) (e - 1) := by
  rw [round_sticky]
  unfold jamQ
  by_cases h : a % b = 0
  · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
      Nat.add_zero]
    have := round_scale f neg (a / b) 1 e
    rw [Nat.pow_one, Nat.mul_comm] at this
    exact this.symm
  · simp [h]

end safecc.Front.Fp
