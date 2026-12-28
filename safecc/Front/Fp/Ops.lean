-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Arith

/-!
# Addition, multiplication, division, comparison and conversion to integers

What the functions compute for each operation, in natural numbers and
integers, against `safecc.C.Ieee`: `addR_eq`, `mul_jam`, `div_eq`,
`cmpR_eq` and `tointR_eq`.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-! ## Encodings and magnitudes -/

/-- An encoding without its sign. -/
def magF (f : Format) (b : Nat) : Nat := b % 2 ^ (f.mbits + f.ebits)

theorem magF_eq (f : Format) (b : Nat) : magF f b = expF f b * 2 ^ f.mbits + fracF f b := by
  unfold magF expF fracF
  rw [Nat.pow_add, Nat.mod_mul, Nat.mul_comm]; omega

theorem fracF_lt (f : Format) (b : Nat) : fracF f b < 2 ^ f.mbits := Nat.mod_lt _ (two_pow_pos _)

/-- The order of magnitudes is that of the fields. -/
theorem mag_lt {K E1 F1 E2 F2 : Nat} (h1 : F1 < K) (h2 : F2 < K) :
    E1 * K + F1 < E2 * K + F2 ↔ E1 < E2 ∨ (E1 = E2 ∧ F1 < F2) := by
  rcases Nat.lt_trichotomy E1 E2 with h | h | h
  · have := Nat.mul_le_mul_right K (show E1 + 1 ≤ E2 from h)
    rw [Nat.add_mul] at this; omega
  · subst h; omega
  · have := Nat.mul_le_mul_right K (show E2 + 1 ≤ E1 from h)
    rw [Nat.add_mul] at this; omega

theorem cls_mag {f : Format} (hf : Shape f) (b : Nat) :
    (clsF f b = 2 ↔ f.emask * 2 ^ f.mbits < magF f b) ∧
    (clsF f b = 1 ↔ magF f b = f.emask * 2 ^ f.mbits) ∧ clsF f b ≤ 2 := by
  have h1 := fracF_lt f b
  have h2 := expF_le hf b
  have h3 := @mag_lt (2 ^ f.mbits) f.emask 0 (expF f b) (fracF f b) (two_pow_pos _) h1
  have h4 := @mag_lt (2 ^ f.mbits) (expF f b) (fracF f b) f.emask 0 h1 (two_pow_pos _)
  rw [← magF_eq] at h3 h4
  unfold clsF
  split
  · rename_i he
    rw [magF_eq, he] at *
    split <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> omega

/-- An encoding is its sign and its magnitude. -/
theorem enc_eq {f : Format} (hf : Shape f) {b : Nat} (hb : b < 2 ^ f.width) :
    b = f.sign (signF f b == 1) + magF f b := by
  rw [← sign_eq hf (signF_lt f b)]
  have h := Nat.div_add_mod b (2 ^ (f.mbits + f.ebits))
  have : b / 2 ^ (f.mbits + f.ebits) < 2 := by
    apply Nat.div_lt_of_lt_mul
    rw [hf.width, Nat.pow_succ] at hb; exact hb
  unfold signF magF
  rw [Nat.mod_eq_of_lt this, Nat.mul_comm]
  exact h.symm

theorem inf_enc {f : Format} (hf : Shape f) {b : Nat} (hb : b < 2 ^ f.width) (h : clsF f b = 1) :
    f.inf (signF f b == 1) = b := by
  have h1 := enc_eq hf hb
  rw [(cls_mag hf b).2.1.1 h] at h1
  exact h1.symm

/-! ## Addition (§6.5.6) -/

/-- The sum of two finite numbers, by the model. -/
def addFin (f : Format) (s : Bool) (m : Nat) (e : Int) (t : Bool) (n : Nat) (k : Int) : Nat :=
  let lo := min e k
  let z := signed s (m * 2 ^ (e - lo).toNat) + signed t (n * 2 ^ (k - lo).toNat)
  if z == 0 then f.zero (s && t) else round f (z < 0) z.natAbs lo

theorem addFin_comm (f : Format) (s : Bool) (m : Nat) (e : Int) (t : Bool) (n : Nat) (k : Int) :
    addFin f s m e t n k = addFin f t n k s m e := by
  unfold addFin
  simp only [Int.min_comm k e, Bool.and_comm t s]
  rw [Int.add_comm]

/-- `m × 2^d ± n` with the last `d` digits jammed, where `m` is even. -/
theorem jam_add {m d x : Nat} (hm : m % 2 = 0) : jam (m * 2 ^ d + x) d = m + jam x d := by
  have hd := two_pow_pos d
  unfold jam
  rw [Nat.add_comm (m * 2 ^ d), Nat.mul_comm m, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left]
  generalize x / 2 ^ d = q
  generalize x % 2 ^ d = r
  split <;> split <;> omega

theorem jam_sub {m d x : Nat} (hm : m % 2 = 0) (hx : x ≤ m * 2 ^ d) :
    jam (m * 2 ^ d - x) d = m - jam x d ∧ (x % 2 ^ d ≠ 0 → (m * 2 ^ d - x) / 2 ^ d = m - x / 2 ^ d - 1) ∧
      jam x d ≤ m := by
  have hd := two_pow_pos d
  have h1 := Nat.div_add_mod x (2 ^ d)
  have h2 := Nat.mod_lt x hd
  unfold jam
  generalize x / 2 ^ d = q at *
  generalize x % 2 ^ d = r at *
  have hqm : q ≤ m := by
    have : 2 ^ d * q ≤ 2 ^ d * m := by rw [Nat.mul_comm _ m]; omega
    exact Nat.le_of_mul_le_mul_left this hd
  obtain ⟨u, hu⟩ : ∃ u, m = q + u := ⟨m - q, by omega⟩
  have e : m * 2 ^ d = 2 ^ d * q + 2 ^ d * u := by rw [hu, Nat.mul_comm, Nat.mul_add]
  by_cases hr : r = 0
  · have : m * 2 ^ d - x = 2 ^ d * u := by omega
    rw [this, Nat.mul_div_cancel_left _ hd, Nat.mul_mod_right]
    simp [hr]; omega
  · have hu0 : u ≠ 0 := by rintro rfl; omega
    obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
    have : m * 2 ^ d - x = (2 ^ d - r) + 2 ^ d * w := by rw [Nat.mul_add] at e; omega
    rw [this, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : 2 ^ d - r < 2 ^ d)]
    have h3 : 2 ^ d - r ≠ 0 := by omega
    simp only [ne_eq, h3, not_false_eq_true, true_and, hr, forall_const]
    refine ⟨?_, by omega, ?_⟩
    · split <;> split <;> omega
    · split <;> omega

/-- The sum as the function computes it, for operands with the greater
exponent first: three more digits, and the smaller operand jammed. -/
def addR (f : Format) (s t : Bool) (m n : Nat) (e : Int) (d : Nat) : Nat :=
  if s = t then round f s (m * 8 + jam (n * 8) d) (e - 3)
  else if jam (n * 8) d < m * 8 then round f s (m * 8 - jam (n * 8) d) (e - 3)
  else if m * 8 < jam (n * 8) d then round f t (jam (n * 8) d - m * 8) (e - 3)
  else 0

theorem round8 (f : Format) (s : Bool) (m : Nat) (e : Int) :
    round f s (m * 8) (e - 3) = round f s m e := round_scale f s m 3 e

theorem addR_eq (f : Format) (s t : Bool) {m n : Nat} {e k : Int} {d : Nat} (hd : e - k = d)
    (hn : n < 2 ^ (f.mbits + 1)) (hm : d ≠ 0 → 2 ^ f.mbits ≤ m) :
    addFin f s m e t n k = addR f s t m n e d := by
  have hlo : min e k = k := by omega
  have hpd := two_pow_pos d
  have hp1 : 2 ^ (f.mbits + 1) = 2 * 2 ^ f.mbits := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (f.mbits + 2) = 4 * 2 ^ f.mbits := by rw [Nat.pow_add]; omega
  -- digits are cut off only if the exponents differ by at least four
  have h4 : n * 8 % 2 ^ d ≠ 0 → 4 ≤ d := by
    intro h
    by_cases h4 : 4 ≤ d
    · exact h4
    · exfalso; apply h
      have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
  have hq : n * 8 % 2 ^ d ≠ 0 → n * 8 / 2 ^ d < 2 ^ f.mbits := by
    intro h
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_right (2 ^ f.mbits) (Nat.pow_le_pow_right (n := 2) (by decide) (h4 h))
    omega
  -- the exact sums, eight times
  have key1 : ∀ s, round f s (m * 2 ^ d + n) k = round f s (m * 8 + jam (n * 8) d) (e - 3) := by
    intro s
    have hz : (m * 2 ^ d + n) * 8 = m * 8 * 2 ^ d + n * 8 := by
      rw [Nat.add_mul, Nat.mul_right_comm]
    rw [← round8, hz, ← jam_add (by omega), round_jam f s (d := d)]
    · congr 1; omega
    · by_cases h : n * 8 % 2 ^ d = 0
      · left; rw [Nat.add_comm (m * 8 * 2 ^ d), Nat.mul_comm (m * 8), Nat.add_mul_mod_self_left]; exact h
      · right
        rw [Nat.add_comm (m * 8 * 2 ^ d), Nat.mul_comm (m * 8), Nat.add_mul_div_left _ _ hpd]
        have := hm (by have := h4 h; omega)
        generalize n * 8 / 2 ^ d = q
        omega
  have key2 : ∀ s, n ≤ m * 2 ^ d →
      round f s (m * 2 ^ d - n) k = round f s (m * 8 - jam (n * 8) d) (e - 3) ∧ jam (n * 8) d ≤ m * 8 := by
    intro s hle
    have hz : (m * 2 ^ d - n) * 8 = m * 8 * 2 ^ d - n * 8 := by
      rw [Nat.sub_mul, Nat.mul_right_comm]
    have hle' : n * 8 ≤ m * 8 * 2 ^ d := by rw [Nat.mul_right_comm]; omega
    obtain ⟨j1, j2, j3⟩ := jam_sub (m := m * 8) (d := d) (x := n * 8) (by omega) hle'
    refine ⟨?_, j3⟩
    rw [← round8, hz, ← j1, round_jam f s (d := d)]
    · congr 1; omega
    · by_cases h : n * 8 % 2 ^ d = 0
      · left
        have h1 := Nat.div_add_mod (n * 8) (2 ^ d)
        have : m * 8 * 2 ^ d - n * 8 = 2 ^ d * (m * 8 - n * 8 / 2 ^ d) := by
          rw [Nat.mul_sub, Nat.mul_comm (m * 8)]; omega
        rw [this]; exact Nat.mul_mod_right _ _
      · right
        rw [j2 h]
        have := hm (by have := h4 h; omega)
        have := hq h
        omega
  -- the smaller exponent has the greater number only if they are equal
  have key3 : m * 2 ^ d < n → d = 0 := by
    intro h
    by_cases h0 : d = 0
    · exact h0
    · exfalso
      have := hm h0
      have : 2 ^ f.mbits * 2 ^ 1 ≤ m * 2 ^ d :=
        Nat.mul_le_mul this (Nat.pow_le_pow_right (by decide) (by omega))
      omega
  have hjam0 : jam (n * 8) d = m * 8 → n ≤ m * 2 ^ d → n = m * 2 ^ d := by
    intro h hle
    by_cases h0 : n * 8 % 2 ^ d = 0
    · rw [jam_exact h0] at h
      have := Nat.div_add_mod (n * 8) (2 ^ d)
      rw [h0, h, Nat.mul_comm (2 ^ d), Nat.mul_right_comm] at this; omega
    · exfalso
      have h1 := hm (by have := h4 h0; omega)
      have h2 := hq h0
      unfold jam at h; split at h <;> omega
  unfold addFin addR
  simp only [hlo, hd, Int.toNat_natCast, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
  generalize hM : m * 2 ^ d = M at *
  by_cases hst : s = t
  · subst hst
    simp only [ite_true, Bool.and_self]
    rw [← key1]
    by_cases h0 : M + n = 0
    · have : M = 0 ∧ n = 0 := by omega
      rw [this.1, this.2]
      cases s <;> simp [signed, round_zero]
    · cases s
      · have : (signed false M + signed false n == 0) = false := by simp [signed]; omega
        simp only [this, Bool.false_eq_true, ite_false]
        have h1 : ¬ (signed false M + signed false n < 0) := by simp [signed]; omega
        simp only [h1, decide_false]
        congr 1
      · have : (signed true M + signed true n == 0) = false := by simp [signed]; omega
        simp only [this, Bool.false_eq_true, ite_false]
        have h1 : signed true M + signed true n < 0 := by simp [signed]; omega
        simp only [h1, decide_true]
        congr 1
        simp only [signed, ite_true]; omega
  · have ht : t = !s := by cases s <;> cases t <;> simp_all
    subst ht
    simp only [Bool.eq_not_self, ite_false, Bool.and_not_self]
    have hsum : signed s M + signed (!s) n = if s then (n : Int) - M else (M : Int) - n := by
      cases s <;> simp [signed] <;> omega
    rw [hsum]
    rcases Nat.lt_trichotomy n M with h | h | h
    · obtain ⟨k2, k3⟩ := key2 s (Nat.le_of_lt h)
      have hlt : jam (n * 8) d < m * 8 := by
        rcases Nat.lt_or_eq_of_le k3 with h' | h'
        · exact h'
        · have := hjam0 h' (Nat.le_of_lt h); omega
      rw [ite_eq_left hlt, ← k2]
      cases s
      · have h1 : ((M : Int) - n == 0) = false := by simp; omega
        have h2 : ¬ ((M : Int) - n < 0) := by omega
        simp only [Bool.false_eq_true, ite_false, h1, h2, decide_false]
        congr 1; omega
      · have h1 : ((n : Int) - M == 0) = false := by simp; omega
        have h2 : (n : Int) - M < 0 := by omega
        simp only [ite_true, h1, h2, decide_true, Bool.false_eq_true, ite_false]
        congr 1; omega
    · have h1 : jam (n * 8) d = m * 8 := by
        have : n * 8 = m * 8 * 2 ^ d := by rw [Nat.mul_right_comm, hM, h]
        rw [this, jam_mul]
      rw [h1, ite_eq_right (Nat.lt_irrefl (m * 8)), ite_eq_right (Nat.lt_irrefl (m * 8))]
      subst h
      cases s <;> simp [Format.zero, Format.sign]
    · have h0 := key3 h
      subst h0
      rw [Nat.pow_zero, Nat.mul_one] at hM
      rw [jam_zero]
      subst hM
      have he : e = k := by omega
      subst he
      rw [ite_eq_right (show ¬ n * 8 < m * 8 by omega), ite_eq_left (show m * 8 < n * 8 by omega),
        ← Nat.sub_mul, round8]
      cases s
      · have h1 : ((m : Int) - n == 0) = false := by simp; omega
        have h2 : (m : Int) - n < 0 := by omega
        simp only [Bool.false_eq_true, ite_false, h1, h2, decide_true, Bool.not_false]
        congr 1; omega
      · have h1 : ((n : Int) - m == 0) = false := by simp; omega
        have h2 : ¬ ((n : Int) - m < 0) := by omega
        simp only [ite_true, h1, h2, decide_false, Bool.false_eq_true, ite_false, Bool.not_true]
        congr 1; omega

/-- The model's sum by the classes of the operands. -/
theorem add_cases {f : Format} (hf : Shape f) {a b : Nat} (ha : a < 2 ^ f.width) (hb : b < 2 ^ f.width) :
    Ieee.add f a b = if clsF f a = 2 ∨ clsF f b = 2 then f.nan
      else if clsF f a = 1 then (if clsF f b = 1 ∧ signF f a ≠ signF f b then f.nan else a)
      else if clsF f b = 1 then b
      else addFin f (signF f a == 1) (manF f a) (exF f a) (signF f b == 1) (manF f b) (exF f b) := by
  have h1 := signF_lt f a
  have h2 := signF_lt f b
  unfold Ieee.add
  rw [decode_eq hf, decode_eq hf]
  by_cases a2 : clsF f a = 2
  · simp [a2]
  by_cases b2 : clsF f b = 2
  · by_cases a1 : clsF f a = 1 <;> simp [a2, b2, a1]
  by_cases a1 : clsF f a = 1
  · by_cases b1 : clsF f b = 1
    · simp only [a1, b1, inf_enc hf ha a1, show ¬ (1 = 2) by decide, ite_false, ite_true, or_self, true_and]
      have : ((signF f a == 1) == (signF f b == 1)) = true ↔ signF f a = signF f b := by
        have : signF f a = 0 ∨ signF f a = 1 := by omega
        have : signF f b = 0 ∨ signF f b = 1 := by omega
        rcases ‹signF f a = 0 ∨ _› with h | h <;> rcases this with h' | h' <;> simp [h, h']
      by_cases h : signF f a = signF f b
      · rw [ite_eq_left (this.2 h), ite_eq_right (by simp [h])]
      · simp [h, this]
    · simp [a1, b1, b2, inf_enc hf ha a1]
  · by_cases b1 : clsF f b = 1
    · simp [a1, a2, b1, inf_enc hf hb b1]
    · simp only [a1, a2, b1, b2, ite_false, or_self]
      rfl

/-! ## Multiplication (§6.5.5) -/

/-- The product of two halves of 64 bits each, from those of their halves
of 32 bits. -/
theorem mul_parts (m n : Nat) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    let p0 := m % 2 ^ 32 * (n % 2 ^ 32)
    let p1 := m % 2 ^ 32 * (n / 2 ^ 32)
    let p2 := m / 2 ^ 32 * (n % 2 ^ 32)
    let p3 := m / 2 ^ 32 * (n / 2 ^ 32)
    let mid := p0 / 2 ^ 32 + p1 % 2 ^ 32 + p2 % 2 ^ 32
    p0 < 2 ^ 64 ∧ p1 < 2 ^ 64 ∧ p2 < 2 ^ 64 ∧ p3 < 2 ^ 64 ∧ mid < 2 ^ 64 ∧
      p3 + p1 / 2 ^ 32 + p2 / 2 ^ 32 + mid / 2 ^ 32 = m * n / 2 ^ 64 ∧
      p0 % 2 ^ 32 + mid * 2 ^ 32 % 2 ^ 64 = m * n % 2 ^ 64 := by
  intro p0 p1 p2 p3 mid
  have b : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    fun x y hx hy => Nat.mul_le_mul (by omega) (by omega)
  have m0 : m % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have n0 : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have m1 : m / 2 ^ 32 < 2 ^ 32 := by omega
  have n1 : n / 2 ^ 32 < 2 ^ 32 := by omega
  have h0 : p0 ≤ _ := b _ _ m0 n0
  have h1 : p1 ≤ _ := b _ _ m0 n1
  have h2 : p2 ≤ _ := b _ _ m1 n0
  have h3 : p3 ≤ _ := b _ _ m1 n1
  have e : m * n = p3 * 2 ^ 64 + (p1 + p2) * 2 ^ 32 + p0 := by
    show _ = m / 2 ^ 32 * (n / 2 ^ 32) * 2 ^ 64 + (m % 2 ^ 32 * (n / 2 ^ 32) + m / 2 ^ 32 * (n % 2 ^ 32)) * 2 ^ 32 +
      m % 2 ^ 32 * (n % 2 ^ 32)
    conv => lhs; rw [← Nat.div_add_mod m (2 ^ 32), ← Nat.div_add_mod n (2 ^ 32)]
    generalize m / 2 ^ 32 = x
    generalize m % 2 ^ 32 = y
    generalize n / 2 ^ 32 = z
    generalize n % 2 ^ 32 = w
    have t1 : 2 ^ 32 * x * (2 ^ 32 * z) = x * z * 2 ^ 64 := by rw [Nat.mul_mul_mul_comm]; omega
    have t2 : 2 ^ 32 * x * w = x * w * 2 ^ 32 := by rw [Nat.mul_assoc]; omega
    have t3 : y * (2 ^ 32 * z) = y * z * 2 ^ 32 := by rw [Nat.mul_left_comm]; omega
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, t1, t2, t3]; omega
  rw [e]
  have hmid : mid = p0 / 2 ^ 32 + p1 % 2 ^ 32 + p2 % 2 ^ 32 := rfl
  clear_value p0 p1 p2 p3 mid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The leading 64 digits of a number of two words, and a sticky one. -/
theorem jam_words {hi lo l : Nat} (hlo : lo < 2 ^ 64) (hl : blen hi = l) (hl0 : hi ≠ 0) (hl64 : l < 64) :
    (hi * 2 ^ (64 - l) ||| lo / 2 ^ l ||| if lo % 2 ^ l ≠ 0 then 1 else 0) = jam (hi * 2 ^ 64 + lo) l ∧
      2 ^ 63 ≤ (hi * 2 ^ 64 + lo) / 2 ^ l ∧ hi * 2 ^ (64 - l) < 2 ^ 64 := by
  have h64 : 2 ^ (64 - l) * 2 ^ l = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨b1, b2⟩ := log2_bounds hl0
  rw [blen_ne hl0] at hl
  have hw : hi * 2 ^ 64 + lo = lo + 2 ^ l * (hi * 2 ^ (64 - l)) := by
    rw [← h64, Nat.mul_left_comm (2 ^ l), Nat.mul_comm (2 ^ l)]; omega
  have e1 : (hi * 2 ^ 64 + lo) / 2 ^ l = hi * 2 ^ (64 - l) + lo / 2 ^ l := by
    rw [hw, Nat.add_mul_div_left _ _ (two_pow_pos l), Nat.add_comm]
  have e2 : (hi * 2 ^ 64 + lo) % 2 ^ l = lo % 2 ^ l := by rw [hw, Nat.add_mul_mod_self_left]
  have hll : lo / 2 ^ l < 2 ^ (64 - l) := by
    apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, h64]; exact hlo
  have hor : hi * 2 ^ (64 - l) ||| lo / 2 ^ l = hi * 2 ^ (64 - l) + lo / 2 ^ l := by
    rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt hll hi).symm
  refine ⟨by rw [hor, ← e1, ← e2, jam_or], ?_, ?_⟩
  · rw [e1]
    have h1 := Nat.mul_le_mul_right (2 ^ (64 - l)) b1
    rw [← Nat.pow_add, show hi.log2 + (64 - l) = 63 by omega] at h1
    generalize lo / 2 ^ l = q
    omega
  · have h1 := (Nat.mul_lt_mul_right (two_pow_pos (64 - l))).2 b2
    rw [← Nat.pow_add, show hi.log2 + 1 + (64 - l) = 64 by omega] at h1
    exact h1

/-- The model's product by the classes of the operands. -/
theorem mul_cases {f : Format} (hf : Shape f) (a b : Nat) :
    Ieee.mul f a b = if clsF f a = 2 ∨ clsF f b = 2 then f.nan
      else if clsF f a = 1 ∨ clsF f b = 1 then
        (if (clsF f a = 0 ∧ manF f a = 0) ∨ (clsF f b = 0 ∧ manF f b = 0) then f.nan
         else f.inf ((signF f a == 1) != (signF f b == 1)))
      else round f ((signF f a == 1) != (signF f b == 1)) (manF f a * manF f b) (exF f a + exF f b) := by
  have h1 := (cls_mag hf a).2.2
  have h2 := (cls_mag hf b).2.2
  unfold Ieee.mul
  rw [decode_eq hf, decode_eq hf]
  have c1 : clsF f a = 0 ∨ clsF f a = 1 ∨ clsF f a = 2 := by omega
  have c2 : clsF f b = 0 ∨ clsF f b = 1 ∨ clsF f b = 2 := by omega
  rcases c1 with a1 | a1 | a1 <;> rcases c2 with b1 | b1 | b1 <;> simp [a1, b1]
  rw [show ((signF f b == 1) != (signF f a == 1)) = ((signF f a == 1) != (signF f b == 1)) from
    bne_comm]

/-! ## Division (§6.5.5) -/

/-- The model's quotient by the classes of the operands. -/
theorem div_cases {f : Format} (hf : Shape f) (a b : Nat) :
    let s := (signF f a == 1) != (signF f b == 1)
    Ieee.div f a b = if clsF f a = 2 ∨ clsF f b = 2 ∨ (clsF f a = 1 ∧ clsF f b = 1) then f.nan
      else if clsF f a = 1 then f.inf s
      else if clsF f b = 1 then f.zero s
      else if manF f b = 0 then (if manF f a = 0 then f.nan else f.inf s)
      else round f s (jamQ (manF f a * 2 ^ (2 * f.mbits + 4)) (manF f b))
        (exF f a - exF f b - (2 * f.mbits + 4 : Nat) - 1) := by
  intro s
  have h1 := (cls_mag hf a).2.2
  have h2 := (cls_mag hf b).2.2
  unfold Ieee.div
  rw [decode_eq hf, decode_eq hf]
  have c1 : clsF f a = 0 ∨ clsF f a = 1 ∨ clsF f a = 2 := by omega
  have c2 : clsF f b = 0 ∨ clsF f b = 1 ∨ clsF f b = 2 := by omega
  rcases c1 with a1 | a1 | a1 <;> rcases c2 with b1 | b1 | b1 <;> simp [a1, b1, round_quot, s]

/-- The quotient that the function computes, from operands moved to the
left by `i` and `j` digits, with `D` digits after the point, rounds as that of
the model. -/
theorem div_round (f : Format) (s : Bool) {m n i j K D : Nat} (hD : f.mbits + 3 ≤ D) (hn : 0 < n) (hm : m ≠ 0)
    (hnl : n < 2 ^ (f.mbits + 1)) (hm' : 2 ^ K ≤ m * 2 ^ i) (hn' : n * 2 ^ j < 2 ^ (K + 1)) (e k : Int) :
    round f s (jamQ (m * 2 ^ i * 2 ^ D) (n * 2 ^ j)) (e - i - (k - j) - (D + 1)) =
      round f s (jamQ (m * 2 ^ (2 * f.mbits + 4)) n) (e - k - (2 * f.mbits + 4 : Nat) - 1) := by
  have hj := two_pow_pos j
  -- both are the quotient with more digits
  have q1 : 2 ^ (f.mbits + 2) ≤ jamQ (m * 2 ^ i * 2 ^ D) (n * 2 ^ j) := by
    have : 2 ^ (f.mbits + 2) ≤ m * 2 ^ i * 2 ^ D / (n * 2 ^ j) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos hn hj)).2
      have h1 : 2 ^ (f.mbits + 2) * (n * 2 ^ j) ≤ 2 ^ (f.mbits + 2) * 2 ^ (K + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hn')
      have h2 : 2 ^ K * 2 ^ (f.mbits + 3) ≤ m * 2 ^ i * 2 ^ D :=
        Nat.mul_le_mul hm' (Nat.pow_le_pow_right (by decide) hD)
      have h3 : 2 ^ (f.mbits + 2) * 2 ^ (K + 1) = 2 ^ K * 2 ^ (f.mbits + 3) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      omega
    unfold jamQ; omega
  have q2 : 2 ^ (f.mbits + 2) ≤ jamQ (m * 2 ^ (2 * f.mbits + 4)) n := by
    have : 2 ^ (f.mbits + 2) ≤ m * 2 ^ (2 * f.mbits + 4) / n := by
      apply (Nat.le_div_iff_mul_le hn).2
      have h1 : 2 ^ (f.mbits + 2) * n ≤ 2 ^ (f.mbits + 2) * 2 ^ (f.mbits + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hnl)
      have h2 : 1 * 2 ^ (2 * f.mbits + 4) ≤ m * 2 ^ (2 * f.mbits + 4) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [← Nat.pow_add] at h1
      have h3 : 2 ^ (f.mbits + 2 + (f.mbits + 1)) ≤ 2 ^ (2 * f.mbits + 4) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    unfold jamQ; omega
  rw [← round_jamQ f s _ (Nat.mul_pos hn hj) _ (2 * f.mbits + 4 + j) q1,
    ← round_jamQ f s _ hn _ (i + D) q2]
  have e1 : m * 2 ^ i * 2 ^ D * 2 ^ (2 * f.mbits + 4 + j) =
      m * 2 ^ (2 * f.mbits + 4) * 2 ^ (i + D) * 2 ^ j := by
    simp only [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  rw [e1, jamQ_scale]
  congr 1; omega

/-! ## Comparison (§6.5.8, §6.5.9) -/

/-- The result of the comparison function: 2 for a NaN, else -1, 0 or 1. -/
def ordI : Option Ordering → Int
  | none => 2
  | some .lt => -1
  | some .eq => 0
  | some .gt => 1

/-- What the function computes from the signs and magnitudes. -/
def cmpR (f : Format) (a b : Nat) : Int :=
  if f.emask * 2 ^ f.mbits < magF f a ∨ f.emask * 2 ^ f.mbits < magF f b then 2
  else if magF f a = 0 ∧ magF f b = 0 then 0
  else if signF f a ≠ signF f b then (if signF f a ≠ 0 then -1 else 1)
  else if magF f a = magF f b then 0
  else if (if magF f a < magF f b then 1 else 0) ≠ signF f a then -1 else 1

theorem ordI_compare (x y : Int) : ordI (some (compare x y)) = if x < y then -1 else if x = y then 0 else 1 := by
  rcases Int.lt_trichotomy x y with h | h | h
  · rw [Int.compare_eq_lt.2 h]; simp [ordI, h]
  · rw [Int.compare_eq_eq.2 h]; simp [ordI, h]
  · rw [Int.compare_eq_gt.2 h, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- The number of a finite datum in units of the least one. -/
def unitF (f : Format) (b : Nat) : Nat := manF f b * 2 ^ (expF f b - 1)

theorem unitF_eq {f : Format} {b : Nat} (h : clsF f b = 0) {lo : Int} (h1 : 1 - (f.bias : Int) - f.mbits ≤ lo)
    (h2 : lo ≤ exF f b) :
    unitF f b = manF f b * 2 ^ (exF f b - lo).toNat * 2 ^ (lo - (1 - f.bias - f.mbits)).toNat := by
  unfold unitF
  rw [Nat.mul_assoc, ← Nat.pow_add]
  congr 2
  have : expF f b ≠ f.emask := by intro he; simp only [clsF, he, ite_true] at h; split at h <;> omega
  unfold exF at *
  split at h2 <;> rename_i hc
  · rw [ite_eq_left hc]; omega
  · rw [ite_eq_right hc]; omega

/-- The order of finite numbers is that of their encodings. -/
theorem unitF_lt {f : Format} {a b : Nat} (ha : clsF f a = 0) (hb : clsF f b = 0)
    (h : magF f a < magF f b) : unitF f a < unitF f b := by
  have ha' : expF f a ≠ f.emask := by intro he; simp only [clsF, he, ite_true] at ha; split at ha <;> omega
  have hb' : expF f b ≠ f.emask := by intro he; simp only [clsF, he, ite_true] at hb; split at hb <;> omega
  rw [magF_eq, magF_eq, mag_lt (fracF_lt f a) (fracF_lt f b)] at h
  have h1 := fracF_lt f a
  have h2 := fracF_lt f b
  unfold unitF manF
  simp only [ha', hb', false_or]
  rcases h with h | ⟨h, h'⟩
  · rw [ite_eq_right (show ¬ expF f b = 0 by omega)]
    have h3 : 2 ^ f.mbits * 2 ^ (expF f b - 1) ≤ (fracF f b + 2 ^ f.mbits) * 2 ^ (expF f b - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    by_cases h0 : expF f a = 0
    · rw [ite_eq_left h0, h0]
      have h4 := Nat.mul_le_mul_left (2 ^ f.mbits) (two_pow_pos (expF f b - 1))
      simp only [Nat.zero_sub, Nat.pow_zero, Nat.mul_one]; omega
    · rw [ite_eq_right h0]
      have h4 : (fracF f a + 2 ^ f.mbits) * 2 ^ (expF f a - 1) < 2 * 2 ^ f.mbits * 2 ^ (expF f a - 1) :=
        (Nat.mul_lt_mul_right (two_pow_pos _)).2 (by omega)
      have h5 : 2 * 2 ^ f.mbits * 2 ^ (expF f a - 1) ≤ 2 ^ f.mbits * 2 ^ (expF f b - 1) := by
        rw [Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      omega
  · rw [h]
    apply (Nat.mul_lt_mul_right (two_pow_pos _)).2
    split <;> omega

theorem magF_zero {f : Format} {b : Nat} (h : clsF f b = 0) : magF f b = 0 ↔ manF f b = 0 := by
  have ha' : expF f b ≠ f.emask := by intro he; simp only [clsF, he, ite_true] at h; split at h <;> omega
  have hp := two_pow_pos f.mbits
  rw [magF_eq]
  unfold manF
  simp only [ha', false_or]
  split
  · rename_i h0; rw [h0]; omega
  · rename_i h0
    have := Nat.mul_pos (Nat.pos_of_ne_zero h0) hp
    omega

theorem cmpR_eq {f : Format} (hf : Shape f) (a b : Nat) : cmpR f a b = ordI (Ieee.cmp f a b) := by
  obtain ⟨a2, a1, a0⟩ := cls_mag hf a
  obtain ⟨b2, b1, b0⟩ := cls_mag hf b
  have sa := signF_lt f a
  have sb := signF_lt f b
  have hp : 0 < f.emask * 2 ^ f.mbits := Nat.mul_pos (by have := hf.emask; omega) (two_pow_pos _)
  have beqs : ∀ n, n < 2 → (n = 0 ∧ (n == 1) = false) ∨ (n = 1 ∧ (n == 1) = true) := by
    intro n hn
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp
  unfold Ieee.cmp cmpR
  rw [decode_eq hf, decode_eq hf]
  simp only [← a2, ← b2]
  by_cases ha2 : clsF f a = 2
  · simp [ha2, ordI]
  by_cases hb2 : clsF f b = 2
  · by_cases ha1 : clsF f a = 1 <;> simp [ha2, hb2, ha1, ordI]
  simp only [ha2, hb2, or_self, ite_false]
  by_cases ha1 : clsF f a = 1 <;> by_cases hb1 : clsF f b = 1
  · simp only [ha1, hb1, ite_true]
    have e1 := a1.1 ha1; have e2 := b1.1 hb1
    rw [ite_eq_right (by omega), e1, e2]
    rcases beqs _ sa with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases beqs _ sb with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
      simp [u1, v1, ordI]
  · simp only [ha1, hb1, ite_true, ite_false]
    have e1 := a1.1 ha1
    have e2 : magF f b < f.emask * 2 ^ f.mbits := by omega
    rw [ite_eq_right (by omega)]
    rcases beqs _ sa with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases beqs _ sb with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
      simp only [u1, v1, ordI] <;>
      simp [show ¬ magF f a = magF f b by omega, show ¬ magF f a < magF f b by omega]
  · simp only [ha1, hb1, ite_true, ite_false]
    have e1 := b1.1 hb1
    have e2 : magF f a < f.emask * 2 ^ f.mbits := by omega
    rw [ite_eq_right (by omega)]
    rcases beqs _ sa with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases beqs _ sb with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
      simp only [u1, v1, ordI] <;>
      simp [show ¬ magF f a = magF f b by omega, show magF f a < magF f b by omega]
  · simp only [ha1, hb1, ite_false]
    have ha0 : clsF f a = 0 := by omega
    have hb0 : clsF f b = 0 := by omega
    rw [ordI_compare]
    obtain ⟨la, -⟩ := exF_bounds hf a
    obtain ⟨lb, -⟩ := exF_bounds hf b
    generalize hlo : min (exF f a) (exF f b) = lo
    have ua := unitF_eq ha0 (lo := lo) (by omega) (by omega)
    have ub := unitF_eq hb0 (lo := lo) (by omega) (by omega)
    have pa := two_pow_pos (exF f a - lo).toNat
    have pb := two_pow_pos (exF f b - lo).toNat
    have za := magF_zero ha0
    have zb := magF_zero hb0
    have za' : manF f a * 2 ^ (exF f a - lo).toNat = 0 ↔ manF f a = 0 := by
      rw [Nat.mul_eq_zero]; omega
    have zb' : manF f b * 2 ^ (exF f b - lo).toNat = 0 ↔ manF f b = 0 := by
      rw [Nat.mul_eq_zero]; omega
    generalize manF f a * 2 ^ (exF f a - lo).toNat = x at *
    generalize manF f b * 2 ^ (exF f b - lo).toNat = y at *
    have pc := two_pow_pos (lo - (1 - f.bias - f.mbits)).toNat
    generalize 2 ^ (lo - (1 - (f.bias : Int) - f.mbits)).toNat = c at *
    have l1 : magF f a < magF f b → x < y := fun h => by
      have := unitF_lt ha0 hb0 h
      rw [ua, ub] at this
      exact Nat.lt_of_mul_lt_mul_right this
    have l2 : magF f b < magF f a → y < x := fun h => by
      have := unitF_lt hb0 ha0 h
      rw [ua, ub] at this
      exact Nat.lt_of_mul_lt_mul_right this
    have l3 : magF f a = magF f b → x = y := fun h => by
      have hh := h
      rw [magF_eq, magF_eq] at hh
      have g1 := @mag_lt (2 ^ f.mbits) (expF f a) (fracF f a) (expF f b) (fracF f b) (fracF_lt f a) (fracF_lt f b)
      have g2 := @mag_lt (2 ^ f.mbits) (expF f b) (fracF f b) (expF f a) (fracF f a) (fracF_lt f b) (fracF_lt f a)
      have g3 : expF f a = expF f b := by omega
      have g4 : fracF f a = fracF f b := by omega
      have : unitF f a = unitF f b := by unfold unitF manF; rw [g3, g4]
      rw [ua, ub] at this
      exact Nat.eq_of_mul_eq_mul_right pc this
    rcases beqs _ sa with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases beqs _ sb with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
      simp only [u1, v1, signed, beq_self_eq_true, ite_true, Nat.reduceBEq, Bool.false_eq_true, ite_false,
        ne_eq, not_true_eq_false, not_false_eq_true, Nat.zero_ne_one, Nat.one_ne_zero] <;>
      (repeat' split) <;> omega

/-! ## Conversion to an integer (§6.3.1.4p1) -/

/-- What the function computes: the number modulo `2^64`, where it has a
place in 64 bits. -/
def tointR (f : Format) (a : Nat) : Nat :=
  let m := manF f a
  let e := exF f a
  let t := if 64 ≤ e ∨ e ≤ -64 then 0 else if 0 ≤ e then m * 2 ^ e.toNat % 2 ^ 64 else m / 2 ^ (-e).toNat
  if clsF f a ≠ 0 then 0 else if signF f a ≠ 0 then (2 ^ 64 - t) % 2 ^ 64 else t

theorem tointR_eq {f : Format} (hf : Fits f) {a : Nat} {v : Int} (h : Ieee.toInt f a = some v)
    (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 64) : (tointR f a : Int) = v % 2 ^ 64 := by
  have hc := (cls_mag hf.shape a).2.2
  have sa := signF_lt f a
  have hm := manF_lt (f := f) a
  have hm' : manF f a < 2 ^ 53 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by have := hf.mb52; omega))
  unfold Ieee.toInt at h
  rw [decode_eq hf.shape] at h
  have hc' : clsF f a = 0 := by
    have : clsF f a = 0 ∨ clsF f a = 1 ∨ clsF f a = 2 := by omega
    rcases this with h' | h' | h'
    · exact h'
    · simp [h'] at h
    · simp [h'] at h
  simp only [hc', show ¬ (0 = 2) by decide, show ¬ (0 = 1) by decide, ite_false, Option.some.injEq] at h
  unfold tointR
  simp only [hc', ne_eq, not_true_eq_false, ite_false]
  generalize manF f a = m at *
  generalize exF f a = e at *
  -- the magnitude of the number
  generalize hx : (if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat) = x at h
  have ht : (if 64 ≤ e ∨ e ≤ -64 then 0 else if 0 ≤ e then m * 2 ^ e.toNat % 2 ^ 64 else m / 2 ^ (-e).toNat)
      = x % 2 ^ 64 := by
    have hxl : x < 2 ^ 64 := by
      unfold signed at h; split at h <;> omega
    by_cases he : 64 ≤ e
    · rw [ite_eq_left (by omega : e ≥ 0)] at hx
      rw [ite_eq_left (Or.inl he)]
      by_cases hm0 : m = 0
      · subst hm0; simp at hx; subst hx; rfl
      · exfalso
        have : 1 * 2 ^ 64 ≤ m * 2 ^ e.toNat :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
    · by_cases he' : e ≤ -64
      · rw [ite_eq_right (by omega : ¬ e ≥ 0)] at hx
        rw [ite_eq_left (Or.inr he')]
        have : 2 ^ 64 ≤ 2 ^ (-e).toNat := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.div_eq_of_lt (by omega)] at hx
        subst hx; rfl
      · rw [ite_eq_right (by omega)]
        by_cases he0 : 0 ≤ e
        · rw [ite_eq_left he0] at hx ⊢; rw [hx]
        · rw [ite_eq_right he0] at hx ⊢; rw [hx, Nat.mod_eq_of_lt hxl]
  rw [ht]
  have : signF f a = 0 ∨ signF f a = 1 := by omega
  rcases this with hs | hs
  · simp only [hs, signed, Nat.zero_ne_one, beq_iff_eq, ite_false, not_true_eq_false] at h ⊢
    subst h; omega
  · simp only [hs, signed, beq_self_eq_true, ite_true, Nat.one_ne_zero, not_false_eq_true] at h ⊢
    subst h; omega

end safecc.Front.Fp
