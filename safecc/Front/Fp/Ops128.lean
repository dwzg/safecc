-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Ops

/-!
# Numbers of two words

The functions for `long double` keep a number below `2^128` in two words
of 64 digits, `h * 2^64 + l`. What they compute from the words, as facts
on natural numbers: shifts (`shl_words`, `shr_words`), rounding to
binary128 (`rne_words`, `pack_words`), and the fields of an encoding.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-- The low word of a number, and the high one. -/
theorem words (W : Nat) : W / 2 ^ 64 * 2 ^ 64 + W % 2 ^ 64 = W := by omega

theorem words_div {h l : Nat} (hl : l < 2 ^ 64) : (h * 2 ^ 64 + l) / 2 ^ 64 = h := by omega
theorem words_mod {h l : Nat} (hl : l < 2 ^ 64) : (h * 2 ^ 64 + l) % 2 ^ 64 = l := by omega

/-! ## Shifts -/

/-- A shift to the left by 64 or more digits that keeps the number below
`2^128`. -/
theorem shl_words_ge {h l k : Nat} (hW : (h * 2 ^ 64 + l) * 2 ^ (64 + k) < 2 ^ 128) :
    l * 2 ^ k < 2 ^ 64 ∧ (h * 2 ^ 64 + l) * 2 ^ (64 + k) / 2 ^ 64 = l * 2 ^ k ∧
      (h * 2 ^ 64 + l) * 2 ^ (64 + k) % 2 ^ 64 = 0 := by
  have hk := two_pow_pos k
  have e : (h * 2 ^ 64 + l) * 2 ^ (64 + k) = (h * 2 ^ 64 + l) * 2 ^ k * 2 ^ 64 := by
    rw [Nat.pow_add, Nat.mul_assoc]; congr 1; omega
  rw [e] at hW ⊢
  have h1 : (h * 2 ^ 64 + l) * 2 ^ k < 2 ^ 64 := by omega
  have h2 : h * 2 ^ 64 + l ≤ (h * 2 ^ 64 + l) * 2 ^ k := Nat.le_mul_of_pos_right _ hk
  have h0 : h = 0 := by omega
  subst h0
  simp only [Nat.zero_mul, Nat.zero_add] at *
  exact ⟨h1, by omega, by omega⟩

/-- A shift to the left by less than 64 digits. -/
theorem shl_words {h l n : Nat} (hl : l < 2 ^ 64) (h0 : 0 < n) (hn : n < 64)
    (hW : (h * 2 ^ 64 + l) * 2 ^ n < 2 ^ 128) :
    h * 2 ^ n < 2 ^ 64 ∧ (h * 2 ^ n ||| l / 2 ^ (64 - n)) = (h * 2 ^ 64 + l) * 2 ^ n / 2 ^ 64 ∧
      l * 2 ^ n % 2 ^ 64 = (h * 2 ^ 64 + l) * 2 ^ n % 2 ^ 64 := by
  have e : (h * 2 ^ 64 + l) * 2 ^ n = h * 2 ^ n * 2 ^ 64 + l * 2 ^ n := by
    rw [Nat.add_mul, Nat.mul_right_comm]
  have h64 : 2 ^ 64 = 2 ^ (64 - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have hd : l * 2 ^ n / 2 ^ 64 = l / 2 ^ (64 - n) := by
    rw [h64]; exact Nat.mul_div_mul_right _ _ (two_pow_pos n)
  have hlt : l / 2 ^ (64 - n) < 2 ^ n := by
    apply Nat.div_lt_of_lt_mul; rw [← h64]; exact hl
  have hor : h * 2 ^ n ||| l / 2 ^ (64 - n) = h * 2 ^ n + l / 2 ^ (64 - n) := by
    rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt hlt h).symm
  rw [e] at hW ⊢
  rw [hor, ← hd]
  refine ⟨by omega, by omega, by omega⟩

/-- A shift to the right by less than 64 digits. -/
theorem shr_words {h l n : Nat} (hl : l < 2 ^ 64) (h0 : 0 < n) (hn : n < 64) :
    (l / 2 ^ n ||| h * 2 ^ (64 - n) % 2 ^ 64) = (h * 2 ^ 64 + l) / 2 ^ n % 2 ^ 64 ∧
      h / 2 ^ n = (h * 2 ^ 64 + l) / 2 ^ n / 2 ^ 64 ∧ (h * 2 ^ 64 + l) % 2 ^ n = l % 2 ^ n := by
  have h64 : 2 ^ 64 = 2 ^ (64 - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have e : h * 2 ^ 64 + l = l + 2 ^ n * (h * 2 ^ (64 - n)) := by
    rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ n), ← h64]; omega
  have e1 : (h * 2 ^ 64 + l) / 2 ^ n = h * 2 ^ (64 - n) + l / 2 ^ n := by
    rw [e, Nat.add_mul_div_left _ _ (two_pow_pos n), Nat.add_comm]
  have hlt : l / 2 ^ n < 2 ^ (64 - n) := by
    apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, ← h64]; exact hl
  -- the digits of `h` that leave its word and those that stay
  have hm := Nat.div_add_mod h (2 ^ n)
  have hml := Nat.mod_lt h (two_pow_pos n)
  have e2 : h * 2 ^ (64 - n) = h / 2 ^ n * 2 ^ 64 + h % 2 ^ n * 2 ^ (64 - n) := by
    conv => lhs; rw [← hm]
    rw [Nat.add_mul, h64, Nat.mul_right_comm, Nat.mul_comm (2 ^ n * _)]
    congr 1
    rw [Nat.mul_left_comm, Nat.mul_comm (2 ^ n), Nat.mul_assoc]
  have e3 : h % 2 ^ n * 2 ^ (64 - n) + 2 ^ (64 - n) ≤ 2 ^ 64 := by
    have := Nat.mul_le_mul_right (2 ^ (64 - n)) (show h % 2 ^ n + 1 ≤ 2 ^ n from hml)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ n), ← h64] at this
    exact this
  have hor : l / 2 ^ n ||| h % 2 ^ n * 2 ^ (64 - n) = h % 2 ^ n * 2 ^ (64 - n) + l / 2 ^ n := by
    rw [Nat.or_comm, Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt hlt _).symm
  have e4 : h * 2 ^ (64 - n) % 2 ^ 64 = h % 2 ^ n * 2 ^ (64 - n) := by
    have := two_pow_pos (64 - n)
    rw [e2, Nat.mul_add_mod_of_lt' (by omega)]
  refine ⟨?_, ?_, by rw [e, Nat.add_mul_mod_self_left]⟩
  · rw [e4, hor, e1, e2, Nat.add_assoc, Nat.mul_add_mod_of_lt' (by omega)]
  · rw [e1, e2]
    generalize h / 2 ^ n = q
    generalize h % 2 ^ n * 2 ^ (64 - n) = r at *
    generalize l / 2 ^ n = s at *
    omega
where
  Nat.mul_add_mod_of_lt' {a b c : Nat} (h : c < b) : (a * b + c) % b = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-- What is cut off by a shift of 64 digits and one of `k` more. -/
theorem shr_cut (W k : Nat) : W / 2 ^ (64 + k) = W / 2 ^ 64 / 2 ^ k ∧
    (W % 2 ^ (64 + k) = 0 ↔ W % 2 ^ 64 = 0 ∧ W / 2 ^ 64 % 2 ^ k = 0) := by
  refine ⟨by rw [Nat.pow_add, Nat.div_div_eq_div_mul], ?_⟩
  rw [Nat.pow_add, Nat.mod_mul]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem blen_words {h l : Nat} (hl : l < 2 ^ 64) :
    blen (h * 2 ^ 64 + l) = if h = 0 then blen l else 64 + blen h := by
  split
  · rename_i h0; rw [h0]; simp
  · rename_i h0
    have : (h * 2 ^ 64 + l) / 2 ^ 64 = h := words_div hl
    rw [blen_shift (k := 64) (by rw [this]; exact h0), this]; omega

/-! ## Rounding -/

/-- Rounding by a shift that leaves one digit more, and that digit. -/
theorem rne_words {W d : Nat} (h0 : 0 < d) :
    rne W d = W / 2 ^ (d - 1) / 2 + if W / 2 ^ (d - 1) % 2 = 1 ∧
      (W % 2 ^ (d - 1) ≠ 0 ∨ W / 2 ^ (d - 1) / 2 % 2 = 1) then 1 else 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  have hc := two_pow_pos c
  unfold rne
  simp only [Nat.add_sub_cancel]
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_mul]
  have h1 := Nat.mod_lt W hc
  generalize W % 2 ^ c = r at *
  generalize W / 2 ^ c = x at *
  have h2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h2 with h2 | h2 <;> rw [h2]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  · generalize x / 2 = y at *
    simp only [Nat.mul_one, true_and]
    split <;> split <;> omega

/-! ## Encodings -/

theorem f128 : binary128.mbits = 112 ∧ binary128.ebits = 15 ∧ binary128.bias = 16383 ∧
    binary128.emask = 32767 ∧ binary128.emin = -16382 ∧ binary128.width = 128 ∧
    binary128.nan = 2 ^ 64 * (524280 * 2 ^ 44) := by decide

theorem sign128 {n : Nat} (hn : n < 2) : binary128.sign (n == 1) = n * 2 ^ 63 * 2 ^ 64 := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

theorem inf128 {n : Nat} (hn : n < 2) :
    binary128.inf (n == 1) = (n * 2 ^ 63 + 32767 * 2 ^ 48) * 2 ^ 64 := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> decide

theorem enc_ge' {c a b : Nat} (k t M : Nat) (h : c = a + b) : k * 2 ^ c ≤ t * 2 ^ c + M ↔
    k * 2 ^ a ≤ t * 2 ^ a + M / 2 ^ b := by
  subst h
  rw [← Nat.le_div_iff_mul_le (two_pow_pos _), ← Nat.le_div_iff_mul_le (two_pow_pos _),
    Nat.add_comm, Nat.add_mul_div_right _ _ (two_pow_pos _), Nat.add_comm (t * 2 ^ a),
    Nat.add_mul_div_right _ _ (two_pow_pos _), Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm b]

/-- Whether an encoding is an infinity or beyond, from its high word. -/
theorem enc_ge {k t M : Nat} : t * 2 ^ 112 + M ≥ k * 2 ^ 112 ↔ k * 2 ^ 48 ≤ t * 2 ^ 48 + M / 2 ^ 64 :=
  enc_ge' (c := 112) (a := 48) (b := 64) k t M (by decide)

theorem add_words (a b M : Nat) : (a * 2 ^ 64 + (b * 2 ^ 64 + M)) / 2 ^ 64 = a + (b + M / 2 ^ 64) ∧
    (a * 2 ^ 64 + (b * 2 ^ 64 + M)) % 2 ^ 64 = M % 2 ^ 64 := by
  have e' : a * 2 ^ 64 + (b * 2 ^ 64 + M) = M + 2 ^ 64 * (a + b) := by
    rw [Nat.mul_add, Nat.mul_comm a, Nat.mul_comm b]; omega
  rw [e', Nat.add_mul_div_left _ _ (two_pow_pos 64), Nat.add_mul_mod_self_left]
  exact ⟨by omega, rfl⟩

theorem enc_words' {c : Nat} (n t M : Nat) (h : c = 48 + 64) :
    (n * 2 ^ 63 * 2 ^ 64 + (t * 2 ^ c + M)) / 2 ^ 64 = n * 2 ^ 63 + (t * 2 ^ 48 + M / 2 ^ 64) ∧
    (n * 2 ^ 63 * 2 ^ 64 + (t * 2 ^ c + M)) % 2 ^ 64 = M % 2 ^ 64 := by
  have e : t * 2 ^ c = t * 2 ^ 48 * 2 ^ 64 := by rw [h, Nat.pow_add, Nat.mul_assoc]
  rw [e]
  exact add_words (n * 2 ^ 63) (t * 2 ^ 48) M

/-- An encoding of two words. -/
theorem enc_words (n t M : Nat) :
    (n * 2 ^ 63 * 2 ^ 64 + (t * 2 ^ 112 + M)) / 2 ^ 64 = n * 2 ^ 63 + (t * 2 ^ 48 + M / 2 ^ 64) ∧
    (n * 2 ^ 63 * 2 ^ 64 + (t * 2 ^ 112 + M)) % 2 ^ 64 = M % 2 ^ 64 :=
  enc_words' (c := 112) n t M (by decide)

/-- The fields of an encoding, from its words. -/
theorem fields128 {hi lo : Nat} (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    expF binary128 (hi * 2 ^ 64 + lo) = hi / 2 ^ 48 % 32768 ∧
    fracF binary128 (hi * 2 ^ 64 + lo) = hi % 2 ^ 48 * 2 ^ 64 + lo ∧
    signF binary128 (hi * 2 ^ 64 + lo) = hi / 2 ^ 63 ∧
    magF binary128 (hi * 2 ^ 64 + lo) = hi % 2 ^ 63 * 2 ^ 64 + lo := by
  unfold expF fracF signF magF
  simp only [f128.1, f128.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem man113 (b : Nat) : manF binary128 b < 2 ^ 113 := manF_lt (f := binary128) b

theorem ex128 (b : Nat) : -16494 ≤ exF binary128 b ∧ exF binary128 b ≤ 16384 := by
  have := exF_bounds shape128 b
  rw [f128.2.2.1, f128.1] at this
  omega

/-- The digits of a number of two words that are left when those of the
high word are cut off are one word. -/
theorem jam_word {hi lo : Nat} (hlo : lo < 2 ^ 64) :
    (hi * 2 ^ 64 + lo) / 2 ^ blen hi < 2 ^ 64 ∧ jam (hi * 2 ^ 64 + lo) (blen hi) < 2 ^ 64 := by
  have hb : hi < 2 ^ blen hi := by
    by_cases h : hi = 0
    · rw [h]; exact two_pow_pos _
    · rw [blen_ne h]; exact (log2_bounds h).2
  have h1 : (hi * 2 ^ 64 + lo) / 2 ^ blen hi < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have := Nat.mul_le_mul_right (2 ^ 64) (show hi + 1 ≤ 2 ^ blen hi from hb)
    rw [Nat.add_mul] at this
    omega
  refine ⟨h1, ?_⟩
  unfold jam; split <;> omega

/-- The model's conversion by the class of its operand. -/
theorem convert_cases {f : Format} (hf : Shape f) (g : Format) (a : Nat) :
    Ieee.convert f g a = if clsF f a = 2 then g.nan else if clsF f a = 1 then g.inf (signF f a == 1)
      else round g (signF f a == 1) (manF f a) (exF f a) := by
  unfold Ieee.convert
  rw [decode_eq hf]
  split <;> rename_i h
  · split at h
    · rename_i h'; rw [ite_eq_left h']
    · split at h <;> cases h
  · split at h
    · cases h
    · rename_i h'
      split at h
      · rename_i h''; cases h; rw [ite_eq_right h', ite_eq_left h'']
      · cases h
  · split at h
    · cases h
    · rename_i h'
      split at h
      · cases h
      · rename_i h''; cases h; rw [ite_eq_right h', ite_eq_right h'']

/-! ## Conversion to an integer (§6.3.1.4p1) -/

/-- What `q2u` computes: the number modulo `2^64`. -/
def tointQ (x : Nat) : Nat :=
  let m := manF binary128 x
  let e := exF binary128 x
  let t := if 0 ≤ e then (if e < 64 then m % 2 ^ 64 * 2 ^ e.toNat % 2 ^ 64 else 0)
    else m / 2 ^ (-e).toNat % 2 ^ 64
  if clsF binary128 x ≠ 0 then 0 else if signF binary128 x ≠ 0 then (2 ^ 64 - t) % 2 ^ 64 else t

theorem tointQ_eq {x : Nat} {v : Int} (h : Ieee.toInt binary128 x = some v) :
    (tointQ x : Int) = v % 2 ^ 64 := by
  have hc := (cls_mag shape128 x).2.2
  have sa := signF_lt binary128 x
  unfold Ieee.toInt at h
  rw [decode_eq shape128] at h
  have hc' : clsF binary128 x = 0 := by
    have : clsF binary128 x = 0 ∨ clsF binary128 x = 1 ∨ clsF binary128 x = 2 := by omega
    rcases this with h' | h' | h'
    · exact h'
    · simp [h'] at h
    · simp [h'] at h
  simp only [hc', show ¬ (0 = 2) by decide, show ¬ (0 = 1) by decide, ite_false, Option.some.injEq] at h
  unfold tointQ
  simp only [hc', ne_eq, not_true_eq_false, ite_false]
  generalize manF binary128 x = m at *
  generalize exF binary128 x = e at *
  generalize hy : (if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat) = y at h
  have ht : (if 0 ≤ e then (if e < 64 then m % 2 ^ 64 * 2 ^ e.toNat % 2 ^ 64 else 0)
      else m / 2 ^ (-e).toNat % 2 ^ 64) = y % 2 ^ 64 := by
    by_cases he : 0 ≤ e
    · rw [ite_eq_left he] at hy ⊢
      subst hy
      split
      · rw [Nat.mod_mul_mod]
      · obtain ⟨k, hk⟩ : ∃ k, e.toNat = 64 + k := ⟨e.toNat - 64, by omega⟩
        rw [hk, Nat.pow_add, Nat.mul_left_comm, Nat.mul_mod_right]
    · rw [ite_eq_right he] at hy ⊢
      rw [hy]
  rw [ht]
  have : signF binary128 x = 0 ∨ signF binary128 x = 1 := by omega
  rcases this with hs | hs
  · simp only [hs, signed, Nat.zero_ne_one, beq_iff_eq, ite_false, not_true_eq_false] at h ⊢
    subst h; omega
  · simp only [hs, signed, beq_self_eq_true, ite_true, Nat.one_ne_zero, not_false_eq_true] at h ⊢
    subst h; omega

/-! ## Sums and differences -/

theorem ite_bit (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) ≤ 1 := by split <;> omega

/-- The sum of two numbers of two words, with the carry. -/
theorem add_two {h l h' l' : Nat} (hl : l < 2 ^ 64) (hl' : l' < 2 ^ 64) :
    (h + (h' + if (l + l') % 2 ^ 64 < l' then 1 else 0)) * 2 ^ 64 + (l + l') % 2 ^ 64 =
      (h * 2 ^ 64 + l) + (h' * 2 ^ 64 + l') := by
  split <;> omega

/-- The difference of two numbers of two words, with the borrow. -/
theorem sub_two {h l h' l' : Nat} (hl : l < 2 ^ 64) (hl' : l' < 2 ^ 64)
    (hle : h' < h ∨ (h = h' ∧ l' < l)) :
    h' + (if l < l' then 1 else 0) ≤ h ∧ (h - (h' + if l < l' then 1 else 0)) * 2 ^ 64 +
      (l + 2 ^ 64 - l') % 2 ^ 64 = (h * 2 ^ 64 + l) - (h' * 2 ^ 64 + l') := by
  split <;> refine ⟨by omega, ?_⟩ <;> omega

/-- A lost digit is marked in the low word. -/
theorem jam_low {W k : Nat} (h : W % 2 ^ k ≠ 0) :
    W / 2 ^ k / 2 ^ 64 * 2 ^ 64 + (W / 2 ^ k % 2 ^ 64 ||| 1) = jam W k ∧
      (W / 2 ^ k % 2 ^ 64 ||| 1) < 2 ^ 64 := by
  unfold jam
  rw [or_one]
  generalize W / 2 ^ k = X
  simp only [h, ne_eq, not_false_eq_true, true_and]
  split <;> constructor <;> omega

/-! ## Products -/

/-- The carry of a sum of two words. -/
theorem carry {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ∃ k, k ≤ 1 ∧ (if (a + b) % 2 ^ 64 < b then 1 else 0) = k ∧ a + b = k * 2 ^ 64 + (a + b) % 2 ^ 64 := by
  by_cases h : (a + b) % 2 ^ 64 < b
  · exact ⟨1, by omega, ite_eq_left h, by omega⟩
  · exact ⟨0, by omega, ite_eq_right h, by omega⟩

/-- The product of two numbers of two words, from the four products of
words: its words from the lowest, with the carries. -/
theorem mul_sum {A C D E u c w v z y : Nat} (hC : C < 2 ^ 113) (hD : D < 2 ^ 113) (hA : A < 2 ^ 128)
    (hu : u = (A / 2 ^ 64 + C % 2 ^ 64) % 2 ^ 64)
    (hc : c = C / 2 ^ 64 + if u < C % 2 ^ 64 then 1 else 0)
    (hw : w = (u + D % 2 ^ 64) % 2 ^ 64)
    (hv : v = c + (D / 2 ^ 64 + if w < D % 2 ^ 64 then 1 else 0))
    (hz : z = (v + E % 2 ^ 64) % 2 ^ 64)
    (hy : y = E / 2 ^ 64 + if z < E % 2 ^ 64 then 1 else 0) :
    A % 2 ^ 64 = ((E * 2 ^ 64 + (C + D)) * 2 ^ 64 + A) % 2 ^ 64 ∧
    w = ((E * 2 ^ 64 + (C + D)) * 2 ^ 64 + A) / 2 ^ 64 % 2 ^ 64 ∧
    y * 2 ^ 64 + z = ((E * 2 ^ 64 + (C + D)) * 2 ^ 64 + A) / 2 ^ 64 / 2 ^ 64 ∧ v < 2 ^ 51 := by
  have e : (E * 2 ^ 64 + (C + D)) * 2 ^ 64 + A = A + 2 ^ 64 * (E * 2 ^ 64 + (C + D)) := by
    rw [Nat.mul_comm (2 ^ 64) (E * 2 ^ 64 + (C + D)), Nat.add_comm]
  rw [e, Nat.add_mul_div_left _ _ (two_pow_pos 64), Nat.add_mul_mod_self_left]
  have hA' : A / 2 ^ 64 < 2 ^ 64 := by apply Nat.div_lt_of_lt_mul; exact hA
  have hC' : C / 2 ^ 64 < 2 ^ 49 := by apply Nat.div_lt_of_lt_mul; exact hC
  have hD' : D / 2 ^ 64 < 2 ^ 49 := by apply Nat.div_lt_of_lt_mul; exact hD
  have eC := words C
  have eD := words D
  have eE := words E
  have lC := Nat.mod_lt C (two_pow_pos 64)
  have lD := Nat.mod_lt D (two_pow_pos 64)
  have lE := Nat.mod_lt E (two_pow_pos 64)
  clear hA hC hD e
  generalize A / 2 ^ 64 = a1 at *
  generalize C / 2 ^ 64 = c1 at *
  generalize C % 2 ^ 64 = c0 at *
  generalize D / 2 ^ 64 = d1 at *
  generalize D % 2 ^ 64 = d0 at *
  generalize E / 2 ^ 64 = e1 at *
  generalize E % 2 ^ 64 = e0 at *
  subst eC eD
  obtain ⟨k1, p1, q1, r1⟩ := carry hA' lC
  rw [← hu] at q1 r1
  rw [q1] at hc
  have hul : u < 2 ^ 64 := by rw [hu]; exact Nat.mod_lt _ (by decide)
  obtain ⟨k2, p2, q2, r2⟩ := carry hul lD
  rw [← hw] at q2 r2
  rw [q2] at hv
  have hwl : w < 2 ^ 64 := by rw [hw]; exact Nat.mod_lt _ (by decide)
  have hvl : v < 2 ^ 51 := by omega
  obtain ⟨k3, p3, q3, r3⟩ := carry (Nat.lt_trans hvl (by decide)) lE
  rw [← hz] at q3 r3
  rw [q3] at hy
  clear hu hw hz q1 q2 q3 hul
  have h3 : a1 + (E * 2 ^ 64 + (c1 * 2 ^ 64 + c0 + (d1 * 2 ^ 64 + d0))) = w + 2 ^ 64 * (E + v) := by omega
  rw [h3, Nat.add_mul_div_left _ _ (two_pow_pos 64), Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hwl,
    Nat.mod_eq_of_lt hwl]
  refine ⟨rfl, rfl, ?_, hvl⟩
  rw [hy, Nat.add_mul, Nat.zero_add]
  exact aux r3 eE
where
  aux {p q z e v e0 : Nat} (h1 : v + e0 = q + z) (h2 : p + e0 = e) : p + q + z = e + v := by omega

/-- The product of two numbers of two words. -/
theorem mul_words (h l h' l' : Nat) : (h * 2 ^ 64 + l) * (h' * 2 ^ 64 + l') =
    (h * h' * 2 ^ 64 + (l * h' + h * l')) * 2 ^ 64 + l * l' := by
  generalize 2 ^ 64 = B
  have e1 : h * B * (h' * B) = h * h' * B * B := by
    rw [Nat.mul_mul_mul_comm, Nat.mul_assoc (h * h')]
  have e2 : l * (h' * B) = l * h' * B := (Nat.mul_assoc ..).symm
  have e3 : h * B * l' = h * l' * B := Nat.mul_right_comm ..
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, e1, e2, e3]
  omega

/-- A shift by less than 64 digits of a number of three words, when two
are left. -/
theorem shr3 {T k : Nat} (h0 : 0 < k) (hk : k < 64) (hT : T / 2 ^ k < 2 ^ 128) :
    (T % 2 ^ 64 / 2 ^ k ||| T / 2 ^ 64 % 2 ^ 64 * 2 ^ (64 - k) % 2 ^ 64) = T / 2 ^ k % 2 ^ 64 ∧
    (T / 2 ^ 64 % 2 ^ 64 / 2 ^ k ||| T / 2 ^ 64 / 2 ^ 64 * 2 ^ (64 - k) % 2 ^ 64) = T / 2 ^ k / 2 ^ 64 ∧
    T % 2 ^ 64 % 2 ^ k = T % 2 ^ k := by
  have l0 := Nat.mod_lt T (two_pow_pos 64)
  have l1 := Nat.mod_lt (T / 2 ^ 64) (two_pow_pos 64)
  obtain ⟨a1, a2, a3⟩ := shr_words (h := T / 2 ^ 64) l0 h0 hk
  obtain ⟨b1, -, -⟩ := shr_words (h := T / 2 ^ 64 / 2 ^ 64) l1 h0 hk
  rw [words] at a1 a2 a3 b1
  rw [Nat.mod_mul_mod, a1, b1, a2]
  refine ⟨rfl, ?_, a3.symm⟩
  apply Nat.mod_eq_of_lt
  apply Nat.div_lt_of_lt_mul
  exact hT

/-- The digits of a number that are left when those of `P / 2^128` are cut
off. -/
theorem top_digits {P l : Nat} (h0 : P / 2 ^ 64 / 2 ^ 64 ≠ 0) (hl : blen (P / 2 ^ 64 / 2 ^ 64) = l) :
    P / 2 ^ l < 2 ^ 128 ∧ 2 ^ 127 ≤ P / 2 ^ l := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add] at h0 hl
  obtain ⟨b1, b2⟩ := log2_bounds h0
  rw [blen_ne h0] at hl
  rw [hl] at b2
  have hp := two_pow_pos (64 + 64)
  constructor
  · apply Nat.div_lt_of_lt_mul
    exact (Nat.div_lt_iff_lt_mul hp).1 b2
  · apply (Nat.le_div_iff_mul_le (two_pow_pos l)).2
    have h1 := (Nat.le_div_iff_mul_le hp).1 b1
    rw [← Nat.pow_add] at h1 ⊢
    rw [show 127 + l = (P / 2 ^ (64 + 64)).log2 + (64 + 64) by omega]
    exact h1

/-! ## Comparison -/

/-- The order of two numbers of two words. -/
theorem words_cmp {h l h' l' : Nat} (hl : l < 2 ^ 64) (hl' : l' < 2 ^ 64) :
    (h * 2 ^ 64 + l < h' * 2 ^ 64 + l' ↔ h < h' ∨ (h = h' ∧ l < l')) ∧
    (h * 2 ^ 64 + l = h' * 2 ^ 64 + l' ↔ h = h' ∧ l = l') ∧ (h * 2 ^ 64 + l = 0 ↔ h = 0 ∧ l = 0) := by
  refine ⟨mag_lt hl hl', ?_, ?_⟩ <;> omega

end safecc.Front.Fp
