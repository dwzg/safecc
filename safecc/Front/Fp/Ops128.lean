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

end safecc.Front.Fp
