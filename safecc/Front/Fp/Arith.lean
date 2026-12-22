-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Round

/-!
# The arithmetic of the functions against the model

For each function for floating-point arithmetic, that what its steps
compute is what the model `safecc.C.Ieee` says: facts on natural numbers
and integers, without the C program. They hold for the formats of at most
64 bits (`IsF`).
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-- The formats of `float` and `double` (§F.2). -/
def IsF (f : Format) : Prop := f = binary32 ∨ f = binary64

/-- What the functions need of the parameters of a format. -/
structure Fits (f : Format) : Prop where
  mb2 : 2 ≤ f.mbits
  mb52 : f.mbits ≤ 52
  eb2 : 2 ≤ f.ebits
  eb11 : f.ebits ≤ 11
  width : f.width = f.mbits + f.ebits + 1
  bias1 : 1 ≤ f.bias
  bias2 : f.bias ≤ 1023
  emask : f.emask = 2 * f.bias + 1
  pow : 2 ^ f.ebits = 2 * f.bias + 2
  emin : f.emin = 1 - f.bias
  /-- The exponent field has the place it needs above the fraction. -/
  top : (f.emask + 1) * 2 ^ f.mbits = 2 ^ (f.mbits + f.ebits)
  sign : 2 ^ (f.mbits + f.ebits) ≤ 2 ^ 63

/-- What the facts below need of a format, of any width. -/
structure Shape (f : Format) : Prop where
  mb2 : 2 ≤ f.mbits
  eb2 : 2 ≤ f.ebits
  width : f.width = f.mbits + f.ebits + 1
  bias1 : 1 ≤ f.bias
  emask : f.emask = 2 * f.bias + 1
  pow : 2 ^ f.ebits = 2 * f.bias + 2
  emin : f.emin = 1 - f.bias
  top : (f.emask + 1) * 2 ^ f.mbits = 2 ^ (f.mbits + f.ebits)

theorem Fits.shape {f : Format} (h : Fits f) : Shape f :=
  ⟨h.mb2, h.eb2, h.width, h.bias1, h.emask, h.pow, h.emin, h.top⟩

instance {f : Format} : Coe (Fits f) (Shape f) := ⟨Fits.shape⟩

theorem shape128 : Shape binary128 := by constructor <;> decide

theorem IsF.fits {f : Format} (h : IsF f) : Fits f := by
  rcases h with rfl | rfl <;> constructor <;> decide

theorem IsF.shape {f : Format} (h : IsF f) : Shape f := h.fits.shape

/-- The number of digits of `m`. -/
def blen (m : Nat) : Nat := if m = 0 then 0 else m.log2 + 1

theorem blen_ne {m : Nat} (h : m ≠ 0) : blen m = m.log2 + 1 := by simp [blen, h]

theorem blen_shift {m k : Nat} (h : m / 2 ^ k ≠ 0) : blen m = blen (m / 2 ^ k) + k := by
  have hm : m ≠ 0 := by rintro rfl; simp at h
  rw [blen_ne hm, blen_ne h, log2_shift h]; omega

theorem blen_small {m : Nat} (h : m < 2) : blen m = m := by
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl
  · rfl
  · decide

theorem blen_le {m k : Nat} (h : m < 2 ^ k) : blen m ≤ k := by
  unfold blen
  split
  · omega
  · rename_i h0
    have := (Nat.log2_lt h0).2 h; omega

/-! ## Taking a datum apart -/

/-- The fields of an encoding. -/
def expF (f : Format) (b : Nat) : Nat := b / 2 ^ f.mbits % 2 ^ f.ebits
def fracF (f : Format) (b : Nat) : Nat := b % 2 ^ f.mbits
def signF (f : Format) (b : Nat) : Nat := b / 2 ^ (f.mbits + f.ebits) % 2

/-- What `unpack` says of an encoding: 2 for a NaN, 1 for an infinity, 0
for a finite number. -/
def clsF (f : Format) (b : Nat) : Nat :=
  if expF f b = f.emask then (if fracF f b = 0 then 1 else 2) else 0

/-- The digits and the exponent it gives for a finite number. -/
def manF (f : Format) (b : Nat) : Nat :=
  if expF f b = f.emask ∨ expF f b = 0 then fracF f b else fracF f b + 2 ^ f.mbits
def exF (f : Format) (b : Nat) : Int :=
  if expF f b = f.emask ∨ expF f b = 0 then 1 - f.bias - f.mbits else expF f b - f.bias - f.mbits

theorem signF_lt (f : Format) (b : Nat) : signF f b < 2 := Nat.mod_lt _ (by decide)

theorem decode_eq {f : Format} (hf : Shape f) (b : Nat) :
    decode f b = if clsF f b = 2 then .nan else if clsF f b = 1 then .inf (signF f b == 1)
      else .fin (signF f b == 1) (manF f b) (exF f b) := by
  have hm := hf.emask
  have hw : f.width - 1 = f.mbits + f.ebits := by rw [hf.width]; omega
  unfold decode clsF manF exF signF
  simp only [hw, hf.emin, ← show expF f b = b / 2 ^ f.mbits % 2 ^ f.ebits from rfl,
    ← show fracF f b = b % 2 ^ f.mbits from rfl]
  by_cases h1 : expF f b = f.emask
  · by_cases h2 : fracF f b = 0 <;> simp [h1, h2]
  · by_cases h2 : expF f b = 0
    · have : ¬ 0 = f.emask := by omega
      simp [h2, this]
    · simp [h1, h2]

theorem manF_lt {f : Format} (b : Nat) : manF f b < 2 ^ (f.mbits + 1) := by
  have : fracF f b < 2 ^ f.mbits := Nat.mod_lt _ (two_pow_pos _)
  unfold manF; rw [Nat.pow_succ]; split <;> omega

/-- A number whose exponent is not the least has its leading digit. -/
theorem manF_norm {f : Format} {b : Nat} (h : exF f b ≠ 1 - f.bias - f.mbits) :
    2 ^ f.mbits ≤ manF f b := by
  unfold exF at h; unfold manF
  split at h
  · exact absurd rfl h
  · rename_i h'; rw [ite_eq_right h']; omega

theorem expF_le {f : Format} (hf : Shape f) (b : Nat) : expF f b ≤ f.emask := by
  have := Nat.mod_lt (b / 2 ^ f.mbits) (two_pow_pos f.ebits)
  have h1 := hf.pow; have h2 := hf.emask
  show b / 2 ^ f.mbits % 2 ^ f.ebits ≤ _
  omega

theorem exF_bounds {f : Format} (hf : Shape f) (b : Nat) :
    1 - (f.bias : Int) - f.mbits ≤ exF f b ∧ exF f b ≤ f.bias + 1 := by
  have := expF_le hf b; have := hf.emask
  unfold exF; split <;> omega

/-! ## Signs and infinities -/

theorem sign_eq {f : Format} (hf : Shape f) {n : Nat} (hn : n < 2) :
    n * 2 ^ (f.mbits + f.ebits) = f.sign (n == 1) := by
  have hw : f.width - 1 = f.mbits + f.ebits := by rw [hf.width]; omega
  have : n = 0 ∨ n = 1 := by omega
  unfold Format.sign
  rw [hw]
  rcases this with rfl | rfl <;> simp

theorem sign_lt {f : Format} (hf : Fits f) {n : Nat} (hn : n < 2) :
    f.sign (n == 1) < 18446744073709551616 := by
  have h1 := hf.sign
  rw [← sign_eq hf.shape hn]
  have : n * 2 ^ (f.mbits + f.ebits) ≤ 1 * 2 ^ (f.mbits + f.ebits) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem inf_lt {f : Format} (hf : Shape f) : f.emask * 2 ^ f.mbits < 2 ^ (f.mbits + f.ebits) := by
  have h1 := hf.top; have h2 := two_pow_pos f.mbits
  rw [Nat.add_mul] at h1; omega

/-- The sign and the other bits do not overlap. -/
theorem sign_or {f : Format} (hf : Shape f) {n x : Nat} (hn : n < 2) (hx : x < 2 ^ (f.mbits + f.ebits)) :
    f.sign (n == 1) ||| x = f.sign (n == 1) + x := by
  rw [← sign_eq hf hn, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt hx n).symm

/-! ## Rounding, as the function does it -/

theorem mant_le (f : Format) {m : Nat} (hm : m ≠ 0) (e : Int) :
    mantOf m e (topOf f m e - f.mbits) ≤ 2 ^ (f.mbits + 1) := by
  obtain ⟨-, h2⟩ := log2_bounds hm
  have ht : e + m.log2 ≤ topOf f m e := by unfold topOf; omega
  generalize topOf f m e = top at *
  unfold mantOf
  split
  · have h3 : m * 2 ^ (e - (top - f.mbits)).toNat ≤ 2 ^ (m.log2 + 1) * 2 ^ (e - (top - f.mbits)).toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt h2)
    rw [← Nat.pow_add] at h3
    exact Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) (by omega))
  · have h3 : m < 2 ^ (top - f.mbits - e).toNat * 2 ^ (f.mbits + 1) := by
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    have h4 := Nat.div_lt_of_lt_mul h3
    unfold rne
    split <;> omega

theorem rne_big {m d : Nat} (hm : m < 2 ^ 64) (hd : 64 < d) : rne m d = 0 := by
  have h1 : 2 ^ 64 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  unfold rne
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]

theorem rne_64 {m : Nat} (hm : m < 2 ^ 64) : rne m 64 = if 2 ^ 63 < m then 1 else 0 := by
  unfold rne
  rw [Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm]
  simp

end safecc.Front.Fp
