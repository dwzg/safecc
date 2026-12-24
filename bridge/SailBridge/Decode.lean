-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Interp

/-!
# Lemmas for the Sail decoder

The Sail decoder (`encdec_backwards`, behind `ext_decode`) tries the
encodings of the model one after the other. Each try tests fields of the
word, cut out with `Sail.BitVec.extractLsb`, against constants. These
lemmas turn such a test into arithmetic on the word's value, which
`omega` decides from what is known of the word, and evaluate the
decoders of the fields.
-/

namespace SailBridge

open_model

theorem beq_toNat {n : Nat} (a b : BitVec n) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h, this]

theorem sail_extract_toNat {w : Nat} (x : BitVec w) (hi lo : Nat) :
    (Sail.BitVec.extractLsb x hi lo).toNat = x.toNat / 2 ^ lo % 2 ^ (hi - lo + 1) := by
  simp [Sail.BitVec.extractLsb, Nat.shiftRight_eq_div_pow]

theorem dec_false {p : Prop} [Decidable p] (h : ¬p) : decide p = false := by simp [h]

theorem dec_true {p : Prop} [Decidable p] (h : p) : decide p = true := by simp [h]

/-- With 32 registers (no `E` base), every 5-bit field names a register. -/
theorem reg_matches (x : BitVec 5) : encdec_reg_backwards_matches x = true := rfl

theorem run_reg_backwards (x : BitVec 5) (σ : SState) :
    run (encdec_reg_backwards x) σ = .ok (.Regidx x, σ) := by
  obtain ⟨⟨n, hn⟩⟩ := x
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | n + 32, h => exact absurd h (by omega)

/-- A bit of a word, as arithmetic. -/
theorem access_eq_zero {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) (h : x.toNat / 2 ^ i % 2 = 0) :
    BitVec.access x i = 0#1 := by
  have : x.getLsbD i = false := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp [h]
  rw [BitVec.getLsbD_eq_getElem hi] at this
  simp [BitVec.access, hi, this]

end SailBridge
