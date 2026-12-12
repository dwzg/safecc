-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Clauses
import SailBridge.Step
import SailBridge.OpImm
import SailBridge.Op

/-!
# The `M` extension's operations, and every register-register step

`mul`, `div`, `divu`, `rem` and `remu` (RISC-V Unprivileged ISA, "M"
Extension for Integer Multiplication and Division), at `XLEN` 64. They
are the five operations of the extension safecc emits; `mulh`, `mulhsu`,
`mulhu` and the `W` forms are not in safecc's instruction set.
- `run_decode_mul`, `run_decode_div`, `run_decode_rem`: Sail's decoder on
  a word with the `OP` opcode and `funct7` 1 (clauses 36 to 38). Each
  clause asks whether the `M` extension is enabled, which holds when
  `misa.M` is set (`run_ext_M`; `MConfig.misaM`).
- `run_execute_mul`, `run_execute_div`, `run_execute_rem`: `execute`
  writes `mulValue`, `divValue`, `remValue` of the source registers.
- `mul_value`, `div_value`, `rem_value`: those are the values of safecc's
  `ROp.eval`. Sail computes on unbounded integers and truncates, so the
  proofs are about integers: the low half of a product is the same for
  signed and unsigned operands, and a signed quotient leaves the range
  only for `-2^63 / -1` (`tdiv_overflow`).
- `try_step_op`: **the step agrees** for every register-register
  instruction safecc decodes, the base ones (`try_step_rtype`) and these
  five, except the `NTL` hint encodings.
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- With `misa.M` set, the `M` extension is enabled. -/
theorem run_ext_M (σ : SState) (h : _get_Misa_M (σ.read .misa) = 1#1) :
    run (currentlyEnabled .Ext_M) σ = .ok (true, σ) := by
  simp only [currentlyEnabled, hartSupports]
  sail_eval [h]

/-- `funct3` 0 is the low half of the signed product. -/
theorem mul_op_backwards_0 (σ : SState) :
    encdec_mul_op_backwards_matches 0#3 = true ∧
      run (encdec_mul_op_backwards 0#3) σ =
        .ok ({ result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }, σ) := ⟨rfl, rfl⟩

/-- Sail's decoder on a word with the `OP` opcode, `funct7` 1 and `funct3`
0, with the `M` extension on: `MUL` for the low half of the signed
product (clause 36). -/
theorem run_decode_mul (w : BitVec 32) (σ : SState) (hm : _get_Misa_M (σ.read .misa) = 1#1)
    (hop : w.toNat % 128 = 51) (hf7 : w.toNat / 33554432 % 128 = 1) (hf3 : w.toNat / 4096 % 8 = 0) :
    run (ext_decode w) σ = .ok (.Make_instruction_M (.MUL (.Regidx (Sail.BitVec.extractLsb w 24 20),
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7),
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })), σ) := by
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  have h3 : Sail.BitVec.extractLsb w 14 12 = 0#3 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; simpa using hf3
  dec_clause [decTry36, h3, (mul_op_backwards_0 σ).1, (mul_op_backwards_0 σ).2, run_orM, run_ext_M σ hm]

/-- Every bit is a boolean. -/
theorem bool_bit_matches (x : BitVec 1) : bool_bit_backwards_matches x = true := by
  obtain ⟨⟨n, hn⟩⟩ := x
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => exact absurd h (by omega)

/-- The boolean of a bit: whether it is one. -/
theorem bool_bit_eq (x : BitVec 1) : bool_bit_backwards x = decide (x.toNat = 1) := by
  obtain ⟨⟨n, hn⟩⟩ := x
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => exact absurd h (by omega)

/-- Sail's decoder on a word with the `OP` opcode, `funct7` 1 and `funct3`
4 (`div`) or 5 (`divu`), with the `M` extension on: `DIV`, unsigned for
`divu` (clause 37). -/
theorem run_decode_div (w : BitVec 32) (σ : SState) (u : Bool)
    (hm : _get_Misa_M (σ.read .misa) = 1#1) (hop : w.toNat % 128 = 51)
    (hf7 : w.toNat / 33554432 % 128 = 1) (hf3 : w.toNat / 4096 % 8 = if u then 5 else 4) :
    run (ext_decode w) σ = .ok (.Make_instruction_D (.DIV (.Regidx (Sail.BitVec.extractLsb w 24 20),
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7), u)), σ) := by
  have hu : bool_bit_backwards (Sail.BitVec.extractLsb w 12 12) = u := by
    rw [bool_bit_eq, sail_extract_toNat]
    cases u <;> simp at hf3 ⊢ <;> omega
  have hf : w.toNat / 8192 % 4 = 2 := by cases u <;> simp at hf3 <;> omega
  clear hf3
  rw [← hu, ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  dec_clause [decTry37, run_ext_M σ hm, bool_bit_matches]

/-- Sail's decoder on a word with the `OP` opcode, `funct7` 1 and `funct3`
6 (`rem`) or 7 (`remu`), with the `M` extension on: `REM`, unsigned for
`remu` (clause 38). -/
theorem run_decode_rem (w : BitVec 32) (σ : SState) (u : Bool)
    (hm : _get_Misa_M (σ.read .misa) = 1#1) (hop : w.toNat % 128 = 51)
    (hf7 : w.toNat / 33554432 % 128 = 1) (hf3 : w.toNat / 4096 % 8 = if u then 7 else 6) :
    run (ext_decode w) σ = .ok (.Make_instruction_R (.REM (.Regidx (Sail.BitVec.extractLsb w 24 20),
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7), u)), σ) := by
  have hu : bool_bit_backwards (Sail.BitVec.extractLsb w 12 12) = u := by
    rw [bool_bit_eq, sail_extract_toNat]
    cases u <;> simp at hf3 ⊢ <;> omega
  have hf : w.toNat / 8192 % 4 = 3 := by cases u <;> simp at hf3 <;> omega
  clear hf3
  rw [← hu, ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  dec_clause [decTry38, run_ext_M σ hm, bool_bit_matches]

/-- The value the model's `MUL` writes for `mul`: the low half of the product. -/
def mulValue (a b : BitVec 64) : BitVec 64 :=
  mult_to_bits_half (l := 64) .Signed .Signed a b .Low

/-- The value the model's `DIV` instruction writes. -/
def divValue (u : Bool) (a b : BitVec 64) : BitVec 64 :=
  let rs1_int := if u then BitVec.toNatInt a else BitVec.toInt a
  let rs2_int := if u then BitVec.toNatInt b else BitVec.toInt b
  let quotient := if rs2_int == 0 then Neg.neg 1 else Int.tdiv rs1_int rs2_int
  let quotient := if (!u) && (quotient ≥b (2 ^i (Functions.xlen -i 1))) then Neg.neg (2 ^i (Functions.xlen -i 1)) else quotient
  to_bits_truncate (l := 64) quotient

/-- The value the model's `REM` instruction writes. -/
def remValue (u : Bool) (a b : BitVec 64) : BitVec 64 :=
  let rs1_int := if u then BitVec.toNatInt a else BitVec.toInt a
  let rs2_int := if u then BitVec.toNatInt b else BitVec.toInt b
  to_bits_truncate (l := 64) (if rs2_int == 0 then rs1_int else Int.tmod rs1_int rs2_int)

/-- The model's `MUL` for the low half of the signed product writes
`mulValue` of the two source registers. -/
theorem run_execute_mul (rs2 rs1 rd : BitVec 5) (σ : SState) :
    run (execute (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (mulValue (σ.getX rs1.toNat) (σ.getX rs2.toNat))) := by
  sail_eval [execute, execute_Make_instruction_M, run_rX_bits]
  erw [run_wX_bits]
  rfl

/-- The model's `DIV` writes `divValue` of the two source registers. -/
theorem run_execute_div (rs2 rs1 rd : BitVec 5) (u : Bool) (σ : SState) :
    run (execute (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, u)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (divValue u (σ.getX rs1.toNat) (σ.getX rs2.toNat))) := by
  sail_eval [execute, execute_Make_instruction_D, run_rX_bits, run_wX_bits]
  rfl

/-- The model's `REM` writes `remValue` of the two source registers. -/
theorem run_execute_rem (rs2 rs1 rd : BitVec 5) (u : Bool) (σ : SState) :
    run (execute (.Make_instruction_R (.REM (.Regidx rs2, .Regidx rs1, .Regidx rd, u)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (remValue u (σ.getX rs1.toNat) (σ.getX rs2.toNat))) := by
  sail_eval [execute, execute_Make_instruction_R, run_rX_bits, run_wX_bits]
  rfl

open safecc.Rv in
/-- Sail's truncation of an integer to 64 bits is safecc's `trunc`. -/
theorem to_bits_truncate_toNat (z : Int) : (to_bits_truncate (l := 64) z).toNat = safecc.Rv.trunc 64 z := by
  simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, safecc.Rv.trunc]
  omega

open safecc.Rv in
/-- Truncating a word's signed value gives the word back. -/
theorem trunc_toInt (x : BitVec 64) : safecc.Rv.trunc 64 x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [safecc.Rv.trunc]; split <;> omega

open safecc.Rv in
/-- Sail's `mul` is safecc's: the low 64 bits of the product do not
depend on reading the operands as signed or unsigned. -/
theorem mul_value (a b : BitVec 64) : (mulValue a b).toNat = ROp.eval 64 .mul a.toNat b.toNat := by
  have h : ∀ z : Int, (Sail.BitVec.extractLsb (to_bits_truncate (l := 128) z) 63 0).toNat = safecc.Rv.trunc 64 z := by
    intro z
    simp only [sail_extract_toNat, to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, safecc.Rv.trunc]
    omega
  have hm : ∀ x : BitVec 64, x.toInt % 2 ^ 64 = (x.toNat : Int) % 2 ^ 64 := by
    intro x; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  refine (h (a.toInt * b.toInt)).trans ?_
  simp only [ROp.eval, safecc.Rv.trunc]
  rw [Int.mul_emod, hm, hm, ← Int.mul_emod]


/-- The quotient of two integers in the signed 64-bit range, the divisor
not zero, leaves the range only for `-2^63 / -1`. -/
theorem tdiv_overflow (x y : Int) (hx : -2 ^ 63 ≤ x ∧ x < 2 ^ 63) (hy : -2 ^ 63 ≤ y ∧ y < 2 ^ 63)
    (h0 : y ≠ 0) : 2 ^ 63 ≤ x.tdiv y ↔ x = -2 ^ 63 ∧ y = -1 := by
  by_cases h1 : y = 1
  · subst h1; rw [Int.tdiv_one]; omega
  by_cases h2 : y = -1
  · subst h2; rw [Int.tdiv_neg, Int.tdiv_one]; omega
  · have h3 : 2 ≤ y.natAbs := by omega
    have h4 : x.natAbs / y.natAbs ≤ x.natAbs / 2 := Nat.div_le_div_left h3 (by decide)
    have h5 : (x.tdiv y).natAbs = x.natAbs / y.natAbs := Int.natAbs_tdiv x y
    omega

/-- A word's signed value is in the signed range. -/
theorem asSigned_bounds (x : BitVec 64) :
    -2 ^ 63 ≤ safecc.Rv.asSigned 64 x.toNat ∧ safecc.Rv.asSigned 64 x.toNat < 2 ^ 63 := by
  have := x.isLt
  simp only [safecc.Rv.asSigned]; split <;> omega

/-- A word's signed value is zero exactly when the word is. -/
theorem asSigned_eq_zero (x : BitVec 64) : safecc.Rv.asSigned 64 x.toNat = 0 ↔ x.toNat = 0 := by
  have := x.isLt
  simp only [safecc.Rv.asSigned]; split <;> omega

/-- The model's `2 ^ (xlen - 1)`. -/
theorem pow_xlen : (2 : Int) ^ ((Functions.xlen : Int) - 1) = 2 ^ 63 := rfl

open safecc.Rv in
/-- Sail's `div` and `divu` are safecc's (RISC-V Unprivileged ISA, "Division
Operations": by zero all ones, the signed overflow the dividend). -/
theorem div_value (u : Bool) (a b : BitVec 64) :
    (divValue u a b).toNat = ROp.eval 64 (if u then .divu else .div) a.toNat b.toNat := by
  cases u
  · simp only [divValue, to_bits_truncate_toNat, ROp.eval, Bool.false_eq_true, ↓reduceIte, toInt_asSigned,
      Bool.not_false, Bool.true_and, beq_iff_eq, asSigned_eq_zero, pow_xlen, decide_eq_true_eq, ge_iff_le]
    by_cases hb : b.toNat = 0
    · simp only [hb, ↓reduceIte]; rfl
    · have ho := tdiv_overflow _ _ (asSigned_bounds a) (asSigned_bounds b) (mt (asSigned_eq_zero b).1 hb)
      simp only [hb, ↓reduceIte, ho]
      split
      · next h =>
        have h1 := h.1; have := a.isLt
        simp only [asSigned] at h1
        simp only [safecc.Rv.trunc]
        split at h1 <;> omega
      · rfl
  · have ha := a.isLt
    simp only [divValue, to_bits_truncate_toNat, ROp.eval, ↓reduceIte, BitVec.toNatInt, Int.ofNat_eq_natCast, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, beq_iff_eq]
    by_cases hb : b.toNat = 0
    · simp only [hb, Int.natCast_eq_zero, ↓reduceIte]; rfl
    · have hb' : ¬((b.toNat : Int) = 0) := by omega
      have hq : a.toNat / b.toNat ≤ a.toNat := Nat.div_le_self _ _
      simp only [hb, hb', ↓reduceIte, ← Int.ofNat_tdiv, trunc_natCast]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq ha)

open safecc.Rv in
/-- Sail's `rem` and `remu` are safecc's (by zero the dividend, the signed
overflow zero). -/
theorem rem_value (u : Bool) (a b : BitVec 64) :
    (remValue u a b).toNat = ROp.eval 64 (if u then .remu else .rem) a.toNat b.toNat := by
  cases u
  · simp only [remValue, to_bits_truncate_toNat, ROp.eval, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
      toInt_asSigned, asSigned_eq_zero]
    by_cases hb : b.toNat = 0
    · simp only [hb, ↓reduceIte, ← toInt_asSigned, trunc_toInt]
    · simp only [hb, ↓reduceIte]
      split
      · next h => rw [h.1, h.2]; rfl
      · rfl
  · have ha := a.isLt
    simp only [remValue, to_bits_truncate_toNat, ROp.eval, ↓reduceIte, BitVec.toNatInt, Int.ofNat_eq_natCast, beq_iff_eq]
    by_cases hb : b.toNat = 0
    · simp only [hb, Int.natCast_eq_zero, ↓reduceIte, trunc_natCast]; omega
    · have hb' : ¬((b.toNat : Int) = 0) := by omega
      have hq : a.toNat % b.toNat ≤ a.toNat := Nat.mod_le _ _
      simp only [hb, hb', ↓reduceIte, ← Int.ofNat_tmod, trunc_natCast]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq ha)

/-- **The step agrees** for every register-register instruction: on a
word safecc decodes as `.op`, from states that agree, the model's
`try_step` and safecc's `fstep` reach states that agree, and the model's
configuration holds again. Not covered: `add` with `rd` and `rs1` zero,
which the model may decode as an `NTL` hint. -/
theorem try_step_op {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.ROp} {rd rs1 rs2 : safecc.Rv.Reg}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.op o rd rs1 rs2))
    (hz : ¬(o = .add ∧ rd = 0 ∧ rs1 = 0))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hof, hrd, hrs1, hrs2⟩ := decode_op hd'
  obtain ⟨h7, h3⟩ := ofF_fields hof
  cases o
  case mul =>
    exact try_step_op_of hX n hag hc hd hs hpma hx hlo _ mulValue
      (fun σ0 h0 => run_decode_mul _ σ0 h0.misaM hop h7 h3)
      (fun σ0 => by rw [run_execute_mul, hrd, hrs1, hrs2]) mul_value
  case div =>
    exact try_step_op_of hX n hag hc hd hs hpma hx hlo _ (divValue false)
      (fun σ0 h0 => run_decode_div _ σ0 false h0.misaM hop h7 h3)
      (fun σ0 => by rw [run_execute_div, hrd, hrs1, hrs2]) (div_value false)
  case divu =>
    exact try_step_op_of hX n hag hc hd hs hpma hx hlo _ (divValue true)
      (fun σ0 h0 => run_decode_div _ σ0 true h0.misaM hop h7 h3)
      (fun σ0 => by rw [run_execute_div, hrd, hrs1, hrs2]) (div_value true)
  case rem =>
    exact try_step_op_of hX n hag hc hd hs hpma hx hlo _ (remValue false)
      (fun σ0 h0 => run_decode_rem _ σ0 false h0.misaM hop h7 h3)
      (fun σ0 => by rw [run_execute_rem, hrd, hrs1, hrs2]) (rem_value false)
  case remu =>
    exact try_step_op_of hX n hag hc hd hs hpma hx hlo _ (remValue true)
      (fun σ0 h0 => run_decode_rem _ σ0 true h0.misaM hop h7 h3)
      (fun σ0 => by rw [run_execute_rem, hrd, hrs1, hrs2]) (rem_value true)
  all_goals exact try_step_rtype hX n hag hc hd (by simp [BaseROp]) hz hs hpma hx hlo

end SailBridge
