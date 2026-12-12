-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Regs
import SailBridge.Decode
import SailBridge.Extensions
import safecc.Rv.Exec
import safecc.Rv.Encode

/-!
# Pilot: `addi`

The first instruction of the bridge (RISC-V Unprivileged ISA, "Integer
Register-Immediate Instructions"), at `XLEN` 64:
- `run_execute_addi`: what the Sail model's `execute` does with an `ADDI`
  instruction on a bridge state; `addi_agrees`: it writes the register
  that safecc's `IOp.eval` computes.
- `run_decode_addi`: Sail's decoder, on a word with the `OP-IMM` opcode
  and `funct3` 0, gives that `ADDI` instruction, whatever the other
  fields, and leaves the state alone. `decode_addi`: a word safecc's
  decoder reads as `addi` is such a word, with the same fields.
- `addi_decode_execute`: together, Sail decodes and executes such a word
  as safecc does.

The step around decoding and executing (`try_step`: fetch, the program
counter, interrupts) comes next (`docs/planning/06-sail-bridge.md`).
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- What Sail's `execute` does with `addi rd, rs1, imm`. -/
theorem run_execute_addi (imm : BitVec 12) (rs1 rd : BitVec 5) (σ : SState) :
    run (execute (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (σ.getX rs1.toNat + imm.signExtend 64)) := by
  simp only [execute, execute_Make_instruction_I, run_bind, run_rX_bits, run_wX_bits, Except.bind]
  rfl

/-- Sail's sum is safecc's `addi` on the immediate's value. -/
theorem addi_value (x : BitVec 64) (imm : BitVec 12) :
    (x + imm.signExtend 64).toNat = safecc.Rv.IOp.eval 64 .addi x.toNat imm.toInt := by
  simp only [safecc.Rv.IOp.eval, safecc.Rv.trunc, BitVec.toNat_add, BitVec.signExtend,
    BitVec.toNat_ofInt]
  have hx := x.isLt
  generalize x.toNat = a at hx ⊢
  generalize imm.toInt = t
  omega

/-- `addi` in the Sail model and in safecc write the same register with
the same value, so the integer registers stay in agreement. -/
theorem addi_agrees {s : safecc.Rv.State} {σ : SState} (h : RegsAgree s σ)
    (rd rs1 : safecc.Rv.Reg) (imm : BitVec 12) :
    RegsAgree (s.set rd (safecc.Rv.IOp.eval 64 .addi (s.get rs1) imm.toInt))
      (σ.setX rd.val (σ.getX rs1.val + imm.signExtend 64)) := by
  have := h.set rd (σ.getX rs1.val + imm.signExtend 64)
  rwa [addi_value, h rs1] at this

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
/-- Sail's decoder on a word with the `OP-IMM` opcode (`0010011`) and
`funct3` 0: `ADDI`, with the word's immediate and registers. The tries
before it (`ZICBOP`, `NTL`, `PAUSE`, `LPAD`, `UTYPE`, `JAL`, `JALR`,
`BTYPE`) fail on its fields. -/
theorem run_decode_addi (w : BitVec 32) (σ : SState) (hop : w.toNat % 128 = 19) (hf3 : w.toNat / 4096 % 8 = 0) :
    run (ext_decode w) σ = .ok (.Make_instruction_I (.ITYPE (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7), .ADDI)), σ) := by
  have h3 : Sail.BitVec.extractLsb w 14 12 = 0#3 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; simp; omega
  obtain ⟨b, hb⟩ := run_zicfilp σ
  unfold ext_decode encdec_backwards
  simp only [run_bind]
  have h7 : Sail.BitVec.extractLsb w 6 0 = 19#7 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; simp; omega
  repeat
    conv => lhs; arg 1; simp (disch := omega) only [h3, h7, hb, run_zihintpause, reg_matches,
      iop_matches_0, uop_matches_19, run_bind, except_bind_ok, run_reg_backwards, run_iop_backwards_0,
      beq_toNat, sail_extract_toNat, dec_false, dec_true,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.pow_zero,
      Nat.div_one, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, run_pure, Nat.reduceEqDiff, decide_false, decide_true]
    simp only [except_bind_ok]
    simp only [run_bind]
  conv => lhs; arg 1; simp (disch := omega) only [h3, h7, hb, run_zihintpause, reg_matches,
      iop_matches_0, uop_matches_19, run_bind, except_bind_ok, run_reg_backwards, run_iop_backwards_0,
      beq_toNat, sail_extract_toNat, dec_false, dec_true,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.pow_zero,
      Nat.div_one, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, run_pure, Nat.reduceEqDiff, decide_false, decide_true]
  simp only [except_bind_ok]
  rfl
/-- A word safecc's decoder reads as `addi rd, rs1, imm` has the `OP-IMM`
opcode and `funct3` 0, and Sail's fields of it are `rd`, `rs1` and
`imm`. -/
theorem decode_addi {w : BitVec 32} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    (h : safecc.Rv.decode 64 w.toNat = some (.opimm .addi rd rs1 imm)) :
    w.toNat % 128 = 19 ∧ w.toNat / 4096 % 8 = 0 ∧
      (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      (Sail.BitVec.extractLsb w 31 20).toInt = imm := by
  simp only [safecc.Rv.decode] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · split at h <;> simp at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  split at h
  · rename_i hop
    simp only [safecc.Rv.decodeOpImm] at h
    split at h
    · rename_i hf3
      simp only [Option.some.injEq, safecc.Rv.Instr.opimm.injEq] at h
      obtain ⟨-, hrd, hrs1, himm⟩ := h
      subst hrd hrs1 himm
      have hw := w.isLt
      refine ⟨hop, by omega, ?_, ?_, ?_⟩
      · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
      · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
      · rw [BitVec.toInt_eq_toNat_cond, sail_extract_toNat]
        simp only [safecc.Rv.sext]
        split <;> split <;> omega
    all_goals (repeat' split at h)
    all_goals simp at h
  split at h
  · simp [Option.map_eq_some_iff] at h
  · simp at h
/-- Sail decodes and executes a word that safecc decodes as `addi` as
safecc executes it: it retires, and the integer registers agree after. -/
theorem addi_decode_execute {w : BitVec 32} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    {s : safecc.Rv.State} {σ : SState}
    (hd : safecc.Rv.decode 64 w.toNat = some (.opimm .addi rd rs1 imm)) (h : RegsAgree s σ) :
    ∃ σ', run (ext_decode w >>= execute) σ = .ok (RETIRE_SUCCESS, σ') ∧
      RegsAgree (s.set rd (safecc.Rv.IOp.eval 64 .addi (s.get rs1) imm)) σ' := by
  obtain ⟨hop, hf3, hrd, hrs1, himm⟩ := decode_addi hd
  refine ⟨σ.setX (Sail.BitVec.extractLsb w 11 7).toNat
      (σ.getX (Sail.BitVec.extractLsb w 19 15).toNat +
        (Sail.BitVec.extractLsb w 31 20).signExtend 64), ?_, ?_⟩
  · rw [run_bind, run_decode_addi w σ hop hf3, except_bind_ok]
    exact run_execute_addi _ _ _ σ
  · have := addi_agrees h rd rs1 (Sail.BitVec.extractLsb w 31 20)
    rw [himm] at this
    rw [hrd, hrs1]
    exact this

end SailBridge
