-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Regs
import SailBridge.Clauses
import safecc.Rv.Exec
import safecc.Rv.Encode

/-!
# Register-immediate instructions (`ITYPE`)

`addi`, `slti`, `sltiu`, `xori`, `ori` and `andi` (RISC-V Unprivileged
ISA, "Integer Register-Immediate Instructions"), at `XLEN` 64. The
shifts are another clause of the Sail decoder and are not covered here.
- `run_execute_itype`: what the Sail model's `execute` does with an
  `ITYPE` instruction on a bridge state: it writes `iopValue`.
  `itype_value`, `itype_agrees`: that is the value safecc's `IOp.eval`
  computes, so the integer registers stay in agreement.
- `run_decode_itype`: Sail's decoder, on a word with the `OP-IMM` opcode
  and a `funct3` other than the shifts', gives the `ITYPE` instruction
  with the word's fields, and leaves the state alone. The word must not
  be a prefetch hint (`ZICBOP`, encoded as `ori` with `rd` zero), which
  the decoder tries first.
- `decode_itype`: a word safecc's decoder reads as one of the six
  operations is such a word, with the same fields.

The step around decoding and executing is in `SailBridge.OpImmStep`.
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- The value the model's `ITYPE` instruction writes. -/
def iopValue (op : iop) (x immext : BitVec 64) : BitVec 64 :=
  match op with
  | .ADDI => x + immext
  | .SLTI => zero_extend (m := 64) (bool_to_bit (zopz0zI_s x immext))
  | .SLTIU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u x immext))
  | .ANDI => x &&& immext
  | .ORI => x ||| immext
  | .XORI => x ^^^ immext

/-- What Sail's `execute` does with an `ITYPE` instruction. -/
theorem run_execute_itype (imm : BitVec 12) (rs1 rd : BitVec 5) (op : iop) (σ : SState) :
    run (execute (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, op)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (iopValue op (σ.getX rs1.toNat) (imm.signExtend 64))) := by
  cases op <;>
    (simp only [execute, execute_Make_instruction_I, run_bind, run_rX_bits, run_wX_bits, Except.bind]; rfl)

/-- The model's operation for safecc's (the shifts are another clause). -/
def sailIOp : safecc.Rv.IOp → iop
  | .addi => .ADDI | .slti => .SLTI | .sltiu => .SLTIU | .xori => .XORI | .ori => .ORI | _ => .ANDI

/-- The sign-extended immediate, as safecc truncates it. -/
theorem signExtend_toNat (imm : BitVec 12) : (imm.signExtend 64).toNat = safecc.Rv.trunc 64 imm.toInt := by
  simp only [BitVec.signExtend, BitVec.toNat_ofInt, safecc.Rv.trunc]
  rfl

theorem signExtend_toInt (imm : BitVec 12) : (imm.signExtend 64).toInt = imm.toInt := by
  rw [BitVec.toInt_signExtend_of_le (by decide)]

/-- A register's signed value is safecc's `asSigned`. -/
theorem toInt_asSigned (x : BitVec 64) : x.toInt = safecc.Rv.asSigned 64 x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [safecc.Rv.asSigned]
  split <;> split <;> omega

/-- Sail's value is safecc's `IOp.eval` on the immediate's value. -/
theorem itype_value (op : safecc.Rv.IOp) (hs : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai) (x : BitVec 64)
    (imm : BitVec 12) :
    (iopValue (sailIOp op) x (imm.signExtend 64)).toNat = safecc.Rv.IOp.eval 64 op x.toNat imm.toInt := by
  cases op
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, safecc.Rv.trunc, BitVec.toNat_add, BitVec.signExtend,
      BitVec.toNat_ofInt]
    have hx := x.isLt
    generalize x.toNat = a at hx ⊢
    generalize imm.toInt = t
    omega
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, zopz0zI_s]
    rw [signExtend_toInt, toInt_asSigned]
    by_cases h : safecc.Rv.asSigned 64 x.toNat < imm.toInt <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, zopz0zI_u, ← signExtend_toNat, BitVec.toNatInt,
      Int.ofNat_eq_natCast, Int.ofNat_lt]
    by_cases h : x.toNat < (BitVec.signExtend 64 imm).toNat <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> rfl
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, ← signExtend_toNat, BitVec.toNat_xor]
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, ← signExtend_toNat, BitVec.toNat_or]
  · simp only [sailIOp, iopValue, safecc.Rv.IOp.eval, ← signExtend_toNat, BitVec.toNat_and]
  all_goals simp at hs

/-- An `ITYPE` instruction in the Sail model and in safecc write the same
register with the same value, so the integer registers stay in
agreement. -/
theorem itype_agrees {s : safecc.Rv.State} {σ : SState} (h : RegsAgree s σ)
    (op : safecc.Rv.IOp) (hs : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai)
    (rd rs1 : safecc.Rv.Reg) (imm : BitVec 12) :
    RegsAgree (s.set rd (safecc.Rv.IOp.eval 64 op (s.get rs1) imm.toInt))
      (σ.setX rd.val (iopValue (sailIOp op) (σ.getX rs1.val) (imm.signExtend 64))) := by
  have := h.set rd (iopValue (sailIOp op) (σ.getX rs1.val) (imm.signExtend 64))
  rwa [itype_value op hs, h rs1] at this

/-- The model's operation for a `funct3` of the `ITYPE` clause. -/
def iopOf (f3 : Nat) : iop :=
  if f3 = 0 then .ADDI else if f3 = 2 then .SLTI else if f3 = 3 then .SLTIU
  else if f3 = 4 then .XORI else if f3 = 6 then .ORI else .ANDI

/-- The decoder of the `funct3` field of the `ITYPE` clause. -/
theorem iop_backwards (x : BitVec 3) (h1 : x.toNat ≠ 1) (h5 : x.toNat ≠ 5) (σ : SState) :
    encdec_iop_backwards_matches x = true ∧ run (encdec_iop_backwards x) σ = .ok (iopOf x.toNat, σ) := by
  obtain ⟨⟨n, hn⟩⟩ := x
  match n, hn with
  | 0, _ => exact ⟨rfl, rfl⟩
  | 1, _ => exact absurd rfl h1
  | 2, _ => exact ⟨rfl, rfl⟩
  | 3, _ => exact ⟨rfl, rfl⟩
  | 4, _ => exact ⟨rfl, rfl⟩
  | 5, _ => exact absurd rfl h5
  | 6, _ => exact ⟨rfl, rfl⟩
  | 7, _ => exact ⟨rfl, rfl⟩
  | n + 8, h => exact absurd h (by omega)

/-- Sail's decoder on a word with the `OP-IMM` opcode (`0010011`) and a
`funct3` other than 1 and 5 (the shifts), which is not a prefetch hint:
the `ITYPE` instruction with the word's fields. Clauses 0 to 5 fail on
the opcode or, for the hint, on `hz`. -/
theorem run_decode_itype (w : BitVec 32) (σ : SState) (hop : w.toNat % 128 = 19)
    (h1 : w.toNat / 4096 % 8 ≠ 1) (h5 : w.toNat / 4096 % 8 ≠ 5) (hz : w.toNat % 32768 ≠ 24595) :
    run (ext_decode w) σ = .ok (.Make_instruction_I (.ITYPE (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7),
      iopOf (w.toNat / 4096 % 8))), σ) := by
  rw [ext_decode_eq]
  iterate 6 dec_skip
  apply run_orElseTry_some
  have e : (Sail.BitVec.extractLsb w 14 12).toNat = w.toNat / 4096 % 8 := by
    rw [sail_extract_toNat]
  obtain ⟨hm, hr⟩ := iop_backwards (Sail.BitVec.extractLsb w 14 12) (by omega) (by omega) σ
  rw [e] at hr
  dec_clause [decTry6, hm, hr]
/-- A word safecc's decoder reads as one of the six `ITYPE` operations has
the `OP-IMM` opcode and a `funct3` other than the shifts', it is not a
prefetch hint unless it is `ori` with `rd` zero, and Sail's fields of it
are the operation, `rd`, `rs1` and `imm`. -/
theorem decode_itype {w : BitVec 32} {op : safecc.Rv.IOp} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    (h : safecc.Rv.decode 64 w.toNat = some (.opimm op rd rs1 imm))
    (hs : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai) (hz : ¬(op = .ori ∧ rd = 0)) :
    w.toNat % 128 = 19 ∧ w.toNat / 4096 % 8 ≠ 1 ∧ w.toNat / 4096 % 8 ≠ 5 ∧
      w.toNat % 32768 ≠ 24595 ∧
      iopOf (w.toNat / 4096 % 8) = sailIOp op ∧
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
    have hw := w.isLt
    have e : w.toNat / 4096 % 8 = w.toNat / 128 / 32 % 8 := by omega
    split at h
    iterate 6
      · rename_i hf3
        simp only [Option.some.injEq, safecc.Rv.Instr.opimm.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [e, hf3]
        refine ⟨hop, by omega, by omega, ?_, rfl, ?_, ?_, ?_⟩
        · first
            | omega
            | (simp only [safecc.Rv.regOf, Fin.ext_iff, true_and] at hz
               simp only [Fin.val_zero] at hz
               omega)
        · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
        · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
        · rw [BitVec.toInt_eq_toNat_cond, sail_extract_toNat]
          simp only [safecc.Rv.sext]
          split <;> split <;> omega
    all_goals (repeat' split at h)
    all_goals simp at h
    all_goals simp [h] at hs
  split at h
  · simp [Option.map_eq_some_iff] at h
  · simp at h

end SailBridge
