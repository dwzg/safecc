-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Regs
import safecc.Rv.Exec

/-!
# Pilot: `addi`

The first instruction of the bridge. `run_execute_addi` computes what the
Sail model's `execute` does with an `ADDI` instruction on a bridge state;
`addi_agrees` shows it writes the register that safecc's `IOp.eval` at
`XLEN` 64 computes (RISC-V Unprivileged ISA, "Integer Register-Immediate
Instructions"). Decoding and the step around `execute` come next
(`docs/planning/06-sail-bridge.md`).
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

end SailBridge
