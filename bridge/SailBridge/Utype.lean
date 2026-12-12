-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Clauses
import SailBridge.Step
import SailBridge.OpImm
import SailBridge.Mul

/-!
# `lui` and `auipc` (`UTYPE`)

The two instructions with a 20-bit upper immediate (RISC-V Unprivileged
ISA, "Integer Register-Immediate Instructions"), at `XLEN` 64. Both are
one clause of the Sail decoder, which also holds `PAUSE` and the landing
pad `LPAD`.
- `run_execute_utype`: `execute` writes `uopValue`; `auipc` reads `PC`,
  which is still the instruction's address while it executes.
- `utype_value_lui`, `utype_value_auipc`: that is safecc's value, the
  sign-extended immediate times 4096 (`uoff_toNat`), plus `pc` for
  `auipc`.
- `run_decode_utype`, `decode_utype`: the two decoders agree.
- `try_step_lui`, `try_step_auipc`: the whole step agrees. `auipc` with
  `rd` zero has the landing pad's encoding; the model reads it as
  `auipc` because `Zicfilp` is off (`MConfig.mlpe`).
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions


/-- The value the model's `UTYPE` instruction writes. -/
def uopValue (op : uop) (imm : BitVec 20) (pc : BitVec 64) : BitVec 64 :=
  let off : BitVec 64 := sign_extend (m := 64) (imm +++ 0x000#12)
  match op with
  | .LUI => off
  | .AUIPC => pc + off

/-- The model's `UTYPE` writes `uopValue`: the offset for `lui`, `PC` plus
the offset for `auipc`. -/
theorem run_execute_utype (imm : BitVec 20) (rd : BitVec 5) (op : uop) (σ : SState) :
    run (execute (.Make_instruction_U (.UTYPE (imm, .Regidx rd, op)))) σ =
      .ok (RETIRE_SUCCESS, σ.setX rd.toNat (uopValue op imm (σ.read .PC))) := by
  cases op <;> sail_eval [execute, execute_Make_instruction_U, run_wX_bits, get_arch_pc, run_readReg] <;> rfl

/-- The opcode of the model's `UTYPE` operations. -/
def uopOpcode : uop → Nat
  | .LUI => 55 | .AUIPC => 23

/-- The two `U`-type opcodes decode to their operations. -/
theorem uop_backwards (op : uop) (σ : SState) :
    encdec_uop_backwards_matches (BitVec.ofNat 7 (uopOpcode op)) = true ∧
    run (encdec_uop_backwards (BitVec.ofNat 7 (uopOpcode op))) σ = .ok (op, σ) := by
  cases op <;> exact ⟨rfl, rfl⟩

/-- Sail's decoder on a word with the `LUI` or `AUIPC` opcode: the `UTYPE`
instruction with the word's fields (clause 2). The clause first tries
`PAUSE` (another opcode) and the landing pad `LPAD`, which is encoded as
`auipc` with `rd` zero and needs `Zicfilp`, which is off (`hp`, `hl`). -/
theorem run_decode_utype (w : BitVec 32) (σ : SState) (op : uop)
    (hp : σ.read .cur_privilege = .Machine) (hl : _get_Seccfg_MLPE (σ.read .mseccfg) = 0#1)
    (hop : w.toNat % 128 = uopOpcode op) :
    run (ext_decode w) σ = .ok (.Make_instruction_U (.UTYPE (Sail.BitVec.extractLsb w 31 12,
      .Regidx (Sail.BitVec.extractLsb w 11 7), op)), σ) := by
  have hb := run_zicfilp_off σ hp hl
  have h6 : Sail.BitVec.extractLsb w 6 0 = BitVec.ofNat 7 (uopOpcode op) := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; cases op <;> simpa [uopOpcode] using hop
  have hq : w.toNat % 128 ≠ 19 ∧ w.toNat % 128 ≠ 51 ∧ w.toNat % 128 ≠ 15 := by
    cases op <;> simp only [uopOpcode] at hop <;> omega
  clear hop
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  dec_clause [decTry2, hb, h6, (uop_backwards op σ).1, (uop_backwards op σ).2]

/-- The offset of a `U`-type immediate: safecc's `sext 20 imm * 4096`. -/
theorem uoff_toNat (imm : BitVec 20) :
    (sign_extend (m := 64) (imm +++ 0x000#12)).toNat =
      safecc.Rv.trunc 64 (safecc.Rv.sext 20 imm.toNat * 4096) := by
  have hi := imm.isLt
  have h : (imm +++ 0x000#12).toInt = safecc.Rv.sext 20 imm.toNat * 4096 := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_append]
    simp only [safecc.Rv.sext, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow, Nat.zero_mod,
      Nat.or_zero]
    split <;> split <;> omega
  rw [← h, ← trunc_toInt, sign_extend, Sail.BitVec.signExtend, BitVec.toInt_signExtend_of_le (by decide)]

/-- Sail's `lui` value is safecc's. -/
theorem utype_value_lui (imm : BitVec 20) (pc : BitVec 64) :
    (uopValue .LUI imm pc).toNat = safecc.Rv.trunc 64 (safecc.Rv.sext 20 imm.toNat * 4096) :=
  uoff_toNat imm

/-- Sail's `auipc` value is safecc's. -/
theorem utype_value_auipc (imm : BitVec 20) (pc : BitVec 64) :
    (uopValue .AUIPC imm pc).toNat =
      safecc.Rv.trunc 64 (pc.toNat + safecc.Rv.sext 20 imm.toNat * 4096) := by
  have hp := pc.isLt
  simp only [uopValue, BitVec.toNat_add, uoff_toNat, safecc.Rv.trunc]
  omega

set_option maxHeartbeats 800000 in
/-- A word safecc's decoder reads as `lui` or `auipc` has that opcode, and
Sail's fields of it are `rd` and the immediate. -/
theorem decode_utype {w : BitVec 32} {rd : safecc.Rv.Reg} {imm : Int} (op : uop)
    (h : safecc.Rv.decode 64 w.toNat =
      some (match op with | .LUI => .lui rd imm | .AUIPC => .auipc rd imm)) :
    w.toNat % 128 = uopOpcode op ∧ (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      safecc.Rv.sext 20 (Sail.BitVec.extractLsb w 31 12).toNat = imm := by
  have hw := w.isLt
  simp only [safecc.Rv.decode] at h
  cases op <;> simp only at h <;> (repeat' split at h) <;> first
    | (simp only [Option.some.injEq, safecc.Rv.Instr.lui.injEq, safecc.Rv.Instr.auipc.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       refine ⟨by assumption, ?_, ?_⟩
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
       · rw [sail_extract_toNat]; congr 1; simp; omega)
    | (simp [Option.map_eq_some_iff] at h; done)
    | (simp only [safecc.Rv.decodeOpImm] at h
       repeat' split at h
       all_goals simp at h)

/-- **The step agrees** for `lui` (`try_step_setX`). -/
theorem try_step_lui {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {rd : safecc.Rv.Reg} {imm : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.lui rd imm))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hrd, himm⟩ := decode_utype .LUI hd'
  refine try_step_setX hX n hag hc hd hs hpma hx hlo _ rd (safecc.Rv.trunc 64 (imm * 4096)) rd.val
    (fun σ0 => uopValue .LUI (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 12)
      (σ0.read .PC))
    (fun t ht => ?_) (fun σ0 h0 => run_decode_utype _ σ0 .LUI h0.priv h0.mlpe hop) (fun σ0 => ?_)
    (fun σ0 hr _ => ?_)
  · simp only [safecc.Rv.exec, hX, Except.ok.injEq] at ht
    exact ht.symm
  · rw [run_execute_utype, hrd]
  · have := hr.set rd (uopValue .LUI (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 12)
      (σ0.read .PC))
    rwa [utype_value_lui, himm] at this

/-- **The step agrees** for `auipc` (`try_step_setX`). -/
theorem try_step_auipc {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {rd : safecc.Rv.Reg} {imm : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.auipc rd imm))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hrd, himm⟩ := decode_utype .AUIPC hd'
  refine try_step_setX hX n hag hc hd hs hpma hx hlo _ rd
    (safecc.Rv.trunc 64 (s.pc + imm * 4096)) rd.val
    (fun σ0 => uopValue .AUIPC (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 12)
      (σ0.read .PC))
    (fun t ht => ?_) (fun σ0 h0 => run_decode_utype _ σ0 .AUIPC h0.priv h0.mlpe hop) (fun σ0 => ?_)
    (fun σ0 hr hpc => ?_)
  · simp only [safecc.Rv.exec, hX, Except.ok.injEq] at ht
    exact ht.symm
  · rw [run_execute_utype, hrd]
  · have := hr.set rd (uopValue .AUIPC (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 12)
      (σ0.read .PC))
    have hv : (uopValue .AUIPC (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 12)
        (σ0.read .PC)).toNat = safecc.Rv.trunc 64 (s.pc + imm * 4096) := by
      rw [utype_value_auipc, himm, hpc, hag.pc]
    rwa [hv] at this

end SailBridge
