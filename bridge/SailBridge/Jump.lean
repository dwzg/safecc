-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Clauses
import SailBridge.Step
import SailBridge.OpImm
import SailBridge.Mul

/-!
# Jumps and branches (`JAL`, `JALR`, `BTYPE`)

`jal`, `jalr`, and `beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu` (RISC-V
Unprivileged ISA, "Control Transfer Instructions"), at `XLEN` 64. These
write `nextPC`, which the step then moves to `PC`, so they go through
`try_step_exec` (`SailBridge.Step`).
- `run_jump_to`: the model's `jump_to` on a 4-aligned target sets
  `nextPC`. On another target it would trap; safecc's `jumpTo` faults
  there, so the step theorems, which assume `fstep` succeeds, never meet
  that case.
- `jalImm`, `btypeImm`: the offsets Sail's decoder assembles from the
  word's bits; `jalImm_toNat`, `btypeImm_toNat`: they are safecc's `jImm`
  and `bImm`.
- `add_signExtend_toNat`, `toInt_sext`: `PC` plus a sign-extended offset
  is safecc's truncated sum.
- `update_zero_toNat`: `JALR` clears bit 0 of its target; safecc divides
  by 2 and multiplies by 2.
- `br_taken`: the six branch conditions agree.
- `try_step_jal`, `try_step_jalr`, `try_step_branch`: the whole step
  agrees.

`jalr` runs `update_elp_state`, which would expect a landing pad next if
`Zicfilp` were enabled; `MConfig.mlpe` keeps it off.
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions


/-- A bit of a word, as arithmetic. -/
theorem access_eq_zero {w : Nat} (x : BitVec w) (i : Nat) (hi : i < w) (h : x.toNat / 2 ^ i % 2 = 0) :
    BitVec.access x i = 0#1 := by
  have : x.getLsbD i = false := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp [h]
  rw [BitVec.getLsbD_eq_getElem hi] at this
  simp [BitVec.access, hi, this]

/-- A jump to a 4-aligned target sets `nextPC`. -/
theorem run_jump_to (target : BitVec 64) (σ : SState) (h : target.toNat % 4 = 0) :
    run (jump_to target) σ = .ok (RETIRE_SUCCESS, σ.write .nextPC target) := by
  have h0 : BitVec.access target 0 = 0#1 := access_eq_zero _ _ (by decide) (by omega)
  have h1 : BitVec.access target 1 = 0#1 := access_eq_zero _ _ (by decide) (by omega)
  sail_eval [jump_to, ext_control_check_pc, h0, h1, PreSail.sail_assert, bit_to_bool, set_next_pc]
  rfl

/-- The model's `JAL`, when the target is 4-aligned: `nextPC` becomes the
target and `rd` the address of the next instruction. -/
theorem run_execute_jal (imm : BitVec 21) (rd : BitVec 5) (σ : SState)
    (h : (σ.read .PC + sign_extend (m := 64) imm).toNat % 4 = 0) :
    run (execute (.Make_instruction_J (.JAL (imm, .Regidx rd)))) σ =
      .ok (RETIRE_SUCCESS, (σ.write .nextPC (σ.read .PC + sign_extend (m := 64) imm)).setX rd.toNat
        (σ.read .nextPC)) := by
  sail_eval [execute, execute_Make_instruction_J, get_next_pc, run_readReg, run_jump_to _ _ h, RETIRE_SUCCESS,
    run_wX_bits]


/-- The value of a concatenation. -/
theorem append_toNat {n m : Nat} (x : BitVec n) (y : BitVec m) :
    (BitVec.append x y).toNat = x.toNat * 2 ^ m + y.toNat := by
  show (x ++ y).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- A word's signed value is safecc's `sext` of its unsigned value. -/
theorem toInt_sext {n : Nat} (x : BitVec (n + 1)) : x.toInt = safecc.Rv.sext (n + 1) x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp only [safecc.Rv.sext, Nat.add_sub_cancel]
  have h : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have h' : ((2 ^ (n + 1) : Nat) : Int) = (2 : Int) ^ (n + 1) := by simp
  split <;> split <;> omega

/-- Adding a sign-extended offset to the program counter: safecc's
truncated sum. -/
theorem add_signExtend_toNat {w : Nat} (pc : BitVec 64) (x : BitVec w) (hw : w ≤ 64) :
    (pc + sign_extend (m := 64) x).toNat = safecc.Rv.trunc 64 (pc.toNat + x.toInt) := by
  have h : (sign_extend (m := 64) x).toNat = safecc.Rv.trunc 64 x.toInt := by
    rw [← trunc_toInt, sign_extend, Sail.BitVec.signExtend, BitVec.toInt_signExtend_of_le hw]
  have hp := pc.isLt
  rw [BitVec.toNat_add, h]; simp only [safecc.Rv.trunc]; omega

/-- The offset of `JAL`, from the word's bits 31, 19–12, 20 and 30–21. -/
def jalImm (w : BitVec 32) : BitVec 21 :=
  ((((Sail.BitVec.extractLsb w 31 31 +++ Sail.BitVec.extractLsb w 19 12) +++
    Sail.BitVec.extractLsb w 20 20) +++ Sail.BitVec.extractLsb w 30 21) +++ 0#1)

/-- Sail's `JAL` offset is safecc's `jImm` of the word's upper 20 bits. -/
theorem jalImm_toNat (w : BitVec 32) : (jalImm w).toNat = safecc.Rv.jImm (w.toNat / 4096) := by
  have hw := w.isLt
  simp only [jalImm, HAppend.hAppend, append_toNat, sail_extract_toNat, safecc.Rv.jImm, BitVec.toNat_ofNat,
    Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
  omega

/-- Sail's decoder on a word with the `JAL` opcode (clause 3). -/
theorem run_decode_jal (w : BitVec 32) (σ : SState) (hop : w.toNat % 128 = 111) :
    run (ext_decode w) σ = .ok (.Make_instruction_J (.JAL (jalImm w,
      .Regidx (Sail.BitVec.extractLsb w 11 7))), σ) := by
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  dec_clause [decTry3]
  rfl


/-- A word safecc's decoder reads as `jal` has the `JAL` opcode, and
Sail's fields of it are `rd` and the offset. -/
theorem decode_jal {w : BitVec 32} {rd : safecc.Rv.Reg} {off : Int}
    (h : safecc.Rv.decode 64 w.toNat = some (.jal rd off)) :
    w.toNat % 128 = 111 ∧ (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      safecc.Rv.sext 21 (jalImm w).toNat = off := by
  have hw := w.isLt
  simp only [safecc.Rv.decode] at h
  (repeat' split at h) <;> first
    | (simp only [Option.some.injEq, safecc.Rv.Instr.jal.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       refine ⟨by assumption, ?_, ?_⟩
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
       · rw [jalImm_toNat]; congr 2; omega)
    | (simp [Option.map_eq_some_iff] at h; done)
    | (simp only [safecc.Rv.decodeOpImm] at h
       repeat' split at h
       all_goals simp at h)

/-- **The step agrees** for `jal` (`try_step_exec`). safecc's `fstep`
succeeds only when the target is 4-aligned, so the model does not trap. -/
theorem try_step_jal {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {rd : safecc.Rv.Reg} {off : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.jal rd off))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hrd, himm⟩ := decode_jal hd'
  refine try_step_exec hX n hag hc hd hs hpma hx hlo _
    (fun σ0 => (σ0.write .nextPC (σ0.read .PC + sign_extend (m := 64)
      (jalImm (σ.readMem (σ.read .PC).toNat 4)))).setX rd.val (σ0.read .nextPC))
    (fun σ0 _ => run_decode_jal _ σ0 hop) (fun σ0 hin hex => ?_)
  have ht : (σ0.read .PC + sign_extend (m := 64) (jalImm (σ.readMem (σ.read .PC).toNat 4))).toNat =
      safecc.Rv.trunc 64 (s.pc + off) := by
    rw [add_signExtend_toNat _ _ (by decide), toInt_sext, himm, hin.pc, hag.pc]
  simp only [safecc.Rv.exec, hX, safecc.Rv.jumpTo] at hex
  split at hex
  · rename_i hal
    simp only [Except.ok.injEq] at hex
    subst hex
    rw [← ht] at hal
    refine ⟨by rw [run_execute_jal _ _ _ hal, hrd], ?_⟩
    have := ExecOut.jump_link hag hin rd (σ0.read .PC + sign_extend (m := 64)
      (jalImm (σ.readMem (σ.read .PC).toNat 4)))
    rwa [ht] at this
  · cases hex

/-- Clearing bit 0 of a word. -/
theorem update_zero_toNat (x : BitVec 64) : (BitVec.update x 0 0#1).toNat = x.toNat / 2 * 2 := by
  have h0 : BitVec.update x 0 0#1 = (~~~1#64 &&& x) ||| 0#64 := rfl
  have h : BitVec.update x 0 0#1 = (x >>> 1) <<< 1 := by
    rw [h0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [-BitVec.reduceNot]
    · have h1 : 1 + (i - 1) = i := by omega
      simp [hi, hi0, h1, -BitVec.reduceNot]
  have hx := x.isLt
  rw [h]; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

/-- The target of `JALR`: the sum with bit 0 cleared. -/
def jalrTarget (a : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  BitVec.update (a + sign_extend (m := 64) imm) 0 0#1

/-- The model's `JALR`, when the target is 4-aligned and landing pads are
off (so `update_elp_state` does nothing). -/
theorem run_execute_jalr (imm : BitVec 12) (rs1 rd : BitVec 5) (σ : SState) (hc : MConfig σ)
    (h : (jalrTarget (σ.getX rs1.toNat) imm).toNat % 4 = 0) :
    run (execute (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)))) σ =
      .ok (RETIRE_SUCCESS, (σ.write .nextPC (jalrTarget (σ.getX rs1.toNat) imm)).setX rd.toNat
        (σ.read .nextPC)) := by
  have hz := run_zicfilp_off _ (hc.write_nextPC (jalrTarget (σ.getX rs1.toNat) imm)).priv
    (hc.write_nextPC (jalrTarget (σ.getX rs1.toNat) imm)).mlpe
  unfold jalrTarget at h hz ⊢
  sail_eval [execute, execute_Make_instruction_J, get_next_pc, run_readReg, run_rX_bits, run_jump_to _ _ h,
    RETIRE_SUCCESS, update_elp_state, hz, run_wX_bits]

/-- Sail's decoder on a word with the `JALR` opcode and `funct3` 0
(clause 4). -/
theorem run_decode_jalr (w : BitVec 32) (σ : SState) (hop : w.toNat % 128 = 103)
    (hf3 : w.toNat / 4096 % 8 = 0) :
    run (ext_decode w) σ = .ok (.Make_instruction_J (.JALR (Sail.BitVec.extractLsb w 31 20,
      .Regidx (Sail.BitVec.extractLsb w 19 15), .Regidx (Sail.BitVec.extractLsb w 11 7))), σ) := by
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  dec_clause [decTry4]

/-- A word safecc's decoder reads as `jalr` has the `JALR` opcode and
`funct3` 0, and Sail's fields of it are `rd`, `rs1` and the offset. -/
theorem decode_jalr {w : BitVec 32} {rd rs1 : safecc.Rv.Reg} {off : Int}
    (h : safecc.Rv.decode 64 w.toNat = some (.jalr rd rs1 off)) :
    w.toNat % 128 = 103 ∧ w.toNat / 4096 % 8 = 0 ∧ (Sail.BitVec.extractLsb w 11 7).toNat = rd.val ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      safecc.Rv.sext 12 (Sail.BitVec.extractLsb w 31 20).toNat = off := by
  have hw := w.isLt
  simp only [safecc.Rv.decode] at h
  (repeat' split at h) <;> first
    | (simp only [Option.some.injEq, safecc.Rv.Instr.jalr.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       refine ⟨by assumption, by omega, ?_, ?_, ?_⟩
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
       · rw [sail_extract_toNat]; congr 1; simp; omega)
    | (simp [Option.map_eq_some_iff] at h; done)
    | (simp only [safecc.Rv.decodeOpImm] at h
       repeat' split at h
       all_goals simp at h)

/-- **The step agrees** for `jalr` (`try_step_exec`). Both models read
`rs1` before they write `rd`. -/
theorem try_step_jalr {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {rd rs1 : safecc.Rv.Reg} {off : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.jalr rd rs1 off))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf3, hrd, hrs1, himm⟩ := decode_jalr hd'
  refine try_step_exec hX n hag hc hd hs hpma hx hlo _
    (fun σ0 => (σ0.write .nextPC (jalrTarget (σ0.getX rs1.val)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20))).setX rd.val (σ0.read .nextPC))
    (fun σ0 _ => run_decode_jalr _ σ0 hop hf3) (fun σ0 hin hex => ?_)
  have ht : (jalrTarget (σ0.getX rs1.val)
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)).toNat =
      safecc.Rv.trunc 64 (s.get rs1 + off) / 2 * 2 := by
    rw [jalrTarget, update_zero_toNat, add_signExtend_toNat _ _ (by decide), toInt_sext, himm, hin.regs rs1]
  simp only [safecc.Rv.exec, hX, safecc.Rv.jumpTo] at hex
  split at hex
  · rename_i hal
    simp only [Except.ok.injEq] at hex
    subst hex
    rw [← ht] at hal
    refine ⟨?_, ?_⟩
    · rw [← hrs1] at hal
      rw [← hrd, ← hrs1]
      exact run_execute_jalr _ _ _ _ hin.conf hal
    · have := ExecOut.jump_link hag hin rd (jalrTarget (σ0.getX rs1.val)
        (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20))
      rwa [ht] at this
  · cases hex


/-! ## Branches -/

/-- Whether the model's `BTYPE` instruction branches. -/
def brTaken (op : bop) (a b : BitVec 64) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BLT => zopz0zI_s a b
  | .BGE => zopz0zKzJ_s a b
  | .BLTU => zopz0zI_u a b
  | .BGEU => zopz0zKzJ_u a b

/-- The model's `BTYPE`: if the branch is taken (and then the target is
4-aligned), `nextPC` becomes the target; otherwise nothing changes. -/
theorem run_execute_btype (imm : BitVec 13) (rs2 rs1 : BitVec 5) (op : bop) (σ : SState)
    (h : brTaken op (σ.getX rs1.toNat) (σ.getX rs2.toNat) = true →
      (σ.read .PC + sign_extend (m := 64) imm).toNat % 4 = 0) :
    run (execute (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op)))) σ =
      .ok (RETIRE_SUCCESS, if brTaken op (σ.getX rs1.toNat) (σ.getX rs2.toNat) then
        σ.write .nextPC (σ.read .PC + sign_extend (m := 64) imm) else σ) := by
  by_cases ht : brTaken op (σ.getX rs1.toNat) (σ.getX rs2.toNat) = true
  · have h' := run_jump_to _ σ (h ht)
    simp only [ht, ↓reduceIte]
    cases op <;> simp only [brTaken] at ht <;>
      sail_eval [execute, execute_Make_instruction_B, run_rX_bits, run_readReg, ht, h']
  · simp only [ht]
    cases op <;> simp only [brTaken] at ht <;>
      sail_eval [execute, execute_Make_instruction_B, run_rX_bits, run_readReg, ht]


/-- The model's branch operation of safecc's. -/
def sailBop : safecc.Rv.BrOp → bop
  | .beq => .BEQ | .bne => .BNE | .blt => .BLT | .bge => .BGE | .bltu => .BLTU | .bgeu => .BGEU

/-- Sail's branch condition is safecc's. -/
theorem br_taken (o : safecc.Rv.BrOp) (a b : BitVec 64) :
    brTaken (sailBop o) a b = safecc.Rv.BrOp.taken 64 o a.toNat b.toNat := by
  cases o
  case beq =>
    simp only [sailBop, brTaken, safecc.Rv.BrOp.taken]
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]
  case bne =>
    simp only [sailBop, brTaken, safecc.Rv.BrOp.taken]
    rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]
  case blt =>
    simp only [sailBop, brTaken, safecc.Rv.BrOp.taken, zopz0zI_s, toInt_asSigned]
  case bge =>
    simp only [sailBop, brTaken, safecc.Rv.BrOp.taken, zopz0zKzJ_s, toInt_asSigned, ge_iff_le]
  case bltu =>
    simp only [sailBop, brTaken, safecc.Rv.BrOp.taken, zopz0zI_u, BitVec.toNatInt, Int.ofNat_eq_natCast,
      Int.ofNat_lt]
  case bgeu =>
    simp only [sailBop, brTaken, safecc.Rv.BrOp.taken, zopz0zKzJ_u, BitVec.toNatInt, Int.ofNat_eq_natCast,
      ge_iff_le, Int.ofNat_le]

/-- The offset of `BTYPE`, from the word's bits 31, 7, 30–25 and 11–8. -/
def btypeImm (w : BitVec 32) : BitVec 13 :=
  ((((Sail.BitVec.extractLsb w 31 31 +++ Sail.BitVec.extractLsb w 7 7) +++
    Sail.BitVec.extractLsb w 30 25) +++ Sail.BitVec.extractLsb w 11 8) +++ 0#1)

/-- Sail's `BTYPE` offset is safecc's `bImm` of the word's `rd` and
`funct7` fields. -/
theorem btypeImm_toNat (w : BitVec 32) :
    (btypeImm w).toNat = safecc.Rv.bImm (w.toNat / 128 % 32) (w.toNat / 33554432) := by
  have hw := w.isLt
  simp only [btypeImm, HAppend.hAppend, append_toNat, sail_extract_toNat, safecc.Rv.bImm, BitVec.toNat_ofNat,
    Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
  omega

/-- The `funct3` of safecc's branch operation decodes to the model's. -/
theorem bop_backwards (o : safecc.Rv.BrOp) (σ : SState) :
    encdec_bop_backwards_matches (BitVec.ofNat 3 o.f3) = true ∧
      run (encdec_bop_backwards (BitVec.ofNat 3 o.f3)) σ = .ok (sailBop o, σ) := by
  cases o <;> exact ⟨rfl, rfl⟩

/-- Sail's decoder on a word with the `BRANCH` opcode and the `funct3` of
a branch operation (clause 5). -/
theorem run_decode_btype (w : BitVec 32) (σ : SState) (o : safecc.Rv.BrOp) (hop : w.toNat % 128 = 99)
    (hf3 : w.toNat / 4096 % 8 = o.f3) :
    run (ext_decode w) σ = .ok (.Make_instruction_B (.BTYPE (btypeImm w,
      .Regidx (Sail.BitVec.extractLsb w 24 20), .Regidx (Sail.BitVec.extractLsb w 19 15), sailBop o)), σ) := by
  have h3 : Sail.BitVec.extractLsb w 14 12 = BitVec.ofNat 3 o.f3 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]
    cases o <;> simp [safecc.Rv.BrOp.f3] at hf3 ⊢ <;> omega
  clear hf3
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  dec_clause [decTry5, h3, (bop_backwards o σ).1, (bop_backwards o σ).2]
  rfl


/-- The `funct3` that names a branch operation is its own. -/
theorem ofF3_f3 {a : Nat} {o : safecc.Rv.BrOp} (h : safecc.Rv.BrOp.ofF3 a = some o) : a = o.f3 := by
  unfold safecc.Rv.BrOp.ofF3 at h
  split at h <;> first | (cases h; rfl) | cases h

/-- A word safecc's decoder reads as a branch has the `BRANCH` opcode and
the operation's `funct3`, and Sail's fields of it are `rs1`, `rs2` and the
offset. -/
theorem decode_branch {w : BitVec 32} {o : safecc.Rv.BrOp} {rs1 rs2 : safecc.Rv.Reg} {off : Int}
    (h : safecc.Rv.decode 64 w.toNat = some (.branch o rs1 rs2 off)) :
    w.toNat % 128 = 99 ∧ w.toNat / 4096 % 8 = o.f3 ∧
      (Sail.BitVec.extractLsb w 19 15).toNat = rs1.val ∧
      (Sail.BitVec.extractLsb w 24 20).toNat = rs2.val ∧
      safecc.Rv.sext 13 (btypeImm w).toNat = off := by
  have hw := w.isLt
  simp only [safecc.Rv.decode] at h
  (repeat' split at h) <;> first
    | (simp only [Option.map_eq_some_iff, safecc.Rv.Instr.branch.injEq] at h
       obtain ⟨o', hof, rfl, rfl, rfl, rfl⟩ := h
       have h3 := ofF3_f3 hof
       refine ⟨by assumption, by omega, ?_, ?_, ?_⟩
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
       · rw [sail_extract_toNat]; simp [safecc.Rv.regOf]; omega
       · rw [btypeImm_toNat]; congr 2; omega)
    | (simp [Option.map_eq_some_iff] at h; done)
    | (simp only [safecc.Rv.decodeOpImm] at h
       repeat' split at h
       all_goals simp at h)

/-- **The step agrees** for the six branches (`try_step_exec`): taken to a
4-aligned target, or not taken. -/
theorem try_step_branch {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {o : safecc.Rv.BrOp} {rs1 rs2 : safecc.Rv.Reg} {off : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.branch o rs1 rs2 off))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  have hd' := hd
  rw [← hag.word] at hd'
  obtain ⟨hop, hf3, hrs1, hrs2, himm⟩ := decode_branch hd'
  refine try_step_exec hX n hag hc hd hs hpma hx hlo _
    (fun σ0 => if brTaken (sailBop o) (σ0.getX rs1.val) (σ0.getX rs2.val) then
      σ0.write .nextPC (σ0.read .PC + sign_extend (m := 64) (btypeImm (σ.readMem (σ.read .PC).toNat 4)))
      else σ0)
    (fun σ0 _ => run_decode_btype _ σ0 o hop hf3) (fun σ0 hin hex => ?_)
  have ht : (σ0.read .PC + sign_extend (m := 64) (btypeImm (σ.readMem (σ.read .PC).toNat 4))).toNat =
      safecc.Rv.trunc 64 (s.pc + off) := by
    rw [add_signExtend_toNat _ _ (by decide), toInt_sext, himm, hin.pc, hag.pc]
  have hb : brTaken (sailBop o) (σ0.getX rs1.val) (σ0.getX rs2.val) =
      safecc.Rv.BrOp.taken 64 o (s.get rs1) (s.get rs2) := by
    rw [br_taken, hin.regs rs1, hin.regs rs2]
  simp only [safecc.Rv.exec, hX, safecc.Rv.jumpTo] at hex
  rw [← hrs1, ← hrs2] at hb ⊢
  by_cases htk : safecc.Rv.BrOp.taken 64 o (s.get rs1) (s.get rs2) = true
  · simp only [htk, ↓reduceIte] at hex
    split at hex
    · rename_i hal
      simp only [Except.ok.injEq] at hex
      subst hex
      rw [← ht] at hal
      refine ⟨?_, ?_⟩
      · exact run_execute_btype _ _ _ _ _ (fun _ => hal)
      · simp only [hb, htk, ↓reduceIte]
        have := ExecOut.jump hag hin (σ0.read .PC + sign_extend (m := 64)
          (btypeImm (σ.readMem (σ.read .PC).toNat 4)))
        rwa [ht] at this
    · cases hex
  · simp only [htk, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hex
    subst hex
    refine ⟨?_, ?_⟩
    · exact run_execute_btype _ _ _ _ _ (fun h => absurd (hb ▸ h) htk)
    · simp only [hb, htk]
      exact ExecOut.fall hag hin

end SailBridge
