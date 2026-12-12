-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Step
import SailBridge.OpImm

/-!
# A whole step: register-immediate instructions

`try_step_itype`: on a word safecc decodes as `addi`, `slti`, `sltiu`,
`xori`, `ori` or `andi`, from states that agree, the Sail model's
`try_step` and safecc's `fstep` reach states that agree, and the model's
configuration holds again. It instantiates the step around an
instruction (`run_try_step_retire`, `SailBridge.Step`) with the decoder
and `execute` lemmas of `SailBridge.OpImm`.

Not covered yet: `ori` with `rd` zero, which the Sail model may decode as
a prefetch hint (`ZICBOP`), and the shifts.
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- **The step agrees.** On a word safecc decodes as a register-immediate
operation other than a shift, from states that agree, the model's
`try_step` and safecc's `fstep` reach states that agree, and the model's
configuration holds again. The code is in executable memory (`hpma`,
`hx`) above the model's devices (`hlo`; below are the CLINT and the
signature device). -/
theorem try_step_itype {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {op : safecc.Rv.IOp} {rd rs1 : safecc.Rv.Reg} {imm : Int}
    {reg : PMA_Region} (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.opimm op rd rs1 imm))
    (hsh : op ≠ .slli ∧ op ≠ .srli ∧ op ≠ .srai) (hz : ¬(op = .ori ∧ rd = 0))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions := by
  obtain ⟨hal, hs⟩ := fstep_decoded hX hd hs
  simp only [safecc.Rv.exec, hX, Except.ok.injEq] at hs
  subst hs
  have hw := readMem_toNat_4 hag.mem (σ.read .PC).toNat
  rw [hag.pc] at hw
  rw [← hw] at hd
  obtain ⟨hop, h1, h5, hnz, hiop, hrd, hrs1, himm⟩ := decode_itype hd hsh hz
  rw [← hag.pc] at hal hlo hop h1 h5 hnz hiop hrd hrs1 himm
  have hrvc : Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; simp; omega
  obtain ⟨v, b, hrun⟩ := run_try_step_retire n σ _ reg _ _ hc rfl hpma hx hal hlo hrvc
    (fun σ0 => run_decode_itype _ σ0 hop h1 h5 hnz) (fun v b => run_execute_itype _ _ _ _ _)
    (fun v b => (hc.pre _ v b).setX _ _)
  refine ⟨_, hrun, ⟨?_, ?_, ?_⟩, (hc.pre _ v b).setX _ _ |>.post, ?_⟩
  · intro i
    have := itype_agrees (hag.regs.pre (σ.read .PC) v b) op hsh rd rs1
      (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)
    rw [himm] at this
    rw [SState.post_getX, hrd, hrs1, hiop]
    exact this i
  · rw [SState.post_read_PC]
    simp only [reduceReadSetX, SState.pre_read_nextPC]
    rw [addInt_4_toNat, hag.pc]
  · intro a
    rw [SState.post_mem, mem_setX, SState.pre_mem, hag.mem]
    simp only [safecc.Rv.State.set]
    split <;> rfl
  · rw [SState.post_read_pma_regions]
    simp only [reduceReadSetX, SState.pre_read_pma_regions]

end SailBridge
