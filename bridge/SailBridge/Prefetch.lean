-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Clauses
import SailBridge.Vmem

/-!
# Prefetch hints

The model decodes `ori` with `rd` zero and an immediate whose low five
bits are 0, 1 or 3 as a prefetch hint (`ZICBOP`: `prefetch.i`,
`prefetch.r`, `prefetch.w`; "Cache-Block Prefetch Instructions" of the
`Zicbop` extension, which the model's hart supports). safecc decodes the
same word as `ori` to `x0`, which writes nothing.

The model's hint computes the address of the cache block and runs a
load's translation and access checks on it, ignoring the result. In the
configuration `MConfig` these change no state: `run_execute_zicbop`.
The cache block's address is aligned to the block size, which the
model's PMA check requires of a cache access (`and_block_mask`).

## Main results
- `run_decode_zicbop`: the decoder's clause 0 on such a word.
- `run_execute_zicbop`: the hint retires and changes nothing.
-/

set_option autoImplicit false

namespace SailBridge

open_model

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false in -- `hpm`: RV32 has no pointer masking
/-- A prefetch's access information in machine mode. -/
theorem run_default_access_info_prefetch (p : cbop_zicbop) (σ : SState) (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2) :
    run (default_access_info (.CacheAccess (.CB_prefetch p))) σ =
      .ok ({ eff_privilege := .Machine, pmlen := 0, as_guest := false }, σ) := by
  cases p <;>
  · sail_eval [default_access_info, effectivePrivilege, is_implicit_access, hp, hm, get_pmlen, is_pmm_applicable,
      get_pmm, hpm, pmlen_of_mode]
    try rfl

/-- In machine mode, a prefetch's virtual address is its physical address. -/
theorem run_translate_prefetch (p : cbop_zicbop) (va : BitVec XLEN) (σ : SState)
    (hp : σ.read .cur_privilege = .Machine) :
    run (translateAddr (.Virtaddr va) (.CacheAccess (.CB_prefetch p)) .Machine) σ =
      .ok (.Ok (.Physaddr (pbits% va), .PBMT_PMA, ()), σ) := by
  simp only [translateAddr, run_SailME_run]
  sail_eval [run_satp_mode_M, is_shadow_stack_access, is_svukte_qualified, translate_vs_stage, read_senvcfg, inVirtualPrivilege, privLevel_is_virtual, hp]
  simp [merge, zero_extend, bits_of_virtaddr, init_ext_ptw, Sail.BitVec.zeroExtend]

/-- The physical-memory-attribute check of a prefetch runs to some result
and changes no state. -/
theorem run_pmaCheck_prefetch (p : cbop_zicbop) (a : BitVec PLEN) (n : Nat) (σ : SState)
    (hal : a.toNat % n = 0) :
    ∃ r, run (pmaCheck (.Physaddr a) n (.CacheAccess (.CB_prefetch p)) .PBMT_PMA false) σ = .ok (r, σ) := by
  have h4 : ((BitVec.toNatInt a).tmod ↑n == 0) = true := by
    simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, ← Int.ofNat_tmod, beq_iff_eq]
    omega
  simp only [pmaCheck, run_SailME_run]
  cases p <;> rcases hm : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n with _ | ⟨b, sz, att, dt⟩ <;>
    sail_eval [hm, accessFaultFromAccessType, h4, override_PMA, mag_pma_check, is_mag_applicable_access,
      is_aligned_paddr, PreSail.sail_assert]
  all_goals first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)

/-- Masking a word with the cache-block mask clears its low 6 bits. -/
theorem and_block_mask (y : BitVec XLEN) :
    y &&& ~~~(zero_extend (m := XLEN) (ones (n := plat_cache_block_size_exp))) = (y >>> 6) <<< 6 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h6 : i < 6
  · simp [zero_extend, Sail.BitVec.zeroExtend, ones, sail_ones, plat_cache_block_size_exp, hi, h6,
      -BitVec.reduceNot, -BitVec.reduceAllOnes]
    intro _
    have h63 : ∀ j (h : j < 6), (~~~0#6)[j] = true := by decide
    exact h63 i h6
  · have h1 : 6 + (i - 6) = i := by omega
    simp [zero_extend, Sail.BitVec.zeroExtend, ones, sail_ones, plat_cache_block_size_exp, hi, h6, h1,
      -BitVec.reduceNot, -BitVec.reduceAllOnes]
    intro _
    exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- The model's prefetch hints (`ZICBOP`), in the configuration `MConfig`:
they retire and change no state. The hint computes the address of a cache
block and runs the access checks on it, ignoring their result. -/
theorem run_execute_zicbop (p : cbop_zicbop) (rs1 : BitVec 5) (off : BitVec 12) (σ : SState) (hc : MConfig σ) :
    run (execute (.Make_instruction_Z (.ZICBOP (p, .Regidx rs1, off)))) σ = .ok (RETIRE_SUCCESS, σ) := by
  sail_eval [execute, execute_Make_instruction_Z, run_rX_bits,
    run_default_access_info_prefetch p σ hc.priv hc.mprv hc.pmm, get_transformed_data_addr, ext_data_get_addr,
    run_transform_ea, run_translate_prefetch p _ σ hc.priv, phys_access_check, run_pmpCheck_M _ _ _ σ hc.pmp]
  have hal : (σ.getX rs1.toNat + ((σ.getX rs1.toNat + sign_extend (m := XLEN) off &&&
      ~~~(zero_extend (m := XLEN) (ones (n := plat_cache_block_size_exp)))) - σ.getX rs1.toNat)).toNat % 64 = 0 := by
    have e : ∀ x m : BitVec XLEN, x + (m - x) = m := by
      intro x m; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub]; omega
    rw [e, and_block_mask]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨r, hr⟩ := run_pmaCheck_prefetch p _ 64 σ (by rw [pbits_toNat]; exact hal)
  have h64 : ((2 : Int) ^ ((plat_cache_block_size_exp : Nat) : Int)).toNat = 64 := rfl
  rw [h64, hr]
  cases r <;> rfl

/-- `Zicbop` is enabled. -/
theorem run_zicbop (σ : SState) : run (currentlyEnabled .Ext_Zicbop) σ = .ok (true, σ) := by
  simp only [currentlyEnabled, hartSupports]; rfl

/-- The fields 0, 1 and 3 are the three prefetch operations. -/
theorem cbop_backwards (x : BitVec 5) (h : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 3) :
    encdec_cbop_zicbop_backwards_matches x = true ∧
      ∃ p, ∀ σ : SState, run (encdec_cbop_zicbop_backwards x) σ = .ok (p, σ) := by
  obtain ⟨⟨n, hn⟩⟩ := x
  simp only [BitVec.toNat_ofFin] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, _, fun _ => rfl⟩

/-- Sail's decoder on `ori x0, rs1, imm` with bits 4–0 of `imm` equal to
0, 1 or 3: a prefetch hint (clause 0). -/
theorem run_decode_zicbop (w : BitVec 32) (h15 : w.toNat % 32768 = 24595)
    (hr : w.toNat / 1048576 % 32 = 0 ∨ w.toNat / 1048576 % 32 = 1 ∨ w.toNat / 1048576 % 32 = 3) :
    ∃ p, ∀ σ : SState, run (ext_decode w) σ = .ok (.Make_instruction_Z (.ZICBOP (p,
      .Regidx (Sail.BitVec.extractLsb w 19 15), Sail.BitVec.extractLsb w 31 25 +++ 0#5)), σ) := by
  obtain ⟨hm, p, hp⟩ := cbop_backwards (Sail.BitVec.extractLsb w 24 20)
    (by rw [sail_extract_toNat]; simpa using hr)
  refine ⟨p, fun σ => ?_⟩
  rw [ext_decode_eq]
  apply run_orElseTry_some
  dec_clause [decTry0, hm, hp σ, run_zicbop]

end SailBridge
