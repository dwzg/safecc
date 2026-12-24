-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Vmem
import SailBridge.Clint

/-!
# Loads and stores that reach the CLINT

The model's memory access takes another path when the physical address
lies in a device: `mem_read` and `mem_write_value` ask `is_mmio_readable`
and `is_mmio_writable`, and hand the access to `mmio_read` and
`mmio_write`, which call `clint_load` and `clint_store`. This file
follows that path for the accesses the CLINT accepts (`Clint.accepts`):
a 4-byte (on RV64 also an 8-byte) access at `msip`, `mtimecmp` or
`mtime`, or a 4-byte access at the high half of the last two. Each of them is aligned, so
it is never split, and none wraps.

The model's hart is hart 0 (`mhartid`), which places its registers at
the offsets `Clint` uses. The CLINT's region is assumed readable and
writable in the PMA table, with PMP off, as `Vmem.lean` assumes of RAM.

## Main results
- `run_clint_load`, `run_clint_store`: the model's `clint_load` and
  `clint_store` are `Clint.read` and `Clint.write`.
- `run_mem_read_clint`, `run_mem_write_ea_clint`,
  `run_mem_write_value_clint`: the physical access.
- `run_vmem_read_clint`, `run_vmem_write_clint`: a load's and a store's
  whole access, from the register and the offset.
- `SState.setClint` and what it keeps.
-/

set_option autoImplicit false

namespace SailBridge

open_model

/-- An access inside the CLINT's region is a device access of the model. -/
theorem run_within_clint (a : BitVec PLEN) (w : Nat) (σ : SState) (hh : σ.read .mhartid = 0#XLEN)
    (h1 : clintBase ≤ a.toNat) (h2 : a.toNat + w ≤ clintBase + clintSize) :
    run (within_clint (.Physaddr a) w) σ = .ok (true, σ) := by
  sail_eval [within_clint, plat_have_clint, hh]
  have e : BitVec.toNatInt a = (a.toNat : Int) := rfl
  simp only [clintBase, clintSize] at h1 h2
  have c1 : (33554432 ≤ (a.toNat : Int) ∧ (a.toNat : Int) + w ≤ 33554432 + 49152) := by omega
  simp only [clint_base_int, clint_size_int, e, c1, decide_true, Bool.and_self]

/-- The accesses the CLINT accepts, as addresses of the model. -/
theorem clint_cases {a : BitVec PLEN} {n : Nat} (h : Clint.accepts a.toNat n = true) :
    (a = 33554432#PLEN ∧ n = 4) ∨ (a = 33554432#PLEN ∧ n = 8) ∨
    (a = 33570816#PLEN ∧ n = 4) ∨ (a = 33570816#PLEN ∧ n = 8) ∨ (a = 33570820#PLEN ∧ n = 4) ∨
    (a = 33603576#PLEN ∧ n = 4) ∨ (a = 33603576#PLEN ∧ n = 8) ∨ (a = 33603580#PLEN ∧ n = 4) := by
  have e1 : Clint.msipAt = 33554432 := rfl
  have e2 : Clint.mtimecmpAt = 33570816 := rfl
  have e3 : Clint.mtimeAt = 33603576 := rfl
  rw [Clint.accepts_iff, e1, e2, e3] at h
  have k : ∀ m : Nat, m < 2 ^ PLEN → a.toNat = m → a = BitVec.ofNat PLEN m := fun m hm hk =>
    BitVec.eq_of_toNat_eq (by rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm])
  rcases h with ⟨(h | h) | h, rfl | rfl⟩ | ⟨h | h, rfl⟩ <;> have := k _ (by decide) h <;> simp [this]

theorem run_clint_load (acc : MemoryAccessType mem_payload) (a : BitVec PLEN) (n : Nat) (σ : SState)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    ∃ v : BitVec (8 * n), run (clint_load acc (.Physaddr a) n) σ = .ok (.Ok v, σ) ∧
      v.toNat = (clintOf σ).read a.toNat n := by
  rcases clint_cases hacc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact absurd hacc (by decide)
    | skip
  all_goals
    have h1 := (σ.read .msip).isLt
    have h2 := (σ.read .mtimecmp).isLt
    have h3 := (σ.read .mtime).isLt
    sail_eval [clint_load, hh, get_config_print_clint]
    refine ⟨_, rfl, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Clint.read_msip, Clint.read_mtimecmp,
      Clint.read_mtimecmp_hi, Clint.read_mtime, Clint.read_mtime_hi, clintOf, zero_extend,
      Sail.BitVec.zeroExtend, BitVec.zeroExtend, BitVec.toNat_setWidth, sail_extract_toNat, Nat.reduceMul,
      Nat.reduceSub, Nat.reduceAdd, Nat.pow_zero, Nat.div_one, Int.cast_ofNat_Int, Int.reduceMul,
      Int.reduceToNat]
    try omega

/-- Replacing the low half of a doubleword. -/
theorem splice_lo (x : BitVec 64) (y : BitVec 32) :
    Sail.BitVec.updateSubrange' x 0 32 y = x.extractLsb' 32 32 ++ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_updateSubrange' _ _ _ _ _ hi, BitVec.getLsbD_append]
  by_cases h : i < 32
  · simp [h]
  · have e : 32 + (i - 32) = i := by omega
    have h' : i - 32 < 32 := by omega
    simp [h, h', e]

/-- Replacing the high half of a doubleword. -/
theorem splice_hi (x : BitVec 64) (y : BitVec 32) :
    Sail.BitVec.updateSubrange' x 32 32 y = y ++ x.extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_updateSubrange' _ _ _ _ _ hi, BitVec.getLsbD_append]
  by_cases h : i < 32
  · have h2 : ¬ 32 ≤ i := by omega
    simp [h, h2]
  · have h2 : 32 ≤ i := by omega
    simp [h, h2, hi]

/-- Replacing bit 0 of a word. -/
theorem splice_bit (x : BitVec 32) (y : BitVec 1) :
    Sail.BitVec.updateSubrange' x 0 1 y = x.extractLsb' 1 31 ++ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_updateSubrange' _ _ _ _ _ hi, BitVec.getLsbD_append]
  by_cases h : i < 1
  · simp [h]
  · have e : 1 + (i - 1) = i := by omega
    have h' : i - 1 < 31 := by omega
    simp [h, h', e]

/-- Bit 0 of a value, as the model reads it. -/
theorem access_zero {w : Nat} (v : BitVec w) (hw : 0 < w) :
    Sail.BitVec.access v 0 = BitVec.ofNat 1 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sail.BitVec.access, getElem!_pos v 0 hw, BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.pow_one]
  rw [← BitVec.getLsbD_eq_getElem hw, BitVec.getLsbD, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one v.toNat with h | h <;> simp [h]

/-- The model's state with the CLINT's registers replaced. -/
def SState.setClint (σ : SState) (c : Clint) : SState :=
  ((σ.write .msip c.msip).write .mtimecmp c.mtimecmp).write .mtime c.mtime

/-- A store to the CLINT writes its registers only. -/
theorem fr_clint_store (p : physaddr) (n : Nat) (v : BitVec (8 * n)) :
    Frame [.msip, .mtimecmp, .mtime] (clint_store p n v) := by
  frame

set_option linter.unusedSimpArgs false in
theorem run_clint_store_aux (a : BitVec PLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    ∃ τ, run (clint_store (.Physaddr a) n v) σ = .ok (.Ok true, τ) ∧
      clintOf τ = (clintOf σ).write a.toNat n v.toNat := by
  rcases clint_cases hacc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact absurd hacc (by decide)
    | skip
  all_goals
    sail_eval [clint_store, hh, get_config_print_clint]
    refine ⟨_, rfl, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, clintOf, reduceReadWrite]
    first
      | (rw [Clint.write_msip _ _ _ (by decide)]
         simp only [Clint.mk.injEq, and_true, true_and]
         rw [access_zero v (by decide)]
         exact splice_bit _ _)
      | (rw [Clint.write_mtimecmp _ _ _ (by decide)]
         simp only [Clint.mk.injEq, and_true, true_and]
         first
           | (rw [Clint.put_lo, BitVec.ofNat_toNat]
              exact splice_lo _ _)
           | (rw [Clint.put_all, BitVec.ofNat_toNat]
              try rfl))
      | (rw [Clint.write_mtimecmp_hi]
         simp only [Clint.mk.injEq, and_true, true_and]
         rw [Clint.put_hi, BitVec.ofNat_toNat]
         exact splice_hi _ _)
      | (rw [Clint.write_mtime _ _ _ (by decide)]
         simp only [Clint.mk.injEq, and_true, true_and]
         first
           | (rw [Clint.put_lo, BitVec.ofNat_toNat]
              exact splice_lo _ _)
           | (rw [Clint.put_all, BitVec.ofNat_toNat]
              try rfl))
      | (rw [Clint.write_mtime_hi]
         simp only [Clint.mk.injEq, and_true, true_and]
         rw [Clint.put_hi, BitVec.ofNat_toNat]
         exact splice_hi _ _)

/-- **A store to the CLINT.** The model writes the register the access
names, as `Clint.write` says, and nothing else. -/
theorem run_clint_store (a : BitVec PLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    run (clint_store (.Physaddr a) n v) σ =
      .ok (.Ok true, σ.setClint ((clintOf σ).write a.toNat n v.toNat)) := by
  obtain ⟨τ, h, hc⟩ := run_clint_store_aux a n v σ hh hacc
  obtain ⟨r, τ', h', hx, hm, hregs⟩ := Frame.def_.mp (fr_clint_store (.Physaddr a) n v) σ
  rw [h] at h'
  cases h'
  rw [h, ← hc]
  exact congrArg (fun t => Except.ok (Result.Ok true, t))
    (put_eq [.msip, .mtimecmp, .mtime] σ τ (nonX_list _ rfl) hx hm hregs).symm

/-! ## The way to the device

An access the CLINT accepts is aligned, so the model does not split it:
it checks the physical memory attributes and the PMP, finds the address
in the CLINT's region, and calls `clint_load` or `clint_store`. -/

/-- An access the CLINT accepts is aligned. -/
theorem clint_aligned {a : BitVec PLEN} {n : Nat} (hacc : Clint.accepts a.toNat n = true) :
    is_aligned_paddr (.Physaddr a) n = true := by
  rcases clint_cases hacc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The physical-memory-attribute check of an aligned load from a readable
region passes. -/
theorem run_pmaCheck_load_al (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.readable = true) (hal : is_aligned_paddr (.Physaddr a) n = true) :
    ∃ info, run (pmaCheck (.Physaddr a) n (.Load .Data) .PBMT_PMA false) σ = .ok (.Ok info, σ) := by
  simp only [pmaCheck, run_SailME_run]
  sail_eval [hpma, hr, override_PMA, mag_pma_check, is_mag_applicable_access,
    PreSail.sail_assert, hal]
  exact ⟨_, rfl⟩

/-- The physical-memory-attribute check of an aligned store to a writable
region passes. -/
theorem run_pmaCheck_store_al (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true) (hal : is_aligned_paddr (.Physaddr a) n = true) :
    ∃ info, run (pmaCheck (.Physaddr a) n (.Store .Data) .PBMT_PMA false) σ = .ok (.Ok info, σ) := by
  simp only [pmaCheck, run_SailME_run]
  sail_eval [hpma, hr, override_PMA, mag_pma_check, is_mag_applicable_access,
    PreSail.sail_assert, hal]
  exact ⟨_, rfl⟩

/-- The model does not split an aligned access. -/
theorem run_split_aligned (a : BitVec PLEN) (n g : Nat) (sp : Splittability) (σ : SState)
    (hal : is_aligned_paddr (.Physaddr a) n = true) :
    run (split_misaligned (.Physaddr a) n g sp) σ = .ok ((1, (n : Int)), σ) := by
  have h : (Int.tmod (BitVec.toNatInt a) n == 0) = true := hal
  sail_eval [split_misaligned, h]

/-- An access the CLINT accepts is a device access of the model, as a
read and as a write. -/
theorem run_mmio_readable_clint (a : BitVec PLEN) (n : Nat) (σ : SState) (hh : σ.read .mhartid = 0#XLEN)
    (hacc : Clint.accepts a.toNat n = true) :
    run (within_mmio_readable (.Physaddr a) n) σ = .ok (true, σ) := by
  obtain ⟨h1, h2, -⟩ := Clint.accepts_in hacc
  sail_eval [within_mmio_readable, get_config_rvfi, run_within_clint a n σ hh h1 h2]

theorem run_mmio_writable_clint (a : BitVec PLEN) (n : Nat) (σ : SState) (hh : σ.read .mhartid = 0#XLEN)
    (hacc : Clint.accepts a.toNat n = true) :
    run (within_mmio_writable (.Physaddr a) n) σ = .ok (true, σ) := by
  obtain ⟨h1, h2, -⟩ := Clint.accepts_in hacc
  sail_eval [within_mmio_writable, get_config_rvfi, run_within_clint a n σ hh h1 h2]

set_option hygiene false in
/-- A read of `w` bytes that goes to the CLINT in one piece. -/
macro "dev_read " w:num : tactic => `(tactic| (
    sail_eval [mem_read, mem_read_priv_meta,
      checked_mem_read, check_pma_with_pmp_priority, hinfo, hsplit, read_kind_of_flags, misaligned_order,
      sys_misaligned_order_decreasing]
    rw [runE_untilFuelM (fun x => x.2.1) _
      (fun p => ((BitVec.setWidth (8 * 1 * $w : Int).toNat
        (BitVec.updateSubrange (BitVec.setWidth (8 * 1 * $w) p.1.1) (8 * ((p.1.2.2 : Int) + 1) * $w - 1).toNat
          (8 * (p.1.2.2 : Int) * $w).toNat
          (BitVec.setWidth _ d)),
        (if (p.1.2.2 == (1 - 1 : Int).toNat) = true then (true, p.1.2.2)
          else (p.1.2.1, ((p.1.2.2 : Int) + 1).toNat)).fst,
        (if (p.1.2.2 == (1 - 1 : Int).toNat) = true then (true, p.1.2.2)
          else (p.1.2.1, ((p.1.2.2 : Int) + 1).toNat)).snd), p.2))
      (fun p => p.2 = σ ∧ p.1.2.2 = 0)]
    · simp (config := {decide := true}) only [untilIter, Int.reduceToNat, ↓reduceIte, Nat.reduceBEq,
        Bool.false_eq_true, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Int.natCast_zero, Int.zero_add, except_bind_ok, MemoryOpResult_drop_meta, merge, runE_pure, except_map_ok,
        Int.natCast_one, Nat.reduceSub, Nat.add_zero, Int.cast_ofNat_Int, Nat.one_mul, Nat.mul_one]
      try dsimp only [reduceIteClosed, Int.cast_ofNat_Int, Int.reduceMul, Int.reduceAdd, Int.reduceSub,
        Int.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Int.natCast_zero, Int.natCast_one]
      congr 1
      refine congrArg (·, σ) (congrArg Result.Ok ?_)
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact updateSubrange_full' _ _ (by decide) _
    · rintro ⟨⟨dd, fin, i⟩, σ'⟩ ⟨hσ, hi⟩
      simp only at hσ hi
      subst hσ hi
      dsimp only
      sail_eval [ha, bits_of_physaddr, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ' hpmp,
        sail_assert, run_mmio_readable_clint a $w σ' hh hacc, mmio_read,
        run_within_clint a $w σ' hh (Clint.accepts_in hacc).1 (Clint.accepts_in hacc).2.1, hd,
        Int.reduceToNat, Int.natCast_zero, Int.zero_mul]
    · rintro ⟨⟨dd, fin, i⟩, σ'⟩ ⟨hσ, hi⟩ hc
      simp only at hσ hi
      subst hi
      simp at hc
    · exact ⟨rfl, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- **A load from the CLINT.** A read the CLINT accepts, from a readable
region with PMP off, returns the register's value and changes nothing. -/
theorem run_mem_read_clint (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.readable = true)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    ∃ d : BitVec (8 * n),
      run (mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) n false false false) σ = .ok (.Ok d, σ) ∧
        d.toNat = (clintOf σ).read a.toNat n := by
  obtain ⟨d, hd, hv⟩ := run_clint_load (.Load .Data) a n σ hh hacc
  have hal := clint_aligned hacc
  obtain ⟨info, hinfo⟩ := run_pmaCheck_load_al a n σ reg hpma hr hal
  have hsplit := run_split_aligned a n info.granule_size_exp info.splittable σ hal
  have ha : ∀ x : BitVec PLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  refine ⟨d, ?_, hv⟩
  have hw := (Clint.accepts_in hacc).2.2
  cases_clint_width hw <;>
    simp only [Int.cast_ofNat_Int] at hsplit
  · dev_read 4
  all_goals dev_read 8

set_option hygiene false in
/-- The address announcement of a write of `w` bytes that goes to the
CLINT in one piece. -/
macro "dev_ea " w:num : tactic => `(tactic| (
    simp only [mem_write_ea, run_SailME_run]
    sail_eval [check_pma_with_pmp_priority, hinfo, hsplit, write_kind_of_flags, misaligned_order,
      sys_misaligned_order_decreasing]
    rw [runE_untilFuelM (fun x => x.1) _
      (fun p => (((if (p.1.2 == (1 - 1 : Int).toNat) = true then (true, p.1.2)
          else (p.1.1, ((p.1.2 : Int) + 1).toNat)).fst,
        (if (p.1.2 == (1 - 1 : Int).toNat) = true then (true, p.1.2)
          else (p.1.1, ((p.1.2 : Int) + 1).toNat)).snd), p.2))
      (fun p => p.2 = σ ∧ p.1.2 = 0)]
    · simp (config := {decide := true}) only [untilIter, Int.reduceToNat, ↓reduceIte, Nat.reduceBEq,
        Bool.false_eq_true, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Int.natCast_zero, Int.zero_add, except_bind_ok, merge, runE_pure, except_map_ok,
        Int.natCast_one, Nat.reduceSub, Nat.add_zero, Int.cast_ofNat_Int, Nat.one_mul, Nat.mul_one]
      try rfl
    · rintro ⟨⟨fin, i⟩, σ'⟩ ⟨hσ, hi⟩
      simp only at hσ hi
      subst hσ hi
      dsimp only
      sail_eval [ha, bits_of_physaddr, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ' hpmp,
        sail_assert, run_mmio_writable_clint a $w σ' hh hacc, Int.reduceToNat, Int.natCast_zero, Int.zero_mul]
    · rintro ⟨⟨fin, i⟩, σ'⟩ ⟨hσ, hi⟩ hc
      simp only at hσ hi
      subst hi
      simp at hc
    · exact ⟨rfl, rfl⟩))

/-- The address announcement of a store the CLINT accepts. -/
theorem run_mem_write_ea_clint (a : BitVec PLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    run (mem_write_ea (.Physaddr a) n .Machine (.Store .Data) .PBMT_PMA false false false) σ =
      .ok (.Ok (), σ) := by
  have hal := clint_aligned hacc
  obtain ⟨info, hinfo⟩ := run_pmaCheck_store_al a n σ reg hpma hr hal
  have hsplit := run_split_aligned a n info.granule_size_exp info.splittable σ hal
  have ha : ∀ x : BitVec PLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  have hw := (Clint.accepts_in hacc).2.2
  cases_clint_width hw <;>
    simp only [Int.cast_ofNat_Int] at hsplit
  · dev_ea 4
  all_goals dev_ea 8

set_option hygiene false in
/-- A write of `w` bytes that goes to the CLINT in one piece. -/
macro "dev_write " w:num : tactic => `(tactic| (
    simp only [mem_write_value, mem_write_value_priv_meta, checked_mem_write, run_SailME_run]
    sail_eval [check_pma_with_pmp_priority, hinfo, hsplit, write_kind_of_flags, misaligned_order,
      sys_misaligned_order_decreasing]
    rw [runE_untilFuelM (fun x => x.1) _
      (fun p => (((if (p.1.2.1 == (1 - 1 : Int).toNat) = true then (true, p.1.2.1)
          else (p.1.1, ((p.1.2.1 : Int) + 1).toNat)).fst,
        (if (p.1.2.1 == (1 - 1 : Int).toNat) = true then (true, p.1.2.1)
          else (p.1.1, ((p.1.2.1 : Int) + 1).toNat)).snd, (p.1.2.2 && true)),
        p.2.setClint ((clintOf p.2).write a.toNat $w v.toNat)))
      (fun p => p.2 = σ ∧ p.1.2.1 = 0)]
    · simp (config := {decide := true}) only [untilIter, Int.reduceToNat, ↓reduceIte, Nat.reduceBEq,
        Bool.false_eq_true, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd,
        Int.natCast_zero, Int.zero_add, except_bind_ok, merge, runE_pure, except_map_ok,
        Int.natCast_one, Nat.reduceSub, Nat.add_zero, Int.cast_ofNat_Int, Nat.one_mul, Nat.mul_one,
        Bool.and_true]
      try rfl
    · rintro ⟨⟨fin, i, ws⟩, σ'⟩ ⟨hσ, hi⟩
      simp only at hσ hi
      subst hσ hi
      dsimp only
      sail_eval [ha, bits_of_physaddr, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ' hpmp,
        sail_assert, run_mmio_writable_clint a $w σ' hh hacc, mmio_write,
        run_within_clint a $w σ' hh (Clint.accepts_in hacc).1 (Clint.accepts_in hacc).2.1,
        run_clint_store a $w _ σ' hh hacc, Int.reduceToNat, Int.natCast_zero, Int.zero_mul]
      rw [show BitVec.setWidth (8 * $w) (Sail.BitVec.extractLsb v (8 * (0 + 1) * $w - 1 : Int).toNat
        (8 * 0 * $w : Int).toNat) = v from setWidth_extract_full _ _ (by decide) _]
    · rintro ⟨⟨fin, i, ws⟩, σ'⟩ ⟨hσ, hi⟩ hc
      simp only at hσ hi
      subst hi
      simp at hc
    · exact ⟨rfl, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- **A store to the CLINT.** A write the CLINT accepts, to a writable
region with PMP off, changes the CLINT's registers as `Clint.write` says
and nothing else. -/
theorem run_mem_write_value_clint (a : BitVec PLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (reg : PMA_Region)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    run (mem_write_value (.Physaddr a) n v .Machine (.Store .Data) .PBMT_PMA false false false) σ =
      .ok (.Ok true, σ.setClint ((clintOf σ).write a.toNat n v.toNat)) := by
  have hal := clint_aligned hacc
  obtain ⟨info, hinfo⟩ := run_pmaCheck_store_al a n σ reg hpma hr hal
  have hsplit := run_split_aligned a n info.granule_size_exp info.splittable σ hal
  have ha : ∀ x : BitVec PLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  have hw := (Clint.accepts_in hacc).2.2
  cases_clint_width hw <;>
    simp only [Int.cast_ofNat_Int] at hsplit
  · dev_write 4
  all_goals dev_write 8

/-- Translating and reading a load from the CLINT in machine mode. -/
theorem run_translate_and_read_clint (a : BitVec XLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% a)) n = some reg)
    (hr : reg.attributes.readable = true)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    ∃ d : BitVec (8 * n),
      run (translate_and_read_value (.Virtaddr a) n (.Load .Data)
        { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
        .ok (.Ok (.Physaddr (pbits% a), d), σ) ∧ d.toNat = (clintOf σ).read a.toNat n := by
  rw [← pbits_toNat a] at hacc ⊢
  obtain ⟨d, hd, hv⟩ := run_mem_read_clint (pbits% a) n σ reg hpmp hpma hr hh hacc
  refine ⟨d, ?_, hv⟩
  sail_eval [translate_and_read_value, run_translate_load a σ hp, hd]

/-- Translating and writing a store to the CLINT in machine mode. -/
theorem run_translate_and_write_clint (a : BitVec XLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (reg : PMA_Region)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% a)) n = some reg)
    (hr : reg.attributes.writable = true)
    (hh : σ.read .mhartid = 0#XLEN) (hacc : Clint.accepts a.toNat n = true) :
    run (translate_and_write_value (.Virtaddr a) n v (.Store .Data)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
      .ok (.Ok true, σ.setClint ((clintOf σ).write a.toNat n v.toNat)) := by
  rw [← pbits_toNat a] at hacc ⊢
  sail_eval [translate_and_write_value, run_translate_store a σ hp,
    run_mem_write_ea_clint (pbits% a) n σ reg hpmp hpma hr hh hacc,
    run_mem_write_value_clint (pbits% a) n v σ reg hpmp hpma hr hh hacc]

/-- The widths the CLINT accepts are widths of a load or store, and its
accesses do not wrap. -/
theorem clint_width {a : BitVec XLEN} {n : Nat} (h : Clint.accepts a.toNat n = true) :
    (access_width% n) ∧ a.toNat + n ≤ 2 ^ XLEN := by
  obtain ⟨-, h2, h3⟩ := Clint.accepts_in h
  have e1 : clintBase = 33554432 := rfl
  have e2 : clintSize = 49152 := rfl
  refine ⟨by omega, by omega⟩

/-- **A load from the CLINT**, from the register and the offset:
`vmem_read` returns the register's value and changes nothing. -/
theorem run_vmem_read_clint (rs1 : BitVec 5) (off : BitVec XLEN) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hc : MConfig σ)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.getX rs1.toNat + off))) n = some reg)
    (hr : reg.attributes.readable = true)
    (hacc : Clint.accepts (σ.getX rs1.toNat + off).toNat n = true) :
    ∃ d : BitVec (8 * n),
      run (vmem_read (.Regidx rs1) off n (.Load .Data) false false false) σ = .ok (.Ok d, σ) ∧
        d.toNat = (clintOf σ).read (σ.getX rs1.toNat + off).toNat n := by
  obtain ⟨d, hd, hv⟩ := run_translate_and_read_clint _ n σ reg hc.priv hc.pmp hpma hr hc.hartid hacc
  exact ⟨d, run_vmem_read_of rs1 off n σ d (clint_width hacc).1 hc.priv hc.mprv hc.pmm hc.triggers
    (clint_width hacc).2 hd, hv⟩

/-- **A store to the CLINT**, from the register and the offset:
`vmem_write` changes the CLINT's registers as `Clint.write` says. -/
theorem run_vmem_write_clint (rs1 : BitVec 5) (off : BitVec XLEN) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (reg : PMA_Region) (hc : MConfig σ)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.getX rs1.toNat + off))) n = some reg)
    (hr : reg.attributes.writable = true)
    (hacc : Clint.accepts (σ.getX rs1.toNat + off).toNat n = true) :
    run (vmem_write (.Regidx rs1) off n v (.Store .Data) false false false) σ =
      .ok (.Ok true, σ.setClint ((clintOf σ).write (σ.getX rs1.toNat + off).toNat n v.toNat)) :=
  run_vmem_write_of rs1 off n v σ
    (fun w => σ.setClint ((clintOf σ).write (σ.getX rs1.toNat + off).toNat n w.toNat))
    (clint_width hacc).1 hc.priv hc.mprv hc.pmm hc.triggers (clint_width hacc).2
    (fun w => run_translate_and_write_clint _ n w σ reg hc.priv hc.pmp hpma hr hc.hartid hacc)

/-! ## What a write to the CLINT keeps -/

theorem SState.setClint_getX (σ : SState) (c : Clint) (i : Nat) : (σ.setClint c).getX i = σ.getX i := rfl

theorem SState.setClint_mem (σ : SState) (c : Clint) : (σ.setClint c).mem = σ.mem := rfl

theorem SState.setClint_read_nextPC (σ : SState) (c : Clint) :
    (σ.setClint c).read .nextPC = σ.read .nextPC := rfl

theorem SState.setClint_read_pma_regions (σ : SState) (c : Clint) :
    (σ.setClint c).read .pma_regions = σ.read .pma_regions := rfl

/-- The CLINT's registers after `setClint` are the ones set. -/
theorem SState.clintOf_setClint (σ : SState) (c : Clint) : clintOf (σ.setClint c) = c := rfl

/-- Writing the CLINT's registers keeps the configuration. -/
theorem MConfig.setClint {σ : SState} (h : MConfig σ) (c : Clint) : MConfig (σ.setClint c) :=
  ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif, h.misaM, h.mlpe, h.mprv, h.pmm, h.hartid, h.tvec⟩

end SailBridge
