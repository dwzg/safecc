-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Step

/-!
# Data memory: a load's read and a store's write

The model's `vmem_read` and `vmem_write` on an aligned 1-, 2-, 4- or 8-byte
access to RAM above the devices, in the configuration `MConfig`. A load
from a readable region returns the bridge memory's bytes and changes no
state; a store to a writable region replaces them (`SState.writeMem`).

Both compute the access information (`default_access_info`), transform
the effective address (pointer masking, off), check the triggers (off)
and the alignment (misaligned accesses are allowed and split; here the
access is aligned), split at a page boundary (an aligned access does not
cross one), and then translate (machine mode: the identity), check PMP
(off) and the PMA region, and access RAM. A store first announces its
address (`mem_write_ea`), which the interpretation ignores.

## Main results
- `run_mem_read_data`, `run_vmem_read_load`: the physical read and the
  whole `vmem_read`.
- `to_bytes_le_1` … `to_bytes_le_8`: the model's conversion of a value to
  bytes and back is the identity.
- `run_mem_write_value`, `run_vmem_write_store`: the physical write and
  the whole `vmem_write`.
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 1000000 in
theorem from_bytes_le_1 (v : BitVec 8) : from_bytes_le (bitvec_to_vecbytes (n := 1) v) = v := by
  simp only [from_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 2 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  have hb : ∀ k : Int, k.toNat < 1 → (bitvec_to_vecbytes (n := 1) v)[k]! = Sail.BitVec.slice v (8 * k.toNat) 8 := by
    intro k hk
    show (bitvec_to_vecbytes (n := 1) v)[k.toNat]! = _
    simp [bitvec_to_vecbytes, hk]
    try (congr 1; omega)
  repeat rw [hb _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.slice]
  rw [show ∀ x : BitVec 8, (pure x : Id (BitVec 8)) = x from fun _ => rfl]
  have hi' : i < 8 := by simpa using hi
  simp [BitVec.getLsbD_extractLsb', hi']
  all_goals clear hi hb
  all_goals iterate 8 (rcases i with _ | i; · simp)
  all_goals omega

set_option maxHeartbeats 1000000 in
theorem from_bytes_le_2 (v : BitVec 16) : from_bytes_le (bitvec_to_vecbytes (n := 2) v) = v := by
  simp only [from_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 3 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  have hb : ∀ k : Int, k.toNat < 2 → (bitvec_to_vecbytes (n := 2) v)[k]! = Sail.BitVec.slice v (8 * k.toNat) 8 := by
    intro k hk
    show (bitvec_to_vecbytes (n := 2) v)[k.toNat]! = _
    simp [bitvec_to_vecbytes, hk]
    try (congr 1; omega)
  repeat rw [hb _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.slice]
  rw [show ∀ x : BitVec 16, (pure x : Id (BitVec 16)) = x from fun _ => rfl]
  have hi' : i < 16 := by simpa using hi
  simp [BitVec.getLsbD_extractLsb', hi']
  all_goals clear hi hb
  all_goals iterate 16 (rcases i with _ | i; · simp)
  all_goals omega

set_option maxHeartbeats 1000000 in
theorem from_bytes_le_8 (v : BitVec 64) : from_bytes_le (bitvec_to_vecbytes (n := 8) v) = v := by
  simp only [from_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 9 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  have hb : ∀ k : Int, k.toNat < 8 → (bitvec_to_vecbytes (n := 8) v)[k]! = Sail.BitVec.slice v (8 * k.toNat) 8 := by
    intro k hk
    show (bitvec_to_vecbytes (n := 8) v)[k.toNat]! = _
    simp [bitvec_to_vecbytes, hk]
    try (congr 1; omega)
  repeat rw [hb _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.slice]
  rw [show ∀ x : BitVec 64, (pure x : Id (BitVec 64)) = x from fun _ => rfl]
  have hi' : i < 64 := by simpa using hi
  simp [BitVec.getLsbD_extractLsb', hi']
  all_goals clear hi hb
  all_goals iterate 64 (rcases i with _ | i; · simp)
  all_goals omega


/-- A RAM read is the bridge memory's bytes, for any plain access. -/
theorem run_read_ram_plain (acc : MemoryAccessType mem_payload) (a : BitVec 64) (n : Nat) (σ : SState) :
    run (read_ram .Read_plain acc (.Physaddr a) n false) σ =
      .ok ((from_bytes_le (bitvec_to_vecbytes (σ.readMem a.toNat n)), ()), σ) := by
  sail_eval [read_ram, ArchSem.sail_mem_read]
  rfl

/-- The physical-memory-attribute check of an aligned load from a
readable region passes, with no split. -/
theorem run_pmaCheck_load (a : BitVec 64) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.readable = true)
    (hal : a.toNat % n = 0) :
    run (pmaCheck (.Physaddr a) n (.Load .Data) .PBMT_PMA false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }, σ) := by
  have h4 : ((BitVec.toNatInt a).tmod ↑n == 0) = true := by
    simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, ← Int.ofNat_tmod, beq_iff_eq]
    omega
  simp only [pmaCheck, run_SailME_run]
  sail_eval [hpma, hr, h4, override_PMA, mag_pma_check, is_mag_applicable_access, is_aligned_paddr,
    PreSail.sail_assert]
  rfl

/-- In machine mode, a load's virtual address is its physical address. -/
theorem run_translate_load (va : BitVec 64) (σ : SState) (hp : σ.read .cur_privilege = .Machine) :
    run (translateAddr (.Virtaddr va) (.Load .Data) .Machine) σ =
      .ok (.Ok (.Physaddr va, .PBMT_PMA, ()), σ) := by
  simp only [translateAddr, run_SailME_run]
  sail_eval [run_satp_mode_M, is_shadow_stack_access, is_svukte_qualified, translate_vs_stage, read_senvcfg, inVirtualPrivilege, privLevel_is_virtual, hp]
  simp [merge, zero_extend, bits_of_virtaddr, init_ext_ptw, Sail.BitVec.zeroExtend]

/-- An aligned read of 1, 2, 4 or 8 bytes of readable RAM above the
devices, with PMP off: the bridge memory's bytes. -/
theorem run_mem_read_data (a : BitVec 64) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.readable = true)
    (hal : a.toNat % n = 0)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) n false false false) σ =
      .ok (.Ok (σ.readMem a.toNat n), σ) := by
  have hpos : 0 < n := by omega
  sail_eval [mem_read, mem_read_priv_meta,
    checked_mem_read, check_pma_with_pmp_priority, run_pmaCheck_load a n σ reg hpma hr hal,
    split_misaligned, read_kind_of_flags, misaligned_order, sys_misaligned_order_decreasing]
  have ha : ∀ x : BitVec 64, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  sail_eval [untilFuelM, untilFuelM.go, Int.reduceToNat, ha, bits_of_physaddr, Int.natCast_zero, Int.zero_mul,
    Int.toNat_natCast, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ hpmp,
    run_mmio_readable a n σ hlo hpos hhtif, run_read_ram_plain, sail_assert]
  simp only [MemoryOpResult_drop_meta, merge, runE_pure, except_map_ok]
  have e : from_bytes_le (bitvec_to_vecbytes (σ.readMem a.toNat n)) = σ.readMem a.toNat n := by
    rcases hn with rfl | rfl | rfl | rfl
    · exact from_bytes_le_1 _
    · exact from_bytes_le_2 _
    · exact from_bytes_le_4 _
    · exact from_bytes_le_8 _
  rw [e]
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp only [Int.reduceToNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd] at *
    congr 1
    refine congrArg (·, σ) (congrArg Result.Ok ?_)
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
    simp [hi]

/-- A load's access information in machine mode: no `MPRV` redirection and
no pointer masking. -/
theorem run_default_access_info_load (σ : SState) (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2) :
    run (default_access_info (.Load .Data)) σ =
      .ok ({ eff_privilege := .Machine, pmlen := 0, as_guest := false }, σ) := by
  sail_eval [default_access_info, effectivePrivilege, is_implicit_access, hp, hm, get_pmlen, is_pmm_applicable,
    get_pmm, hpm, pmlen_of_mode]
  rfl

/-- With pointer masking off in machine mode, an effective address is
used as it is. -/
theorem run_transform_ea (a : BitVec 64) (σ : SState) :
    run (transform_effective_address (.Virtaddr a)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false }) σ = .ok (.Virtaddr a, σ) := by
  sail_eval [transform_effective_address, run_satp_mode_M, pm_transform_PA]
  refine congrArg (fun x => Except.ok (virtaddr.Virtaddr x, σ)) ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, hi]
  intro _
  have : Functions.xlen = 64 := rfl
  omega

/-- Masking a word with the page mask clears its low 12 bits. -/
theorem and_page_mask (x : BitVec 64) :
    x &&& Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12)) = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h12 : i < 12
  · simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', ones, zeros, hi, h12, -BitVec.reduceNot, -BitVec.reduceAllOnes]
  · have h1 : 12 + (i - 12) = i := by omega
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', ones, zeros, sail_ones, hi, h12, h1, -BitVec.reduceNot, -BitVec.reduceAllOnes]

theorem subInt_addInt_toNat (a : BitVec 64) (n : Nat) (h : 0 < n) (hlt : a.toNat + n ≤ 2 ^ 64) :
    (BitVec.subInt (BitVec.addInt a ↑n) 1).toNat = a.toNat + n - 1 := by
  simp only [BitVec.subInt, BitVec.addInt, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- An aligned access of 1, 2, 4 or 8 bytes stays within a page. -/
theorem run_split_page (a : BitVec 64) (n : Nat) (σ : SState) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hal : a.toNat % n = 0) :
    run (split_on_page_boundary a n) σ = .ok (((n : Int), 0), σ) := by
  have ha := a.isLt
  have hc : (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12)) ==
      BitVec.subInt (BitVec.addInt a ↑n) 1 &&&
        Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12))) = true := by
    rw [beq_iff_eq, and_page_mask, and_page_mask]
    apply BitVec.eq_of_toNat_eq
    have hs : (BitVec.subInt (BitVec.addInt a ↑n) 1).toNat = a.toNat + n - 1 :=
      subInt_addInt_toNat a n (by omega) (by rcases hn with rfl | rfl | rfl | rfl <;> omega)
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hs]
    rcases hn with rfl | rfl | rfl | rfl <;> omega
  sail_eval [split_on_page_boundary]
  exact (congrArg (fun b : Bool => run (if b = true then _ else _) σ) hc).trans rfl

theorem run_vmem_off (σ : SState) : run (is_vmem_active .Machine) σ = .ok (false, σ) := by
  sail_eval [is_vmem_active, privLevel_is_virtual, run_satp_mode_M]

/-- A two-iteration loop (`foreach` from 0 to 1) whose second iteration
changes nothing. -/
theorem runE_forIn_01 {ρ β : Type} (b b1 : β) (f : Int → β → SailME ρ (ForInStep β)) (σ σ1 : SState)
    (h0 : runE (f 0 b) σ = .ok (.ok (.yield b1), σ1))
    (h1 : runE (f 1 b1) σ1 = .ok (.ok (.yield b1), σ1)) :
    runE (forIn ({ stop := 1 } : IntRange) b f) σ = .ok (.ok b1, σ1) := by
  show runE (IntRange.forIn'.loop _ (fun i _ b => f i b) b 0 _) σ = _
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true (by decide)), runE_bind, h0]
  show runE (IntRange.forIn'.loop _ (fun i _ b => f i b) b1 1 _) σ1 = _
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true (by decide)), runE_bind, h1]
  show runE (IntRange.forIn'.loop _ (fun i _ b => f i b) b1 2 _) σ1 = _
  rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false (by decide))]
  rfl

/-- With every trigger disabled, no memory trigger matches after an
access either. -/
theorem run_match_mem_trigger_after (p : Privilege) (pl : MemoryTriggerPayload) (g : Bool) (σ : SState)
    (ht : TriggersOff (σ.read .triggers)) :
    run (match_memory_trigger_after p pl g) σ = .ok ((), σ) := by
  sail_eval [match_memory_trigger_after, run_sdtrig, match_memory_triggers, PreSail.sail_assert,
    Functions.num_triggers]
  obtain ⟨d0, h0⟩ := ht 0
  sail_eval [h0, trigger_is_in_chain]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

/-- Translating and reading an aligned load of RAM in machine mode. -/
theorem run_translate_and_read_load (a : BitVec 64) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.readable = true)
    (hal : a.toNat % n = 0)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (translate_and_read_value (.Virtaddr a) n (.Load .Data)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
      .ok (.Ok (.Physaddr a, σ.readMem a.toNat n), σ) := by
  sail_eval [translate_and_read_value, run_translate_load a σ hp,
    run_mem_read_data a n σ reg hn hpmp hpma hr hal hlo hhtif]

open Lean Meta Simp in
/-- Reduce an `if` whose closed condition evaluates. -/
dsimproc reduceIteClosed (ite _ _ _) := fun e => do
  let_expr ite _ c inst a b := e | return .continue
  if c.hasFVar || c.hasMVar then return .continue
  let i ← withDefault (whnf (mkApp2 (mkConst ``Decidable.decide) c inst))
  if i.isConstOf ``true then return .visit a
  else if i.isConstOf ``false then return .visit b
  else return .continue

theorem updateSubrange_full (k : Nat) (v : BitVec (k+1)) :
    BitVec.updateSubrange (0#(k+1)) k 0 (BitVec.setWidth (k - 0 + 1) v) = v := by
  ext i hi
  simp [BitVec.updateSubrange, BitVec.updateSubrange']

theorem updateSubrange_full' (hi w : Nat) (h : hi + 1 = w) (v : BitVec w) :
    BitVec.updateSubrange (zeros : BitVec w) hi 0 (BitVec.setWidth (hi - 0 + 1) v) = v := by
  subst h
  exact updateSubrange_full hi v

theorem run_vmem_read_load (rs1 : BitVec 5) (off : BitVec 64) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2)
    (ht : TriggersOff (σ.read .triggers))
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.getX rs1.toNat + off)) n = some reg)
    (hr : reg.attributes.readable = true)
    (hal : (σ.getX rs1.toNat + off).toNat % n = 0)
    (hlo : 201326624 ≤ (σ.getX rs1.toNat + off).toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (vmem_read (.Regidx rs1) off n (.Load .Data) false false false) σ =
      .ok (.Ok (σ.readMem (σ.getX rs1.toNat + off).toNat n), σ) := by
  have hmis : plat_misaligned_exception (.Load .Data) false = none := rfl
  have ha : ∀ x : BitVec 64, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  have hrd := run_translate_and_read_load _ n σ reg hn hp hpmp hpma hr hal hlo hhtif
  have hsp := run_split_page (σ.getX rs1.toNat + off) n σ hn hal
  sail_eval [vmem_read, run_default_access_info_load σ hp hm hpm, vmem_read_explicit, get_transformed_data_addr,
    ext_data_get_addr, run_rX_bits, run_transform_ea, vmem_read_addr, PreSail.sail_assert, is_load_reserved,
    hp, run_match_mem_trigger_before _ _ _ σ ht, hmis, ite_self, bits_of_virtaddr, hsp, run_vmem_off]
  rcases hn with rfl | rfl | rfl | rfl <;>
  · rw [runE_forIn_01 (σ1 := σ) (b1 := σ.readMem (σ.getX rs1.toNat + off).toNat _)]
    · sail_eval [hp, run_match_mem_trigger_after _ _ _ σ ht]
      rfl
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [ha, run_transform_ea, hrd, Int.reduceBEq, Int.reduceGT]
      congr 4
      exact updateSubrange_full' _ _ (by decide) _
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [Int.reduceBEq, Int.reduceGT, Int.sub_self]

/-! ## A store's write -/

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 1 byte. -/
theorem to_bytes_le_1 (v : BitVec 8) : vecbytes_to_bitvec (to_bytes_le (n := 1) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 2 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 1, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a : BitVec 8, vectorUpdate (vectorInit (n := 1) (BitVec.zero 8)) (Int.toNat 0) a = #v[a] :=
    fun _ => rfl
  rw [hv]
  have hf : ∀ a : BitVec 8, vecbytes_to_bitvec #v[a] =
      (BitVec.zero 8).or ((a.zeroExtend 8).shiftLeft 0) := fun _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 8 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 2 bytes. -/
theorem to_bytes_le_2 (v : BitVec 16) : vecbytes_to_bitvec (to_bytes_le (n := 2) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 3 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 2, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a b : BitVec 8, vectorUpdate (vectorUpdate (vectorInit (n := 2) (BitVec.zero 8)) (Int.toNat 0) a) (0 + 1 : Int).toNat b = #v[a, b] :=
    fun _ _ => rfl
  rw [hv]
  have hf : ∀ a b : BitVec 8, vecbytes_to_bitvec #v[a, b] =
      ((BitVec.zero 16).or ((a.zeroExtend 16).shiftLeft 0)).or ((b.zeroExtend 16).shiftLeft 8) := fun _ _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 16 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 4 bytes. -/
theorem to_bytes_le_4 (v : BitVec 32) : vecbytes_to_bitvec (to_bytes_le (n := 4) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 5 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 4, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a b c d : BitVec 8, vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorInit (n := 4) (BitVec.zero 8)) (Int.toNat 0) a) (0 + 1 : Int).toNat b) (0 + 1 + 1 : Int).toNat c) (0 + 1 + 1 + 1 : Int).toNat d = #v[a, b, c, d] :=
    fun _ _ _ _ => rfl
  rw [hv]
  have hf : ∀ a b c d : BitVec 8, vecbytes_to_bitvec #v[a, b, c, d] =
      ((((BitVec.zero 32).or ((a.zeroExtend 32).shiftLeft 0)).or ((b.zeroExtend 32).shiftLeft 8)).or ((c.zeroExtend 32).shiftLeft 16)).or ((d.zeroExtend 32).shiftLeft 24) := fun _ _ _ _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 32 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega

set_option maxHeartbeats 1000000 in
/-- Sail's conversion to bytes and back is the identity on 8 bytes. -/
theorem to_bytes_le_8 (v : BitVec 64) : vecbytes_to_bitvec (to_bytes_le (n := 8) v) = v := by
  simp only [to_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 9 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  rw [show ∀ x : Vector (BitVec 8) 8, (pure x : Id _) = x from fun _ => rfl]
  have hv : ∀ a b c d e f g h : BitVec 8, vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorUpdate (vectorInit (n := 8) (BitVec.zero 8)) (Int.toNat 0) a) (0 + 1 : Int).toNat b) (0 + 1 + 1 : Int).toNat c) (0 + 1 + 1 + 1 : Int).toNat d) (0 + 1 + 1 + 1 + 1 : Int).toNat e) (0 + 1 + 1 + 1 + 1 + 1 : Int).toNat f) (0 + 1 + 1 + 1 + 1 + 1 + 1 : Int).toNat g) (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : Int).toNat h = #v[a, b, c, d, e, f, g, h] :=
    fun _ _ _ _ _ _ _ _ => rfl
  rw [hv]
  have hf : ∀ a b c d e f g h : BitVec 8, vecbytes_to_bitvec #v[a, b, c, d, e, f, g, h] =
      ((((((((BitVec.zero 64).or ((a.zeroExtend 64).shiftLeft 0)).or ((b.zeroExtend 64).shiftLeft 8)).or ((c.zeroExtend 64).shiftLeft 16)).or ((d.zeroExtend 64).shiftLeft 24)).or ((e.zeroExtend 64).shiftLeft 32)).or ((f.zeroExtend 64).shiftLeft 40)).or ((g.zeroExtend 64).shiftLeft 48)).or ((h.zeroExtend 64).shiftLeft 56) := fun _ _ _ _ _ _ _ _ => rfl
  rw [hf]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 64 (rcases i with _ | i; · simp [Sail.BitVec.extractLsb])
  omega


/-- The low bits of a word, up to its width, are the word. -/
theorem setWidth_extract_full (hi w : Nat) (h : hi + 1 = w) (v : BitVec w) :
    BitVec.setWidth w (Sail.BitVec.extractLsb v hi 0) = v := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [Sail.BitVec.extractLsb, hi']

/-- Truncating the low bits of a word truncates the word. -/
theorem setWidth_extract_low {m : Nat} (x : BitVec m) (hi w : Nat) (h : w ≤ hi + 1) :
    BitVec.setWidth w (Sail.BitVec.extractLsb x hi 0) = BitVec.setWidth w x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp [Sail.BitVec.extractLsb, hi']
  intro _; omega

/-- A RAM write replaces the bridge memory's bytes. -/
theorem run_write_ram (a : BitVec 64) (n : Nat) (v : BitVec (8 * n)) (m : Unit) (σ : SState) :
    run (write_ram .Write_plain (.Store .Data) (.Physaddr a) n v m) σ =
      .ok (true, σ.writeMem a.toNat n (vecbytes_to_bitvec (to_bytes_le v))) := by
  sail_eval [write_ram, ArchSem.sail_mem_write]
  rfl

/-- Announcing a write's address changes nothing. -/
theorem run_write_ram_ea (a : BitVec 64) (n : Nat) (σ : SState) :
    run (write_ram_ea .Write_plain (.Store .Data) (.Physaddr a) n) σ = .ok ((), σ) := by
  sail_eval [write_ram_ea, ArchSem.sail_mem_address_announce]
  rfl

/-- The physical-memory-attribute check of an aligned store to a writable
region passes, with no split. -/
theorem run_pmaCheck_store (a : BitVec 64) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hal : a.toNat % n = 0) :
    run (pmaCheck (.Physaddr a) n (.Store .Data) .PBMT_PMA false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }, σ) := by
  have h4 : ((BitVec.toNatInt a).tmod ↑n == 0) = true := by
    simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, ← Int.ofNat_tmod, beq_iff_eq]
    omega
  simp only [pmaCheck, run_SailME_run]
  sail_eval [hpma, hr, h4, override_PMA, mag_pma_check, is_mag_applicable_access, is_aligned_paddr,
    PreSail.sail_assert]
  rfl

/-- In machine mode, a store's virtual address is its physical address. -/
theorem run_translate_store (va : BitVec 64) (σ : SState) (hp : σ.read .cur_privilege = .Machine) :
    run (translateAddr (.Virtaddr va) (.Store .Data) .Machine) σ =
      .ok (.Ok (.Physaddr va, .PBMT_PMA, ()), σ) := by
  simp only [translateAddr, run_SailME_run]
  sail_eval [run_satp_mode_M, is_shadow_stack_access, is_svukte_qualified, translate_vs_stage, read_senvcfg, inVirtualPrivilege, privLevel_is_virtual, hp]
  simp [merge, zero_extend, bits_of_virtaddr, init_ext_ptw, Sail.BitVec.zeroExtend]

/-- A write above the model's devices, with HTIF not configured, goes to
memory, not to a device. -/
theorem run_mmio_writable (a : BitVec 64) (w : Nat) (σ : SState)
    (hlo : 201326624 ≤ a.toNat) (hw : 0 < w) (hhtif : σ.read .htif_tohost_base = none) :
    run (within_mmio_writable (.Physaddr a) w) σ = .ok (false, σ) := by
  sail_eval [within_mmio_writable, get_config_rvfi, within_clint, within_sig,
    within_htif_writable, hhtif, plat_have_clint, plat_have_sig]
  have e : BitVec.toNatInt a = (a.toNat : Int) := rfl
  have c1 : ¬ (33554432 ≤ (a.toNat : Int) ∧ (a.toNat : Int) + w ≤ 33554432 + 49152) := by omega
  have c2 : ¬ (201326592 ≤ (a.toNat : Int) ∧ (a.toNat : Int) + w ≤ 201326592 + 32) := by omega
  split <;> simp only [run_pure, except_bind_ok, clint_base_int, clint_size_int,
    sig_base_int, sig_size_int, e, decide_eq_true_eq, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true,
    c1, c2, hhtif, Bool.false_and]

/-- The address announcement of an aligned store to writable RAM. -/
theorem run_mem_write_ea (a : BitVec 64) (n : Nat) (σ : SState) (reg : PMA_Region)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hal : a.toNat % n = 0)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (mem_write_ea (.Physaddr a) n .Machine (.Store .Data) .PBMT_PMA false false false) σ =
      .ok (.Ok (), σ) := by
  have hpos : 0 < n := by omega
  simp only [mem_write_ea, run_SailME_run]
  sail_eval [check_pma_with_pmp_priority, run_pmaCheck_store a n σ reg hpma hr hal,
    split_misaligned, write_kind_of_flags, misaligned_order, sys_misaligned_order_decreasing]
  have ha : ∀ x : BitVec 64, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  sail_eval [untilFuelM, untilFuelM.go, Int.reduceToNat, ha, bits_of_physaddr, Int.natCast_zero, Int.zero_mul,
    Int.toNat_natCast, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ hpmp,
    run_mmio_writable a n σ hlo hpos hhtif, run_write_ram_ea, sail_assert]
  rfl

/-- An aligned write of 1, 2, 4 or 8 bytes to writable RAM above the
devices, with PMP off: the bridge memory's bytes are replaced. -/
theorem run_mem_write_value (a : BitVec 64) (n : Nat) (v : BitVec (8 * n)) (σ : SState) (reg : PMA_Region)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hal : a.toNat % n = 0)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (mem_write_value (.Physaddr a) n v .Machine (.Store .Data) .PBMT_PMA false false false) σ =
      .ok (.Ok true, σ.writeMem a.toNat n v) := by
  have hpos : 0 < n := by omega
  simp only [mem_write_value, mem_write_value_priv_meta, checked_mem_write, run_SailME_run]
  sail_eval [check_pma_with_pmp_priority, run_pmaCheck_store a n σ reg hpma hr hal,
    split_misaligned, write_kind_of_flags, misaligned_order, sys_misaligned_order_decreasing]
  have ha : ∀ x : BitVec 64, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  sail_eval [untilFuelM, untilFuelM.go, Int.reduceToNat, ha, bits_of_physaddr, Int.natCast_zero, Int.zero_mul,
    Int.toNat_natCast, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ hpmp,
    run_mmio_writable a n σ hlo hpos hhtif, run_write_ram, sail_assert]
  simp only [merge, runE_pure, except_map_ok, ↓reduceIte]
  have e : ∀ w : BitVec (8 * n), vecbytes_to_bitvec (to_bytes_le w) = w := by
    rcases hn with rfl | rfl | rfl | rfl
    · exact to_bytes_le_1
    · exact to_bytes_le_2
    · exact to_bytes_le_4
    · exact to_bytes_le_8
  rw [e]
  rcases hn with rfl | rfl | rfl | rfl <;>
  · simp only [Int.reduceToNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd,
      Int.zero_add, Int.mul_one, Int.zero_mul, Int.mul_zero]
    congr 3
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Sail.BitVec.extractLsb, hi]

/-- Translating and writing an aligned store to RAM in machine mode. -/
theorem run_translate_and_write_store (a : BitVec 64) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (reg : PMA_Region)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr a) n = some reg)
    (hr : reg.attributes.writable = true)
    (hal : a.toNat % n = 0)
    (hlo : 201326624 ≤ a.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (translate_and_write_value (.Virtaddr a) n v (.Store .Data)
      { eff_privilege := .Machine, pmlen := 0, as_guest := false } false false false) σ =
      .ok (.Ok true, σ.writeMem a.toNat n v) := by
  sail_eval [translate_and_write_value, run_translate_store a σ hp,
    run_mem_write_ea a n σ reg hn hpmp hpma hr hal hlo hhtif,
    run_mem_write_value a n v σ reg hn hpmp hpma hr hal hlo hhtif]

/-- A store's access information in machine mode: no `MPRV` redirection
and no pointer masking. -/
theorem run_default_access_info_store (σ : SState) (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2) :
    run (default_access_info (.Store .Data)) σ =
      .ok ({ eff_privilege := .Machine, pmlen := 0, as_guest := false }, σ) := by
  sail_eval [default_access_info, effectivePrivilege, is_implicit_access, hp, hm, get_pmlen, is_pmm_applicable,
    get_pmm, hpm, pmlen_of_mode]
  rfl

/-- The model's `vmem_write` on an aligned store to writable RAM above
the devices: the bridge memory's bytes are replaced. -/
theorem run_vmem_write_store (rs1 : BitVec 5) (off : BitVec 64) (n : Nat) (v : BitVec (8 * n)) (σ : SState)
    (reg : PMA_Region)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (hp : σ.read .cur_privilege = .Machine)
    (hm : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1)
    (hpm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2)
    (ht : TriggersOff (σ.read .triggers))
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.getX rs1.toNat + off)) n = some reg)
    (hr : reg.attributes.writable = true)
    (hal : (σ.getX rs1.toNat + off).toNat % n = 0)
    (hlo : 201326624 ≤ (σ.getX rs1.toNat + off).toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (vmem_write (.Regidx rs1) off n v (.Store .Data) false false false) σ =
      .ok (.Ok true, σ.writeMem (σ.getX rs1.toNat + off).toNat n v) := by
  have hmis : plat_misaligned_exception (.Store .Data) false = none := rfl
  have ha : ∀ x : BitVec 64, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  have hwr := fun w => run_translate_and_write_store _ n w σ reg hn hp hpmp hpma hr hal hlo hhtif
  have hsp := run_split_page (σ.getX rs1.toNat + off) n σ hn hal
  sail_eval [vmem_write, run_default_access_info_store σ hp hm hpm, vmem_write_explicit, get_transformed_data_addr,
    ext_data_get_addr, run_rX_bits, run_transform_ea, vmem_write_addr, PreSail.sail_assert, is_store_conditional,
    hp, run_match_mem_trigger_before _ _ _ σ ht, hmis, ite_self, bits_of_virtaddr, hsp, run_vmem_off]
  rcases hn with rfl | rfl | rfl | rfl <;>
  · rw [runE_forIn_01 (σ1 := σ.writeMem (σ.getX rs1.toNat + off).toNat _ v) (b1 := true)]
    · rfl
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [ha, run_transform_ea, hwr, Int.reduceBEq, Int.reduceGT]
      congr 3
      exact setWidth_extract_full _ _ (by decide) _
    · dsimp only [reduceIteClosed, Bool.false_and, Int.toNat_natCast]
      sail_eval [Int.reduceBEq, Int.reduceGT, Int.sub_self]

end SailBridge
