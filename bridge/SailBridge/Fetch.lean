-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Eval
import SailBridge.Decode

/-!
# Fetching an instruction

What the Sail model's `fetch` does in the configuration safecc's programs
run in: machine mode, no physical memory protection entries, and code in
executable RAM above the model's devices. The fetch then goes through
address translation (none in machine mode), the physical memory attribute
and PMP checks, and the device test, and reads the word from the bridge
memory (`SState.mem`). `run_fetch` states the result; the other lemmas
are its steps.
-/

namespace SailBridge

open_model

set_option linter.unusedSimpArgs false

/-- In machine mode, translation is off (`Bare`) (Privileged ISA, "Supervisor
Address Translation and Protection (`satp`) Register": `satp` applies to S and U
modes only). -/
theorem run_satp_mode_M (σ : SState) : run (Functions.satp_mode .Machine) σ = .ok (.Bare, σ) := by
  sail_eval [Functions.satp_mode]

/-- An instruction fetch is made at the current privilege: `mstatus.MPRV`
modifies explicit loads and stores only (Privileged ISA, "Memory
Privilege in `mstatus`"). -/
theorem run_effPriv_fetch (m : BitVec 64) (p : Privilege) (σ : SState) :
    run (effectivePrivilege (.InstructionFetch ()) m p) σ = .ok (p, σ) := by
  simp only [effectivePrivilege, is_implicit_access]
  rfl

/-- The physical address of an untranslated virtual address is the same
number. -/
theorem pbits_toNat (a : BitVec XLEN) : (pbits% a).toNat = a.toNat := by
  first | rfl | (rw [BitVec.toNat_setWidth]; have := a.isLt; omega)

/-- In machine mode, an instruction fetch's virtual address is its physical
address. -/
theorem run_translate_M (va : BitVec XLEN) (σ : SState) (hp : σ.read .cur_privilege = .Machine) :
    run (translateAddr (.Virtaddr va) (.InstructionFetch ()) .Machine) σ =
      .ok (.Ok (.Physaddr (pbits% va), .PBMT_PMA, ()), σ) := by
  simp only [translateAddr, run_SailME_run]
  sail_eval [run_satp_mode_M, is_shadow_stack_access, is_svukte_qualified, translate_vs_stage, read_senvcfg, inVirtualPrivilege, privLevel_is_virtual, hp]
  simp [merge, zero_extend, bits_of_virtaddr, init_ext_ptw, Sail.BitVec.zeroExtend]

/-- The physical-memory-attribute check of an aligned 4-byte fetch from an
executable region passes, with no split. -/
theorem run_pmaCheck_fetch (pc : BitVec PLEN) (σ : SState) (reg : PMA_Region)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr pc) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0) :
    run (pmaCheck (.Physaddr pc) 4 (.InstructionFetch ()) .PBMT_PMA false) σ =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }, σ) := by
  have h4 : ((BitVec.toNatInt pc).tmod ↑(4 : Nat) == 0) = true := by
    simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, ← Int.ofNat_tmod, beq_iff_eq]
    omega
  simp only [pmaCheck, run_SailME_run]
  sail_eval [hpma, hx, h4, override_PMA, mag_pma_check, is_mag_applicable_access, is_aligned_paddr]
  rfl

/-- Every PMP entry is off: its address-matching mode `A` is `OFF`
(Privileged ISA, "Physical Memory Protection CSRs"). This is what reset
establishes: it clears `A` and `L` of each entry and leaves the other
bits alone. -/
def PmpOff (v : Vector (BitVec 8) 64) : Prop := ∀ i : Nat, _get_Pmpcfg_ent_A v[i]! = 0#2

/-- `PmpOff` at an `Int` index, as the model's loops use. -/
theorem PmpOff.int {v : Vector (BitVec 8) 64} (h : PmpOff v) (i : Int) : _get_Pmpcfg_ent_A v[i]! = 0#2 :=
  h i.toNat

theorem pmp_A0_access : BitVec.access (0#2) 1 = 0#1 := rfl
theorem pmp_off : pmpAddrMatchType_encdec_backwards 0#2 = .OFF := rfl

/-- With every PMP entry off, a machine-mode access passes the PMP check
(Privileged ISA, "Physical Memory Protection": with no matching entry,
an M-mode access succeeds). -/
theorem run_pmpCheck_M (a : BitVec PLEN) (w : Nat) (acc : MemoryAccessType mem_payload) (σ : SState)
    (hpmp : PmpOff (σ.read .pmpcfg_n)) :
    run (pmpCheck (.Physaddr a) w acc .Machine) σ = .ok (none, σ) := by
  simp only [pmpCheck, run_SailME_run]
  sail_eval [sys_pmp_count]
  rw [runE_forIn_yield]
  · rfl
  intro i hi
  have hi' : 0 ≤ i ∧ i ≤ 15 := by
    simp [Membership.mem] at hi; omega
  split <;> sail_eval [pmpReadAddrReg, pmpMatchAddr, hpmp.int i, hpmp i.toNat, hpmp (i - 1).toNat, pmp_A0_access, pmp_off]

/-- The model's platform: the CLINT at 0x2000000 (48 KiB) and the signature
device at 0xC000000 (32 bytes). -/
theorem clint_base_int : BitVec.toNatInt plat_clint_base = 33554432 := by decide
theorem clint_size_int : BitVec.toNatInt plat_clint_size = 49152 := by decide
theorem sig_base_int : BitVec.toNatInt plat_sig_base = 201326592 := by decide
theorem sig_size_int : BitVec.toNatInt plat_sig_size = 32 := by decide

/-- An access above the model's devices, with HTIF not configured, goes to
memory, not to a device. -/
theorem run_mmio_readable (a : BitVec PLEN) (w : Nat) (σ : SState)
    (hlo : 201326624 ≤ a.toNat) (hw : 0 < w) (hhtif : σ.read .htif_tohost_base = none) :
    run (within_mmio_readable (.Physaddr a) w) σ = .ok (false, σ) := by
  sail_eval [within_mmio_readable, get_config_rvfi, within_clint, within_sig, within_htif_readable,
    within_htif_writable, hhtif, plat_have_clint, plat_have_sig]
  have e : BitVec.toNatInt a = (a.toNat : Int) := rfl
  have c1 : ¬ (33554432 ≤ (a.toNat : Int) ∧ (a.toNat : Int) + w ≤ 33554432 + 49152) := by omega
  have c2 : ¬ (201326592 ≤ (a.toNat : Int) ∧ (a.toNat : Int) + w ≤ 201326592 + 32) := by omega
  split <;> simp only [run_pure, except_bind_ok, clint_base_int, clint_size_int,
    sig_base_int, sig_size_int, e, decide_eq_true_eq, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true,
    c1, c2, hhtif, Bool.false_and]

/-- A RAM read is the bridge memory's bytes. -/
theorem run_read_ram (a : BitVec PLEN) (n : Nat) (σ : SState) :
    run (read_ram .Read_plain (.InstructionFetch ()) (.Physaddr a) n false) σ =
      .ok ((from_bytes_le (bitvec_to_vecbytes (σ.readMem a.toNat n)), ()), σ) := by
  sail_eval [read_ram, ArchSem.sail_mem_read]
  rfl

/-- Sail's conversion from bytes and back is the identity on a 32-bit
word. -/
theorem from_bytes_le_4 (v : BitVec 32) : from_bytes_le (bitvec_to_vecbytes (n := 4) v) = v := by
  simp only [from_bytes_le, Id.run, forIn, ForIn'.forIn', IntRange.forIn']
  iterate 5 (rw [IntRange.forIn'.loop.eq_1]; simp (config := {decide := true}) only [↓reduceDIte, pure_bind, bind_pure])
  have hb : ∀ k : Int, k.toNat < 4 → (bitvec_to_vecbytes (n := 4) v)[k]! = Sail.BitVec.slice v (8 * k.toNat) 8 := by
    intro k hk
    show (bitvec_to_vecbytes (n := 4) v)[k.toNat]! = _
    simp [bitvec_to_vecbytes, getElem!_def, hk]
  rw [hb _ (by decide), hb _ (by decide), hb _ (by decide), hb _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.slice]
  rw [show ∀ x : BitVec 32, (pure x : Id (BitVec 32)) = x from fun _ => rfl]
  have hi' : i < 32 := by simpa using hi
  simp [BitVec.getLsbD_extractLsb', hi']
  clear hi hb
  match i, hi' with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp
  | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp
  | 8, _ => simp
  | 9, _ => simp
  | 10, _ => simp
  | 11, _ => simp
  | 12, _ => simp
  | 13, _ => simp
  | 14, _ => simp
  | 15, _ => simp
  | 16, _ => simp
  | 17, _ => simp
  | 18, _ => simp
  | 19, _ => simp
  | 20, _ => simp
  | 21, _ => simp
  | 22, _ => simp
  | 23, _ => simp
  | 24, _ => simp
  | 25, _ => simp
  | 26, _ => simp
  | 27, _ => simp
  | 28, _ => simp
  | 29, _ => simp
  | 30, _ => simp
  | 31, _ => simp
  | n + 32, h => exact absurd h (by omega)

/-- Fetching 4 bytes at a 4-aligned address in executable RAM, in machine
mode with PMP off, reads them from the bridge memory and changes
nothing. -/
theorem run_fetch_bytes (pc : BitVec XLEN) (σ : SState) (reg : PMA_Region)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% pc)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hhtif : σ.read .htif_tohost_base = none) :
    run (fetch_bytes pc pc 4) σ = .ok (.FetchBytes_Success (σ.readMem pc.toNat 4), σ) := by
  rw [← pbits_toNat pc] at hal hlo ⊢
  simp only [fetch_bytes, run_SailME_run]
  sail_eval [ext_fetch_check_pc, run_effPriv_fetch, run_translate_M _ _ hp, mem_read, mem_read_priv_meta,
    checked_mem_read, check_pma_with_pmp_priority, run_pmaCheck_fetch (pbits% pc) σ reg hpma hx hal, hp,
    split_misaligned, read_kind_of_flags, misaligned_order, sys_misaligned_order_decreasing]
  have ha : ∀ x : BitVec PLEN, BitVec.addInt x 0 = x := by simp [BitVec.addInt]
  sail_eval [untilFuelM, untilFuelM.go, Int.reduceToNat, ha, bits_of_physaddr, Int.natCast_zero, Int.zero_mul,
    Int.toNat_natCast, PreSail.sail_assert, run_pmpCheck_M _ _ _ σ hpmp,
    run_mmio_readable (pbits% pc) 4 σ hlo (by decide) hhtif, run_read_ram, sail_assert]
  simp only [MemoryOpResult_drop_meta, merge, runE_pure, except_map_ok]
  have e := from_bytes_le_4 (σ.readMem (pbits% pc).toNat 4)
  simp only [Int.reduceToNat, Int.reduceMul, Int.reduceAdd, Int.reduceSub, Nat.reduceMul, Nat.reduceAdd] at *
  rw [e]
  congr 1
  refine congrArg (·, σ) (congrArg (FetchBytes_Result.FetchBytes_Success (k_width := 4)) ?_)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  simp [hi]

/-- **Fetch.** In machine mode with PMP off, at a 4-aligned `PC` in
executable RAM above the devices, whose word is not compressed (its low
two bits are `11`, RISC-V Unprivileged ISA, "Base Instruction-Length
Encoding"), the model fetches that word and changes nothing. -/
theorem run_fetch (pc : BitVec XLEN) (σ : SState) (reg : PMA_Region)
    (hpc : σ.read .PC = pc)
    (hp : σ.read .cur_privilege = .Machine)
    (hpmp : PmpOff (σ.read .pmpcfg_n))
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% pc)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hhtif : σ.read .htif_tohost_base = none)
    (hrvc : Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 1 0 = 3#2) :
    run (fetch ()) σ = .ok (.F_Base (σ.readMem pc.toNat 4), σ) := by
  have hb0 : pc.getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero]; simp; omega
  have hb1 : pc.getLsbD 1 = false := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]; simp; omega
  have h0 : BitVec.access pc 0 = 0#1 := by
    simp only [Sail.BitVec.access, getElem!_pos pc 0 (by decide), ← BitVec.getLsbD_eq_getElem, hb0]; decide
  have h1 : BitVec.access pc 1 = 0#1 := by
    simp only [Sail.BitVec.access, getElem!_pos pc 1 (by decide), ← BitVec.getLsbD_eq_getElem, hb1]; decide
  have hav : is_aligned_vaddr (virtaddr.Virtaddr pc) 4 = true := by
    simp only [is_aligned_vaddr, BitVec.toNatInt, Int.ofNat_eq_natCast, ← Int.ofNat_tmod, beq_iff_eq]
    omega
  have hzic : run (currentlyEnabled .Ext_Ziccif) σ = .ok (true, σ) := by
    simp only [currentlyEnabled, hartSupports]; rfl
  have hrvc' : Sail.BitVec.extractLsb (Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 15 0) 1 0 = 3#2 := by
    rw [← hrvc]; apply BitVec.eq_of_toNat_eq; simp only [sail_extract_toNat]; omega
  sail_eval [fetch, get_config_rvfi, ext_fetch_check_pc, hpc, h0, h1, hav, hzic,
    run_fetch_bytes pc σ reg hp hpmp hpma hx hal hlo hhtif, isRVC, hrvc']
  rfl

end SailBridge
