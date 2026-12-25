-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Ends
import SailBridge.Map

/-!
# Reset

The step and run theorems assume the configuration `MConfig`. This module
shows where it comes from: the model's `reset ()` establishes it
(`run_reset`), so a run that starts with a reset agrees with safecc's
(`reset_frun_agree`, and `reset_frun_agree_main` from the memory maps).

Reset writes some sixty registers, many through functions that legalise a
CSR against the extensions enabled. Most of that does not matter here:
the proof walks `reset` as a straight-line program (`SailBridge.Ends`),
takes from each such function only which registers it may write (the
frames below), and at the end reads the conditions of `MConfig` off the
chain of writes. Three parts need more than a frame: `reset_pmp`, a
loop that turns every PMP entry off (`Ends.reset_pmp`), the update of
`mseccfg`, which must keep the field `PMM` (`Ends.update_mseccfg`), and
`reset_tvecs`, which sets the mode of the trap vectors to direct
(`run_reset_tvecs`).

Two things reset does not decide are assumptions of the theorems:
- `ReservationIdle`: the extern `cancel_reservation`, which the model
  leaves uninterpreted (it clears the load reservation, which is kept
  outside the model's state), runs and leaves the model's state alone;
- `PreReset`: what reset leaves as it finds it and `MConfig` needs:
  every trigger disabled, no trigger written, no HTIF, `mseccfg.PMM`
  zero, and hart number 0. The model's own initial values satisfy the
  first four (`preReset_init`); the hart's number is the platform's
  choice, which the model never writes.

Reset leaves the CLINT's registers (`msip`, `mtimecmp`, `mtime`) as it
finds them: the device state a run starts from is the one before reset.

Reset does not clear `mie`, `mip` or `mideleg`, whose initial values the
model leaves undefined; it clears `mstatus.MIE`, which is why `MConfig`
asks for that and not for `mie` to be zero. Nor does it zero the PMP
configuration: it clears the fields `A` and `L` of each entry (`PmpOff`).

The model's `init_model` checks the configuration (`config_is_valid`)
before it resets; that check is not covered here.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SailBridge

open_model

variable {c0 : Clint}

/-! ### Names of CSRs -/

set_option maxRecDepth 100000 in
/-- The model's CSR numbers of the names reset reports to its callbacks. -/
theorem csr_name (s : String) (v : BitVec 12)
    (h : (s, v) ∈ [("misa", 0x301#12), ("mstatus", 0x300#12), ("mstatush", 0x310#12), ("mseccfg", 0x747#12),
      ("mseccfgh", 0x757#12), ("menvcfg", 0x30A#12), ("menvcfgh", 0x31A#12), ("mcause", 0x342#12),
      ("mie", 0x304#12), ("mip", 0x344#12), ("medeleg", 0x302#12), ("medelegh", 0x312#12),
      ("mideleg", 0x303#12)]) :
    csr_name_map_backwards s = pure v := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  unfold csr_name_map_backwards
  unfold csr_name_map_backwards.match_1
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [String.reduceEq, ↓reduceDIte] <;> rfl

theorem csr_misa : csr_name_map_backwards "misa" = pure 0x301#12 := csr_name _ _ (by simp)
theorem csr_mstatus : csr_name_map_backwards "mstatus" = pure 0x300#12 := csr_name _ _ (by simp)
theorem csr_mstatush : csr_name_map_backwards "mstatush" = pure 0x310#12 := csr_name _ _ (by simp)
theorem csr_mseccfg : csr_name_map_backwards "mseccfg" = pure 0x747#12 := csr_name _ _ (by simp)
theorem csr_mseccfgh : csr_name_map_backwards "mseccfgh" = pure 0x757#12 := csr_name _ _ (by simp)
theorem csr_menvcfg : csr_name_map_backwards "menvcfg" = pure 0x30A#12 := csr_name _ _ (by simp)
theorem csr_menvcfgh : csr_name_map_backwards "menvcfgh" = pure 0x31A#12 := csr_name _ _ (by simp)
theorem csr_mcause : csr_name_map_backwards "mcause" = pure 0x342#12 := csr_name _ _ (by simp)
theorem csr_mie : csr_name_map_backwards "mie" = pure 0x304#12 := csr_name _ _ (by simp)
theorem csr_mip : csr_name_map_backwards "mip" = pure 0x344#12 := csr_name _ _ (by simp)
theorem csr_medeleg : csr_name_map_backwards "medeleg" = pure 0x302#12 := csr_name _ _ (by simp)
theorem csr_medelegh : csr_name_map_backwards "medelegh" = pure 0x312#12 := csr_name _ _ (by simp)
theorem csr_mideleg : csr_name_map_backwards "mideleg" = pure 0x303#12 := csr_name _ _ (by simp)

/-! ### Programs that read only -/

/-- Whether one of the CSRs reset reports is accessible is read from
registers only. -/
theorem ro_csr_accessible (c : BitVec 12) (p : Privilege) (a : CSRAccessType)
    (h : c ∈ [0x747#12, 0x30A#12, 0x303#12, 0x302#12]) : ReadOnly (is_CSR_accessible c p a) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [is_CSR_accessible, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte] <;> read_only

theorem ro_get_xLPE (p : Privilege) : ReadOnly (get_xLPE p) := by
  unfold get_xLPE
  read_only

set_option maxHeartbeats 4000000 in
/-- Whether an extension is enabled is read from registers only. -/
theorem ro_enabled (e : extension) : ReadOnly (currentlyEnabled e) := by
  cases e <;> read_only <;> exact ro_get_xLPE _

theorem ro_virtual_memory_supported : ReadOnly (virtual_memory_supported ()) := by read_only
theorem ro_have_nominal (b : BitVec 2) : ReadOnly (have_nominal_privLevel b) := by read_only
theorem ro_lowest_priv : ReadOnly (lowest_supported_privLevel ()) := by read_only
theorem ro_cbie (a : AllowedCBIE) (o v : BitVec 2) : ReadOnly (legalize_xenvcfg_cbie a o v) := by
  unfold legalize_xenvcfg_cbie
  read_only
theorem ro_tinfo (i : Nat) : ReadOnly (tinfo_at_idx i) := by read_only

/-- Prove `ReadOnly m` for a program of binds, conditions and the
functions above, without unfolding `currentlyEnabled`. -/
macro "ro_walk" : tactic =>
  `(tactic| repeat' (first
      | exact ro_enabled _ | exact ro_cbie _ _ _ | exact ro_interrupts_mask _
      | exact ro_virtual_memory_supported | exact ro_have_nominal _ | exact ro_lowest_priv
      | exact ReadOnly.pure _ | exact ReadOnly.freePure _ | exact ReadOnly.readReg _
      | apply ReadOnly.andM | apply ReadOnly.orM | apply ReadOnly.bind | apply ReadOnly.ite
      | (intro _)))

theorem ro_legalize_menvcfg (o v : BitVec 64) : ReadOnly (legalize_menvcfg o v) := by
  unfold legalize_menvcfg; ro_walk
theorem ro_legalize_mideleg (o v : BitVec XLEN) : ReadOnly (legalize_mideleg o v) := by
  unfold legalize_mideleg; ro_walk
theorem ro_legalize_medeleg (o v : BitVec 64) : ReadOnly (legalize_medeleg o v) := by
  unfold legalize_medeleg; ro_walk
theorem ro_legalize_mie (o v : BitVec XLEN) : ReadOnly (legalize_mie o v) := by
  unfold legalize_mie; ro_walk
theorem ro_legalize_mip (o v : BitVec XLEN) : ReadOnly (legalize_mip o v) := by
  unfold legalize_mip; ro_walk
theorem ro_legalize_mstateen0 (a b : BitVec 64) : ReadOnly (legalize_mstateen0 a b) := by
  unfold legalize_mstateen0; ro_walk
theorem ro_read_mstatus : ReadOnly (read_mstatus ()) := by
  unfold read_mstatus; ro_walk

/-! ### What the parts of reset write -/

theorem sail_pure_bind {α β : Type} (a : α) (f : α → SailM β) : (pure a >>= f) = f a := rfl

/-- `frame`, with the read-only functions above. -/
macro "rframe" : tactic =>
  `(tactic| repeat' (first
    | (with_reducible exact Frame.of_readOnly (ro_csr_accessible _ _ _ (by simp)))
    | (with_reducible exact Frame.of_readOnly (ro_legalize_menvcfg _ _))
    | (with_reducible exact Frame.of_readOnly (ro_legalize_mideleg _ _))
    | (with_reducible exact Frame.of_readOnly (ro_legalize_medeleg _ _))
    | (with_reducible exact Frame.of_readOnly (ro_legalize_mie _ _))
    | (with_reducible exact Frame.of_readOnly (ro_legalize_mip _ _))
    | (with_reducible exact Frame.of_readOnly (ro_legalize_mstateen0 _ _))
    | (with_reducible exact ro_legalize_mstateen0 _ _)
    | (with_reducible exact Frame.of_readOnly ro_read_mstatus)
    | (with_reducible exact Frame.of_readOnly (ro_enabled _))
    | (with_reducible exact ro_enabled _)
    | exact Frame.pure _ | exact Frame.freePure _ | exact Frame.readReg _
    | (apply Frame.writeReg _ _ (fun _ => rfl) (by simp))
    | apply Frame.bind | apply Frame.ite
    | (apply Frame.of_readOnly; read_only)
    | split
    | simp only [currentlyEnabled, hartSupports]
    | (sail_unfold_frame <;> try simp only [])
    | (intro _)))

theorem fr_reset_tvecs : Frame [.mtvec, .stvec, .vstvec] (reset_tvecs ()) := by frame
theorem fr_reset_vmem : Frame [.vsatp, .hgatp, .tlb] (reset_vmem ()) := by frame
theorem fr_reset_stateen :
    Frame [.mstateen0, .hstateen0, .sstateen0, .mstateen1, .mstateen2, .mstateen3] (reset_stateen ()) := by
  rframe
theorem fr_reset_mideleg : Frame [.mideleg] (reset_mideleg ()) := by
  simp only [reset_mideleg, csr_mideleg, sail_pure_bind]; rframe
theorem fr_update_mstatus : Frame [.mstatus] (update_mstatus_for_misa ()) := by
  simp only [update_mstatus_for_misa, csr_mstatus, csr_mstatush, sail_pure_bind]
  apply Frame.bind
  · apply Frame.of_readOnly; ro_walk
  · intro v; rframe
theorem fr_update_menvcfg : Frame [.menvcfg] (update_menvcfg_for_misa ()) := by
  simp only [update_menvcfg_for_misa, csr_menvcfg, csr_menvcfgh, sail_pure_bind]; rframe
theorem fr_update_mideleg : Frame [.mideleg] (update_mideleg_for_misa ()) := by
  simp only [update_mideleg_for_misa, csr_mideleg, sail_pure_bind]; rframe
theorem fr_update_medeleg : Frame [.medeleg] (update_medeleg_for_misa ()) := by
  simp only [update_medeleg_for_misa, csr_medeleg, csr_medelegh, sail_pure_bind]; rframe
theorem fr_update_mie : Frame [.mie] (update_mie_for_misa ()) := by
  simp only [update_mie_for_misa, csr_mie, sail_pure_bind]; rframe
theorem fr_update_mip_misa : Frame [.mip] (update_mip_for_misa ()) := by
  simp only [update_mip_for_misa, csr_mip, sail_pure_bind]; rframe

/-! ### Bit fields -/

/-- Updating the bits `hi..lo` leaves a field outside them alone. -/
theorem extractLsb_updateSubrange_disjoint {w : Nat} (x : BitVec w) (hi lo hi' lo' : Nat)
    (y : BitVec (hi - lo + 1)) (h : hi' < lo ∨ hi < lo') (hl : lo ≤ hi) (hl' : lo' ≤ hi') :
    Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange x hi lo y) hi' lo' = Sail.BitVec.extractLsb x hi' lo' := by
  ext i hlt
  simp only [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']
  have hw : ¬ lo' + i < w → x.getLsbD (lo' + i) = false := fun h => BitVec.getLsbD_of_ge _ _ (by omega)
  rcases h with h | h
  · have h2 : lo' + i < lo := by omega
    by_cases h1 : lo' + i < w <;> simp [h1, h2, hw]
  · have h3 : y.getLsbD (lo' + i - lo) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have h4 : ¬ lo' + i - lo < hi - lo + 1 := by omega
    by_cases h1 : lo' + i < w <;> simp [h1, h3, h4, hw]

/-- The bits `hi..lo` after updating them. -/
theorem extractLsb_updateSubrange_same {w : Nat} (x : BitVec w) (hi lo : Nat)
    (y : BitVec (hi - lo + 1)) (h : hi < w) (hl : lo ≤ hi) :
    Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange x hi lo y) hi lo = y := by
  ext i hlt
  have h1 : lo + i < w := by omega
  have h3 : ¬ lo + i < lo := by omega
  simp [Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', h1, h3, hlt]

theorem fr_reset_triggers : Frame [.tinfos] (reset_triggers ()) := by
  simp only [reset_triggers]
  apply Frame.bind
  · apply Frame.forIn
    intro i b
    rframe
  · intro _; exact Frame.pure _

/-! ### The PMP entries and `mseccfg` -/

theorem setReg_setReg (σ : SState) (r : Register) (v w : RegisterType r) :
    (σ.setReg r v).setReg r w = σ.setReg r w := by
  simp only [SState.setReg]
  congr
  funext r'
  split <;> rfl

theorem setReg_self (σ : SState) (r : Register) : σ.setReg r (σ.regs r) = σ := by
  obtain ⟨x, regs, mem⟩ := σ
  simp only [SState.setReg]
  congr
  funext r'
  split
  · rename_i e; subst e; rfl
  · rfl

/-- A PMP entry after reset has address matching `OFF`. -/
theorem pmp_reset_ent (x : BitVec 8) :
    _get_Pmpcfg_ent_A (_update_Pmpcfg_ent_L (_update_Pmpcfg_ent_A x (pmpAddrMatchType_encdec_forwards .OFF)) 0#1) =
      0#2 := by
  unfold _get_Pmpcfg_ent_A _update_Pmpcfg_ent_L _update_Pmpcfg_ent_A
  rw [extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
    extractLsb_updateSubrange_same _ _ _ _ (by decide) (by decide)]
  rfl

/-- `reset_pmp` turns every PMP entry off, and writes nothing else. -/
theorem Ends.reset_pmp {σ : SState} {Q : Unit → SState → Prop}
    (h : ∀ v, PmpOff v → Q () (σ.write .pmpcfg_n v)) : Ends (reset_pmp ()) σ Q := by
  simp only [Functions.reset_pmp]
  apply Ends.bind
  apply Ends.forIn_inv (fun i _ σ' => 0 ≤ i ∧ ∃ v, σ' = σ.write .pmpcfg_n v ∧
    ∀ j : Nat, (j : Int) < i → _get_Pmpcfg_ent_A v[j]! = 0#2)
  · refine ⟨Int.le_refl 0, σ.read .pmpcfg_n, (setReg_self σ .pmpcfg_n).symm, fun j hj => ?_⟩
    have hj' : (j : Int) < 0 := hj
    omega
  · rintro i ⟨⟩ σ' hi ⟨h0, v, rfl, hv⟩
    have hi' : i ≤ 63 := by
      simp [Membership.mem] at hi; omega
    ends_walk
    refine ⟨(), rfl, ?_, _, setReg_setReg σ .pmpcfg_n _ _, fun j hj => ?_⟩
    · show 0 ≤ i + 1
      omega
    · have hj' : (j : Int) < i + 1 := hj
      simp only [reduceReadWrite, vectorUpdate]
      by_cases e : i.toNat = j
      · subst e
        rw [getElem!_pos _ _ (by omega), Vector.getElem_set!_self]
        exact pmp_reset_ent _
      · rw [getElem!_def, Vector.getElem?_set!_ne e, ← getElem!_def]
        exact hv j (by omega)
  · rintro i ⟨⟩ σ' ⟨h0, v, rfl, hv⟩ hi -
    have hi' : 63 < i := by
      simp [Membership.mem] at hi; omega
    refine Ends.pure (h v fun j => ?_)
    by_cases hj : j < 64
    · exact hv j (by omega)
    · rw [getElem!_def, Vector.getElem?_eq_none (by omega)]
      rfl

/-- Legalising `mseccfg` against itself keeps its `PMM` field. -/
theorem legalize_mseccfg_pmm (o : BitVec 64) (σ : SState) :
    ∃ v, run (legalize_mseccfg o o) σ = .ok (v, σ) ∧ _get_Seccfg_PMM v = _get_Seccfg_PMM o := by
  suffices h : Ends (legalize_mseccfg o o) σ (fun v σ' => σ' = σ ∧ _get_Seccfg_PMM v = _get_Seccfg_PMM o) by
    obtain ⟨v, σ', hr, rfl, hv⟩ := h
    exact ⟨v, hr, hv⟩
  unfold legalize_mseccfg
  apply Ends.bind
  refine Ends.readOnly (by ro_walk) (fun a => ?_)
  apply Ends.bind
  refine Ends.readOnly (by ro_walk) (fun b => ?_)
  apply Ends.bind
  apply Ends.bind
  refine Ends.readOnly (ro_enabled _) (fun c => ?_)
  have key : ∀ (x y : BitVec 1) (z : BitVec 1),
      _get_Seccfg_PMM (_update_Seccfg_USEED (_update_Seccfg_SSEED (_update_Seccfg_MLPE
        (_update_Seccfg_PMM o (_get_Seccfg_PMM o)) x) y) z) = _get_Seccfg_PMM o := by
    intro x y z
    unfold _get_Seccfg_PMM _update_Seccfg_USEED _update_Seccfg_SSEED _update_Seccfg_MLPE _update_Seccfg_PMM
    rw [extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_same _ _ _ _ (by decide) (by decide)]
  split <;> exact Ends.pure (Ends.pure ⟨rfl, key _ _ _⟩)

/-- `update_mseccfg_for_misa` writes `mseccfg` only, and keeps its `PMM`
field. -/
theorem Ends.update_mseccfg {σ : SState} {Q : Unit → SState → Prop}
    (h : ∀ v, _get_Seccfg_PMM v = _get_Seccfg_PMM (σ.read .mseccfg) → Q () (σ.write .mseccfg v)) :
    Ends (update_mseccfg_for_misa ()) σ Q := by
  simp only [update_mseccfg_for_misa, csr_mseccfg, csr_mseccfgh, sail_pure_bind]
  ends_walk
  obtain ⟨v, hr, hv⟩ := legalize_mseccfg_pmm (σ.read .mseccfg) σ
  refine Ends.of_run hr ?_
  ends_walk
  refine Ends.readOnly (ro_csr_accessible _ _ _ (by simp)) (fun c => ?_)
  split <;> exact Ends.pure (h v hv)


/-- `reset_tvecs` sets the mode of each trap vector to direct, and writes
nothing else. -/
theorem run_reset_tvecs (σ : SState) :
    run (reset_tvecs ()) σ = .ok ((),
      ((σ.write .mtvec (Sail.BitVec.updateSubrange (σ.read .mtvec) 1 0 0#2)).write
        .stvec (Sail.BitVec.updateSubrange (σ.read .stvec) 1 0 0#2)).write
        .vstvec (Sail.BitVec.updateSubrange (σ.read .vstvec) 1 0 0#2)) := by
  sail_eval [reset_tvecs, plat_mtvec_direct_mode_supported, plat_stvec_direct_mode_supported,
    plat_vstvec_direct_mode_supported, trapVectorMode_backwards, reduceReadWrite]

/-- The direct mode of a trap vector is not a reserved one. -/
theorem tvec_direct : trapVectorMode_forwards 0#2 ≠ .TV_Reserved :=
  fun h => nomatch (show TrapVectorMode.TV_Direct = .TV_Reserved from h)

/-! ### Reset -/

/-- The reservation extern leaves the model's state alone. The model does
not define `cancel_reservation`: an implementation keeps the load
reservation outside the state the model describes, and clears it there.
This is an assumption about that implementation. -/
def ReservationIdle : Prop := ∀ σ : SState, run (cancel_reservation ()) σ = .ok ((), σ)

/-- What `MConfig` needs and reset leaves as it finds it: every trigger
disabled, no trigger written by the last instruction, no HTIF device, no
pointer masking in machine mode (`mseccfg.PMM` zero), and hart number 0
(`mhartid`, which the model never writes). -/
structure PreReset (σ : SState) : Prop where
  triggers : TriggersOff (σ.read .triggers)
  wti : σ.read .written_trigger_index = none
  htif : σ.read .htif_tohost_base = none
  pmm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2
  hartid : σ.read .mhartid = 0#XLEN

/-- The triggers the model starts with are disabled. -/
theorem triggersOff_init : TriggersOff (vectorInit trig_reset_val) := by
  intro i
  by_cases h : i < 8
  · have e : (vectorInit trig_reset_val : Vector Trigger 8)[i]! = trig_reset_val := by
      rw [getElem!_def, vectorInit, Vector.getElem?_replicate]
      simp only [h, ↓reduceIte]
    rw [e]
    exact ⟨_, rfl⟩
  · have e : (vectorInit trig_reset_val : Vector Trigger 8)[i]! = default := by
      rw [getElem!_def, Vector.getElem?_eq_none (by omega)]
    rw [e]
    exact ⟨_, rfl⟩

/-- The values the model gives these registers before it runs
(`sail_model_init`: the triggers are `trig_reset_val`, no trigger is
written, there is no HTIF, and `mseccfg` is zero legalised, in some state
`τ`) satisfy `PreReset`, for hart 0. -/
theorem preReset_init (σ τ τ' : SState) (ht : σ.read .triggers = vectorInit trig_reset_val)
    (hw : σ.read .written_trigger_index = none) (hh : σ.read .htif_tohost_base = none)
    (hid : σ.read .mhartid = 0#XLEN)
    (hs : run (legalize_mseccfg (Mk_Seccfg (zeros (n := 64))) (zeros (n := 64))) τ = .ok (σ.read .mseccfg, τ')) :
    PreReset σ := by
  refine ⟨ht ▸ triggersOff_init, hw, hh, ?_, hid⟩
  obtain ⟨v, hr, hv⟩ := legalize_mseccfg_pmm (zeros (n := 64)) τ
  have e : run (legalize_mseccfg (Mk_Seccfg (zeros (n := 64))) (zeros (n := 64))) τ = .ok (v, τ) := hr
  rw [e] at hs
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs
  rw [← hs.1, hv]
  rfl

/-- **Reset establishes the configuration.** From a state that satisfies
`PreReset`, the model's `reset ()` runs to a state in the configuration
`MConfig`, with the program counter at the reset address, and with the
integer registers, the memory, the PMA regions and the CLINT's registers
as they were. -/
theorem run_reset (σ : SState) (hcr : ReservationIdle) (hp : PreReset σ) :
    ∃ σ', run (reset ()) σ = .ok ((), σ') ∧ MConfig σ' ∧ σ'.read .PC = σ.read .pc_reset_address ∧
      (∀ i, σ'.getX i = σ.getX i) ∧ σ'.mem = σ.mem ∧ σ'.read .pma_regions = σ.read .pma_regions ∧
      clintOf σ' = clintOf σ := by
  obtain ⟨ht, hw, hh, hpmm, hid⟩ := hp
  suffices h : Ends (reset ()) σ (fun _ σ' => MConfig σ' ∧ σ'.read .PC = σ.read .pc_reset_address ∧
      (∀ i, σ'.getX i = σ.getX i) ∧ σ'.mem = σ.mem ∧ σ'.read .pma_regions = σ.read .pma_regions ∧
      clintOf σ' = clintOf σ) by
    obtain ⟨⟨⟩, σ', h1, h2⟩ := h
    exact ⟨σ', h1, h2⟩
  simp only [reset, reset_sys, reset_misa, update_csrs_for_misa, reset_elp, csr_misa, csr_mstatus, csr_mstatush,
    csr_mcause, sail_pure_bind]
  ends_walk
  ends_frame fr_update_mstatus
  ends_walk
  ends_frame fr_update_menvcfg
  ends_walk
  refine Ends.update_mseccfg ?_
  intro v hv
  simp (config := {decide := true}) only [read_write_same, read_write_ne, hpmm] at hv
  ends_walk
  ends_frame fr_update_mideleg
  ends_walk
  ends_frame fr_update_medeleg
  ends_walk
  ends_frame fr_update_mie
  ends_walk
  ends_frame fr_update_mip_misa
  ends_walk
  refine Ends.of_run (run_reset_tvecs _) ?_
  ends_walk
  refine Ends.readOnly ro_read_mstatus ?_
  ends_walk
  ends_frame fr_reset_mideleg
  ends_walk
  refine Ends.of_run (hcr _) ?_
  ends_walk
  refine Ends.reset_pmp ?_
  intro pv hpv
  ends_walk
  ends_frame fr_reset_stateen
  ends_walk
  ends_frame fr_reset_vmem
  ends_walk
  ends_frame fr_reset_triggers
  ends_walk
  simp only [_get_Seccfg_PMM] at hv
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [read_write_same, read_write_ne, getX_write, mem_write, clintOf,
      _get_Mstatus_MIE, _get_Mstatus_MPRV, _get_Misa_M, _get_Seccfg_MLPE, _get_Seccfg_PMM, _get_Mtvec_Mode,
      extractLsb_updateSubrange_disjoint, extractLsb_updateSubrange_same, hartSupports, bool_to_bit,
      ht, hw, hh, hid, hpv, hv, implies_true, eq_self, tvec_direct, ne_eq, not_false_eq_true]

/-- Reset, for a safecc state: if the integer registers and the memory
agree before the reset, safecc's `pc` is the reset address, and the
CLINT's registers are those the machine's events so far leave (for a
machine that starts, none: `c0` is then the CLINT before the reset), the
states agree after it. -/
theorem reset_agree {s : safecc.Rv.State} {σ : SState} (hcr : ReservationIdle) (hp : PreReset σ)
    (hregs : RegsAgree s σ) (hpc : (σ.read .pc_reset_address).toNat = s.pc)
    (hmem : ∀ a, (σ.mem a).toNat = (s.mem a).toNat)
    (hcl : clintOf σ = c0.run s.events.reverse) :
    ∃ σ', run (reset ()) σ = .ok ((), σ') ∧ MConfig σ' ∧ AgreeDev c0 s σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions := by
  obtain ⟨σ', hr, hc, hpc', hx, hm, hR, hcl'⟩ := run_reset σ hcr hp
  refine ⟨σ', hr, hc, ⟨⟨fun i => ?_, ?_, fun a => ?_⟩, hcl'.trans hcl⟩, hR⟩
  · rw [hx]; exact hregs i
  · rw [hpc']; exact hpc
  · rw [hm]; exact hmem a

/-- **Reset, then a run.** The model, reset and then stepped, agrees with
safecc's `frun` from a state with the same integer registers and memory
whose `pc` is the reset address: no assumption on the machine's
configuration remains but `PreReset` and `ReservationIdle`. -/
theorem reset_frun_agree {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} (hcr : ReservationIdle) (hp : PreReset σ)
    (hregs : RegsAgree s σ) (hpc : (σ.read .pc_reset_address).toNat = s.pc)
    (hmem : ∀ a, (σ.mem a).toNat = (s.mem a).toNat)
    (hcl : clintOf σ = c0.run s.events.reverse)
    (hcode : CodeOk cfg (σ.read .pma_regions)) (hok : RunOk c0 cfg (σ.read .pma_regions) n s)
    (hrun : safecc.Rv.frun cfg n s = .ok s') :
    ∃ σ1 σ', run (reset ()) σ = .ok ((), σ1) ∧ sailRun cfg.halt n σ1 = .ok σ' ∧ AgreeDev c0 s' σ' ∧ MConfig σ' := by
  obtain ⟨σ1, hr, hc, hag, hR⟩ := reset_agree hcr hp hregs hpc hmem hcl
  obtain ⟨σ', hrun', hag', hc', -⟩ := frun_agree hX _ (hR ▸ hcode) n hag hc hR (hR ▸ hok) hrun
  exact ⟨σ1, σ', hr, hrun', hag', hc'⟩

/-- **Reset, then a run, from the memory maps.** `reset_frun_agree` with
its assumptions on the code and on the loads and stores of the run
replaced by assumptions on the two memory maps, as in `frun_agree_main`:
`[lo, hi)` is main memory of the model, above its devices; in safecc's
machine every address outside it is vacant, the code is inside it, and
the devices are devices of the model (`DevicesOk`: none, or the
CLINT); and safecc's machine faults on misaligned accesses, or that memory
permits them. -/
theorem reset_frun_agree_main {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) {lo hi : Nat} (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} (hcr : ReservationIdle) (hp : PreReset σ)
    (hregs : RegsAgree s σ) (hpc : (σ.read .pc_reset_address).toNat = s.pc)
    (hmem : ∀ a, (σ.mem a).toNat = (s.mem a).toNat)
    (hcl : clintOf σ = c0.run s.events.reverse)
    (hmain : MainAt (σ.read .pma_regions) lo hi) (hlo : 201326624 ≤ lo) (hhi : hi ≤ 2 ^ XLEN)
    (hdev : DevicesOk c0 cfg.platform (σ.read .pma_regions))
    (hvac : ∀ a, a < lo ∨ hi ≤ a → cfg.vacant a = true)
    (hrom : ∀ a, a % 4 = 0 → cfg.rom a = true → lo ≤ a ∧ a + 4 ≤ hi)
    (hmis : cfg.aligned = false → MisalignedAt (σ.read .pma_regions) lo hi)
    (hrun : safecc.Rv.frun cfg n s = .ok s') :
    ∃ σ1 σ', run (reset ()) σ = .ok ((), σ1) ∧ sailRun cfg.halt n σ1 = .ok σ' ∧ AgreeDev c0 s' σ' ∧ MConfig σ' :=
  reset_frun_agree hX n hcr hp hregs hpc hmem hcl (codeOk_of_main hmain hlo hrom)
    (RunOk.of_memOk hX (memOk_of_main hmain hlo hhi hdev.at_ hvac hmis) hdev.input n s) hrun

end SailBridge
