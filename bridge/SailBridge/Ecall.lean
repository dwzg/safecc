-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Agree
import SailBridge.Reset

/-!
# The environment call

safecc's machine stops at `ecall`: what the call does is the execution
environment's (`safecc.Rv.Exit`). This file says what the Sail model does
at that instruction in the configuration `MConfig`: it takes the trap
"environment call from M-mode" (RISC-V Privileged ISA, "Machine Cause
Register").
-/

namespace SailBridge

open_model

/-- Sail's decoder on the word of `ecall` (clause 32). -/
theorem run_decode_ecall (w : BitVec 32) (σ : SState) (hw : w.toNat = 115) :
    run (ext_decode w) σ = .ok (.Make_instruction_E (.ECALL ()), σ) := by
  rw [ext_decode_eq]
  repeat dec_skip
  apply run_orElseTry_some
  have e : w = 115#32 := BitVec.eq_of_toNat_eq hw
  subst e
  simp only [decTry32]
  rfl

/-- The exception of `ecall` in machine mode. -/
def ecallCtx : ExceptionContext :=
  { trap := .E_M_EnvCall ()
    excinfo_is_gva := false
    excinfo := 0#XLEN
    excinfo2 := none
    excinst := none
    excinst_offset := 0#5
    ext := none }

/-- The model's `ECALL` in machine mode: the result is the trap, and the
state is unchanged. -/
theorem run_execute_ecall (σ : SState) (hp : σ.read .cur_privilege = .Machine) :
    run (execute (.Make_instruction_E (.ECALL ()))) σ =
      .ok (.Trap (.Machine, ecallCtx, σ.read .PC), σ) := by
  sail_eval [execute, execute_Make_instruction_E, hp, trap]
  rfl

/-! ## The trap handler -/

/-- A program that only reads, with no result, does nothing. -/
theorem ReadOnly.run_unit {m : SailM Unit} (h : ReadOnly m) (σ : SState) : run m σ = .ok ((), σ) :=
  (h.run_eq σ).choose_spec

/-- The model does not support `Smdbltrp`. -/
theorem run_smdbltrp (σ : SState) : run (currentlyEnabled .Ext_Smdbltrp) σ = .ok (false, σ) := by
  simp only [currentlyEnabled, hartSupports]; rfl

theorem run_machine_trap_set_mdt (σ : SState) : run (machine_trap_set_mdt ()) σ = .ok ((), σ) := by
  sail_eval [machine_trap_set_mdt, run_smdbltrp]

/-- An exception in machine mode is handled in machine mode, whatever
`medeleg` holds (RISC-V Privileged ISA, "Machine Trap Delegation
Registers": traps never go to a less privileged mode). -/
theorem run_exception_delegatee_M (e : ExceptionType) (σ : SState) :
    run (exception_delegatee e .Machine) σ = .ok (.Machine, σ) := by
  obtain ⟨bS, hS⟩ := ro_enabled_S.run_eq σ
  obtain ⟨bH, hH⟩ := ro_enabled_H.run_eq σ
  sail_eval [exception_delegatee, hS, hH, inVirtualPrivilege]
  split <;> sail_eval [hS, hH] <;> cases bS <;> cases bH <;> sail_eval [hH] <;>
    (try split) <;> sail_eval [hH] <;> (try split) <;> rfl

/-- With every trigger disabled, there are no matches to clear. -/
theorem run_clear_mcontrol6 (σ : SState) (ht : TriggersOff (σ.read .triggers)) :
    run (clear_mcontrol6_matches ()) σ = .ok ((), σ) := by
  sail_eval [clear_mcontrol6_matches, run_sdtrig, Functions.num_triggers]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

/-- With every trigger disabled, no exception trigger matches. -/
theorem run_match_etrigger (e : ExceptionType) (p q : Privilege) (σ : SState)
    (ht : TriggersOff (σ.read .triggers)) :
    run (match_etrigger_triggers e p q) σ = .ok ((), σ) := by
  sail_eval [match_etrigger_triggers, run_sdtrig, Functions.num_triggers]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

set_option maxRecDepth 100000 in
/-- The model's CSR numbers of the names the trap handler reports to its
callbacks. -/
theorem csr_name_trap (s : String) (v : BitVec 12)
    (h : (s, v) ∈ [("mtval", 0x343#12), ("mepc", 0x341#12), ("mtval2", 0x34B#12), ("mtinst", 0x34A#12),
      ("tcontrol", 0x7A5#12)]) :
    csr_name_map_backwards s = pure v := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  unfold csr_name_map_backwards
  unfold csr_name_map_backwards.match_1
  rcases h with h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [String.reduceEq, ↓reduceDIte] <;> rfl

theorem csr_mtval : csr_name_map_backwards "mtval" = pure 0x343#12 := csr_name_trap _ _ (by simp)
theorem csr_mepc : csr_name_map_backwards "mepc" = pure 0x341#12 := csr_name_trap _ _ (by simp)
theorem csr_mtval2 : csr_name_map_backwards "mtval2" = pure 0x34B#12 := csr_name_trap _ _ (by simp)
theorem csr_mtinst : csr_name_map_backwards "mtinst" = pure 0x34A#12 := csr_name_trap _ _ (by simp)
theorem csr_tcontrol : csr_name_map_backwards "tcontrol" = pure 0x7A5#12 := csr_name_trap _ _ (by simp)

/-- Reporting a trap into machine mode to the callbacks changes nothing. -/
theorem run_track_trap (i : Bool) (c : BitVec 6) (σ : SState) :
    run (track_trap .Machine i c) σ = .ok ((), σ) := by
  obtain ⟨bD, hD⟩ := (ro_enabled .Ext_Ssdbltrp).run_eq σ
  obtain ⟨bH, hH⟩ := ro_enabled_H.run_eq σ
  sail_eval [track_trap, csr_mstatus, csr_mstatush, csr_mcause, csr_mtval, csr_mepc, csr_mtval2,
    csr_mtinst, read_mstatus, hD, hH]
  cases bD <;> cases bH <;> sail_eval [hD, hH, csr_mtval2, csr_mtinst] <;> rfl

/-- `mcause` after an exception with code 11: the interrupt bit is clear
and the code is 11, whatever the register held. -/
theorem mcause_ecall (x : BitVec XLEN) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange x XMSB XMSB 0#1) XMSB_PRED 0
      (zero_extend (m := XMSB) 11#6) = 11#XLEN := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange]
  rw [getLsbD_updateSubrange' _ _ _ _ _ hi, getLsbD_updateSubrange' _ _ _ _ _ hi]
  by_cases h : i < XMSB
  · have e : (0 ≤ i ∧ i < 0 + (XMSB_PRED - 0 + 1)) := ⟨Nat.zero_le _, by omega⟩
    simp only [e, and_self, ↓reduceIte]
    by_cases h6 : i < 6
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have ht : Nat.testBit 11 i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : 11 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [zero_extend, Sail.BitVec.zeroExtend, BitVec.getLsbD_ofNat, ht]
  · have e : i = XMSB := by omega
    subst e
    simp

/-- `mstatus` after a trap from machine mode into machine mode: `MPIE`
takes the value of `MIE`, `MIE` is cleared, `MPP` is machine mode, and
`MPV`, `GVA` and `MPELP` are cleared (RISC-V Privileged ISA, "Privilege
and Global Interrupt-Enable Stack in mstatus Register"). -/
def trapStatus (m : BitVec 64) : BitVec 64 :=
  let m0 := Sail.BitVec.updateSubrange m 41 41 0#1
  Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange m0 7 7 (_get_Mstatus_MIE m0)) 3 3 0#1)
    12 11 3#2) 39 39 0#1) 38 38 0#1

/-- The state after the model's trap handler has taken an exception with
cause `c` at `pc`, from machine mode into machine mode: the trap
registers are written, and nothing else. -/
def SState.trap (σ : SState) (c pc : BitVec XLEN) : SState :=
  ((((((((((σ.write .mstatus (Sail.BitVec.updateSubrange (σ.read .mstatus) 41 41 0#1)).write .elp 0#1).write
    .mcause c).write .mstatus (trapStatus (σ.read .mstatus))).write
    .mtval 0#XLEN).write .mtval2 0#XLEN).write .mtinst 0#XLEN).write .mepc pc).write
    .cur_privilege .Machine).write .tcontrol
      (_update_TControl_mte (_update_TControl_mpte (σ.read .tcontrol)
        (_get_TControl_mte (σ.read .tcontrol))) 0#1))

/-- Writing a register twice is writing it once. -/
theorem SState.write_write (σ : SState) (r : Register) (v w : RegisterType r) (h : isX r = false) :
    (σ.write r v).write r w = σ.write r w := by
  obtain ⟨hw, -⟩ := nonX_of_isX r h
  rw [hw, hw, hw]
  simp only [SState.setReg, SState.mk.injEq, true_and, and_true]
  funext r'
  split <;> rfl

/-- **The trap handler on `ecall`.** In the configuration `MConfig`, when
the trap vector's mode is not reserved (`htv`), the model's exception
handler for the environment call at `pc` returns the handler's address
and leaves the state `σ.trap 11 pc`. -/
theorem run_exception_handler_ecall (σ : SState) (pc epc : BitVec XLEN) (hc : MConfig σ)
    (htv : tvec_addr (σ.read .mtvec) 11#XLEN = some epc) :
    run (exception_handler .Machine ecallCtx pc) σ = .ok (epc, σ.trap 11#XLEN pc) := by
  obtain ⟨hp, -, hmie, ht, hwti, help, -⟩ := hc
  obtain ⟨b, hb⟩ := run_prevent_reentrance_M
    ((σ.write .mstatus (Sail.BitVec.updateSubrange (σ.read .mstatus) 41 41 0#1)).write .elp 0#1)
  have ht1 : TriggersOff (((σ.write .mstatus (Sail.BitVec.updateSubrange (σ.read .mstatus) 41 41 0#1)).write
      .elp 0#1).read .triggers) := ht
  sail_eval [exception_handler, run_exception_delegatee_M, get_config_print_exception, trap_handler,
    run_machine_trap_set_mdt, trap_handler_inner, get_config_print_interrupt, hartSupports,
    zicfilp_preserve_elp_on_trap, reset_elp, generate_trap_event, ecallCtx, hp, help,
    landing_pad_bits_backwards, reduceReadWrite, hb, run_match_icount _ _ _ ht1, run_clear_mcontrol6 _ ht1, ht,
    trapCause_is_interrupt, trapCause_bits, exceptionType_bits_forwards, bool_to_bit,
    inVirtualPrivilege, privLevel_is_virtual, privLevel_to_bits, privLevel_bits_backwards,
    xtval_is_gva, xtval_exception_value, tval, handle_trap_extension, run_sdtrig,
    tcontrol_trap_into_mmode, csr_tcontrol, run_track_trap, prepare_trap_vector, run_match_etrigger,
    hmie, bool_bit_forwards, Int.reduceSub, Int.reduceToNat, mcause_ecall, htv,
    SState.write_write _ .mstatus _ _ rfl, SState.write_write _ .mcause _ _ rfl]
  show Except.map _ (Except.map _ ((run (match_etrigger_triggers _ _ _) (σ.trap 11#XLEN pc)).bind _)) = _
  rw [run_match_etrigger _ _ _ _ (show TriggersOff ((σ.trap 11#XLEN pc).read .triggers) from ht)]
  rfl

/-- The address a trap vector gives an exception: its base. -/
def trapBase (m : BitVec XLEN) : BitVec XLEN := (_get_Mtvec_Base m) +++ 0b00#2

/-- An exception goes to the base of the trap vector, in the direct and
in the vectored mode (RISC-V Privileged ISA, "Machine Trap-Vector
Base-Address Register"). -/
theorem tvec_addr_ecall (m : BitVec XLEN)
    (h : trapVectorMode_forwards (_get_Mtvec_Mode m) ≠ .TV_Reserved) :
    tvec_addr m 11#XLEN = some (trapBase m) := by
  unfold tvec_addr
  cases hm : trapVectorMode_forwards (_get_Mtvec_Mode m) with
  | TV_Direct => rfl
  | TV_Vector => rfl
  | TV_Reserved => exact absurd hm h

/-! ## The step -/

/-- The core of the step at an `ecall`: the word is fetched and decoded,
and its execution asks for the trap; the state has only `nextPC` set. -/
theorem run_hart_active_ecall (n : Nat) (σ : SState) (pc : BitVec XLEN) (reg : PMA_Region)
    (hc : MConfig σ) (hpc : σ.read .PC = pc)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% pc)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hw : (σ.readMem pc.toNat 4).toNat = 115) :
    ∃ info, run (run_hart_active n) σ =
      .ok (.Step_Execute (.Trap (.Machine, ecallCtx, pc), info), σ.write .nextPC (BitVec.addInt pc 4)) := by
  have hrvc : Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat, hw]; rfl
  have hexec := run_execute_ecall (σ.write .nextPC (BitVec.addInt pc 4)) hc.priv
  obtain ⟨hp, -, hmie, ht, -, help, hpmp, hhtif, -, -⟩ := hc
  obtain ⟨b, hb⟩ := run_prevent_reentrance_M σ
  sail_eval [run_hart_active, hp, run_find_pending_trigger _ σ ht, run_dispatchInterrupt σ hmie,
    run_match_mem_trigger_before _ _ _ σ ht, inVirtualPrivilege, privLevel_is_virtual, hpc, hb,
    run_fetch pc σ reg hpc hp hpmp hpma hx hal hlo hhtif hrvc, ext_fetch_hook,
    run_decode_ecall _ σ hw, get_config_print_instr, run_lpad σ help]
  sail_eval [hexec, reduceReadWrite, hpc]
  exact ⟨_, rfl⟩

/-- The state the model's step leaves at an `ecall` at `pc`, when the
trap handler is at `epc`: `try_step` has updated `mip` (to some `v`) and
decided whether to count an instruction (some `b`); the trap is taken
(`SState.trap`, with the address of the `ecall` in `mepc`), and `PC` is
the handler's address. -/
def SState.ecall (σ : SState) (pc epc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) : SState :=
  ((((σ.pre pc v b).trap 11#XLEN pc).write .nextPC epc).write .PC epc).write .written_event_index none

/-- **The whole step at an `ecall`.** In the configuration `MConfig`,
when the word at `pc` is that of `ecall` and the trap vector's mode is
not reserved, `try_step` takes the trap "environment call from M-mode". -/
theorem run_try_step_ecall (n : Nat) (σ : SState) (pc epc : BitVec XLEN) (reg : PMA_Region)
    (hc : MConfig σ) (hpc : σ.read .PC = pc)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% pc)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hw : (σ.readMem pc.toNat 4).toNat = 115)
    (htv : tvec_addr (σ.read .mtvec) 11#XLEN = some epc) :
    ∃ v b, run (try_step n false) σ = .ok (false, σ.ecall pc epc v b) := by
  obtain ⟨_, vmip, hmip⟩ := fr_update_mip.single (fun _ _ => rfl) σ
  obtain ⟨bm, hbm⟩ := (show ReadOnly (should_inc_minstret .Machine) by read_only).run_eq (σ.write .mip vmip)
  have hc1 : MConfig ((σ.write .mip vmip).write .minstret_increment bm) :=
    ⟨hc.priv, hc.hart, hc.mie, hc.triggers, hc.wti, hc.elp, hc.pmp, hc.htif, hc.misaM, hc.mlpe, hc.mprv,
      hc.pmm, hc.hartid, hc.tvec⟩
  obtain ⟨info, hinfo⟩ := run_hart_active_ecall n ((σ.write .mip vmip).write .minstret_increment bm)
    pc reg hc1 hpc hpma hx hal hlo hw
  have hc2 : MConfig (σ.pre pc vmip bm) := hc.pre pc vmip bm
  obtain ⟨bH, hH⟩ := ro_enabled_H.run_eq (σ.pre pc vmip bm)
  have hh := run_exception_handler_ecall (σ.pre pc vmip bm) pc epc hc2 htv
  have ha : allows_transformed_instruction ecallCtx.trap = false := rfl
  simp only [SState.pre] at hH hh
  simp only [SState.trap, reduceReadWrite] at hh
  refine ⟨vmip, bm, ?_⟩
  sail_eval [try_step, ext_pre_step_hook, hmip, reduceReadWrite, hc.priv, hbm, hc.hart, hinfo,
    transform_exception_context, ha, hH, hh, set_next_pc, run_tick_pc, dispatch_events,
    clear_written_event_index]
  rw [run_update_triggers]
  · rfl
  · simp only [reduceReadWrite, hc.triggers]
  · simp only [reduceReadWrite, hc.wti]

/-- What the model's step at an `ecall` leaves, from `σ` to `σ'`: the
trap "environment call from M-mode" is taken. The integer registers
(with them the system call's number and arguments), the memory, the PMA
regions, the CLINT's registers and `mtvec` are unchanged; `PC` is the trap
handler's address `epc`; `mcause` is 11 with the interrupt bit clear,
`mepc` the address of the `ecall` and `mtval` zero; the hart is in
machine mode with interrupts disabled, and `mstatus` records machine
mode as the previous mode (RISC-V Privileged ISA, "Environment Call and
Breakpoint", "Machine Cause Register"). -/
structure EnvCall (σ σ' : SState) (epc : BitVec XLEN) : Prop where
  x : ∀ i, σ'.getX i = σ.getX i
  mem : σ'.mem = σ.mem
  pma : σ'.read .pma_regions = σ.read .pma_regions
  clint : clintOf σ' = clintOf σ
  tvec : σ'.read .mtvec = σ.read .mtvec
  pc : σ'.read .PC = epc
  cause : σ'.read .mcause = 11#XLEN
  epc : σ'.read .mepc = σ.read .PC
  tval : σ'.read .mtval = 0#XLEN
  priv : σ'.read .cur_privilege = .Machine
  mie : _get_Mstatus_MIE (σ'.read .mstatus) = 0#1
  mpie : _get_Mstatus_MPIE (σ'.read .mstatus) = 0#1
  mpp : _get_Mstatus_MPP (σ'.read .mstatus) = 3#2

/-- The state `SState.ecall` is as `EnvCall` says. -/
theorem SState.ecall_spec (σ : SState) (epc : BitVec XLEN) (v : RegisterType .mip) (b : Bool)
    (hmie : _get_Mstatus_MIE (σ.read .mstatus) = 0#1) :
    EnvCall σ (σ.ecall (σ.read .PC) epc v b) epc := by
  have hst : (σ.ecall (σ.read .PC) epc v b).read .mstatus = trapStatus (σ.read .mstatus) := by
    simp only [SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SState.ecall, SState.trap, SState.pre, reduceGetXWrite]
  · simp only [SState.ecall, SState.trap, SState.pre, reduceMemWrite]
  · simp only [SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  · simp only [clintOf, SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  · simp only [SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  · simp only [SState.ecall, reduceReadWrite]
  · simp only [SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  · simp only [SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  · simp only [SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  · simp only [SState.ecall, SState.trap, SState.pre, reduceReadWrite]
  · rw [hst]
    simp only [trapStatus, _get_Mstatus_MIE]
    rw [extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_same _ _ _ _ (by decide) (by decide)]
  · rw [hst]
    simp only [trapStatus, _get_Mstatus_MPIE]
    rw [extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_same _ _ _ _ (by decide) (by decide)]
    simp only [_get_Mstatus_MIE]
    rw [extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact hmie
  · rw [hst]
    simp only [trapStatus, _get_Mstatus_MPP]
    rw [extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_disjoint _ _ _ _ _ _ (by decide) (by decide) (by decide),
      extractLsb_updateSubrange_same _ _ _ _ (by decide) (by decide)]

/-- A word safecc's decoder reads as `ecall` is the word of `ECALL`. -/
theorem decode_ecall {w : Nat} (h : safecc.Rv.decode XLEN w = some .ecall) : w = 115 := by
  simp only [safecc.Rv.decode] at h
  (repeat' split at h) <;> first
    | omega
    | (simp [Option.map_eq_some_iff] at h; done)
    | (simp only [safecc.Rv.decodeOpImm] at h
       repeat' split at h
       all_goals simp at h)

/-- **The step at an `ecall`.** From states that agree, in the
configuration `MConfig`, where safecc's machine is at an `ecall` (and
stops: the call is the execution environment's), the model's `try_step`
takes the trap "environment call from M-mode" (`EnvCall`), with the
registers and the memory still those of safecc's state. The handler's
address is the base of the trap vector (`trapBase`). -/
theorem try_step_ecall (n : Nat) {s : safecc.Rv.State} {σ : SState} {reg : PMA_Region}
    (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some .ecall)
    (hal : s.pc % 4 = 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ EnvCall σ σ' (trapBase (σ.read .mtvec)) ∧
      RegsAgree s σ' ∧
      (∀ a, (σ'.mem a).toNat = (s.mem a).toNat) ∧ (σ'.read .mepc).toNat = s.pc := by
  have hw := decode_ecall hd
  rw [← hag.word] at hw
  rw [← hag.pc] at hal hlo
  obtain ⟨v, b, hrun⟩ := run_try_step_ecall n σ _ _ reg hc rfl hpma hx hal hlo hw
    (tvec_addr_ecall _ hc.tvec)
  have he := σ.ecall_spec (trapBase (σ.read .mtvec)) v b hc.mie
  refine ⟨_, hrun, he, fun i => ?_, fun a => ?_, ?_⟩
  · rw [he.x]; exact hag.regs i
  · rw [he.mem]; exact hag.mem a
  · rw [he.epc]; exact hag.pc

end SailBridge
