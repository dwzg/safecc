-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Fetch
import SailBridge.Regs
import SailBridge.Frame
import SailBridge.Clint
import safecc.Rv.Fetch

/-!
# A whole step

The Sail model's step function `try_step`, for an instruction that
retires, in the configuration safecc's programs run in (`MConfig`): one
active hart in machine mode, interrupts disabled (`mstatus.MIE` clear),
all triggers disabled, no landing pad expected, every PMP entry off, no HTIF,
`misa.M` set, `mseccfg.MLPE` clear and hart number 0. Around fetching, decoding and executing the instruction,
`try_step` updates `mip`, decides whether to count the instruction
(`minstret`), looks for pending triggers and interrupts, moves the
program counter, and updates the triggers; with the configuration above
none of this changes the registers safecc models, nor the configuration.

This module is independent of the instruction:
- `run_hart_active_retire`: the step's core, `run_hart_active`, given
  what the decoder and `execute` do;
- `run_try_step_retire`: the whole step. The instruction executes in the
  state `σ.pre pc v b` and the step ends in the state `SState.post` of
  the result;
- `Agree`: a safecc state and a model state agree (integer registers,
  program counter, memory); a step theorem also says how the CLINT's
  registers change (`ClintStep`); `fstep_decoded`, `readMem_toNat_4` and
  `addInt_4_toNat` relate safecc's `fstep` to the model's fetch and
  program counter.

`try_step_setX` puts these together for an instruction that writes one
integer register and goes to the next instruction: such an instruction
then needs only its decoder and `execute` lemmas and the agreement of
the value written; see `SailBridge.OpImm`, `SailBridge.Op` and
`SailBridge.Mul`.

`try_step_exec` is the general form, for instructions that also change
`nextPC`: the instruction executes in a state that satisfies `ExecIn` and
must reach one that satisfies `ExecOut`; `ExecOut.fall`, `ExecOut.jump`
and `ExecOut.jump_link` are the three outcomes of jumps and branches. See
`SailBridge.Jump`.
-/

namespace SailBridge

open_model

/-- `update_mip` writes `mip` and nothing else. -/
theorem fr_update_mip : Frame [.mip] (update_mip ()) := by
  frame

/-- Every trigger is disabled. -/
def TriggersOff (v : Vector Trigger 8) : Prop := ∀ i : Nat, ∃ d, v[i]! = .T_disabled d

/-- `TriggersOff` at an `Int` index, as the model's loops use. -/
theorem TriggersOff.int {v : Vector Trigger 8} (h : TriggersOff v) (i : Int) : ∃ d, v[i]! = .T_disabled d :=
  h i.toNat

/-- The model supports `Sdtrig`. -/
theorem run_sdtrig (σ : SState) : run (currentlyEnabled .Ext_Sdtrig) σ = .ok (true, σ) := by
  simp only [currentlyEnabled, hartSupports]; rfl

/-- With every trigger disabled, no trigger is pending. -/
theorem run_find_pending_trigger (p : Privilege) (σ : SState) (ht : TriggersOff (σ.read .triggers)) :
    run (find_highest_priority_pending_trigger p) σ = .ok (none, σ) := by
  sail_eval [find_highest_priority_pending_trigger, run_sdtrig, PreSail.sail_assert, Functions.num_triggers]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

/-- With every trigger disabled, no memory trigger matches (here, the
instruction fetch). -/
theorem run_match_mem_trigger_before (p : Privilege) (pl : MemoryTriggerPayload) (g : Bool) (σ : SState)
    (ht : TriggersOff (σ.read .triggers)) :
    run (match_memory_trigger_before p pl g) σ = .ok (none, σ) := by
  sail_eval [match_memory_trigger_before, run_sdtrig, match_memory_triggers, PreSail.sail_assert, Functions.num_triggers]
  obtain ⟨d0, h0⟩ := ht 0
  sail_eval [h0, trigger_is_in_chain]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

/-- With every trigger disabled, the instruction-count triggers do
nothing. -/
theorem run_match_icount (p : Privilege) (r : Bool) (σ : SState) (ht : TriggersOff (σ.read .triggers)) :
    run (match_icount_triggers p r) σ = .ok ((), σ) := by
  sail_eval [match_icount_triggers, run_sdtrig, Functions.num_triggers]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

/-- With every trigger disabled and none written by the instruction,
the trigger update does nothing. -/
theorem run_update_triggers (σ : SState) (ht : TriggersOff (σ.read .triggers))
    (hw : σ.read .written_trigger_index = none) :
    run (update_triggers ()) σ = .ok ((), σ) := by
  sail_eval [update_triggers, run_sdtrig, Functions.num_triggers, hw, PreSail.sail_assert]
  obtain ⟨d7, h7⟩ := ht.int (((8 : Nat) : Int) - 1)
  sail_eval [h7]
  rw [run_forIn_yield]
  · rfl
  intro i _
  obtain ⟨d, hd⟩ := ht.int i
  sail_eval [hd]

theorem ro_ssip : ReadOnly (supervisor_software_interrupt_pending ()) := by read_only
theorem ro_ext_pending (v : BitVec XLEN) : ReadOnly (external_interrupts_pending v) := by read_only
theorem ro_interrupts_mask (v : BitVec XLEN) : ReadOnly (supported_interrupts_mask v) := by read_only
theorem ro_enabled_S : ReadOnly (currentlyEnabled .Ext_S) := by read_only
theorem ro_enabled_H : ReadOnly (currentlyEnabled .Ext_H) := by read_only

/-- Reading `mip`, with the platform's interrupt lines, changes nothing. -/
theorem ro_read_mip : ReadOnly (read_mip .IncludePlatformInterrupts) := by
  simp only [read_mip]
  repeat' (first
    | exact ReadOnly.pure _ | exact ReadOnly.readReg _ | exact ro_ssip | exact ro_ext_pending _
    | exact ro_interrupts_mask _ | exact ro_enabled_S | apply ReadOnly.bind | apply ReadOnly.ite | intro _)

theorem ite_ok {ε α σ : Type} (c : Prop) [Decidable c] (x y : α) (s : σ) :
    (if c then (Except.ok (x, s) : Except ε (α × σ)) else .ok (y, s)) = .ok (if c then x else y, s) := by
  split <;> rfl

/-- In machine mode with `mstatus.MIE` clear, no interrupt is pending for
any privilege, whatever `mip`, `mie` and the delegation registers hold. -/
theorem run_getPendingSet_M (σ : SState) (hmie : _get_Mstatus_MIE (σ.read .mstatus) = 0#1) :
    run (getPendingSet .Machine) σ = .ok (none, σ) := by
  obtain ⟨m, hm⟩ := ro_read_mip.run_eq σ
  obtain ⟨bs, hs⟩ := ro_enabled_S.run_eq σ
  obtain ⟨bh, hh⟩ := ro_enabled_H.run_eq σ
  have e1 : ∀ σ, run (readReg Register.mideleg : SailM (BitVec XLEN)) σ = .ok (σ.read .mideleg, σ) := fun _ => rfl
  have e2 : ∀ σ, run (readReg Register.hideleg : SailM (BitVec XLEN)) σ = .ok (σ.read .hideleg, σ) := fun _ => rfl
  have e3 : ∀ σ, run (readReg Register.mie : SailM (BitVec XLEN)) σ = .ok (σ.read .mie, σ) := fun _ => rfl
  have e4 : ∀ σ, run (readReg Register.mstatus : SailM (BitVec 64)) σ = .ok (σ.read .mstatus, σ) := fun _ => rfl
  have e5 : ∀ σ, run (readReg Register.vsstatus : SailM (BitVec 64)) σ = .ok (σ.read .vsstatus, σ) := fun _ => rfl
  have b1 : (Privilege.Machine == Privilege.Machine) = true := rfl
  have b2 : (Privilege.Machine == Privilege.Supervisor) = false := rfl
  have b3 : (Privilege.Machine == Privilege.VirtualSupervisor) = false := rfl
  have b4 : (Privilege.Machine == Privilege.User) = false := rfl
  have b5 : (Privilege.Machine == Privilege.VirtualUser) = false := rfl
  have b6 : (Privilege.Machine != Privilege.Machine) = false := rfl
  have b7 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  by_cases hz : (σ.read Register.mie == zeros) = true
  · simp only [getPendingSet, run_bind, e3, except_bind_ok, hz, ↓reduceIte, run_pure]
  · simp only [getPendingSet, run_bind, run_pure, except_bind_ok, run_andM, run_ite, ite_ok, e1, e2, e3, e4, e5,
      b1, b2, b3, b4, b5, b6, b7, hz, hs, hh, hm, hmie, ↓reduceIte, Bool.false_eq_true, Bool.or_false,
      Bool.false_and, ite_self]

/-- In machine mode with `mstatus.MIE` clear, no interrupt is taken
(Privileged ISA, "Machine Status (`mstatus` and `mstatush`) Registers":
while the hart runs in machine mode, interrupts are globally enabled
only if `MIE` is set; an interrupt delegated to a lower privilege is not
taken in machine mode either). -/
theorem run_dispatchInterrupt (σ : SState) (hmie : _get_Mstatus_MIE (σ.read .mstatus) = 0#1) :
    run (dispatchInterrupt .Machine) σ = .ok (none, σ) := by
  sail_eval [dispatchInterrupt, run_getPendingSet_M σ hmie]

/-- The breakpoint re-entrancy check reads registers only. -/
theorem run_prevent_reentrance_M (σ : SState) :
    ∃ b, run (prevent_reentrance .TA_Breakpoint .Machine) σ = .ok (b, σ) := by
  sail_eval [prevent_reentrance, sdtrig_breakpoint_reentrancy]
  exact ⟨_, rfl⟩

/-- With `ELP` zero, no landing pad is expected (`Zicfilp`). -/
theorem run_lpad (σ : SState) (help : σ.read .elp = 0#1) :
    run (is_landing_pad_expected ()) σ = .ok (false, σ) := by
  sail_eval [is_landing_pad_expected, help, landing_pad_bits_backwards]

/-- Whether to count the instruction is read from registers only. -/
theorem run_should_inc_minstret (p : Privilege) (σ : SState) :
    ∃ b, run (should_inc_minstret p) σ = .ok (b, σ) := by
  sail_eval [should_inc_minstret]
  split <;> exact ⟨_, rfl⟩

/-- `tick_pc` moves `nextPC` to `PC`. -/
theorem run_tick_pc (σ : SState) : run (tick_pc ()) σ = .ok ((), σ.write .PC (σ.read .nextPC)) := by
  sail_eval [tick_pc]

/-- The machine configuration safecc's programs run in: one active hart in
machine mode, interrupts disabled (`mstatus.MIE` clear; `mie` and `mip`
may hold anything), no triggers, no landing pad expected, every PMP entry
off, no HTIF, the `M` extension enabled in `misa`,
landing pads off (`mseccfg.MLPE` clear, as after reset), loads and stores
at the hart's own privilege (`mstatus.MPRV` clear), no pointer masking
(`mseccfg.PMM` zero), hart number 0 (`mhartid`, which places the
hart's registers in the CLINT), and a trap vector whose mode is not a
reserved one (`mtvec`, direct after reset), so that a trap has an
address to go to. -/
structure MConfig (σ : SState) : Prop where
  priv : σ.read .cur_privilege = .Machine
  hart : σ.read .hart_state = .HART_ACTIVE ()
  mie : _get_Mstatus_MIE (σ.read .mstatus) = 0#1
  triggers : TriggersOff (σ.read .triggers)
  wti : σ.read .written_trigger_index = none
  elp : σ.read .elp = 0#1
  pmp : PmpOff (σ.read .pmpcfg_n)
  htif : σ.read .htif_tohost_base = none
  misaM : _get_Misa_M (σ.read .misa) = 1#1
  mlpe : _get_Seccfg_MLPE (σ.read .mseccfg) = 0#1
  mprv : _get_Mstatus_MPRV (σ.read .mstatus) = 0#1
  pmm : _get_Seccfg_PMM (σ.read .mseccfg) = 0#2
  hartid : σ.read .mhartid = 0#XLEN
  tvec : trapVectorMode_forwards (_get_Mtvec_Mode (σ.read .mtvec)) ≠ .TV_Reserved

/-- In machine mode with `mseccfg.MLPE` clear, landing pads (`Zicfilp`) are off. -/
theorem run_zicfilp_off (σ : SState) (hp : σ.read .cur_privilege = .Machine)
    (hl : _get_Seccfg_MLPE (σ.read .mseccfg) = 0#1) :
    run (currentlyEnabled .Ext_Zicfilp) σ = .ok (false, σ) := by
  simp only [currentlyEnabled, hartSupports]
  sail_eval [hp, get_xLPE, hl]
  rfl

/-- The core of the step, `run_hart_active`, for an instruction that
retires: no trigger or interrupt is pending, the word at `pc` is fetched
and decoded (`hdec`), `nextPC` is set to `pc + 4`, and the instruction is
executed (`hexec`). -/
theorem run_hart_active_retire (n : Nat) (σ σ2 : SState) (pc : BitVec XLEN) (reg : PMA_Region)
    (instr : instruction) (hc : MConfig σ) (hpc : σ.read .PC = pc)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% pc)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hrvc : Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 1 0 = 3#2)
    (hdec : run (ext_decode (σ.readMem pc.toNat 4)) σ = .ok (instr, σ))
    (hexec : run (execute instr) (σ.write .nextPC (BitVec.addInt pc 4)) = .ok (RETIRE_SUCCESS, σ2)) :
    ∃ info, run (run_hart_active n) σ = .ok (.Step_Execute (.Retire_Success (), info), σ2) := by
  obtain ⟨hp, -, hmie, ht, -, help, hpmp, hhtif, -, -⟩ := hc
  obtain ⟨b, hb⟩ := run_prevent_reentrance_M σ
  sail_eval [run_hart_active, hp, run_find_pending_trigger _ σ ht, run_dispatchInterrupt σ hmie,
    run_match_mem_trigger_before _ _ _ σ ht, inVirtualPrivilege, privLevel_is_virtual, hpc, hb,
    run_fetch pc σ reg hpc hp hpmp hpma hx hal hlo hhtif hrvc, ext_fetch_hook,
    hdec, get_config_print_instr, run_lpad σ help]
  sail_eval [hexec, RETIRE_SUCCESS]
  exact ⟨_, rfl⟩

namespace SState

/-- The state in which the model executes the instruction at `pc`:
`try_step` has updated `mip` (to some `v`), decided whether to count the
instruction (some `b`), and set `nextPC` to `pc + 4`. -/
def pre (σ : SState) (pc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) : SState :=
  ((σ.write .mip v).write .minstret_increment b).write .nextPC (BitVec.addInt pc 4)

/-- The state `try_step` leaves after executing an instruction that
retires: `nextPC` becomes `PC`, `minstret` counts the instruction if
`minstret_increment` is set, and `written_event_index` is cleared. -/
def post (σ : SState) : SState :=
  (if σ.read .minstret_increment = true then
      (σ.write .PC (σ.read .nextPC)).write .minstret (BitVec.addInt (σ.read .minstret) 1)
    else σ.write .PC (σ.read .nextPC)).write .written_event_index none

theorem pre_getX (σ : SState) (pc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) (i : Nat) :
    (σ.pre pc v b).getX i = σ.getX i := rfl

theorem pre_mem (σ : SState) (pc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) :
    (σ.pre pc v b).mem = σ.mem := rfl

theorem pre_read_nextPC (σ : SState) (pc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) :
    (σ.pre pc v b).read .nextPC = BitVec.addInt pc 4 := rfl

theorem pre_read_pma_regions (σ : SState) (pc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) :
    (σ.pre pc v b).read .pma_regions = σ.read .pma_regions := rfl

theorem post_read_PC (σ : SState) : σ.post.read .PC = σ.read .nextPC := by
  unfold post; split <;> rfl

theorem post_read_pma_regions (σ : SState) : σ.post.read .pma_regions = σ.read .pma_regions := by
  unfold post; split <;> rfl

theorem post_getX (σ : SState) (i : Nat) : σ.post.getX i = σ.getX i := by
  unfold post; split <;> rfl

theorem post_mem (σ : SState) : σ.post.mem = σ.mem := by
  unfold post; split <;> rfl

theorem pre_clint (σ : SState) (pc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) :
    clintOf (σ.pre pc v b) = clintOf σ := rfl

theorem post_clint (σ : SState) : clintOf σ.post = clintOf σ := by
  unfold post; split <;> rfl

theorem setX_clint (σ : SState) (i : Nat) (v : BitVec XLEN) : clintOf (σ.setX i v) = clintOf σ := by
  simp only [clintOf, reduceReadSetX]

end SState

theorem MConfig.pre {σ : SState} (h : MConfig σ) (pc : BitVec XLEN) (v : RegisterType .mip) (b : Bool) :
    MConfig (σ.pre pc v b) :=
  ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif, h.misaM, h.mlpe, h.mprv, h.pmm, h.hartid, h.tvec⟩

theorem MConfig.post {σ : SState} (h : MConfig σ) : MConfig σ.post := by
  unfold SState.post
  split <;> exact ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif, h.misaM, h.mlpe, h.mprv, h.pmm, h.hartid, h.tvec⟩

theorem MConfig.setX {σ : SState} (h : MConfig σ) (i : Nat) (v : BitVec XLEN) : MConfig (σ.setX i v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [reduceReadSetX] <;> assumption

/-- **The whole step, for an instruction that retires.** In the
configuration `MConfig`, if the word at `pc` decodes to `instr` (`hdec`)
and `instr` executes from the state `σ.pre pc v b` to `E v b` (`hexec`),
keeping the configuration (`hE`), then `try_step` returns `false` (the
hart is not waiting) in the state `(E v b).post`, for some `v` and `b`. -/
theorem run_try_step_retire (n : Nat) (σ : SState) (pc : BitVec XLEN) (reg : PMA_Region)
    (instr : instruction) (E : RegisterType .mip → Bool → SState)
    (hc : MConfig σ) (hpc : σ.read .PC = pc)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% pc)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hrvc : Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 1 0 = 3#2)
    (hdec : ∀ σ0, MConfig σ0 → run (ext_decode (σ.readMem pc.toNat 4)) σ0 = .ok (instr, σ0))
    (hexec : ∀ v b, run (execute instr) (σ.pre pc v b) = .ok (RETIRE_SUCCESS, E v b))
    (hE : ∀ v b, MConfig (E v b)) :
    ∃ v b, run (try_step n false) σ = .ok (false, (E v b).post) := by
  obtain ⟨_, vmip, hmip⟩ := fr_update_mip.single (fun _ _ => rfl) σ
  obtain ⟨bm, hbm⟩ := (show ReadOnly (should_inc_minstret .Machine) by read_only).run_eq (σ.write .mip vmip)
  obtain ⟨info, hinfo⟩ := run_hart_active_retire n ((σ.write .mip vmip).write .minstret_increment bm) (E vmip bm)
    pc reg instr
    ⟨hc.priv, hc.hart, hc.mie, hc.triggers, hc.wti, hc.elp, hc.pmp, hc.htif, hc.misaM, hc.mlpe, hc.mprv, hc.pmm, hc.hartid, hc.tvec⟩ hpc hpma hx hal hlo
    hrvc (hdec _ ⟨hc.priv, hc.hart, hc.mie, hc.triggers, hc.wti, hc.elp, hc.pmp, hc.htif, hc.misaM, hc.mlpe, hc.mprv, hc.pmm, hc.hartid, hc.tvec⟩)
    (hexec vmip bm)
  obtain ⟨-, hhart2, -, ht2, hwt2, -, -, -, -, -⟩ := hE vmip bm
  refine ⟨vmip, bm, ?_⟩
  sail_eval [try_step, ext_pre_step_hook, hmip, reduceReadWrite, hc.priv, hbm, hc.hart, hinfo, hhart2,
    hart_is_active, PreSail.sail_assert, run_match_icount, ht2, run_tick_pc, dispatch_events,
    clear_written_event_index]
  by_cases hmi : (E vmip bm).read .minstret_increment = true <;>
    sail_eval [SState.post, run_ite, reduceReadWrite, hmi]
  all_goals
    rw [run_update_triggers]
    · rfl
    · simp only [reduceReadWrite, ht2]
    · simp only [reduceReadWrite, hwt2]

/-- A safecc state and a model state agree: the integer
registers, the program counter and the memory are the same. -/
structure Agree (s : safecc.Rv.State) (σ : SState) : Prop where
  regs : RegsAgree s σ
  pc : (σ.read .PC).toNat = s.pc
  mem : ∀ a, (σ.mem a).toNat = (s.mem a).toNat

/-- Writing an integer register keeps the events. -/
theorem events_set (s : safecc.Rv.State) (rd : safecc.Rv.Reg) (v : Nat) : (s.set rd v).events = s.events := by
  unfold safecc.Rv.State.set
  split <;> rfl

/-- The integer registers still agree in the state the instruction
executes in. -/
theorem RegsAgree.pre {s : safecc.Rv.State} {σ : SState} (h : RegsAgree s σ) (pc : BitVec XLEN)
    (v : RegisterType .mip) (b : Bool) : RegsAgree s (σ.pre pc v b) := h

/-- The model's memory, read as a number, is safecc's. -/
theorem memValue_eq_leValue (m : Nat → BitVec 8) (s : safecc.Rv.State)
    (h : ∀ a, (m a).toNat = (s.mem a).toNat) (a n : Nat) :
    SState.memValue m a n = safecc.C.Mem.leValue (s.read a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [SState.memValue, safecc.Rv.State.read, List.range_succ_eq_map, List.map_cons, List.map_map,
      safecc.C.Mem.leValue, Nat.add_zero]
    rw [ih (a + 1), h]
    simp only [safecc.Rv.State.read]
    have e : (fun i => s.mem (a + 1 + i)) = ((fun i => s.mem (a + i)) ∘ Nat.succ) :=
      funext fun i => by simp only [Function.comp_apply]; congr 1; omega
    rw [e]

/-- The word the model fetches is the one safecc decodes. -/
theorem readMem_toNat_4 {s : safecc.Rv.State} {σ : SState} (h : ∀ a, (σ.mem a).toNat = (s.mem a).toNat)
    (a : Nat) : (σ.readMem a 4).toNat = safecc.C.Mem.leValue (s.read a 4) := by
  simp only [SState.readMem, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (memValue_lt _ _ _), memValue_eq_leValue _ s h]

/-- From states that agree, the word the model fetches at its `PC` is the
one safecc decodes. -/
theorem Agree.word {s : safecc.Rv.State} {σ : SState} (h : Agree s σ) :
    (σ.readMem (σ.read .PC).toNat 4).toNat = safecc.C.Mem.leValue (s.read s.pc 4) := by
  rw [readMem_toNat_4 h.mem, h.pc]

/-- The model's next program counter is safecc's. -/
theorem addInt_4_toNat (pc : BitVec XLEN) :
    (BitVec.addInt pc 4).toNat = safecc.Rv.trunc XLEN (pc.toNat + 4) := by
  simp only [BitVec.addInt, BitVec.toNat_add, safecc.Rv.trunc]
  have := pc.isLt
  rw [show (BitVec.ofInt XLEN 4).toNat = 4 from rfl]
  omega

/-- safecc's `fstep`, on a word it decodes as `i`, executes `i` at an
aligned program counter. -/
theorem fstep_decoded {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) {s s' : safecc.Rv.State}
    {i : safecc.Rv.Instr}
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some i)
    (hs : safecc.Rv.fstep cfg s = .ok s') :
    s.pc % 4 = 0 ∧ safecc.Rv.exec cfg s i = .ok s' := by
  unfold safecc.Rv.fstep at hs
  rw [hX, hd] at hs
  split at hs
  · rename_i h
    refine ⟨h.1, ?_⟩
    simp only at hs
    split at hs
    · exact hs
    · cases hs
  · cases hs

/-- A word safecc decodes is not a compressed instruction: its two low
bits are set (RISC-V Unprivileged ISA, "Base Instruction-Length
Encoding"). -/
theorem decode_low {X w : Nat} {i : safecc.Rv.Instr} (h : safecc.Rv.decode X w = some i) : w % 4 = 3 := by
  unfold safecc.Rv.decode at h
  simp only at h
  split at h; · omega
  split at h; · omega
  split at h; · omega
  split at h; · omega
  split at h; · omega
  split at h; · omega
  split at h; · omega
  split at h; · omega
  split at h; · omega
  split at h; · omega
  cases h

/-- **A step that writes one integer register.** Suppose safecc decodes
the word at `pc` as `i`, which writes `v` to `rd` and goes to `pc + 4`
(`hi`), and the model decodes it as `instr` (`hdec`), which writes
`val σ0` to register `k` (`hexec`), and these writes keep the integer
registers in agreement (`hreg`). Then, from states that agree, the
model's `try_step` and safecc's `fstep` reach states that agree, the
model's configuration holds again, and the CLINT's registers are as they
were (`ClintStep`). The code is in executable memory (`hpma`, `hx`) above
the model's devices (`hlo`; below are the CLINT and the signature
device). -/
theorem try_step_setX {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {i : safecc.Rv.Instr} {reg : PMA_Region}
    (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some i)
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (instr : instruction) (rd : safecc.Rv.Reg) (v k : Nat) (val : SState → BitVec XLEN)
    (hi : ∀ t, safecc.Rv.exec cfg s i = .ok t →
      t = { s.set rd v with pc := safecc.Rv.trunc XLEN (s.pc + 4) })
    (hdec : ∀ σ0, MConfig σ0 →
      run (ext_decode (σ.readMem (σ.read .PC).toNat 4)) σ0 = .ok (instr, σ0))
    (hexec : ∀ σ0, run (execute instr) σ0 = .ok (RETIRE_SUCCESS, σ0.setX k (val σ0)))
    (hreg : ∀ σ0, RegsAgree s σ0 → σ0.read .PC = σ.read .PC →
      RegsAgree (s.set rd v) (σ0.setX k (val σ0))) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  obtain ⟨hal, hs⟩ := fstep_decoded hX hd hs
  obtain rfl := hi _ hs
  have hlow := decode_low hd
  rw [← hag.word] at hlow
  rw [← hag.pc] at hal hlo
  have hrvc : Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; simp; omega
  obtain ⟨vm, b, hrun⟩ := run_try_step_retire n σ _ reg _ _ hc rfl hpma hx hal hlo hrvc hdec
    (fun vm b => hexec _) (fun vm b => (hc.pre _ vm b).setX _ _)
  refine ⟨_, hrun, ⟨?_, ?_, ?_⟩, (hc.pre _ vm b).setX _ _ |>.post, ?_, ?_⟩
  · intro j
    rw [SState.post_getX]
    exact hreg _ (hag.regs.pre (σ.read .PC) vm b) rfl j
  · rw [SState.post_read_PC]
    simp only [reduceReadSetX, SState.pre_read_nextPC]
    rw [addInt_4_toNat, hag.pc]
  · intro a
    rw [SState.post_mem, mem_setX, SState.pre_mem, hag.mem]
    simp only [safecc.Rv.State.set]
    split <;> rfl
  · rw [SState.post_read_pma_regions]
    simp only [reduceReadSetX, SState.pre_read_pma_regions]
  · refine ClintStep.same ?_ ?_
    · show (s.set rd v).events = s.events
      rw [events_set]
    · rw [SState.post_clint, SState.setX_clint, SState.pre_clint]

/-- The state an instruction executes in, during a step from `σ`: the
configuration holds, the integer registers agree with `s`, `PC` is still
the instruction's 4-aligned address, `nextPC` the address after it, and
memory and the PMA regions are those of `σ`. -/
structure ExecIn (s : safecc.Rv.State) (σ σ0 : SState) : Prop where
  conf : MConfig σ0
  regs : RegsAgree s σ0
  pc : σ0.read .PC = σ.read .PC
  al : (σ.read .PC).toNat % 4 = 0
  next : σ0.read .nextPC = BitVec.addInt (σ.read .PC) 4
  mem : σ0.mem = σ.mem
  pma : σ0.read .pma_regions = σ.read .pma_regions
  clint : clintOf σ0 = clintOf σ

/-- What executing an instruction must establish for the step to agree
with safecc's state `s'`, reached from `s`: the configuration, the integer
registers, `nextPC` (which the step moves to `PC`), memory, the PMA
regions, and the CLINT's registers after the device events the step added
(`ClintStep`). -/
structure ExecOut (s s' : safecc.Rv.State) (σ τ : SState) : Prop where
  conf : MConfig τ
  regs : RegsAgree s' τ
  next : (τ.read .nextPC).toNat = s'.pc
  mem : ∀ a, (τ.mem a).toNat = (s'.mem a).toNat
  pma : τ.read .pma_regions = σ.read .pma_regions
  clint : ClintStep s s' (clintOf σ) (clintOf τ)

/-- **A step, given what the instruction does.** Suppose safecc decodes
the word at `pc` as `i` and the model as `instr` (`hdec`), and that in a
state the instruction may execute in (`ExecIn`), where safecc's `exec`
gives `s'`, the model's `execute` retires in a state `E σ0` that
agrees with `s'` (`hexec`, `ExecOut`). Then, from states that agree, the
model's `try_step` and safecc's `fstep` reach states that agree, the
model's configuration holds again, and the CLINT's registers are those
before the step after the device events it added (`ClintStep`). -/
theorem try_step_exec {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {i : safecc.Rv.Instr} {reg : PMA_Region}
    (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some i)
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (pbits% (σ.read .PC))) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc)
    (instr : instruction) (E : SState → SState)
    (hdec : ∀ σ0, MConfig σ0 →
      run (ext_decode (σ.readMem (σ.read .PC).toNat 4)) σ0 = .ok (instr, σ0))
    (hexec : ∀ σ0, ExecIn s σ σ0 → safecc.Rv.exec cfg s i = .ok s' →
      run (execute instr) σ0 = .ok (RETIRE_SUCCESS, E σ0) ∧ ExecOut s s' σ (E σ0)) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧ ClintStep s s' (clintOf σ) (clintOf σ') := by
  obtain ⟨hal, hs⟩ := fstep_decoded hX hd hs
  have hlow := decode_low hd
  rw [← hag.word] at hlow
  rw [← hag.pc] at hal hlo
  have hrvc : Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; simp; omega
  have hin : ∀ vm b, ExecIn s σ (σ.pre (σ.read .PC) vm b) := fun vm b =>
    ⟨hc.pre _ vm b, hag.regs.pre _ vm b, rfl, hal, rfl, rfl, rfl, rfl⟩
  obtain ⟨vm, b, hrun⟩ := run_try_step_retire n σ _ reg instr
    (fun vm b => E (σ.pre (σ.read .PC) vm b)) hc rfl hpma hx hal hlo hrvc hdec
    (fun vm b => (hexec _ (hin vm b) hs).1) (fun vm b => (hexec _ (hin vm b) hs).2.conf)
  have ho := (hexec _ (hin vm b) hs).2
  refine ⟨_, hrun, ⟨?_, ?_, ?_⟩, ho.conf.post, ?_, ?_⟩
  · intro j; rw [SState.post_getX]; exact ho.regs j
  · rw [SState.post_read_PC]; exact ho.next
  · intro a; rw [SState.post_mem]; exact ho.mem a
  · rw [SState.post_read_pma_regions]; exact ho.pma
  · rw [SState.post_clint]; exact ho.clint


/-- Writing `nextPC` keeps the configuration. -/
theorem MConfig.write_nextPC {σ : SState} (h : MConfig σ) (v : BitVec XLEN) :
    MConfig (σ.write .nextPC v) :=
  ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif, h.misaM, h.mlpe, h.mprv, h.pmm, h.hartid, h.tvec⟩

/-- Falling through to the next instruction, with the registers and
memory as before. -/
theorem ExecOut.fall {s : safecc.Rv.State} {σ σ0 : SState} (hag : Agree s σ) (hin : ExecIn s σ σ0) :
    ExecOut s { s with pc := safecc.Rv.trunc XLEN (s.pc + 4) } σ σ0 :=
  ⟨hin.conf, hin.regs, by rw [hin.next, addInt_4_toNat, hag.pc], fun a => by rw [hin.mem]; exact hag.mem a,
    hin.pma, .same rfl hin.clint⟩

/-- Jumping to `tgt`. -/
theorem ExecOut.jump {s : safecc.Rv.State} {σ σ0 : SState} (hag : Agree s σ) (hin : ExecIn s σ σ0)
    (tgt : BitVec XLEN) : ExecOut s { s with pc := tgt.toNat } σ (σ0.write .nextPC tgt) :=
  ⟨hin.conf.write_nextPC tgt, hin.regs, rfl, fun a => by rw [← hag.mem a, ← hin.mem]; rfl, hin.pma,
    .same rfl hin.clint⟩

/-- Jumping to `tgt` and writing the address of the next instruction to `rd`. -/
theorem ExecOut.jump_link {s : safecc.Rv.State} {σ σ0 : SState} (hag : Agree s σ)
    (hin : ExecIn s σ σ0) (rd : safecc.Rv.Reg) (tgt : BitVec XLEN) :
    ExecOut s { s.set rd (safecc.Rv.trunc XLEN (s.pc + 4)) with pc := tgt.toNat } σ
      ((σ0.write .nextPC tgt).setX rd.val (σ0.read .nextPC)) := by
  refine ⟨(hin.conf.write_nextPC tgt).setX _ _, ?_, ?_, ?_, ?_, ?_⟩
  rotate_right
  · refine .same ?_ ?_
    · show (s.set rd _).events = s.events
      rw [events_set]
    · rw [SState.setX_clint]; exact hin.clint
  · have h : RegsAgree s (σ0.write .nextPC tgt) := hin.regs
    have hv : (σ0.read .nextPC).toNat = safecc.Rv.trunc XLEN (s.pc + 4) := by
      rw [hin.next, addInt_4_toNat, hag.pc]
    have := h.set rd (σ0.read .nextPC)
    rw [hv] at this
    exact this
  · simp only [reduceReadSetX]; rfl
  · intro a
    rw [mem_setX]
    show (σ0.mem a).toNat = ((s.set rd _).mem a).toNat
    rw [hin.mem, hag.mem]
    simp only [safecc.Rv.State.set]
    split <;> rfl
  · simp only [reduceReadSetX]; exact hin.pma

/-- Falling through to the next instruction after writing `v` to `rd`. -/
theorem ExecOut.fall_set {s : safecc.Rv.State} {σ σ0 : SState} (hag : Agree s σ) (hin : ExecIn s σ σ0)
    (rd : safecc.Rv.Reg) (v : BitVec XLEN) :
    ExecOut s { s.set rd v.toNat with pc := safecc.Rv.trunc XLEN (s.pc + 4) } σ (σ0.setX rd.val v) := by
  refine ⟨hin.conf.setX _ _, hin.regs.set rd v, ?_, ?_, ?_, ?_⟩
  rotate_right
  · refine .same ?_ ?_
    · show (s.set rd _).events = s.events
      rw [events_set]
    · rw [SState.setX_clint]; exact hin.clint
  · simp only [reduceReadSetX]; rw [hin.next, addInt_4_toNat, hag.pc]
  · intro a
    rw [mem_setX]
    show (σ0.mem a).toNat = ((s.set rd _).mem a).toNat
    rw [hin.mem, hag.mem]
    simp only [safecc.Rv.State.set]
    split <;> rfl
  · simp only [reduceReadSetX]; exact hin.pma

/-- The model's memory, read as a word, is safecc's bytes as a number. -/
theorem readMem_toNat {s : safecc.Rv.State} {σ : SState} (h : ∀ a, (σ.mem a).toNat = (s.mem a).toNat)
    (a n : Nat) : (σ.readMem a n).toNat = safecc.C.Mem.leValue (s.read a n) := by
  simp only [SState.readMem, BitVec.toNat_ofNat]
  have := memValue_lt σ.mem a n
  rw [show 2 ^ (8 * n) = 256 ^ n by rw [Nat.pow_mul]]
  rw [Nat.mod_eq_of_lt this, memValue_eq_leValue _ s h]

/-- Byte `i` of the little-endian bytes of `v`. -/
theorem leBytes_getD (n v i : Nat) (h : i < n) :
    ((safecc.C.Mem.leBytes n v).getD i 0).toNat = v / 256 ^ i % 256 := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [safecc.C.Mem.leBytes]
    | succ i =>
      simp only [safecc.C.Mem.leBytes, List.getD_cons_succ]
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Writing memory keeps the configuration. -/
theorem MConfig.writeMem {σ : SState} (h : MConfig σ) (a n : Nat) (v : BitVec (8 * n)) :
    MConfig (σ.writeMem a n v) :=
  ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif, h.misaM, h.mlpe, h.mprv, h.pmm, h.hartid, h.tvec⟩

/-- Falling through to the next instruction after writing the bytes of
`w` at `a`. -/
theorem ExecOut.store {s : safecc.Rv.State} {σ σ0 : SState} (hag : Agree s σ) (hin : ExecIn s σ σ0)
    (a n : Nat) (w : BitVec (8 * n)) :
    ExecOut s { s.write a (safecc.C.Mem.leBytes n w.toNat) with pc := safecc.Rv.trunc XLEN (s.pc + 4) } σ
      (σ0.writeMem a n w) := by
  refine ⟨hin.conf.writeMem _ _ _, fun i => hin.regs i, ?_, ?_, hin.pma, .same rfl hin.clint⟩
  · show (σ0.read .nextPC).toNat = _
    rw [hin.next, addInt_4_toNat, hag.pc]
  · intro x
    show (if a ≤ x ∧ x < a + n then BitVec.ofNat 8 (w.toNat / 256 ^ (x - a)) else σ0.mem x).toNat =
      (if a ≤ x ∧ x < a + (safecc.C.Mem.leBytes n w.toNat).length then
        (safecc.C.Mem.leBytes n w.toNat).getD (x - a) 0 else s.mem x).toNat
    rw [safecc.C.Mem.leBytes_length]
    split
    · rw [leBytes_getD _ _ _ (by omega), BitVec.toNat_ofNat]
    · rw [hin.mem]; exact hag.mem x

end SailBridge
