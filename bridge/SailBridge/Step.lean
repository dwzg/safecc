-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Fetch
import SailBridge.OpImm
import SailBridge.Frame
import safecc.Rv.Fetch

/-!
# A whole step

The Sail model's step function `try_step`, for an instruction that
retires, in the configuration safecc's programs run in (`MConfig`): one
active hart in machine mode, interrupts disabled (`mie` zero), all
triggers disabled, no landing pad expected, no PMP entries and no HTIF.
Around fetching, decoding and executing the instruction, `try_step`
updates `mip`, decides whether to count the instruction (`minstret`),
looks for pending triggers and interrupts, moves the program counter, and
updates the triggers; with the configuration above none of this changes
the registers safecc models, nor the configuration.

This module is independent of the instruction:
- `run_hart_active_retire`: the step's core, `run_hart_active`, given
  what the decoder and `execute` do;
- `run_try_step_retire`: the whole step. The instruction executes in the
  state `σ.pre pc v b` and the step ends in the state `SState.post` of
  the result;
- `Agree`: a safecc state and a model state agree (integer registers,
  program counter, memory); `fstep_decoded`, `readMem_toNat_4` and
  `addInt_4_toNat` relate safecc's `fstep` to the model's fetch and
  program counter.

Each instruction then needs its decoder and `execute` lemmas only; see
`SailBridge.OpImmStep`.
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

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

/-- With `mie` zero, no interrupt is pending (Privileged ISA, "Machine
Interrupt (`mip` and `mie`) Registers"). -/
theorem run_dispatchInterrupt (p : Privilege) (σ : SState) (hmie : σ.read .mie = 0) :
    run (dispatchInterrupt p) σ = .ok (none, σ) := by
  sail_eval [dispatchInterrupt, getPendingSet, hmie]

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
machine mode, interrupts disabled, no triggers, no landing pad expected,
no PMP entries and no HTIF. -/
structure MConfig (σ : SState) : Prop where
  priv : σ.read .cur_privilege = .Machine
  hart : σ.read .hart_state = .HART_ACTIVE ()
  mie : σ.read .mie = 0
  triggers : TriggersOff (σ.read .triggers)
  wti : σ.read .written_trigger_index = none
  elp : σ.read .elp = 0#1
  pmp : σ.read .pmpcfg_n = Vector.replicate 64 0
  htif : σ.read .htif_tohost_base = none

/-- The core of the step, `run_hart_active`, for an instruction that
retires: no trigger or interrupt is pending, the word at `pc` is fetched
and decoded (`hdec`), `nextPC` is set to `pc + 4`, and the instruction is
executed (`hexec`). -/
theorem run_hart_active_retire (n : Nat) (σ σ2 : SState) (pc : BitVec 64) (reg : PMA_Region)
    (instr : instruction) (hc : MConfig σ) (hpc : σ.read .PC = pc)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr pc) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hrvc : Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 1 0 = 3#2)
    (hdec : run (ext_decode (σ.readMem pc.toNat 4)) σ = .ok (instr, σ))
    (hexec : run (execute instr) (σ.write .nextPC (BitVec.addInt pc 4)) = .ok (RETIRE_SUCCESS, σ2)) :
    ∃ info, run (run_hart_active n) σ = .ok (.Step_Execute (.Retire_Success (), info), σ2) := by
  obtain ⟨hp, -, hmie, ht, -, help, hpmp, hhtif⟩ := hc
  obtain ⟨b, hb⟩ := run_prevent_reentrance_M σ
  sail_eval [run_hart_active, hp, run_find_pending_trigger _ σ ht, run_dispatchInterrupt _ σ hmie,
    run_match_mem_trigger_before _ _ _ σ ht, inVirtualPrivilege, privLevel_is_virtual, hpc, hb,
    run_fetch pc σ reg hpc hp hpmp hpma hx hal hlo hhtif hrvc, ext_fetch_hook,
    hdec, get_config_print_instr, run_lpad σ help]
  sail_eval [hexec, RETIRE_SUCCESS]
  exact ⟨_, rfl⟩

namespace SState

/-- The state in which the model executes the instruction at `pc`:
`try_step` has updated `mip` (to some `v`), decided whether to count the
instruction (some `b`), and set `nextPC` to `pc + 4`. -/
def pre (σ : SState) (pc : BitVec 64) (v : RegisterType .mip) (b : Bool) : SState :=
  ((σ.write .mip v).write .minstret_increment b).write .nextPC (BitVec.addInt pc 4)

/-- The state `try_step` leaves after executing an instruction that
retires: `nextPC` becomes `PC`, `minstret` counts the instruction if
`minstret_increment` is set, and `written_event_index` is cleared. -/
def post (σ : SState) : SState :=
  (if σ.read .minstret_increment = true then
      (σ.write .PC (σ.read .nextPC)).write .minstret (BitVec.addInt (σ.read .minstret) 1)
    else σ.write .PC (σ.read .nextPC)).write .written_event_index none

theorem pre_getX (σ : SState) (pc : BitVec 64) (v : RegisterType .mip) (b : Bool) (i : Nat) :
    (σ.pre pc v b).getX i = σ.getX i := rfl

theorem pre_mem (σ : SState) (pc : BitVec 64) (v : RegisterType .mip) (b : Bool) :
    (σ.pre pc v b).mem = σ.mem := rfl

theorem pre_read_nextPC (σ : SState) (pc : BitVec 64) (v : RegisterType .mip) (b : Bool) :
    (σ.pre pc v b).read .nextPC = BitVec.addInt pc 4 := rfl

theorem pre_read_pma_regions (σ : SState) (pc : BitVec 64) (v : RegisterType .mip) (b : Bool) :
    (σ.pre pc v b).read .pma_regions = σ.read .pma_regions := rfl

theorem post_read_PC (σ : SState) : σ.post.read .PC = σ.read .nextPC := by
  unfold post; split <;> rfl

theorem post_read_pma_regions (σ : SState) : σ.post.read .pma_regions = σ.read .pma_regions := by
  unfold post; split <;> rfl

theorem post_getX (σ : SState) (i : Nat) : σ.post.getX i = σ.getX i := by
  unfold post; split <;> rfl

theorem post_mem (σ : SState) : σ.post.mem = σ.mem := by
  unfold post; split <;> rfl

end SState

theorem MConfig.pre {σ : SState} (h : MConfig σ) (pc : BitVec 64) (v : RegisterType .mip) (b : Bool) :
    MConfig (σ.pre pc v b) :=
  ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif⟩

theorem MConfig.post {σ : SState} (h : MConfig σ) : MConfig σ.post := by
  unfold SState.post
  split <;> exact ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif⟩

theorem MConfig.setX {σ : SState} (h : MConfig σ) (i : Nat) (v : BitVec 64) : MConfig (σ.setX i v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [reduceReadSetX] <;> assumption

/-- **The whole step, for an instruction that retires.** In the
configuration `MConfig`, if the word at `pc` decodes to `instr` (`hdec`)
and `instr` executes from the state `σ.pre pc v b` to `E v b` (`hexec`),
keeping the configuration (`hE`), then `try_step` returns `false` (the
hart is not waiting) in the state `(E v b).post`, for some `v` and `b`. -/
theorem run_try_step_retire (n : Nat) (σ : SState) (pc : BitVec 64) (reg : PMA_Region)
    (instr : instruction) (E : RegisterType .mip → Bool → SState)
    (hc : MConfig σ) (hpc : σ.read .PC = pc)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr pc) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hrvc : Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 1 0 = 3#2)
    (hdec : ∀ σ0, run (ext_decode (σ.readMem pc.toNat 4)) σ0 = .ok (instr, σ0))
    (hexec : ∀ v b, run (execute instr) (σ.pre pc v b) = .ok (RETIRE_SUCCESS, E v b))
    (hE : ∀ v b, MConfig (E v b)) :
    ∃ v b, run (try_step n false) σ = .ok (false, (E v b).post) := by
  obtain ⟨_, vmip, hmip⟩ := fr_update_mip.single (fun _ _ => rfl) σ
  obtain ⟨bm, hbm⟩ := (show ReadOnly (should_inc_minstret .Machine) by read_only).run_eq (σ.write .mip vmip)
  obtain ⟨info, hinfo⟩ := run_hart_active_retire n ((σ.write .mip vmip).write .minstret_increment bm) (E vmip bm)
    pc reg instr
    ⟨hc.priv, hc.hart, hc.mie, hc.triggers, hc.wti, hc.elp, hc.pmp, hc.htif⟩ hpc hpma hx hal hlo hrvc (hdec _)
    (hexec vmip bm)
  obtain ⟨-, hhart2, -, ht2, hwt2, -, -, -⟩ := hE vmip bm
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

/-- A safecc state (at `XLEN` 64) and a model state agree: the integer
registers, the program counter and the memory. -/
structure Agree (s : safecc.Rv.State) (σ : SState) : Prop where
  regs : RegsAgree s σ
  pc : (σ.read .PC).toNat = s.pc
  mem : ∀ a, (σ.mem a).toNat = (s.mem a).toNat

/-- The integer registers still agree in the state the instruction
executes in. -/
theorem RegsAgree.pre {s : safecc.Rv.State} {σ : SState} (h : RegsAgree s σ) (pc : BitVec 64)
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

/-- The model's next program counter is safecc's. -/
theorem addInt_4_toNat (pc : BitVec 64) :
    (BitVec.addInt pc 4).toNat = safecc.Rv.trunc 64 (pc.toNat + 4) := by
  simp only [BitVec.addInt, BitVec.toNat_add, safecc.Rv.trunc]
  have := pc.isLt
  rw [show (BitVec.ofInt 64 4).toNat = 4 from rfl]
  omega

/-- safecc's `fstep`, on a word it decodes as `i`, executes `i` at an
aligned program counter. -/
theorem fstep_decoded {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) {s s' : safecc.Rv.State}
    {i : safecc.Rv.Instr}
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some i)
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

end SailBridge
