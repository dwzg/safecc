-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Fetch
import SailBridge.OpImm
import SailBridge.Frame
import safecc.Rv.Fetch

/-!
# A whole step: `addi`

The Sail model's step function `try_step`, on a word safecc decodes as
`addi`, in the configuration safecc's programs run in (`MConfig`): one
active hart in machine mode, interrupts disabled (`mie` zero), all
triggers disabled, no landing pad expected, no PMP entries and no HTIF.
Around fetching, decoding and executing the instruction, `try_step`
updates `mip`, decides whether to count the instruction (`minstret`),
looks for pending triggers and interrupts, moves the program counter, and
updates the triggers; with the configuration above none of this changes
the registers safecc models, nor the configuration.

- `run_hart_active_addi`: the step's core, `run_hart_active`;
- `run_try_step_addi`: the whole step, on the model's state;
- `try_step_addi`: the whole step agrees with safecc's `fstep`: from
  states that agree (`Agree`: integer registers, program counter and
  memory), both machines reach states that agree, and the model's
  configuration holds again, so the next step can follow.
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

/-- The core of the step, `run_hart_active`, on a word with the `OP-IMM`
opcode and `funct3` 0: no trigger or interrupt is pending, the word is
fetched, decoded as `ADDI` and executed; `nextPC` is `PC + 4`. -/
theorem run_hart_active_addi (n : Nat) (σ : SState) (pc : BitVec 64) (reg : PMA_Region)
    (hpc : σ.read .PC = pc)
    (hp : σ.read .cur_privilege = .Machine)
    (hmie : σ.read .mie = 0)
    (ht : TriggersOff (σ.read .triggers))
    (help : σ.read .elp = 0#1)
    (hpmp : σ.read .pmpcfg_n = Vector.replicate 64 0)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr pc) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hhtif : σ.read .htif_tohost_base = none)
    (hop : (σ.readMem pc.toNat 4).toNat % 128 = 19)
    (hf3 : (σ.readMem pc.toNat 4).toNat / 4096 % 8 = 0) :
    ∃ info, run (run_hart_active n) σ = .ok (.Step_Execute (.Retire_Success (), info),
      (σ.write .nextPC (BitVec.addInt pc 4)).setX
        (Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 11 7).toNat
        (σ.getX (Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 19 15).toNat +
          (Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 31 20).signExtend 64)) := by
  have hrvc : Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 1 0 = 3#2 := by
    apply BitVec.eq_of_toNat_eq; rw [sail_extract_toNat]; simp; omega
  obtain ⟨b, hb⟩ := run_prevent_reentrance_M σ
  sail_eval [run_hart_active, hp, run_find_pending_trigger _ σ ht, run_dispatchInterrupt _ σ hmie,
    run_match_mem_trigger_before _ _ _ σ ht, inVirtualPrivilege, privLevel_is_virtual, hpc, hb,
    run_fetch pc σ reg hpc hp hpmp hpma hx hal hlo hhtif hrvc, ext_fetch_hook,
    run_decode_addi _ σ hop hf3, get_config_print_instr, run_lpad σ help, is_lpad_instruction]
  sail_eval [run_execute_addi, RETIRE_SUCCESS]
  exact ⟨_, rfl⟩

/-- The machine configuration the pilot runs under: a single active hart in
machine mode, interrupts disabled, no triggers, no landing pad expected, PMP
off and no HTIF. -/
structure MConfig (σ : SState) : Prop where
  priv : σ.read .cur_privilege = .Machine
  hart : σ.read .hart_state = .HART_ACTIVE ()
  mie : σ.read .mie = 0
  triggers : TriggersOff (σ.read .triggers)
  wti : σ.read .written_trigger_index = none
  elp : σ.read .elp = 0#1
  pmp : σ.read .pmpcfg_n = Vector.replicate 64 0
  htif : σ.read .htif_tohost_base = none

/-- The whole step on such a word: `try_step` returns `false` (the hart
is not waiting), writes the integer register and `PC + 4`, leaves the
memory and the PMA regions alone, and keeps the configuration. -/
theorem run_try_step_addi (n : Nat) (σ : SState) (pc : BitVec 64) (reg : PMA_Region)
    (hc : MConfig σ) (hpc : σ.read .PC = pc)
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr pc) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hal : pc.toNat % 4 = 0)
    (hlo : 201326624 ≤ pc.toNat)
    (hop : (σ.readMem pc.toNat 4).toNat % 128 = 19)
    (hf3 : (σ.readMem pc.toNat 4).toNat / 4096 % 8 = 0) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ MConfig σ' ∧
      σ'.read .PC = BitVec.addInt pc 4 ∧
      σ'.read .pma_regions = σ.read .pma_regions ∧
      σ'.mem = σ.mem ∧
      ∀ i, σ'.getX i = (σ.setX (Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 11 7).toNat
        (σ.getX (Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 19 15).toNat +
          (Sail.BitVec.extractLsb (σ.readMem pc.toNat 4) 31 20).signExtend 64)).getX i := by
  obtain ⟨hp, hhart, hmie, ht, hwt, help, hpmp, hhtif⟩ := hc
  obtain ⟨_, vmip, hmip⟩ := fr_update_mip.single (fun _ _ => rfl) σ
  obtain ⟨bm, hbm⟩ := (show ReadOnly (should_inc_minstret .Machine) by read_only).run_eq (σ.write .mip vmip)
  obtain ⟨info, hinfo⟩ := run_hart_active_addi n ((σ.write .mip vmip).write .minstret_increment bm) pc reg
    hpc hp hmie ht help hpmp hpma hx hal hlo hhtif hop hf3
  sail_eval [try_step, ext_pre_step_hook, hmip, reduceReadWrite, reduceReadSetX, hp, hbm, hhart, hinfo,
    hart_is_active, PreSail.sail_assert, run_match_icount, ht, run_tick_pc, reduceReadMemWrite, reduceGetXWrite,
    readMem_setX, dispatch_events, clear_written_event_index]
  cases bm <;> sail_eval [run_ite, reduceReadWrite, reduceReadSetX]
  all_goals
    rw [run_update_triggers]
    rotate_left
    · simp only [reduceReadWrite, reduceReadSetX, ht]
    · simp only [reduceReadWrite, reduceReadSetX, hwt]
    refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [reduceReadWrite, reduceReadSetX, reduceGetXWrite, reduceMemWrite, getX_setX, mem_setX, hp, hhart, hmie, ht, hwt,
        help, hpmp, hhtif, implies_true]

/-- A safecc state (at `XLEN` 64) and a model state agree: the integer
registers, the program counter and the memory. -/
structure Agree (s : safecc.Rv.State) (σ : SState) : Prop where
  regs : RegsAgree s σ
  pc : (σ.read .PC).toNat = s.pc
  mem : ∀ a, (σ.mem a).toNat = (s.mem a).toNat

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

/-- What safecc's `fstep` does with a word it decodes as `addi`. -/
theorem fstep_addi {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) {s s' : safecc.Rv.State}
    {rd rs1 : safecc.Rv.Reg} {imm : Int}
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.opimm .addi rd rs1 imm))
    (hs : safecc.Rv.fstep cfg s = .ok s') :
    s.pc % 4 = 0 ∧
      s' = { s.set rd (safecc.Rv.IOp.eval 64 .addi (s.get rs1) imm) with pc := safecc.Rv.trunc 64 (s.pc + 4) } := by
  unfold safecc.Rv.fstep at hs
  rw [hX, hd] at hs
  split at hs
  · rename_i h
    refine ⟨h.1, ?_⟩
    simp only [safecc.Rv.exec, hX] at hs
    split at hs
    · simp only [Except.ok.injEq] at hs
      exact hs.symm
    · cases hs
  · cases hs

/-- **The step agrees.** On a word safecc decodes as `addi`, from states
that agree, the model's `try_step` and safecc's `fstep` reach states that
agree, and the model's configuration holds again. The code is in
executable memory (`hpma`, `hx`) above the model's devices (`hlo`; below
are the CLINT and the signature device). -/
theorem try_step_addi {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (n : Nat)
    {s s' : safecc.Rv.State} {σ : SState} {rd rs1 : safecc.Rv.Reg} {imm : Int} {reg : PMA_Region}
    (hag : Agree s σ) (hc : MConfig σ)
    (hd : safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some (.opimm .addi rd rs1 imm))
    (hs : safecc.Rv.fstep cfg s = .ok s')
    (hpma : matching_pma_region (σ.read .pma_regions) (.Physaddr (σ.read .PC)) 4 = some reg)
    (hx : reg.attributes.executable = true)
    (hlo : 201326624 ≤ s.pc) :
    ∃ σ', run (try_step n false) σ = .ok (false, σ') ∧ Agree s' σ' ∧ MConfig σ' ∧
      σ'.read .pma_regions = σ.read .pma_regions := by
  obtain ⟨hal, rfl⟩ := fstep_addi hX hd hs
  have hw := readMem_toNat_4 hag.mem (σ.read .PC).toNat
  rw [hag.pc] at hw
  rw [← hw] at hd
  obtain ⟨hop, hf3, hrd, hrs1, himm⟩ := decode_addi hd
  rw [← hag.pc] at hal hlo hop hf3 hrd hrs1 himm
  obtain ⟨σ', hrun, hc', hpc', hpma', hmem', hx'⟩ :=
    run_try_step_addi n σ _ reg hc rfl hpma hx hal hlo hop hf3
  refine ⟨σ', hrun, ⟨?_, ?_, ?_⟩, hc', hpma'⟩
  · intro i
    have := addi_agrees hag.regs rd rs1 (Sail.BitVec.extractLsb (σ.readMem (σ.read .PC).toNat 4) 31 20)
    rw [himm] at this
    rw [hx', hrd, hrs1]
    exact this i
  · rw [hpc', addInt_4_toNat, hag.pc]
  · intro a
    rw [hmem', hag.mem]
    simp only [safecc.Rv.State.set]
    split <;> rfl

end SailBridge
