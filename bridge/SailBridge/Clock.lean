-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Compiled
import safecc.Compiler.Input

/-!
# The clock

The model's `loop` does more between two steps than `sailRun`: every
`plat_insns_per_tick` iterations it calls `tick_clock`, which adds one to
the CLINT's `mtime` (and to `mcycle`, if that counts). A program that
waits on `mtime` sees it advance only with these ticks.

In safecc's machine a device read returns the value of the platform's
input, a function of the device events so far. A clock is not such a
function: two reads of `mtime` with the same events before them differ
when a tick lies between them. The bridge therefore runs the machine with
an input for each step (`safecc.Rv.trun`), which at step `k` returns what
the model's CLINT holds after `k` iterations of the loop (`clockInput`).
safecc's theorem `safecc.Rv.frun_limit` turns that run into a run under
one input, for every number of steps, and the compiler's theorem holds
for every input
(`toRv_start_timed`): the C program is assumed safe whatever its devices
return.

- `run_try_step_wait`: `loop` calls `try_step` with `exit_wait` set, which
  matters for a waiting hart only.
- `run_tick_clock`: `tick_clock` runs, to the state `SState.tick`, which
  agrees with the same machine state in the same configuration
  (`Agree.tick`, `MConfig.tick`); `mtime` is one more
  (`SState.tick_clint`).
- `sailLoop`: the body of the model's `loop`, iterated at most `n` times
  and until `PC` is the halt address. What it leaves out of `loop` is
  outside the bridge's state or off in `MConfig`: the test of `htif_done`
  (HTIF is off), `cycle_count ()` and the printing.
- `trun_agree`: the machine's run with the clock's input and the model's
  loop end in states that agree.
- `compiled_reset_clock`, `compiled_elf_clock`: a compiled program, from
  the model's reset, with the clock ticking.

With `mstatus.MIE` clear (`MConfig`) the timer interrupt that the tick
may make pending in `mip` is not taken.

The input is one for the whole run: a program that does not halt runs on
the model, with its clock, as one execution of the C program does.
-/

set_option autoImplicit false

namespace SailBridge

open_model

/-- In the configuration `MConfig` the hart is active, so the argument of
`try_step` that lets a waiting hart go on does not matter. -/
theorem run_try_step_wait (n : Nat) (σ : SState) (hc : MConfig σ) (w : Bool) :
    run (try_step n w) σ = run (try_step n false) σ := by
  obtain ⟨_, vmip, hmip⟩ := fr_update_mip.single (fun _ _ => rfl) σ
  obtain ⟨bm, hbm⟩ := (show ReadOnly (should_inc_minstret .Machine) by read_only).run_eq (σ.write .mip vmip)
  sail_eval [try_step, ext_pre_step_hook, hmip, reduceReadWrite, hc.priv, hbm, hc.hart]

/-- The model's state after a tick of the clock: `mtime` is one more, and
so is `mcycle` if it counts (`b`). -/
def SState.tick (σ : SState) (b : Bool) : SState :=
  (if b then σ.write .mcycle (BitVec.addInt (σ.read .mcycle) 1) else σ).write .mtime
    (BitVec.addInt (σ.read .mtime) 1)

/-- The model's `tick_clock`. -/
theorem run_tick_clock (σ : SState) : ∃ b, run (tick_clock ()) σ = .ok ((), σ.tick b) := by
  obtain ⟨b, hb⟩ := (show ReadOnly (should_inc_mcycle (σ.read .cur_privilege)) by read_only).run_eq σ
  refine ⟨b, ?_⟩
  sail_eval [tick_clock, clint_tick_clock, hb]
  cases b <;> sail_eval [SState.tick, reduceReadWrite] <;> rfl

namespace SState

theorem tick_getX (σ : SState) (b : Bool) (i : Nat) : (σ.tick b).getX i = σ.getX i := by
  unfold tick; split <;> rfl

theorem tick_mem (σ : SState) (b : Bool) : (σ.tick b).mem = σ.mem := by
  unfold tick; split <;> rfl

theorem tick_PC (σ : SState) (b : Bool) : (σ.tick b).read .PC = σ.read .PC := by
  unfold tick; split <;> rfl

theorem tick_pma (σ : SState) (b : Bool) : (σ.tick b).read .pma_regions = σ.read .pma_regions := by
  unfold tick; split <;> rfl

/-- A tick adds one to the CLINT's `mtime` and leaves its other registers
alone. -/
theorem tick_clint (σ : SState) (b : Bool) :
    clintOf (σ.tick b) = { clintOf σ with mtime := BitVec.addInt (clintOf σ).mtime 1 } := by
  unfold tick; split <;> rfl

end SState

theorem ClintWrites.tick {c0 : Clint} {evs : List safecc.C.Event} {σ : SState}
    (h : ClintWrites c0 evs (clintOf σ)) (b : Bool) : ClintWrites c0 evs (clintOf (σ.tick b)) := by
  rw [SState.tick_clint]; exact ⟨h.msip, h.mtimecmp⟩

theorem MConfig.tick {σ : SState} (h : MConfig σ) (b : Bool) : MConfig (σ.tick b) := by
  unfold SState.tick
  split <;> exact ⟨h.priv, h.hart, h.mie, h.triggers, h.wti, h.elp, h.pmp, h.htif, h.misaM, h.mlpe, h.mprv, h.pmm, h.hartid, h.tvec⟩

theorem Agree.tick {s : safecc.Rv.State} {σ : SState} (h : Agree s σ) (b : Bool) : Agree s (σ.tick b) :=
  ⟨fun i => by rw [SState.tick_getX]; exact h.regs i, by rw [SState.tick_PC]; exact h.pc,
    fun a => by rw [SState.tick_mem]; exact h.mem a⟩

/-! ## The model's loop -/

/-- One iteration of the model's `loop`: a step (`try_step`, with the
step number `no`, which goes up when the step returns `true`), and then,
every `plat_insns_per_tick` iterations (which `i` counts), a tick of the
clock. The result is the new count, the new step number and the state. -/
noncomputable def sailIter (i no : Nat) (σ : SState) : Except Stop (Nat × Nat × SState) :=
  match run (try_step no true) σ with
  | .ok (w, σ1) =>
    if i + 1 = plat_insns_per_tick then
      match run (tick_clock ()) σ1 with
      | .ok (_, σ2) => .ok (0, if w then no + 1 else no, σ2)
      | .error e => .error e
    else .ok (i + 1, if w then no + 1 else no, σ1)
  | .error e => .error e

/-- The model's `loop`, for at most `n` iterations, stopping when `PC` is
`halt`. -/
noncomputable def sailLoop (halt : Nat) : Nat → Nat → Nat → SState → Except Stop SState
  | 0, _, _, σ => .ok σ
  | n + 1, i, no, σ => if (σ.read .PC).toNat = halt then .ok σ else
    match sailIter i no σ with
    | .ok (i', no', σ') => sailLoop halt n i' no' σ'
    | .error e => .error e

/-- The loop's count, step number and state after `k` iterations from
`(i, no, σ)`, if every iteration returns. -/
noncomputable def sailAt (i no : Nat) (σ : SState) : Nat → Option (Nat × Nat × SState)
  | 0 => some (i, no, σ)
  | k + 1 =>
    match sailAt i no σ k with
    | some (i', no', σ') => (sailIter i' no' σ').toOption
    | none => none

/-- **The clock as an input.** The input of safecc's platform at each step
of the machine: a device read in step `k` returns the value of the CLINT's
register in the model's state after `k` iterations of its loop. -/
noncomputable def clockInput (i no : Nat) (σ : SState) : Nat → safecc.Rv.Input :=
  fun k _ a n =>
    match sailAt i no σ k with
    | some (_, _, σ') => ((clintOf σ').read a n : Nat)
    | none => 0

/-- **A run with the clock agrees.** From states that agree, in the
configuration `MConfig`, with the code where the model can fetch it
(`CodeOk`) and safecc's memory and device the model's (`MemOk`): if
safecc's machine, whose device reads return the registers of the model's
CLINT at the same step (`clockInput`), reaches `s'` in at most `n` steps,
then the model's loop, with its clock ticking, reaches in as many
iterations a state that agrees with `s'`. The device events of the run
leave the CLINT as the model has it, but for its clock (`ClintWrites`). -/
theorem trun_agree {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (R : List PMA_Region)
    (hcode : CodeOk cfg R) (hmem : MemOk cfg R) (i0 no0 : Nat) (σ0 : SState) (n : Nat) :
    ∀ {k i no : Nat} {s s' : safecc.Rv.State} {σ : SState},
      sailAt i0 no0 σ0 k = some (i, no, σ) → Agree s σ → MConfig σ → σ.read .pma_regions = R →
      safecc.Rv.trun cfg (clockInput i0 no0 σ0) k n s = .ok s' →
      ∃ σ', sailLoop cfg.halt n i no σ = .ok σ' ∧ Agree s' σ' ∧ MConfig σ' ∧
        σ'.read .pma_regions = R ∧
        ∃ es, s'.events = es ++ s.events ∧ ClintWrites (clintOf σ) es.reverse (clintOf σ') := by
  induction n with
  | zero =>
    intro k i no s s' σ _ hag hc hR hrun
    simp only [safecc.Rv.trun, Except.ok.injEq] at hrun
    subst hrun
    exact ⟨σ, rfl, hag, hc, hR, [], rfl, .refl _⟩
  | succ n ih =>
    intro k i no s s' σ hat hag hc hR hrun
    simp only [safecc.Rv.trun] at hrun
    simp only [sailLoop, hag.pc]
    split at hrun
    · rename_i hh
      simp only [Except.ok.injEq] at hrun
      subst hrun
      exact ⟨σ, by simp [hh], hag, hc, hR, [], rfl, .refl _⟩
    · rename_i hh
      split at hrun
      · rename_i s1 hs
        have hX' : (cfg.withInput (clockInput i0 no0 σ0 k)).xlen = XLEN := hX
        have hpc : σ.read .PC = BitVec.ofNat XLEN s.pc := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, hag.pc, Nat.mod_eq_of_lt]
          rw [← hag.pc]; exact (σ.read .PC).isLt
        have hfetch : s.pc % 4 = 0 ∧ cfg.rom s.pc = true := by
          unfold safecc.Rv.fstep at hs
          split at hs
          · assumption
          · cases hs
        obtain ⟨hlo, reg, hpma, hx⟩ := hcode s.pc hfetch.1 hfetch.2
        have hdec : ∃ j, safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some j := by
          unfold safecc.Rv.fstep at hs
          rw [hX'] at hs
          split at hs
          · split at hs
            · exact ⟨_, by assumption⟩
            · cases hs
          · cases hs
        obtain ⟨j, hd⟩ := hdec
        have hdata : DataOk (clintOf σ) (cfg.withInput (clockInput i0 no0 σ0 k)) R s j :=
          DataOk.of_memOk hX' hmem (fun a m _ hacc => by
            have hlt := (clintOf σ).read_lt hacc
            have e : ∀ evs, (cfg.withInput (clockInput i0 no0 σ0 k)).platform.input evs a m =
                ((clintOf σ).read a m : Nat) := fun evs => by
              show clockInput i0 no0 σ0 k evs a m = _
              simp only [clockInput, hat]
            simp only [safecc.C.Interp.deviceBits, e]
            have hp : ((2 : Int) ^ (8 * m)) = ((2 ^ (8 * m) : Nat) : Int) := by simp
            rw [hp, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)]
            rfl) (exec_of_fstep hX' hd hs)
        obtain ⟨σ1, hstep, hag1, hc1, hR1, es1, he1, hcl1⟩ := try_step_agree hX' no hag hc hd hs
          (by rw [hR, hpc]; exact hpma) hx hlo (by rw [hR]; exact hdata)
        have hw1 : ClintWrites (clintOf σ) es1.reverse (clintOf σ1) := by
          rw [hcl1]; exact ⟨rfl, rfl⟩
        rw [← run_try_step_wait no σ hc true] at hstep
        by_cases hi : i + 1 = plat_insns_per_tick
        · obtain ⟨b, hb⟩ := run_tick_clock σ1
          have hat' : sailAt i0 no0 σ0 (k + 1) = some (0, no, σ1.tick b) := by
            simp [sailAt, hat, sailIter, hstep, hi, hb, Except.toOption]
          obtain ⟨σ', hrun', hag', hc', hR', es2, he2, hw2⟩ := ih hat' (hag1.tick b) (hc1.tick b)
            ((SState.tick_pma σ1 b).trans (hR1.trans hR)) hrun
          refine ⟨σ', ?_, hag', hc', hR', es2 ++ es1, by rw [he2, he1, List.append_assoc], by
            rw [List.reverse_append]; exact (hw1.tick b).trans hw2⟩
          simp only [hh, ↓reduceIte, sailIter, hstep, hi, hb, Bool.false_eq_true]
          exact hrun'
        · have hat' : sailAt i0 no0 σ0 (k + 1) = some (i + 1, no, σ1) := by
            simp [sailAt, hat, sailIter, hstep, hi, Except.toOption]
          obtain ⟨σ', hrun', hag', hc', hR', es2, he2, hw2⟩ := ih hat' hag1 hc1 (hR1.trans hR) hrun
          refine ⟨σ', ?_, hag', hc', hR', es2 ++ es1, by rw [he2, he1, List.append_assoc], by
            rw [List.reverse_append]; exact hw1.trans hw2⟩
          simp only [hh, ↓reduceIte, sailIter, hstep, hi, Bool.false_eq_true]
          exact hrun'
      · cases hrun

/-! ## Compiled programs -/

open safecc safecc.C safecc.C.Interp safecc.Compiler safecc.Compiler.Pipeline

/-- **A compiled program runs on the Sail model from reset, with the
model's clock ticking.** Under the assumptions of `compiled_reset_agree`,
with the C program safe for every input of the platform (a clock is not a
function of the program's device accesses), and the platform's devices
none or the CLINT (`DevicesAt`): there is an input `I` of the platform
such that
- for every `n`, safecc's machine with the input `I`, started at the
  start-up code with the model's registers and memory, takes `n` steps
  (or halts earlier, at `H`) without a fault, and its device reads return
  what the model's CLINT holds at the same step (it is the run `trun`
  with `clockInput`);
- for every `n`, the model, reset and then run by its loop (`sailLoop`:
  `try_step` and, every `plat_insns_per_tick` iterations, `tick_clock`)
  for as many iterations, reaches a state that agrees with the machine's,
  in the configuration `MConfig` and with the PMA regions it started with,
  and whose CLINT the machine's device events leave from the one before the
  reset, but for its clock (`ClintWrites`);
- the machine with the input `I` behaves as the C program with the input
  `I` (the conclusions of `toRv_start_correct`).
With `τ`, safecc's machine is the one that faults on misaligned loads and
stores (`Rv.Config.aligned`), for a layout at multiples of 16; else it
performs them, and the model's memory has to permit them. -/
theorem compiled_reset_clock {t : Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {τ : Bool} {lo hi E H : Nat} {is : List safecc.Rv.Instr} {σ : SState}
    (ht : t ∈ Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : ∀ I, (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m))
    -- the target of this width; no devices, or the CLINT
    (hxl : t.xlen = XLEN) (hdevs : DevicesAt pf (σ.read .pma_regions))
    -- the start-up code, in main memory of the model
    (his : is = Emit.startOf t m' top FB p'.addr) (hlen : 4 * is.length ≤ H)
    (hval : ∀ i ∈ is, i.valid t.xlen = true)
    (hlo : 201326624 ≤ lo) (hsb : lo ≤ H - 4 * is.length)
    -- the program's memory is main memory of the model
    (hhi : FB + 2 * pf.frameRoom ≤ E) (htext : c.TB + 4 * c.text.length ≤ E) (hE : E ≤ hi)
    (hhi' : hi ≤ 2 ^ XLEN)
    (hmain : MainAt (σ.read .pma_regions) lo hi)
    (hmis : τ = false → MisalignedAt (σ.read .pma_regions) lo hi)
    -- the model before its reset: the program is loaded
    (hcr : ReservationIdle) (hp : PreReset σ)
    (hentry : (σ.read .pc_reset_address).toNat = H - 4 * is.length)
    (hmem : ∀ a, max 4096 pf.floor ≤ a → a < E →
      σ.mem a = ((Emit.initState m' c top FB p'.addr).mem a).toBitVec)
    (hstart : ∀ j k (hj : j < is.length), k < 4 →
      σ.mem (H - 4 * is.length + 4 * j + k) = (is[j].bytes.getD k 0).toBitVec)
    :
    ∃ (σ1 : SState) (I : safecc.Rv.Input),
      let V := outside (max 4096 pf.floor) E
      let L := safecc.Rv.flts ((c.startCfg t (ctx'.withInput I) is V).withAligned τ)
      run (reset ()) σ = .ok ((), σ1) ∧
      (∀ n, ∃ (s' : safecc.Rv.State) (σ' : SState),
        safecc.Rv.frun ((c.startCfg t (ctx'.withInput I) is V).withAligned τ) n (ofSail σ) = .ok s' ∧
        safecc.Rv.trun ((c.startCfg t ctx' is V).withAligned τ) (clockInput 0 0 σ1) 0 n (ofSail σ) = .ok s' ∧
        sailLoop H n 0 0 σ1 = .ok σ' ∧ Agree s' σ' ∧ MConfig σ' ∧
        σ'.read .pma_regions = σ.read .pma_regions ∧
        ClintWrites (clintOf σ) s'.events.reverse (clintOf σ')) ∧
      L.Safe (ofSail σ) ∧
      (∀ v tr, L.Terminates (ofSail σ) v tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
          deviceEvents pf tr0 = tr) ∧
      ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges (ofSail σ)) ∧
      (∀ tr, L.Observes (ofSail σ) tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
          tr <+: deviceEvents pf tr0) := by
  obtain ⟨-, hst, -, -, -, hH4, hHlt⟩ := EmitProof.linkProgram_ok hl
  have hH : c.halt = H := EmitProof.linkProgram_halt hl
  have hplat : ctx'.platform = Stk.stackPlatform pf top := (FrameProof.start_platform hst).1
  have hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom →
      outside (max 4096 pf.floor) E a = false := by
    intro a h1 h2
    simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hvac : ∀ a, H - 4 * is.length ≤ a → a < H → outside (max 4096 pf.floor) E a = true := by
    intro a _ h2
    simp only [outside, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have hm : ∀ a, outside (max 4096 pf.floor) E a = false →
      (ofSail σ).mem a = (Emit.initState m' c top FB p'.addr).mem a := by
    intro a ha
    simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ha
    show UInt8.ofBitVec (σ.mem a) = _
    rw [hmem a (by omega) (by omega)]
  have hcode : safecc.Rv.Loaded (c.startCfg t ctx' is (outside (max 4096 pf.floor) E))
      (ofSail σ) :=
    EmitProof.loaded_start hl (by omega)
      (fun a h1 h2 => by
        show UInt8.ofBitVec (σ.mem a) = _
        rw [hmem a h1 (by omega)])
      (fun j k hj hk => by
        show UInt8.ofBitVec (σ.mem _) = _
        rw [hstart j k hj hk])
  -- the model resets
  obtain ⟨σ1, hr, hc, hag, hR⟩ := reset_agree (c0 := clintOf σ) hcr hp (ofSail_regs σ) rfl
    (fun a => rfl) rfl
  -- safecc's machine runs, with the model's clock as its input
  obtain ⟨I, htr, hs, hbeh⟩ := toRv_start_timed ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit
    (hdevs.below _ (by have := EmitProof.main_addr hl; omega)) htb hram hal his hlen hval hvac h hsafe
    hentry rfl hm hcode (clockInput 0 0 σ1)
  refine ⟨σ1, I, hr, fun n => ?_, hs, hbeh⟩
  have htr := htr n
  have hrun : ∃ s', safecc.Rv.frun ((c.startCfg t (ctx'.withInput I) is
      (outside (max 4096 pf.floor) E)).withAligned τ) n (ofSail σ) = .ok s' := by
    rw [safecc.Rv.frun_flts]
    cases e : (safecc.Rv.flts ((c.startCfg t (ctx'.withInput I) is
        (outside (max 4096 pf.floor) E)).withAligned τ)).run n (ofSail σ) with
    | ok s' => exact ⟨s', rfl⟩
    | error f => exact absurd e (hs n f)
  obtain ⟨s', hs'⟩ := hrun
  rw [hs'] at htr
  -- the model's loop runs alike
  obtain ⟨σ', hσ, hag', hc', hR', es, hes, hw⟩ := trun_agree
    (cfg := (c.startCfg t ctx' is (outside (max 4096 pf.floor) E)).withAligned τ) hxl _
    (codeOk_of_main (hR ▸ hmain) hlo (fun a ha hr => by
      have hr' : (decide (c.halt - 4 * is.length ≤ a ∧ a < c.halt - 4 * is.length + 4 * is.length) ||
          c.rom a) = true := hr
      rw [hH] at hr'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hr'
      rcases hr' with h1 | h1
      · have := EmitProof.main_addr hl
        omega
      · have hma := EmitProof.main_addr hl
        have := EmitProof.linkProgram_rom hl ha h1
        omega))
    (memOk_of_main (hR ▸ hmain) hlo hhi'
      (by show DevicesAt ctx'.platform _; rw [hplat, hR]; exact hdevs.stack top)
      (fun a ha => by
        show outside (max 4096 pf.floor) E a = true
        simp only [outside, Bool.or_eq_true, decide_eq_true_eq]
        omega)
      (fun h => hR ▸ hmis h))
    0 0 σ1 n (k := 0) rfl hag.agree hc rfl htr
  have hhalt : ((c.startCfg t ctx' is (outside (max 4096 pf.floor) E)).withAligned τ).halt = H := hH
  have he : s'.events = es := by rw [hes]; exact List.append_nil es
  have h1 : clintOf σ1 = clintOf σ := hag.clint
  exact ⟨s', σ', hs', htr, hhalt ▸ hσ, hag', hc', hR'.trans hR, by rw [he, ← h1]; exact hw⟩

/-- **A compiled executable runs on the Sail model from reset, with the
model's clock ticking.** `compiled_reset_clock` for the executable of the
linked program (`Emit.elfFile`), under the assumptions of
`compiled_elf_agree`, with the C program safe for every input of the
platform. -/
theorem compiled_elf_clock {t : Target} {prog : Program} {prog' : Sel.Program}
    {prog'' progA progF : Stk.Program} {pf : Platform} {top B FB CB : Nat}
    {ctx : Ctx safecc.C.Stmt} {m : Mem} {p : Pointer} {ctx' : Ctx Stk.Graph} {m' : Mem}
    {p' : Pointer} {c : Emit.Linked} {τ : Bool} {lo hi H sb : Nat} {f : List UInt8}
    {img : safecc.Rv.Elf.Image} {σ : SState} (ht : t ∈ Target.all)
    (hsup : Select.supported t (toCfgReg prog) = true)
    (habi : toAbi t prog = .ok prog') (hstk : Stack.trProg t prog' = .ok prog'')
    (hagg : Agg.trProg t prog'' = .ok progA) (hfr : Frame.trProg t progA = .ok progF)
    (hl : Emit.linkProgram t progF top B CB pf H = .ok (ctx', m', p', c))
    (hpf : pf.frame = Frame.sizes t progA) (hfb : top + Frame.bufEnd progA ≤ FB)
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (h : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    (hsafe : ∀ I, (cLTS (ctx.withInput I)).Safe (.call mainType (.ptr p) [] [], m))
    -- the target of this width; no devices, or the CLINT
    (hxl : t.xlen = XLEN) (hdevs : DevicesAt pf (σ.read .pma_regions))
    -- the executable
    (hf : Emit.elfFile t m' c top FB p'.addr sb = .ok f) (hsb : sb ≤ max 4096 pf.floor)
    (himg : safecc.Rv.Elf.parse f = some img)
    -- the image is in main memory of the model
    (hlo : 201326624 ≤ lo) (hent : lo ≤ img.entry)
    (htext : c.TB + 4 * c.text.length ≤ hi) (hhi' : hi ≤ 2 ^ XLEN)
    (hmain : MainAt (σ.read .pma_regions) lo hi)
    (hmis : τ = false → MisalignedAt (σ.read .pma_regions) lo hi)
    -- the model before its reset: the image is loaded
    (hcr : ReservationIdle) (hp : PreReset σ)
    (hentry : (σ.read .pc_reset_address).toNat = img.entry)
    (hld : ∀ a b, img.mem a = some b → σ.mem a = b.toBitVec)
    :
    ∃ (σ1 : SState) (I : safecc.Rv.Input),
      let is := Emit.startOf t m' top FB p'.addr
      let V := outside (max 4096 pf.floor) (c.TB + 4 * c.text.length)
      let L := safecc.Rv.flts ((c.startCfg t (ctx'.withInput I) is V).withAligned τ)
      run (reset ()) σ = .ok ((), σ1) ∧
      (∀ n, ∃ (s' : safecc.Rv.State) (σ' : SState),
        safecc.Rv.frun ((c.startCfg t (ctx'.withInput I) is V).withAligned τ) n (ofSail σ) = .ok s' ∧
        safecc.Rv.trun ((c.startCfg t ctx' is V).withAligned τ) (clockInput 0 0 σ1) 0 n (ofSail σ) = .ok s' ∧
        sailLoop H n 0 0 σ1 = .ok σ' ∧ Agree s' σ' ∧ MConfig σ' ∧
        σ'.read .pma_regions = σ.read .pma_regions ∧
        ClintWrites (clintOf σ) s'.events.reverse (clintOf σ')) ∧
      L.Safe (ofSail σ) ∧
      (∀ v tr, L.Terminates (ofSail σ) v tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 ∧
          deviceEvents pf tr0 = tr) ∧
      ((cLTS (ctx.withInput I)).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges (ofSail σ)) ∧
      (∀ tr, L.Observes (ofSail σ) tr ↔
        ∃ tr0, (cLTS (ctx.withInput I)).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
          tr <+: deviceEvents pf tr0) := by
  obtain ⟨img', hp', hi'⟩ := Emit.elfFile_spec hf
  rw [himg] at hp'
  cases hp'
  obtain ⟨-, -, -, hlink, -, -, -⟩ := EmitProof.linkProgram_ok hl
  have hH : c.halt = H := EmitProof.linkProgram_halt hl
  have hbs := (EmitProof.linkProgram_bases hl).2.2
  obtain ⟨-, hen, hle, hhl, hval⟩ := Emit.elfImage_entry hi'
  rw [hH] at hen hle hhl
  exact compiled_reset_clock ht hsup habi hstk hagg hfr hl hpf hfb hbuf hfit htb hal h hsafe hxl hdevs
    (E := c.TB + 4 * c.text.length) (hi := hi) rfl hle hval hlo (hen ▸ hent) (by omega)
    (Nat.le_refl _) htext hhi' hmain hmis hcr hp (hentry.trans hen)
    (fun a h1 h2 => hld _ _ (Emit.elfImage_mem hi' (by omega) h2))
    (fun j k hj hk => hld _ _ (by
      have := Emit.elfImage_start hi' hj hk
      rw [hH] at this
      exact this))

end SailBridge
