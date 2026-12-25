-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Clock
import SailBridge.Ecall

/-!
# The exit code on the Sail model

A compiled program ends in its exit code: `addi a7, x0, 93` and `ecall`,
where `main` returns to (`safecc.Compiler.Emit.exitInstrs`). safecc's
machine of `Linked.startCfg` halts there; the model's loop does not stop.
This file runs the model through the two instructions:

* `exit_code_trap`: from states that agree, at the exit code, two more
  iterations of the model's loop (with its clock) end in the trap
  "environment call from M-mode" with 93 in `a7` and `a0` as it was
  (`ExitCall`).
* `compiled_elf_exit`: for the executable of a C program, from reset: if
  the C program terminates with exit status `v`, the model reaches that
  trap after some number of iterations, with `v` in `a0`.

What the trap handler does with the call (to end the program with the
status in `a0`) is the execution environment's.
-/

set_option autoImplicit false

namespace SailBridge

open_model

/-- The state the model's loop reaches (`sailLoop`) is its state after
some number of iterations (`sailAt`). -/
theorem sailLoop_at (halt i0 no0 : Nat) (σ0 : SState) : ∀ (n : Nat) {k i no : Nat} {σ σ' : SState},
    sailAt i0 no0 σ0 k = some (i, no, σ) → sailLoop halt n i no σ = .ok σ' →
    ∃ k' i' no', sailAt i0 no0 σ0 k' = some (i', no', σ')
  | 0, k, i, no, σ, σ', hat, h => by
    simp only [sailLoop, Except.ok.injEq] at h
    exact ⟨k, i, no, h ▸ hat⟩
  | n + 1, k, i, no, σ, σ', hat, h => by
    simp only [sailLoop] at h
    split at h
    · simp only [Except.ok.injEq] at h
      exact ⟨k, i, no, h ▸ hat⟩
    · split at h
      · rename_i i' no' σ1 hit
        exact sailLoop_at halt i0 no0 σ0 n (k := k + 1)
          (by simp [sailAt, hat, hit, Except.toOption]) h
      · cases h

namespace SState

theorem tick_mcause (σ : SState) (b : Bool) : (σ.tick b).read .mcause = σ.read .mcause := by
  unfold tick; split <;> rfl

theorem tick_mepc (σ : SState) (b : Bool) : (σ.tick b).read .mepc = σ.read .mepc := by
  unfold tick; split <;> rfl

theorem tick_mtvec (σ : SState) (b : Bool) : (σ.tick b).read .mtvec = σ.read .mtvec := by
  unfold tick; split <;> rfl

theorem tick_priv (σ : SState) (b : Bool) :
    (σ.tick b).read .cur_privilege = σ.read .cur_privilege := by
  unfold tick; split <;> rfl

end SState

/-- The model has taken the trap of the exit code's `ecall`, which is at
`pc`: it is in machine mode at the base of the trap vector, `mcause` is
"environment call from M-mode", `mepc` is the address of the `ecall`,
`a7` holds the number of Linux's `exit`, and the low 32 bits of `a0`,
signed, are `v`. -/
structure ExitCall (σ : SState) (pc : Nat) (v : Int) : Prop where
  cause : σ.read .mcause = 11#XLEN
  epc : (σ.read .mepc).toNat = pc
  priv : σ.read .cur_privilege = .Machine
  pc : σ.read .PC = trapBase (σ.read .mtvec)
  a7 : (σ.getX 17).toNat = 93
  a0 : safecc.Rv.asSigned 32 ((σ.getX 10).toNat % 2 ^ 32) = v

theorem ExitCall.tick {σ : SState} {pc : Nat} {v : Int} (h : ExitCall σ pc v) (b : Bool) :
    ExitCall (σ.tick b) pc v :=
  ⟨by rw [SState.tick_mcause]; exact h.cause, by rw [SState.tick_mepc]; exact h.epc,
    by rw [SState.tick_priv]; exact h.priv, by rw [SState.tick_PC, SState.tick_mtvec]; exact h.pc,
    by rw [SState.tick_getX]; exact h.a7, by rw [SState.tick_getX]; exact h.a0⟩

/-- **The model runs the exit code.** From states that agree, in the
configuration `MConfig`, after `k` iterations of the model's loop: if
the bytes at safecc's `pc` are those of the exit code, in main memory of
the model, then after two more iterations the model has taken the trap of
the `ecall` (`ExitCall`), with the exit status of safecc's state. Only the
clock has changed the CLINT. -/
theorem exit_code_trap (i0 no0 : Nat) (σ0 : SState) {k i no lo hi : Nat}
    {s : safecc.Rv.State} {σ : SState}
    (hat : sailAt i0 no0 σ0 k = some (i, no, σ)) (hag : Agree s σ) (hc : MConfig σ)
    (hmain : MainAt (σ.read .pma_regions) lo hi) (hlo : 201326624 ≤ lo) (hpc : lo ≤ s.pc)
    (hhi : s.pc + 8 ≤ hi) (hhi' : hi ≤ 2 ^ XLEN) (hal : s.pc % 4 = 0)
    (hset : s.read s.pc 4 =
      (safecc.Rv.Instr.opimm .addi safecc.Rv.sysReg 0 safecc.Rv.sysExit).bytes)
    (hcall : s.read (s.pc + 4) 4 = safecc.Rv.Instr.ecall.bytes) :
    ∃ i' no' σ', sailAt i0 no0 σ0 (k + 2) = some (i', no', σ') ∧
      ExitCall σ' (s.pc + 4) (safecc.Rv.exitStatus s) ∧
      ClintWrites (clintOf σ) [] (clintOf σ') := by
  -- a machine that fetches the two instructions
  let cfg : safecc.Rv.Config :=
    { xlen := XLEN, code := fun _ => none, platform := {}, halt := 0, rom := fun _ => true }
  have hX : cfg.xlen = XLEN := rfl
  have hv : (safecc.Rv.Instr.opimm .addi safecc.Rv.sysReg 0 safecc.Rv.sysExit).valid cfg.xlen = true := by
    show safecc.Rv.fits 12 ((93 : Nat) : Int) = true
    decide
  obtain ⟨s1, he, hpc1, h17, hreg, hmem1, hev1⟩ :=
    safecc.Rv.exec_exit_set (cfg := cfg) (by first | exact .inr hX | exact .inl hX) s (by show s.pc + 4 < 2 ^ XLEN; omega)
  have hs : safecc.Rv.fstep cfg s = .ok s1 := by
    rw [safecc.Rv.fstep_bytes (by first | exact .inr hX | exact .inl hX) hal rfl hset hv]; exact he
  have hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) =
      some (.opimm .addi safecc.Rv.sysReg 0 safecc.Rv.sysExit) := by
    rw [hset]; exact safecc.Rv.decode_instr_bytes (by decide) hv
  have hPC : ∀ {s : safecc.Rv.State} {σ : SState}, Agree s σ → σ.read .PC = BitVec.ofNat XLEN s.pc := by
    intro s σ hag
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hag.pc, Nat.mod_eq_of_lt]
    rw [← hag.pc]; exact (σ.read .PC).isLt
  -- the first instruction
  obtain ⟨reg, hpma, -, -, hx⟩ := hmain s.pc 4 (by omega) hpc (by omega)
  obtain ⟨σ1, hstep, hag1, hc1, hR1, es, hes, hcl⟩ := try_step_agree hX no hag hc hd hs
    (by rw [hPC hag]; exact hpma) hx (by omega) trivial
  have hw1 : ClintWrites (clintOf σ) [] (clintOf σ1) := by
    obtain rfl : es = [] := by rw [hev1] at hes; simpa using hes
    rw [hcl]; exact .refl _
  rw [← run_try_step_wait no σ hc true] at hstep
  have h1 : ∃ i1 σ1', sailAt i0 no0 σ0 (k + 1) = some (i1, no, σ1') ∧ Agree s1 σ1' ∧ MConfig σ1' ∧
      σ1'.read .pma_regions = σ.read .pma_regions ∧ ClintWrites (clintOf σ) [] (clintOf σ1') := by
    by_cases hi : i + 1 = plat_insns_per_tick
    · obtain ⟨b, hb⟩ := run_tick_clock σ1
      exact ⟨0, σ1.tick b, by simp [sailAt, hat, sailIter, hstep, hi, hb, Except.toOption],
        hag1.tick b, hc1.tick b, (SState.tick_pma σ1 b).trans hR1, hw1.tick b⟩
    · exact ⟨i + 1, σ1, by simp [sailAt, hat, sailIter, hstep, hi, Except.toOption], hag1, hc1, hR1, hw1⟩
  obtain ⟨i1, σ1', hat1, hag1', hc1', hR1', hw1'⟩ := h1
  -- the `ecall`
  have hd2 : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s1.read s1.pc 4)) = some .ecall := by
    have e : s1.read s1.pc 4 = s.read (s.pc + 4) 4 := by
      rw [hpc1]; simp only [safecc.Rv.State.read, hmem1]
    rw [e, hcall]
    exact safecc.Rv.decode_instr_bytes (by decide) rfl
  obtain ⟨reg2, hpma2, -, -, hx2⟩ := hmain (s.pc + 4) 4 (by omega) (by omega) (by omega)
  obtain ⟨σ2, hstep2, hen, hregs2, -, hepc⟩ := try_step_ecall no hag1' hc1' hd2 (by rw [hpc1]; omega)
    (by rw [hR1', hPC hag1', hpc1]; exact hpma2) hx2 (by rw [hpc1]; omega)
  rw [← run_try_step_wait no σ1' hc1' true] at hstep2
  have hex : ExitCall σ2 (s.pc + 4) (safecc.Rv.exitStatus s) := by
    refine ⟨hen.cause, by rw [hepc, hpc1], hen.priv, by rw [hen.pc, hen.tvec], ?_, ?_⟩
    · exact (hregs2 safecc.Rv.sysReg).trans h17
    · have e : (σ2.getX 10).toNat = s.get 10 := (hregs2 10).trans (hreg 10 (by decide))
      rw [e]
      rfl
  have hw2 : ClintWrites (clintOf σ) [] (clintOf σ2) := by rw [hen.clint]; exact hw1'
  by_cases hi : i1 + 1 = plat_insns_per_tick
  · obtain ⟨b, hb⟩ := run_tick_clock σ2
    refine ⟨0, no, σ2.tick b, ?_, hex.tick b, hw2.tick b⟩
    show (match sailAt i0 no0 σ0 (k + 1) with
      | some (i', no', σ') => (sailIter i' no' σ').toOption
      | none => none) = _
    rw [hat1]
    simp [sailIter, hstep2, hi, hb, Except.toOption]
  · refine ⟨i1 + 1, no, σ2, ?_, hex, hw2⟩
    show (match sailAt i0 no0 σ0 (k + 1) with
      | some (i', no', σ') => (sailIter i' no' σ').toOption
      | none => none) = _
    rw [hat1]
    simp [sailIter, hstep2, hi, Except.toOption]

/-! ## Compiled programs -/

open safecc safecc.C safecc.C.Interp safecc.Compiler safecc.Compiler.Pipeline

/-- **A compiled executable runs on the Sail model from reset to its call
of `exit`.** Under the assumptions of `compiled_elf_clock`, with its
conclusions for the same input `I` of the platform: if the C program with
the input `I` terminates with exit status `v`, then the model, reset and
run by its loop with its clock ticking, is after some number of
iterations in the trap of the exit code's `ecall` (`ExitCall`): in machine
mode at the base of the trap vector, with `mcause` "environment call
from M-mode", `mepc` the address of the `ecall`, 93 (Linux's `exit`) in
`a7`, and `v` in `a0` (C17 §5.1.2.2.3); and `msip` and `mtimecmp` of the
CLINT hold what the program's accesses to devices leave (`ClintWrites`). -/
theorem compiled_elf_exit {t : Target} {prog : Program} {prog' : Sel.Program}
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
          tr <+: deviceEvents pf tr0) ∧
      (∀ v tr0, (cLTS (ctx.withInput I)).Terminates (.call mainType (.ptr p) [] [], m) v tr0 →
        ∃ k i no σ', sailAt 0 0 σ1 k = some (i, no, σ') ∧ ExitCall σ' (H + 4) v ∧
          ClintWrites (clintOf σ) (deviceEvents pf tr0) (clintOf σ')) := by
  obtain ⟨σ1, I, hr, hn, hsf, hterm, hdiv, hobs⟩ := compiled_elf_clock ht hsup habi hstk hagg hfr hl
    hpf hfb hbuf hfit htb hal h hsafe hxl hdevs hf hsb himg hlo hent htext hhi' hmain hmis hcr hp hentry hld
  refine ⟨σ1, I, hr, hn, hsf, hterm, hdiv, hobs, fun v tr0 hT => ?_⟩
  -- the machine halts, where `main` returns to
  obtain ⟨n, s', hrun, hfin, htr⟩ := (hterm v _).2 ⟨tr0, hT, rfl⟩
  obtain ⟨s'', σ', hfr', -, hloop, hag, hc, hR, hw⟩ := hn n
  rw [safecc.Rv.frun_flts, hrun] at hfr'
  have es : s' = s'' := Except.ok.inj hfr'
  subst es
  have hH : c.halt = H := EmitProof.linkProgram_halt hl
  obtain ⟨-, -, -, -, -, hH4, hHlt⟩ := EmitProof.linkProgram_ok hl
  have hfin' : (if s'.pc = c.halt then some (safecc.Rv.exitStatus s') else none) = some v := hfin
  have hpc : s'.pc = H := by
    by_cases e : s'.pc = c.halt
    · exact e.trans hH
    · simp only [e, ↓reduceIte, reduceCtorEq] at hfin'
  have hv : safecc.Rv.exitStatus s' = v := by
    simp only [hpc, hH, ↓reduceIte, Option.some.injEq] at hfin'
    exact hfin'
  obtain ⟨k, i, no, hat⟩ := sailLoop_at H 0 0 σ1 n (k := 0) rfl hloop
  -- the exit code is still in memory
  obtain ⟨img', hp', hi'⟩ := Emit.elfFile_spec hf
  rw [himg] at hp'
  cases hp'
  obtain ⟨hex1, hex2⟩ := Emit.elfImage_exit hi'
  obtain ⟨-, hen, hle, -, -⟩ := Emit.elfImage_entry hi'
  have hmx : ∀ {j k' : Nat} (hj : j < Emit.exitInstrs.length), k' < 4 →
      s'.mem (H + 4 * j + k') = Emit.exitInstrs[j].bytes.getD k' 0 := by
    intro j k' hj hk
    have hj2 : j < 2 := hj
    have hlen : 4 * Emit.exitInstrs.length = 8 := rfl
    rw [← safecc.Rv.frun_flts] at hrun
    rw [safecc.Rv.frun_vacant n _ _ hrun (x := H + 4 * j + k') (by
      show outside (max 4096 pf.floor) (c.TB + 4 * c.text.length) _ = true
      simp only [outside, Bool.or_eq_true, decide_eq_true_eq]
      omega)]
    show UInt8.ofBitVec (σ.mem _) = _
    rw [hld _ _ (hH ▸ hex2 hj hk)]
  have hma := EmitProof.main_addr hl
  have hlen : 4 * Emit.exitInstrs.length = 8 := rfl
  obtain ⟨i', no', σ'', hat', hex, hw'⟩ := exit_code_trap 0 0 σ1 hat hag hc (hR ▸ hmain) hlo
    (by omega) (by omega) hhi' (by rw [hpc]; exact hH4)
    (safecc.Rv.read_bytes fun k' hk => by
      rw [hpc]
      exact hmx (j := 0) (by decide) hk)
    (safecc.Rv.read_bytes fun k' hk => by
      rw [hpc]
      exact hmx (j := 1) (by decide) hk)
  have htr' : s'.events.reverse = deviceEvents pf tr0 := htr
  exact ⟨k + 2, i', no', σ'', hat', hpc ▸ hv ▸ hex, by
    have := hw.trans hw'; rwa [List.append_nil, htr'] at this⟩

end SailBridge
