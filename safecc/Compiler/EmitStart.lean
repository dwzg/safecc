-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitThm

/-!
# The start-up code

`emit_correct` is about the machine at `main`'s address with the registers
of `Emit.initState`. A machine does not start there: at reset, or when an
operating system starts a program, the registers hold what the platform
left in them. This module proves the code that runs first
(`Emit.startInstrs`): from any registers, it reaches the state of
`emit_correct`, and so the machine that starts at the start-up code
behaves as the source (`start_correct`).

* **Where it lies.** The start-up code ends at the address `main` returns
  to (`Linked.halt`), below the platform's memory. The machine stops
  there, with `main`'s result in `a0`: what comes next (a system call, a
  loop) is the platform's.
* **No data access.** Its addresses are vacant for loads and stores
  (`Rv.Config.vacant`): the machine fetches the start-up code and never
  reads or writes it, so the proof of the program need not know its bytes
  (`Rv.prefix_preserves`).
* **The memory.** The machine may start with any memory that holds the
  start state's bytes where it has data memory, and the code.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Slot)
open Rv (Instr Reg State Config trunc)
open Emit (reg Linked)

/-! ## The run of the start-up code -/

section Run

variable (cfg : Config)

/-- Clearing the registers `l` leaves the others, the memory and the trace. -/
theorem zero_spec : ∀ (l : List Reg) (s : State),
    ((l.map fun r => Instr.opimm .addi r Emit.zero 0).foldl (sexec cfg) s).mem = s.mem ∧
    ((l.map fun r => Instr.opimm .addi r Emit.zero 0).foldl (sexec cfg) s).events = s.events ∧
    ∀ r, ((l.map fun r => Instr.opimm .addi r Emit.zero 0).foldl (sexec cfg) s).get r =
      if r ∈ l then 0 else s.get r
  | [], s => by simp
  | d :: l, s => by
    obtain ⟨h1, h2, h3⟩ := zero_spec l (s.set d (trunc cfg.xlen 0))
    simp only [List.map_cons, List.foldl_cons, sexec_addi_zero]
    refine ⟨by rw [h1, St.set_mem], by rw [h2, St.set_events], fun r => ?_⟩
    rw [h3, Rv.State.get_set,
      show trunc cfg.xlen 0 = 0 from trunc_nat (n := 0) (Nat.two_pow_pos _)]
    by_cases h0 : r = 0
    · subst h0
      simp [St.get_zero]
    · by_cases hd : r = d
      · simp [hd]
      · simp [h0, hd]

/-- Every register but `x0` is among those the start-up code clears. -/
theorem all_regs : ∀ r : Reg, r ≠ 0 → r ∈ (List.range 31).map (fun k => reg (k + 1)) := by
  decide

/-- **The start-up code runs to `main`.** From any registers, the code at
`b`, which ends where the machine stops, reaches `pc` with the stack
pointer, `gp` and `tp` set, `ra` the address after the code and every
other register 0. Memory and trace are as they were. -/
theorem start_run {b sp gp tp pc : Nat} (s : State)
    (hat : At cfg b (Emit.startInstrs cfg.xlen sp gp tp pc)) (hpc : s.pc = b)
    (hH : cfg.halt = b + 4 * (Emit.startInstrs cfg.xlen sp gp tp pc).length)
    (hx : cfg.halt < 2 ^ cfg.xlen) (hsp : sp < 2 ^ cfg.xlen) (hgp : gp < 2 ^ cfg.xlen)
    (htp : tp < 2 ^ cfg.xlen) (hpx : pc < 2 ^ cfg.xlen) (hp4 : pc % 4 = 0) :
    ∃ s', (Rv.lts cfg).run (Emit.startInstrs cfg.xlen sp gp tp pc).length s = .ok s' ∧
      s'.pc = pc ∧ s'.mem = s.mem ∧ s'.events = s.events ∧
      ∀ r, s'.get r = if r = 0 then 0 else if r = reg Stk.sp then sp
        else if r = reg Stk.gp then gp else if r = reg Stk.tp then tp
        else if r = Emit.ra then cfg.halt else 0 := by
  generalize hP : (List.range 31).map (fun k => Instr.opimm .addi (reg (k + 1)) Emit.zero 0) ++
    Emit.li cfg.xlen (reg Stk.sp) sp ++ Emit.li cfg.xlen (reg Stk.gp) gp ++
    Emit.li cfg.xlen (reg Stk.tp) tp ++ Emit.li cfg.xlen Emit.ra pc = P
  have hsplit : Emit.startInstrs cfg.xlen sp gp tp pc = P ++ [.jalr Emit.ra Emit.ra 0] := by
    rw [← hP]; rfl
  rw [hsplit] at hat hH ⊢
  simp only [List.length_append, List.length_singleton] at hH ⊢
  obtain ⟨hatP, hatJ⟩ := At.append cfg hat
  have hzs : ∀ i ∈ (List.range 31).map (fun k => Instr.opimm .addi (reg (k + 1)) Emit.zero 0),
      simple i = true ∧ isMem i = false := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    exact ⟨rfl, rfl⟩
  have hPs : ∀ i ∈ P, simple i = true ∧ isMem i = false := by
    intro i hi
    rw [← hP] at hi
    simp only [List.mem_append] at hi
    rcases hi with (((hi | hi) | hi) | hi) | hi
    · exact hzs i hi
    · exact ⟨li_simple _ _ _ i hi, li_noMem _ _ _ i hi⟩
    · exact ⟨li_simple _ _ _ i hi, li_noMem _ _ _ i hi⟩
    · exact ⟨li_simple _ _ _ i hi, li_noMem _ _ _ i hi⟩
    · exact ⟨li_simple _ _ _ i hi, li_noMem _ _ _ i hi⟩
  have h1 := run_seq' cfg P s (by rw [hpc]; exact hatP) (fun i hi => (hPs i hi).1)
    (clean_noMem cfg s fun i hi => (hPs i hi).2) (by rw [hpc]; omega)
    (fun j hj => by rw [hpc]; omega)
  -- the registers after the simple instructions
  obtain ⟨hzm, hze, hzg⟩ := zero_spec cfg ((List.range 31).map fun k => reg (k + 1)) s
  rw [List.map_map] at hzm hze hzg
  have hfold : P.foldl (sexec cfg) s =
      (((((List.range 31).map (fun k => Instr.opimm .addi (reg (k + 1)) Emit.zero 0)).foldl
        (sexec cfg) s).set (reg Stk.sp) sp).set (reg Stk.gp) gp |>.set (reg Stk.tp) tp).set
          Emit.ra pc := by
    rw [← hP]
    simp only [List.foldl_append]
    rw [li_spec cfg (by decide), li_spec cfg (by decide), li_spec cfg (by decide),
      li_spec cfg (by decide), Nat.mod_eq_of_lt hsp, Nat.mod_eq_of_lt hgp, Nat.mod_eq_of_lt htp,
      Nat.mod_eq_of_lt hpx]
  generalize hZ : ((List.range 31).map (fun k => Instr.opimm .addi (reg (k + 1)) Emit.zero 0)).foldl
    (sexec cfg) s = Z at hfold
  have hzm' : Z.mem = s.mem := by rw [← hZ]; exact hzm
  have hze' : Z.events = s.events := by rw [← hZ]; exact hze
  have hzg' : ∀ r, r ≠ 0 → Z.get r = 0 := by
    intro r hr
    rw [← hZ]
    have := hzg r
    simp only [all_regs r hr, ↓reduceIte] at this
    exact this
  rw [hfold] at h1
  -- the call
  obtain ⟨hcj, hvj⟩ := hatJ 0 (by simp)
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hcj hvj
  generalize hU : ((((Z.set (reg Stk.sp) sp).set (reg Stk.gp) gp).set (reg Stk.tp) tp).set
    Emit.ra pc) = U at h1
  have hUra : U.get Emit.ra = pc := by
    rw [← hU]; exact St.get_set_same (by decide)
  have h2 : (Rv.lts cfg).run 1 { U with pc := s.pc + 4 * P.length } =
      .ok { U.set Emit.ra cfg.halt with pc := pc } := by
    refine run_one cfg (by show s.pc + 4 * P.length ≠ cfg.halt; omega)
      (by show cfg.code (s.pc + 4 * P.length) = _; rw [hpc]; exact hcj) hvj ?_
    simp only [Rv.exec]
    rw [show ({ U with pc := s.pc + 4 * P.length } : State).get Emit.ra = pc from hUra,
      Int.add_zero, trunc_nat hpx, show pc / 2 * 2 = pc by omega,
      show ((s.pc + 4 * P.length : Nat) : Int) + 4 = ((cfg.halt : Nat) : Int) by
        rw [hH, hpc]; push_cast; omega,
      trunc_nat hx]
    simp only [Rv.jumpTo, hp4, ↓reduceIte]
    rfl
  refine ⟨_, by rw [LTS.run_add_ok h1]; exact h2, rfl, ?_, ?_, fun r => ?_⟩
  · show (U.set Emit.ra cfg.halt).mem = _
    rw [St.set_mem, ← hU, St.set_mem, St.set_mem, St.set_mem, St.set_mem, hzm']
  · show (U.set Emit.ra cfg.halt).events = _
    rw [St.set_events, ← hU, St.set_events, St.set_events, St.set_events, St.set_events, hze']
  · show (U.set Emit.ra cfg.halt).get r = _
    rw [← hU]
    simp only [Rv.State.get_set]
    by_cases h0 : r = 0
    · simp only [h0, ↓reduceIte]
    simp only [h0, ↓reduceIte]
    by_cases hra : r = Emit.ra
    · subst hra
      simp only [↓reduceIte, show Emit.ra ≠ reg Stk.sp by decide, show Emit.ra ≠ reg Stk.gp by decide,
        show Emit.ra ≠ reg Stk.tp by decide]
    simp only [hra, ↓reduceIte]
    by_cases h4 : r = reg Stk.tp
    · subst h4
      simp only [↓reduceIte, show reg Stk.tp ≠ reg Stk.sp by decide,
        show reg Stk.tp ≠ reg Stk.gp by decide]
    simp only [h4, ↓reduceIte]
    by_cases h3 : r = reg Stk.gp
    · subst h3
      simp only [↓reduceIte, show reg Stk.gp ≠ reg Stk.sp by decide]
    simp only [h3, ↓reduceIte]
    by_cases h2' : r = reg Stk.sp
    · simp only [h2', ↓reduceIte]
    simp only [h2', ↓reduceIte]
    exact hzg' r h0

end Run

/-! ## The theorem -/

section Correct

open safecc.C (Mem Pointer Platform Placement)

/-- The machine of linked code performs misaligned accesses, unless told
otherwise (`Rv.Config.withAligned`). -/
theorem startCfg_lax (t : safecc.Target) (ctx : Ctx Stk.Graph) (c : Linked) (is : List Instr)
    (V : Nat → Bool) : (c.startCfg t ctx is V).withAligned false = c.startCfg t ctx is V := rfl

theorem exitCfg_lax (t : safecc.Target) (ctx : Ctx Stk.Graph) (c : Linked) (is : List Instr)
    (V : Nat → Bool) : (c.exitCfg t ctx is V).withAligned false = c.exitCfg t ctx is V := rfl

/-- **Pass 10 with its start-up code**, on the machine that fetches its
instructions from memory (`Rv.flts`). Under the hypotheses of
`emit_correct`, let the start-up code `is` (`Emit.startOf`) end at `H`,
the address `main` returns to, with valid instructions, at addresses that
are vacant for loads and stores. Let the machine start at the start-up
code with any registers, no events, and a memory that holds the code and,
wherever the machine has data memory, the bytes of `Emit.initState`.
Then, if the source does not fail, neither does the machine; it reaches
`H` exactly when the source terminates, with the same exit status
(§5.1.2.2.3) and trace, and otherwise produces the same trace prefixes. -/
theorem start_correct {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {τ : Bool} {H : Nat} {is : List Instr} (ht : t ∈ safecc.Target.all)
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (his : is = Emit.startOf t m top FB p.addr) (hlen : 4 * is.length ≤ H)
    (hval : ∀ i ∈ is, i.valid t.xlen = true)
    (hvac : ∀ a, H - 4 * is.length ≤ a → a < H → V a = true)
    (hsafe : (srcLts ctx).Safe (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots)))
    {s : State} (hpc : s.pc = H - 4 * is.length) (hev : s.events = [])
    (hmem : ∀ a, V a = false → s.mem a = (Emit.initState m c top FB p.addr).mem a)
    (hcode : Rv.Loaded ((c.startCfg t ctx is V).withAligned τ) s) :
    let s0 : Stk.State × Raw.Mem := (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    (Rv.flts ((c.startCfg t ctx is V).withAligned τ)).Safe s ∧
    (∀ v tr, (srcLts ctx).Terminates s0 v tr ↔ (Rv.flts ((c.startCfg t ctx is V).withAligned τ)).Terminates s v tr) ∧
    ((srcLts ctx).Diverges s0 ↔ (Rv.flts ((c.startCfg t ctx is V).withAligned τ)).Diverges s) ∧
    (∀ tr, (srcLts ctx).Observes s0 tr ↔ (Rv.flts ((c.startCfg t ctx is V).withAligned τ)).Observes s tr) := by
  intro s0
  obtain ⟨hs, hte, hd, ho⟩ := emit_correct ht hl hbuf hfit hdev htb hram hal hsafe
  obtain ⟨-, -, -, hlink, -, hH4, hHlt⟩ := linkProgram_ok hl
  have hH : c.halt = H := linkProgram_halt hl
  obtain ⟨hma, hmt, hmx, hmf⟩ := main_addr hl
  have hpos : 0 < is.length := by
    rw [his]
    unfold Emit.startOf Emit.startInstrs
    simp only [List.length_append, List.length_singleton]
    omega
  have hsp : Placement.sp top m.slots ≤ top :=
    Nat.le_trans (StackProof.low_le_init _ _) (Nat.div_mul_le_self top 16)
  -- the machine with the start-up code
  have hW : (c.startCfg t ctx is V).withAligned τ = Rv.withCode (cfgOf t ctx c ⟨V, τ⟩) (H - 4 * is.length) is := by
    unfold Linked.startCfg; rw [hH]; rfl
  rw [hW] at hcode ⊢
  generalize hWd : Rv.withCode (cfgOf t ctx c ⟨V, τ⟩) (H - 4 * is.length) is = W at hcode ⊢
  have hnone : ∀ a, H - 4 * is.length ≤ a → a < H - 4 * is.length + 4 * is.length →
      (cfgOf t ctx c ⟨V, τ⟩).code a = none ∧ (cfgOf t ctx c ⟨V, τ⟩).vacant a = true := by
    intro a h1 h2
    refine ⟨?_, hvac a h1 (by omega)⟩
    show c.code a = none
    cases hc : c.code a with
    | none => rfl
    | some i =>
      have h4 := link_aligned hlink hc
      have hr : c.rom a = true := by
        unfold Linked.rom; rw [show a / 4 * 4 = a by omega, hc]; rfl
      have := (linkProgram_rom hl h4 hr).1
      omega
  have hx : Rv.Extends (cfgOf t ctx c ⟨V, τ⟩) W := hWd ▸ Rv.withCode_extends hnone
  have hI : Rv.Image W := hWd ▸ Rv.withCode_image (image_cfgOf ht hlink) (by omega) hval
  have hWx : W.xlen = t.xlen := by rw [← hWd]; rfl
  have hWh : W.halt = H := by rw [← hWd]; exact hH
  have hat : At W (H - 4 * is.length)
      (Emit.startInstrs W.xlen (Placement.sp top m.slots) top FB p.addr) := by
    rw [hWx, show Emit.startInstrs t.xlen (Placement.sp top m.slots) top FB p.addr = is from his.symm]
    intro j hj
    rw [← hWd]
    exact ⟨Rv.withCode_code _ _ _ j hj, hval _ (List.getElem_mem _)⟩
  -- the machine at `main`
  have hfa : (Rv.lts (cfgOf t ctx c ⟨V, τ⟩)).final (Emit.initState m c top FB p.addr) = none := by
    show (if p.addr = c.halt then _ else none) = none
    rw [hH]
    simp only [show p.addr ≠ H by omega, ↓reduceIte]
  have hp4 : p.addr % 4 = 0 := by
    cases hst1 : Rv.step (cfgOf t ctx c ⟨V, τ⟩) (Emit.initState m c top FB p.addr) with
    | error f =>
      have h' : (Rv.lts (cfgOf t ctx c ⟨V, τ⟩)).step (Emit.initState m c top FB p.addr) = .error f := hst1
      exact absurd (show (Rv.lts (cfgOf t ctx c ⟨V, τ⟩)).run 1 (Emit.initState m c top FB p.addr) =
        .error f by simp only [LTS.run, hfa, h']) (hs 1 f)
    | ok u =>
      unfold Rv.step at hst1
      cases hc : c.code p.addr with
      | none =>
        rw [show (cfgOf t ctx c ⟨V, τ⟩).code (Emit.initState m c top FB p.addr).pc = c.code p.addr from rfl,
          hc] at hst1
        cases hst1
      | some i => exact link_aligned hlink hc
  have hX : FB + 2 * pf.frameRoom < 2 ^ W.xlen := by rw [hWx]; exact hfit
  obtain ⟨s1, hrun, hs1pc, hs1m, hs1e, hs1g⟩ := start_run W s hat hpc
    (by rw [hWh, hWx, show Emit.startInstrs t.xlen (Placement.sp top m.slots) top FB p.addr = is
      from his.symm]; omega)
    (by rw [hWh]; omega) (by omega) (by omega) (by omega) (by rw [hWx]; omega) hp4
  have heq : Rv.EqV (cfgOf t ctx c ⟨V, τ⟩) (Emit.initState m c top FB p.addr) s1 := by
    refine ⟨hs1pc, fun r => ?_, by rw [hs1e, hev]; rfl, fun a ha => by rw [hs1m]; exact hmem a ha⟩
    rw [hs1g r, hWh, ← hH]
    rfl
  have hfb : (Rv.lts W).final s = none := by
    show (if s.pc = W.halt then _ else none) = none
    rw [hWh, hpc]
    simp only [show H - 4 * is.length ≠ H by omega, ↓reduceIte]
  obtain ⟨ps, pt, pd, po⟩ := Rv.prefix_preserves hx (rv_eventsGrow W) hrun heq hfa hfb
    (by rw [hev]; rfl) hs
  exact ⟨(Rv.fetch_safe hI hcode).2 ps,
    fun v tr => ((hte v tr).trans (pt v tr)).trans (Rv.fetch_terminates hI hcode).symm,
    (hd.trans pd).trans (Rv.fetch_diverges hI hcode).symm,
    fun tr => ((ho tr).trans (po tr)).trans (Rv.fetch_observes hI hcode).symm⟩

/-- A memory holds the code of the machine with the start-up code
(`Rv.Loaded`) when it holds the start-up code's bytes and, from the lowest
address of an object to the end of the text, the bytes of
`Emit.initState`. -/
theorem loaded_start {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {H : Nat} {is : List Instr} {s : State}
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c)) (htop : top ≤ CB)
    (hmem : ∀ a, max 4096 pf.floor ≤ a → a < c.TB + 4 * c.text.length →
      s.mem a = (Emit.initState m c top FB p.addr).mem a)
    (hstart : ∀ j k (hj : j < is.length), k < 4 →
      s.mem (H - 4 * is.length + 4 * j + k) = is[j].bytes.getD k 0) :
    Rv.Loaded (c.startCfg t ctx is V) s := by
  obtain ⟨-, -, -, hlink, -, -, -⟩ := linkProgram_ok hl
  have hH : c.halt = H := linkProgram_halt hl
  have hcfg : c.startCfg t ctx is V = Rv.withCode (c.cfg t ctx V) (H - 4 * is.length) is := by
    unfold Linked.startCfg; rw [hH]
  rw [hcfg]
  intro a i hc
  have hl4 : i.bytes.length = 4 := safecc.C.Mem.leBytes_length _ _
  rw [Rv.withCode_code_eq] at hc
  split at hc
  · -- in the start-up code
    split at hc
    · obtain ⟨hj, hij⟩ := List.getElem?_eq_some_iff.1 hc
      apply List.ext_getElem (by simp [State.read, hl4])
      intro k hk _
      simp only [State.read, List.length_map, List.length_range] at hk
      simp only [State.read, List.getElem_map, List.getElem_range]
      have := hstart _ k hj hk
      rw [show H - 4 * is.length + 4 * ((a - (H - 4 * is.length)) / 4) + k = a + k by omega,
        hij] at this
      rw [this]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show k < i.bytes.length by omega), Option.getD_some]
    · cases hc
  · -- in the program's code
    have hc' : c.code a = some i := hc
    have h4 := link_aligned hlink hc'
    have hr : c.rom a = true := by
      unfold Linked.rom; rw [show a / 4 * 4 = a by omega, hc']; rfl
    obtain ⟨h1, h2⟩ := linkProgram_rom hl h4 hr
    have hmf := (main_addr hl).2.2.2
    have hL : Rv.Loaded (cfgOf t ctx c ⟨V, false⟩) (Emit.initState m c top FB p.addr) :=
      Rv.loaded_loadCode (fun _ _ hc => link_aligned hlink hc) rfl
    rw [← hL a i hc']
    unfold State.read
    exact List.map_congr_left fun k hk => hmem _ (by omega)
      (by have := List.mem_range.1 hk; omega)

/-- `Emit.startState` is a start state of `start_correct`, whatever its
registers: its memory is that of `Emit.initState` but for the start-up
code, at addresses without data memory, and it holds the code. -/
theorem startState_ok {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {H : Nat} {is : List Instr} (ht : t ∈ safecc.Target.all)
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hlen : 4 * is.length ≤ H) (hval : ∀ i ∈ is, i.valid t.xlen = true)
    (hvac : ∀ a, H - 4 * is.length ≤ a → a < H → V a = true) (FB pc : Nat) (regs : Reg → Nat) :
    (∀ a, V a = false →
      (Emit.startState t ctx m c is top regs).mem a = (Emit.initState m c top FB pc).mem a) ∧
    Rv.Loaded (c.startCfg t ctx is V) (Emit.startState t ctx m c is top regs) := by
  obtain ⟨-, -, -, hlink, -, hH4, -⟩ := linkProgram_ok hl
  have hH : c.halt = H := linkProgram_halt hl
  have hI : Rv.Image (Rv.withCode (cfgOf t ctx c ⟨V, false⟩) (c.halt - 4 * is.length) is) :=
    Rv.withCode_image (image_cfgOf ht hlink) (by omega) hval
  refine ⟨fun a ha => ?_, Rv.loaded_loadCode hI.aligned rfl⟩
  show Rv.loadCode (Rv.withCode (c.cfg t ctx) (c.halt - 4 * is.length) is).code _ a =
    Rv.loadCode c.code _ a
  unfold Rv.loadCode
  rw [Rv.withCode_code_eq, hH]
  have hn : ¬ (H - 4 * is.length ≤ a / 4 * 4 ∧ a / 4 * 4 < H - 4 * is.length + 4 * is.length) := by
    intro ⟨h1, h2⟩
    have := hvac a (by omega) (by omega)
    rw [ha] at this
    cases this
  simp only [hn, ↓reduceIte]
  rfl

end Correct

end safecc.Compiler.EmitProof
