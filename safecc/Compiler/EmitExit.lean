-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.EmitElfProof

/-!
# The exit code

`start_correct` ends where `main` returns to: the machine of
`Linked.startCfg` halts at that address, with `main`'s result in `a0`. An
executable has code there, the exit code (`Emit.exitInstrs`), which ends
the process by Linux's system call `exit` with that result as the exit
status (C17 §5.1.2.2.3). This module proves it.

The machine is that of `Linked.exitCfg`, in an execution environment that
provides `exit` (`Rv.eflts`): it is final at an `ecall` with the number of
`exit` in `a7`, and its exit status is the value in `a0`. Where it halts
plays no part.

* `exit_correct`: `start_correct` for that machine. If the source does not
  fail, neither does the machine; it calls `exit` exactly when the source
  terminates, with the source's exit status as the argument and the same
  trace; and otherwise it runs as the source does.
* `elf_exit_correct`: the same from any state a loader makes from the
  executable.

What remains the platform's is the system call: that the environment ends
the process with that status.
-/

namespace safecc.Compiler.EmitProof

open safecc.C (Ctx Mem Pointer Platform Placement)
open Rv (Instr State)
open Emit (Linked)

/-- **Pass 10 with the start-up code and the exit code.** Under the
hypotheses of `start_correct`, let the addresses of the exit code, the
8 bytes from `H`, be below the platform's memory and vacant for loads and
stores, and let the memory hold the code, the exit code included. Then, if
the source does not fail, neither does the machine in an environment with
`exit`; it reaches the exit code's `ecall`, with the number of `exit` in
`a7`, exactly when the source terminates, with the source's exit status
(§5.1.2.2.3) in `a0` and the same trace; and otherwise it produces the
same trace prefixes. -/
theorem exit_correct {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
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
    (hfl : H + 4 * Emit.exitInstrs.length ≤ max 4096 pf.floor)
    (hvac : ∀ a, H - 4 * is.length ≤ a → a < H + 4 * Emit.exitInstrs.length → V a = true)
    (hsafe : (srcLts ctx).Safe (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots)))
    {s : State} (hpc : s.pc = H - 4 * is.length) (hev : s.events = [])
    (hmem : ∀ a, V a = false → s.mem a = (Emit.initState m c top FB p.addr).mem a)
    (hcode : Rv.Loaded ((c.exitCfg t ctx is V).withAligned τ) s) :
    let s0 : Stk.State × Raw.Mem := (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    (Rv.eflts ((c.exitCfg t ctx is V).withAligned τ)).Safe s ∧
    (∀ v tr, (srcLts ctx).Terminates s0 v tr ↔ (Rv.eflts ((c.exitCfg t ctx is V).withAligned τ)).Terminates s v tr) ∧
    ((srcLts ctx).Diverges s0 ↔ (Rv.eflts ((c.exitCfg t ctx is V).withAligned τ)).Diverges s) ∧
    (∀ tr, (srcLts ctx).Observes s0 tr ↔ (Rv.eflts ((c.exitCfg t ctx is V).withAligned τ)).Observes s tr) := by
  intro s0
  obtain ⟨-, -, -, hlink, -, hH4, hHlt⟩ := linkProgram_ok hl
  have hH : c.halt = H := linkProgram_halt hl
  obtain ⟨hma, hmt, hmx, hmf⟩ := main_addr hl
  have hpos : 0 < is.length := by
    rw [his]
    unfold Emit.startOf Emit.startInstrs
    simp only [List.length_append, List.length_singleton]
    omega
  have hel : Emit.exitInstrs.length = 2 := rfl
  -- the machine with the start-up code, and the one with the exit code too
  have hWd : (c.startCfg t ctx is V).withAligned τ = Rv.withCode (cfgOf t ctx c ⟨V, τ⟩) (H - 4 * is.length) is := by
    unfold Linked.startCfg; rw [hH]; rfl
  have hE : (c.exitCfg t ctx is V).withAligned τ = Rv.withCode ((c.startCfg t ctx is V).withAligned τ) H Emit.exitInstrs := by
    unfold Linked.exitCfg; rw [hH]; rfl
  have hIW : Rv.Image ((c.startCfg t ctx is V).withAligned τ) :=
    hWd ▸ Rv.withCode_image (image_cfgOf ht hlink) (by omega) hval
  have hnone : ∀ a, H ≤ a → a < H + 4 * Emit.exitInstrs.length →
      ((c.startCfg t ctx is V).withAligned τ).code a = none ∧ ((c.startCfg t ctx is V).withAligned τ).vacant a = true := by
    intro a h1 h2
    refine ⟨?_, hvac a (by omega) h2⟩
    rw [hWd, Rv.withCode_code_eq]
    simp only [show ¬ (H - 4 * is.length ≤ a ∧ a < H - 4 * is.length + 4 * is.length) by omega,
      ↓reduceIte]
    show c.code a = none
    cases hc : c.code a with
    | none => rfl
    | some i =>
      have h4 := link_aligned hlink hc
      have hr : c.rom a = true := by
        unfold Linked.rom; rw [show a / 4 * 4 = a by omega, hc]; rfl
      have := (linkProgram_rom hl h4 hr).1
      omega
  have hx : Rv.Extends ((c.startCfg t ctx is V).withAligned τ) ((c.exitCfg t ctx is V).withAligned τ) :=
    hE ▸ Rv.withCode_extends hnone
  have hI : Rv.Image ((c.exitCfg t ctx is V).withAligned τ) :=
    hE ▸ Rv.withCode_image hIW (by omega) (by
      intro i hi
      simp only [Emit.exitInstrs, List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl
      · show Rv.fits 12 ((93 : Nat) : Int) = true
        decide
      · rfl)
  have hLW : Rv.Loaded ((c.startCfg t ctx is V).withAligned τ) s := fun a i hc => hcode a i (hx.code a i hc)
  -- the machine that halts where `main` returns to
  obtain ⟨fs, ft, fd, fo⟩ := start_correct ht hl hbuf hfit hdev htb hram hal his hlen hval
    (fun a h1 h2 => hvac a h1 (by omega)) hsafe hpc hev hmem hLW
  -- the exit code
  have hset : ((c.exitCfg t ctx is V).withAligned τ).code ((c.startCfg t ctx is V).withAligned τ).halt =
      some (.opimm .addi Rv.sysReg 0 Rv.sysExit) := by
    rw [hE, show ((c.startCfg t ctx is V).withAligned τ).halt = H + 4 * 0 from hH]
    exact Rv.withCode_code _ _ _ 0 (by decide)
  have hcall : ((c.exitCfg t ctx is V).withAligned τ).code (((c.startCfg t ctx is V).withAligned τ).halt + 4) = some .ecall := by
    rw [hE, show ((c.startCfg t ctx is V).withAligned τ).halt + 4 = H + 4 * 1 from by rw [show ((c.startCfg t ctx is V).withAligned τ).halt = H from hH]]
    exact Rv.withCode_code _ _ _ 1 (by decide)
  obtain ⟨es, et, ed, eo⟩ := Rv.exit_preserves hx
    (show (Rv.elts ((c.exitCfg t ctx is V).withAligned τ)).EventsGrow from rv_eventsGrow _) hIW.xlen hset hcall
    (by show c.halt + 4 < 2 ^ t.xlen; omega)
    (by show s.pc ≠ c.halt; omega) ((Rv.fetch_safe hIW hLW).1 fs)
  exact ⟨(Rv.efetch_safe hI hcode).2 es,
    fun v tr => (((ft v tr).trans (Rv.fetch_terminates hIW hLW)).trans (et v tr)).trans
      (Rv.efetch_terminates hI hcode).symm,
    ((fd.trans (Rv.fetch_diverges hIW hLW)).trans ed).trans (Rv.efetch_diverges hI hcode).symm,
    fun tr => (((fo tr).trans (Rv.fetch_observes hIW hLW)).trans (eo tr)).trans
      (Rv.efetch_observes hI hcode).symm⟩

/-- A memory that holds the code of a machine and a block of instructions
holds the code of the machine with the block. -/
theorem loaded_withCode {cfg : Rv.Config} {b : Nat} {is : List Instr} {s : State}
    (hL : Rv.Loaded cfg s)
    (hb : ∀ j k (hj : j < is.length), k < 4 → s.mem (b + 4 * j + k) = is[j].bytes.getD k 0) :
    Rv.Loaded (Rv.withCode cfg b is) s := by
  intro a i hc
  have hl4 : i.bytes.length = 4 := safecc.C.Mem.leBytes_length _ _
  rw [Rv.withCode_code_eq] at hc
  split at hc
  · split at hc
    · obtain ⟨hj, hij⟩ := List.getElem?_eq_some_iff.1 hc
      apply List.ext_getElem (by simp [State.read, hl4])
      intro k hk _
      simp only [State.read, List.length_map, List.length_range] at hk
      simp only [State.read, List.getElem_map, List.getElem_range]
      have := hb _ k hj hk
      rw [show b + 4 * ((a - b) / 4) + k = a + k by omega, hij] at this
      rw [this]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show k < i.bytes.length by omega), Option.getD_some]
    · cases hc
  · exact hL a i hc

/-- **The executable of pass 10 is correct, to its exit.** Under the
hypotheses of `elf_correct`, from any state a loader makes from the
executable (`Loads`), the machine in an environment with `exit`
(`Rv.eflts`) behaves as the source: if the source does not fail, neither
does the machine; it calls `exit` exactly when the source terminates, with
the source's exit status (§5.1.2.2.3) as the argument and the same trace;
and otherwise it produces the same trace prefixes. -/
theorem elf_exit_correct {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {τ : Bool} {H lo : Nat} {img : Rv.Elf.Image} {s : State} (ht : t ∈ safecc.Target.all)
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hbuf : top + B ≤ FB) (hfit : FB + 2 * pf.frameRoom < 2 ^ t.xlen)
    (hdev : ∀ d ∈ pf.devices, FB + 2 * pf.frameRoom ≤ d.1 ∨ d.1 + d.2 ≤ max 4096 pf.floor)
    (htb : FB + 2 * pf.frameRoom ≤ CB)
    (hram : ∀ a, max 4096 pf.floor ≤ a → a < FB + 2 * pf.frameRoom → V a = false)
    (hal : τ = true → top % 16 = 0 ∧ FB % 16 = 0 ∧ pf.frameRoom % 16 = 0)
    (hi : Emit.elfImage t m c top FB p.addr lo = .ok img) (hlo : lo ≤ max 4096 pf.floor)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < c.TB + 4 * c.text.length)
    (hsafe : (srcLts ctx).Safe (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots)))
    (hs : Loads img s) :
    let s0 : Stk.State × Raw.Mem := (.call safecc.C.mainType (.int p.addr)
      (((Raw.Regs.init.set Stk.sp (.int (Placement.sp top m.slots))).set Stk.gp
        (.int top)).set Stk.tp (.int FB)) [],
      Stk.initMem m (Placement.sp top m.slots))
    let L := Rv.eflts ((c.exitCfg t ctx (Emit.startOf t m top FB p.addr) V).withAligned τ)
    L.Safe s ∧
    (∀ v tr, (srcLts ctx).Terminates s0 v tr ↔ L.Terminates s v tr) ∧
    ((srcLts ctx).Diverges s0 ↔ L.Diverges s) ∧
    (∀ tr, (srcLts ctx).Observes s0 tr ↔ L.Observes s tr) := by
  obtain ⟨hlen, hval, -, hpc, hmem, hcode⟩ := elf_state hl hbuf htb hi hlo hV hs
  have hH : c.halt = H := linkProgram_halt hl
  obtain ⟨hex, hbytes⟩ := Emit.elfImage_exit hi
  rw [hH] at hex
  refine exit_correct ht hl hbuf hfit hdev htb hram hal rfl hlen hval (by omega) (fun a _ h2 => ?_) hsafe
    hpc hs.events hmem ?_
  · cases hv : V a with
    | true => rfl
    | false => have := (hV a hv).1; omega
  · have hL : Rv.Loaded (c.exitCfg t ctx (Emit.startOf t m top FB p.addr) V) s := by
      unfold Linked.exitCfg
      rw [hH]
      exact loaded_withCode hcode fun j k hj hk => hs.mem _ _ (hH ▸ hbytes hj hk)
    exact fun a i hc => hL a i hc

/-- **The program and its code are apart.** Let the machine have data
memory only from `lo` to the code. Then no page of the executable is both
writable and executable (`Elf.Image.WX`); every instruction the machine
fetches, in any state, lies in an executable segment, and no byte of it in
a writable one; and a step of the machine, from any state, changes the
memory in writable segments only. -/
theorem elf_wx {t : safecc.Target} {prog : Stk.Program} {pf : Platform}
    {top B FB CB : Nat} {ctx : Ctx Stk.Graph} {m : Mem} {p : Pointer} {c : Linked}
    {V : Nat → Bool} {τ : Bool} {H lo : Nat} {img : Rv.Elf.Image}
    (hl : Emit.linkProgram t prog top B CB pf H = .ok (ctx, m, p, c))
    (hi : Emit.elfImage t m c top FB p.addr lo = .ok img)
    (hV : ∀ a, V a = false → lo ≤ a ∧ a < CB) :
    let L := Rv.eflts ((c.exitCfg t ctx (Emit.startOf t m top FB p.addr) V).withAligned τ)
    img.WX ∧
    (∀ s : State, ((∃ s', L.step s = .ok s') ∨ (∃ v, L.final s = some v)) →
      (∃ g ∈ img.segs, g.executable ∧ ∀ k < 4, g.has (s.pc + k)) ∧
      ∀ g ∈ img.segs, g.writable → ∀ k < 4, ¬ g.has (s.pc + k)) ∧
    ∀ (s s' : State) (a : Nat), L.step s = .ok s' → s'.mem a ≠ s.mem a →
      ∃ g ∈ img.segs, g.writable ∧ g.has a := by
  have hwx := Emit.elfImage_wx hi
  obtain ⟨⟨g1, hg1, hx1, hs1⟩, ⟨g2, hg2, hx2, hs2⟩, hw⟩ := Emit.elfImage_segs hi
  obtain ⟨-, -, hle, -, -⟩ := Emit.elfImage_entry hi
  have hCB := (linkProgram_bases hl).1
  rw [hCB] at hs2 hw
  generalize Emit.startOf t m top FB p.addr = is at *
  -- what the machine fetches is in an executable segment
  have hfetch : ∀ a, a % 4 = 0 → ((c.exitCfg t ctx is V).withAligned τ).rom a = true →
      ∃ g ∈ img.segs, g.executable ∧ ∀ k < 4, g.has (a + k) := by
    intro a ha hr
    have hr : (decide (c.halt ≤ a ∧ a < c.halt + 4 * Emit.exitInstrs.length) ||
      (decide (c.halt - 4 * is.length ≤ a ∧ a < c.halt - 4 * is.length + 4 * is.length) ||
        c.rom a)) = true := hr
    have h4 : c.halt % 4 = 0 := by
      obtain ⟨-, -, -, -, -, h, -⟩ := linkProgram_ok hl
      rw [linkProgram_halt hl]; exact h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | hr | hr
    · exact ⟨g1, hg1, hx1, fun k hk => hs1 _ (by omega) (by omega)⟩
    · exact ⟨g1, hg1, hx1, fun k hk => hs1 _ (by omega) (by omega)⟩
    · have := linkProgram_rom hl ha hr
      exact ⟨g2, hg2, hx2, fun k hk => hs2 _ (by omega) (by omega)⟩
  refine ⟨hwx, fun s hs => ?_, fun s s' a hst hne => ?_⟩
  · have h : s.pc % 4 = 0 ∧ ((c.exitCfg t ctx is V).withAligned τ).rom s.pc = true := by
      rcases hs with ⟨s', hs⟩ | ⟨v, hs⟩
      · exact Rv.fstep_fetch hs
      · exact Rv.efinal_fetch hs
    obtain ⟨g, hg, hx, hh⟩ := hfetch s.pc h.1 h.2
    exact ⟨⟨g, hg, hx, hh⟩, fun g' hg' hw' k hk hh' => hwx g' hg' g hg hw' hx _ _ hh' (hh k hk) rfl⟩
  · have h : V a = false := by
      cases e : V a with
      | false => rfl
      | true => exact absurd (Rv.fstep_vacant hst e) hne
    obtain ⟨h1, h2⟩ := hV a h
    exact hw a h1 h2

end safecc.Compiler.EmitProof
