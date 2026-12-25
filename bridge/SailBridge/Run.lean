-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Agree

/-!
# A run

safecc's `frun` steps the machine that fetches from memory until `pc` is
the address `main` returns to (`Config.halt`), for at most `n` steps.
`sailRun` steps the Sail model the same way, and `frun_agree` iterates
`try_step_agree`: the two runs end in states that agree.

The assumptions of the step theorem must hold at every step. They are
stated in terms of safecc's configuration and states and of the model's
PMA regions, which a step does not change:
- `CodeOk`, about the layout alone: safecc's read-only memory, which is
  the only memory its machine fetches from, is above the model's devices
  and in executable regions;
- `RunOk`, along safecc's run: every load and store a step performs is
  to readable or writable memory outside safecc's device regions, or to
  a register of the CLINT (`DataOk`). It is asked only of steps that
  `fstep` takes without a fault.

`RunOk` follows from the memory map (`RunOk.of_memOk`): safecc's machine
faults on an access to a vacant address, and, where it checks that
(`Config.aligned`), on a misaligned one. So a run without a fault
accesses only device registers and addresses that are not vacant, and
`MemOk` asks that those are the CLINT's registers and readable and
writable memory of the model. The compiler's theorem
(`toRv_correct`) gives the run without a fault, on a machine whose memory
is the program's own (`SailBridge.Map` has the model's side).
-/

set_option autoImplicit false

namespace SailBridge

open_model

variable {c0 : Clint}

/-- The model, stepped at most `n` times, stopping when `PC` is `halt`:
`frun`'s loop, on the model. The first argument of `try_step`, the number
of the step, does not affect the theorems (they hold for any). -/
noncomputable def sailRun (halt : Nat) : Nat → SState → Except Stop SState
  | 0, σ => .ok σ
  | n + 1, σ => if (σ.read .PC).toNat = halt then .ok σ else
    match run (try_step n false) σ with
    | .ok (_, σ') => sailRun halt n σ'
    | .error e => .error e

/-- The code is where the model can fetch it: every address safecc's
machine fetches from (a multiple of 4 in its read-only memory) is above
the model's devices, and the word there is in an executable region of the
PMA regions `R`. -/
def CodeOk (cfg : safecc.Rv.Config) (R : List PMA_Region) : Prop :=
  ∀ a, a % 4 = 0 → cfg.rom a = true → 201326624 ≤ a ∧
    ∃ reg, matching_pma_region R (.Physaddr (pbits% (BitVec.ofNat XLEN a))) 4 = some reg ∧
      reg.attributes.executable = true

/-- The states agree, and the model's CLINT registers are those the
machine's device events leave from the state `c0` (`Clint.run`). -/
structure AgreeDev (c0 : Clint) (s : safecc.Rv.State) (σ : SState) : Prop where
  agree : Agree s σ
  clint : clintOf σ = c0.run s.events.reverse

/-- Every load and store among the steps `frun` takes in at most `n` steps
from `s` has an address the step theorems cover (`DataOk`), for a CLINT
whose registers are those the machine's events leave from `c0`. -/
def RunOk (c0 : Clint) (cfg : safecc.Rv.Config) (R : List PMA_Region) : Nat → safecc.Rv.State → Prop
  | 0, _ => True
  | n + 1, s => s.pc = cfg.halt ∨ ∀ s', safecc.Rv.fstep cfg s = .ok s' →
      (∀ i, safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some i →
        DataOk (c0.run s.events.reverse) cfg R s i) ∧
        RunOk c0 cfg R n s'

/-- safecc's memory is memory of the model, and its device the model's
CLINT: an access of 1, 2, 4 or 8 bytes that safecc's machine performs
without a fault (one that is not `misaligned`, and reaches a device register
or no vacant byte, `vacantAccess`) is one the step theorems cover, as a load and as a store:
memory (`AccessOk`) or a register of the CLINT (`DevOk`). -/
def MemOk (cfg : safecc.Rv.Config) (R : List PMA_Region) : Prop :=
  ∀ a n, (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) → safecc.Rv.misaligned cfg a n = false →
    safecc.Rv.vacantAccess cfg a n = false →
    (AccessOk cfg R (·.readable) a n ∨ DevOk cfg R (·.readable) a n) ∧
      (AccessOk cfg R (·.writable) a n ∨ DevOk cfg R (·.writable) a n)

/-- The platform's input is the CLINT's, from the registers `c0`: a device
read returns the value of the register after the device events so far. -/
def InputOk (c0 : Clint) (pf : safecc.C.Platform) : Prop :=
  ∀ evs a n, safecc.C.Interp.inDevice pf a n = true → Clint.accepts a n = true →
    safecc.C.Interp.deviceBits pf evs a n = (c0.run evs).read a n

/-- The instruction a step of `fstep` decodes is the one it executes. -/
theorem exec_of_fstep {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) {s s' : safecc.Rv.State}
    {i : safecc.Rv.Instr} (hd : safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some i)
    (hs : safecc.Rv.fstep cfg s = .ok s') : safecc.Rv.exec cfg s i = .ok s' := by
  unfold safecc.Rv.fstep at hs
  rw [hX, hd] at hs
  split at hs
  · simp only at hs
    split at hs
    · exact hs
    · cases hs
  · cases hs

/-- **The assumption on a step's data follows from the memory map.**
safecc's machine faults on a load from or a store to a vacant address, so
the load or store of an instruction it executes is to a device register
or to an address that is not vacant: with `MemOk`, and a device read that
returns the value of the CLINT `c` (`hi`), the step theorems cover it. -/
theorem DataOk.of_memOk {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) {R : List PMA_Region}
    (hm : MemOk cfg R) {c : Clint} {s s' : safecc.Rv.State} {i : safecc.Rv.Instr}
    (hi : ∀ a n, safecc.C.Interp.inDevice cfg.platform a n = true → Clint.accepts a n = true →
      safecc.C.Interp.deviceBits cfg.platform s.events.reverse a n = c.read a n)
    (he : safecc.Rv.exec cfg s i = .ok s') : DataOk c cfg R s i := by
  cases i <;> try trivial
  case load o rd rs1 off =>
    simp only [safecc.Rv.exec, hX] at he
    split at he
    · cases he
    rename_i hma
    split at he
    · cases he
    · rename_i hv
      rcases (hm (safecc.Rv.trunc XLEN (s.get rs1 + off)) o.bytes
        (by cases o <;> simp [safecc.Rv.LdOp.bytes]) (by simpa using hma) (by simpa using hv)).1 with h | h
      · exact .inl h
      · exact .inr ⟨h, hi _ _ h.1 h.2.1⟩
  case store o rs1 rs2 off =>
    simp only [safecc.Rv.exec, hX] at he
    split at he
    · cases he
    rename_i hma
    split at he
    · cases he
    · split at he
      · cases he
      · rename_i hv
        exact (hm _ _ (by cases o <;> simp [safecc.Rv.StOp.bytes]) (by simpa using hma)
          (by simpa using hv)).2

/-- **The run assumptions follow from the memory map.** With `MemOk`, and
the CLINT's input (`InputOk`), the step theorems cover the loads and
stores of every step the machine takes (`DataOk.of_memOk`). -/
theorem RunOk.of_memOk {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) {R : List PMA_Region}
    (hm : MemOk cfg R) (hi : InputOk c0 cfg.platform) :
    ∀ (n : Nat) (s : safecc.Rv.State), RunOk c0 cfg R n s
  | 0, _ => trivial
  | n + 1, _ => .inr fun _ hs => ⟨fun _ hd =>
      DataOk.of_memOk hX hm (fun a k h1 h2 => hi _ a k h1 h2) (exec_of_fstep hX hd hs),
    RunOk.of_memOk hX hm hi n _⟩

/-- **A run agrees.** From states that agree, the CLINT included
(`AgreeDev`), in the configuration `MConfig`, with the code where the
model can fetch it (`CodeOk`): if
safecc's `frun` reaches `s'` in at most `n` steps, whose loads and stores
the step theorems cover (`RunOk`), then the Sail model, stepped the same
way, reaches a state that agrees with `s'`, in the configuration
`MConfig` and with the same PMA regions. -/
theorem frun_agree {cfg : safecc.Rv.Config} (hX : cfg.xlen = XLEN) (R : List PMA_Region)
    (hcode : CodeOk cfg R)
    (n : Nat) : ∀ {s s' : safecc.Rv.State} {σ : SState}, AgreeDev c0 s σ → MConfig σ →
      σ.read .pma_regions = R → RunOk c0 cfg R n s → safecc.Rv.frun cfg n s = .ok s' →
      ∃ σ', sailRun cfg.halt n σ = .ok σ' ∧ AgreeDev c0 s' σ' ∧ MConfig σ' ∧ σ'.read .pma_regions = R := by
  induction n with
  | zero =>
    intro s s' σ hag hc hR _ hrun
    simp only [safecc.Rv.frun, Except.ok.injEq] at hrun
    subst hrun
    exact ⟨σ, rfl, hag, hc, hR⟩
  | succ n ih =>
    intro s s' σ hag hc hR hok hrun
    simp only [safecc.Rv.frun] at hrun
    simp only [sailRun, hag.agree.pc]
    split at hrun
    · rename_i hh
      simp only [Except.ok.injEq] at hrun
      subst hrun
      exact ⟨σ, by simp [hh], hag, hc, hR⟩
    · rename_i hh
      rcases hok with hok | hok
      · exact absurd hok hh
      split at hrun
      · rename_i s1 hs
        obtain ⟨hdata, hnext⟩ := hok s1 hs
        have hpc : σ.read .PC = BitVec.ofNat XLEN s.pc := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, hag.agree.pc, Nat.mod_eq_of_lt]
          rw [← hag.agree.pc]; exact (σ.read .PC).isLt
        -- safecc fetched: `pc` is a multiple of 4 in read-only memory
        have hfetch : s.pc % 4 = 0 ∧ cfg.rom s.pc = true := by
          unfold safecc.Rv.fstep at hs
          split at hs
          · assumption
          · cases hs
        obtain ⟨hlo, reg, hpma, hx⟩ := hcode s.pc hfetch.1 hfetch.2
        -- the instruction safecc decodes
        have hdec : ∃ i, safecc.Rv.decode XLEN (safecc.C.Mem.leValue (s.read s.pc 4)) = some i := by
          unfold safecc.Rv.fstep at hs
          rw [hX] at hs
          simp only [hfetch.1, hfetch.2, and_self, ↓reduceIte] at hs
          split at hs
          · exact ⟨_, by assumption⟩
          · cases hs
        obtain ⟨i, hd⟩ := hdec
        obtain ⟨σ1, hstep, hag1, hc1, hR1, hcs⟩ := try_step_agree hX n hag.agree hc hd hs
          (by rw [hR, hpc]; exact hpma) hx hlo (by rw [hR, hag.clint]; exact hdata i hd)
        obtain ⟨σ', hrun', hag', hc', hR'⟩ := ih ⟨hag1, hcs.run hag.clint⟩ hc1 (hR1.trans hR) hnext hrun
        refine ⟨σ', ?_, hag', hc', hR'⟩
        simp only [hh, ↓reduceIte, hstep]
        exact hrun'
      · cases hrun

end SailBridge
