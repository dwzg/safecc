-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Agree

/-!
# A run

safecc's `frun` steps the machine that fetches from memory until `pc` is
the address `main` returns to (`Config.halt`), for at most `n` steps.
`sailRun` steps the Sail model the same way, and `frun_agree` iterates
`try_step_agree`: the two runs end in states that agree.

The assumptions of the step theorem must hold at every step. `RunOk`
states them along safecc's run, in terms of safecc's states and the
model's PMA regions, which a step does not change: the code is in
executable memory above the model's devices, and every load and store
is aligned, outside safecc's device regions, and in readable or writable
memory. Discharging `RunOk` for compiled programs, from the layout of
their image and the compiler's guarantees about the addresses it
accesses, is future work.
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- The model, stepped at most `n` times, stopping when `PC` is `halt`:
`frun`'s loop, on the model. The first argument of `try_step`, the number
of the step, does not affect the theorems (they hold for any). -/
noncomputable def sailRun (halt : Nat) : Nat → SState → Except Stop SState
  | 0, σ => .ok σ
  | n + 1, σ => if (σ.read .PC).toNat = halt then .ok σ else
    match run (try_step n false) σ with
    | .ok (_, σ') => sailRun halt n σ'
    | .error e => .error e

/-- What `try_step_agree` assumes of a step from `s`, with the PMA regions
`R`: the instruction is in an executable region above the model's
devices, and if it is a load or a store, its address is one the step
theorems cover (`DataOk`). -/
def StepOk (cfg : safecc.Rv.Config) (R : List PMA_Region) (s : safecc.Rv.State) : Prop :=
  201326624 ≤ s.pc ∧
    (∃ reg, matching_pma_region R (.Physaddr (BitVec.ofNat 64 s.pc)) 4 = some reg ∧
      reg.attributes.executable = true) ∧
    ∀ i, safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some i → DataOk cfg R s i

/-- Every step `frun` takes in at most `n` steps from `s` satisfies
`StepOk`. -/
def RunOk (cfg : safecc.Rv.Config) (R : List PMA_Region) : Nat → safecc.Rv.State → Prop
  | 0, _ => True
  | n + 1, s => s.pc = cfg.halt ∨ (StepOk cfg R s ∧ ∀ s', safecc.Rv.fstep cfg s = .ok s' → RunOk cfg R n s')

/-- **A run agrees.** From states that agree, in the configuration
`MConfig`: if safecc's `frun` reaches `s'` in at most `n` steps, each of
which satisfies `StepOk`, then the Sail model, stepped the same way,
reaches a state that agrees with `s'`, in the configuration `MConfig`
and with the same PMA regions. -/
theorem frun_agree {cfg : safecc.Rv.Config} (hX : cfg.xlen = 64) (R : List PMA_Region)
    (n : Nat) : ∀ {s s' : safecc.Rv.State} {σ : SState}, Agree s σ → MConfig σ → σ.read .pma_regions = R →
      RunOk cfg R n s → safecc.Rv.frun cfg n s = .ok s' →
      ∃ σ', sailRun cfg.halt n σ = .ok σ' ∧ Agree s' σ' ∧ MConfig σ' ∧ σ'.read .pma_regions = R := by
  induction n with
  | zero =>
    intro s s' σ hag hc hR _ hrun
    simp only [safecc.Rv.frun, Except.ok.injEq] at hrun
    subst hrun
    exact ⟨σ, rfl, hag, hc, hR⟩
  | succ n ih =>
    intro s s' σ hag hc hR hok hrun
    simp only [safecc.Rv.frun] at hrun
    simp only [sailRun, hag.pc]
    split at hrun
    · rename_i hh
      simp only [Except.ok.injEq] at hrun
      subst hrun
      exact ⟨σ, by simp [hh], hag, hc, hR⟩
    · rename_i hh
      rcases hok with hok | ⟨⟨hlo, ⟨reg, hpma, hx⟩, hdata⟩, hnext⟩
      · exact absurd hok hh
      split at hrun
      · rename_i s1 hs
        have hpc : σ.read .PC = BitVec.ofNat 64 s.pc := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, hag.pc, Nat.mod_eq_of_lt]
          rw [← hag.pc]; exact (σ.read .PC).isLt
        -- the instruction safecc decodes
        have hdec : ∃ i, safecc.Rv.decode 64 (safecc.C.Mem.leValue (s.read s.pc 4)) = some i := by
          unfold safecc.Rv.fstep at hs
          rw [hX] at hs
          split at hs
          · split at hs
            · exact ⟨_, by assumption⟩
            · cases hs
          · cases hs
        obtain ⟨i, hd⟩ := hdec
        obtain ⟨σ1, hstep, hag1, hc1, hR1⟩ := try_step_agree hX n hag hc hd hs
          (by rw [hR, hpc]; exact hpma) hx hlo (by rw [hR]; exact hdata i hd)
        obtain ⟨σ', hrun', hag', hc', hR'⟩ := ih hag1 hc1 (hR1.trans hR) (hnext s1 hs) hrun
        refine ⟨σ', ?_, hag', hc', hR'⟩
        simp only [hh, ↓reduceIte, hstep]
        exact hrun'
      · cases hrun

end SailBridge
