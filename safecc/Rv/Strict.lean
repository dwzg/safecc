-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Exit

/-!
# The machine that faults on misaligned accesses

The RISC-V Unprivileged ISA (chapter "RV32I", "Load and Store
Instructions") leaves it to the execution environment what a load or store
at an address that is no multiple of its width does: it may be performed,
or raise an exception. `Config.aligned` chooses between the two, and
`Config.strict` is the machine that faults.

A theorem about the strict machine says more than the same one about the
other. A step of the strict machine is a step of the other one, with the
same result (`strict_step`). So where the strict machine never faults, the
other one never does either, and behaves alike: it terminates with the same
exit status and trace, or diverges with the same traces (`strict_run`). The
converse does not hold: a run of the other machine may have a misaligned
access.
-/

namespace safecc.Rv

open safecc.C (Fault Event)

/-- The machine `cfg`, but with a fault at a misaligned load or store. -/
def Config.strict (cfg : Config) : Config := { cfg with aligned := true }

/-- The machine `cfg`, but without that fault: it performs the access byte
by byte. -/
def Config.lax (cfg : Config) : Config := { cfg with aligned := false }

theorem Config.strict_withAligned (cfg : Config) (τ : Bool) :
    cfg.strict.withAligned τ = cfg.withAligned τ := rfl

theorem Config.strict_strict (cfg : Config) : cfg.strict.strict = cfg.strict := rfl

theorem Config.withAligned_true (cfg : Config) : cfg.withAligned true = cfg.strict := rfl

theorem Config.withAligned_false (cfg : Config) : cfg.withAligned false = cfg.lax := rfl

variable {cfg : Config}

/-- An instruction that the strict machine executes, the other one executes
with the same result. -/
theorem strict_exec {s s' : State} {i : Instr} (h : exec cfg.strict s i = .ok s') :
    exec cfg.lax s i = .ok s' := by
  cases i with
  | load op rd rs1 off =>
    simp only [exec] at h ⊢
    split at h
    · cases h
    · exact h
  | store op rs1 rs2 off =>
    simp only [exec] at h ⊢
    split at h
    · cases h
    · exact h
  | _ => exact h

/-- **A step of the strict machine is a step of the other one**, with the
same result, for the machine that fetches its instructions from memory. -/
theorem strict_step {s s' : State} (h : fstep cfg.strict s = .ok s') : fstep cfg.lax s = .ok s' := by
  have key : ∀ o : Option Instr,
      (match o with
        | some i => if i.valid cfg.xlen then exec cfg.strict s i else .error (.stuck "rv: illegal instruction")
        | none => .error (.stuck "rv: illegal instruction")) = Except.ok s' →
      (match o with
        | some i => if i.valid cfg.xlen then exec cfg.lax s i else .error (.stuck "rv: illegal instruction")
        | none => .error (.stuck "rv: illegal instruction")) = Except.ok s' := by
    intro o ho
    cases o with
    | none => cases ho
    | some i =>
      dsimp only at ho ⊢
      split at ho
      · rename_i hv; rw [if_pos hv]; exact strict_exec ho
      · cases ho
  by_cases hc : s.pc % 4 = 0 ∧ cfg.rom s.pc = true
  · have h1 : fstep cfg.strict s = _ := if_pos hc
    have h2 : fstep cfg.lax s = _ := if_pos hc
    rw [h1] at h; rw [h2]
    exact key _ h
  · have h1 : fstep cfg.strict s = _ := if_neg hc
    rw [h1] at h; cases h

theorem strict_runs : ∀ (n : Nat) {s s' : State}, (eflts cfg.strict).run n s = .ok s' →
    (eflts cfg.lax).run n s = .ok s'
  | 0, _, _, h => h
  | n + 1, s, s', h => by
    have hfe : (eflts cfg.lax).final s = (eflts cfg.strict).final s := rfl
    cases hf : (eflts cfg.strict).final s with
    | some v =>
      rw [Compiler.LTS.run_final hf] at h
      rw [Compiler.LTS.run_final (hfe.trans hf)]
      exact h
    | none =>
      cases hs : fstep cfg.strict s with
      | error f => simp only [Compiler.LTS.run, hf, show (eflts cfg.strict).step s = .error f from hs] at h; cases h
      | ok x =>
        rw [Compiler.LTS.run_succ hf (show (eflts cfg.strict).step s = .ok x from hs)] at h
        rw [Compiler.LTS.run_succ (hfe.trans hf) (show (eflts cfg.lax).step s = .ok x from strict_step hs)]
        exact strict_runs n h

/-- **Nothing is lost by the strict machine**: where it never faults, the
machine that performs misaligned accesses never faults either, and
terminates, diverges and produces traces exactly as the strict one, in an
execution environment with `exit` (`eflts`). -/
theorem strict_run {s : State} (h : (eflts cfg.strict).Safe s) :
    (eflts cfg.lax).Safe s ∧
    (∀ v tr, (eflts cfg.lax).Terminates s v tr ↔ (eflts cfg.strict).Terminates s v tr) ∧
    ((eflts cfg.lax).Diverges s ↔ (eflts cfg.strict).Diverges s) ∧
    (∀ tr, (eflts cfg.lax).Observes s tr ↔ (eflts cfg.strict).Observes s tr) := by
  have hr : ∀ n, (eflts cfg.lax).run n s = (eflts cfg.strict).run n s := by
    intro n
    cases hc : (eflts cfg.strict).run n s with
    | error f => exact absurd hc (h n f)
    | ok s' => exact strict_runs n hc
  refine ⟨fun n f => by rw [hr]; exact h n f, fun v tr => ?_, ?_, fun tr => ?_⟩
  · constructor
    · rintro ⟨n, x, h1, h2, h3⟩; exact ⟨n, x, (hr n).symm.trans h1, h2, h3⟩
    · rintro ⟨n, x, h1, h2, h3⟩; exact ⟨n, x, (hr n).trans h1, h2, h3⟩
  · constructor
    · intro hd n
      obtain ⟨x, h1, h2⟩ := hd n
      exact ⟨x, (hr n).symm.trans h1, h2⟩
    · intro hd n
      obtain ⟨x, h1, h2⟩ := hd n
      exact ⟨x, (hr n).trans h1, h2⟩
  · constructor
    · rintro ⟨n, x, h1, h2⟩; exact ⟨n, x, (hr n).symm.trans h1, h2⟩
    · rintro ⟨n, x, h1, h2⟩; exact ⟨n, x, (hr n).trans h1, h2⟩

end safecc.Rv
