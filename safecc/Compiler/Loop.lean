-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.MachineLoop
import safecc.EndToEnd

/-!
# The behaviour of a program that makes every number of turns of a loop

The C machine that gets to a state in which it still runs, after any number of steps (`Machine.Gets`), never fails and never ends, and the events
it shows are those of the memories it gets to.
-/

namespace safecc.Compiler

open safecc.C safecc.C.Machine

variable {ctx : Ctx Stmt}

theorem grows_switchTarget (dm : DataModel) (b : Stmt) (v : Value) : Interp.Grows (Interp.switchTarget dm b v) := by
  unfold Interp.switchTarget; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_switchTarget _ _ _)

theorem grows_step (s : State) : Interp.Grows (Machine.step ctx s) := by
  match s with
  | .lv env e k => cases e <;> simp only [Machine.step] <;> grows
  | .rv env e k => cases e <;> simp only [Machine.step] <;> grows
  | .args env es k => cases es <;> simp only [Machine.step] <;> grows
  | .stmt env s tgt k => cases s <;> cases tgt <;> simp only [Machine.step] <;> grows
  | .call .. => simp only [Machine.step]; grows
  | .retLv p [] | .retRv v [] | .retArgs vs [] | .out o [] => simp only [Machine.step]; grows
  | .retLv p (f :: k) => cases f <;> simp only [Machine.step] <;> grows
  | .retRv v (f :: k) => cases f <;> simp only [Machine.step] <;> grows
  | .retArgs vs (f :: k) => cases f <;> simp only [Machine.step] <;> grows
  | .out o (f :: k) => cases f <;> simp only [Machine.step] <;> grows

/-- The steps of the C machine only add events. -/
theorem cLTS_eventsGrow (ctx : Ctx Stmt) : (cLTS ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((grows_step s.1).prop h)

theorem cLTS_run {n : Nat} : ∀ {s s' : State} {m m' : Mem}, Machine.run ctx n s m = .ok (s', m') → s'.isFinal = false →
    (cLTS ctx).run n (s, m) = .ok (s', m') := by
  induction n with
  | zero => intro s s' m m' h _; cases h; rfl
  | succ n ih =>
    intro s s' m m' h hf
    by_cases hs : s.isFinal = true
    · simp only [Machine.run, hs, ite_true] at h
      cases h
      rw [hs] at hf; cases hf
    · have hn : (cLTS ctx).final (s, m) = none := by
        cases hc : (cLTS ctx).final (s, m) with
        | none => rfl
        | some _ => exact absurd (cLTS_final_isFinal hc) hs
      simp only [Machine.run, hs, Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i s1 m1 hst
        rw [LTS.run_succ hn (by simpa [cLTS] using hst)]
        exact ih h hf
      · cases h

theorem cLTS_nonfinal {s : State} {m : Mem} (h : s.isFinal = false) : (cLTS ctx).final (s, m) = none := by
  cases hc : (cLTS ctx).final (s, m) with
  | none => rfl
  | some _ => rw [cLTS_final_isFinal hc] at h; cases h

/-- **A machine that gets to every turn** never fails, never ends, and shows exactly the events of the memories it gets to. `T n m'` says
that it gets to the memory `m'` with `n` steps or more. -/
theorem loops_behaviour {s : State} {m : Mem} {T : Nat → Mem → Prop} (hT : ∀ n m', T n m' → Gets ctx n s m m')
    (h : ∀ n, ∃ m', T n m') :
    let L := cLTS ctx
    let s0 := ((s, m) : L.S)
    L.Safe s0 ∧ L.Diverges s0 ∧ ∀ tr, L.Observes s0 tr ↔ ∃ n m', T n m' ∧ tr <+: m'.events.reverse := by
  intro L s0
  have hdiv : L.Diverges s0 := by
    intro n
    obtain ⟨m', hm⟩ := h n
    obtain ⟨j, s', hj, hr, hf⟩ := hT n m' hm
    exact LTS.run_nonfinal_before (cLTS_run hr hf) (cLTS_nonfinal hf) hj
  refine ⟨hdiv.safe, hdiv, fun tr => ⟨fun ⟨n, s', hr, hp⟩ => ?_, fun ⟨n, m', hm, hp⟩ => ?_⟩⟩
  · obtain ⟨m', hm⟩ := h n
    obtain ⟨j, s1, hj, hr1, hf⟩ := hT n m' hm
    exact ⟨n, m', hm, hp.trans (LTS.run_events_mono (cLTS_eventsGrow ctx) hr (cLTS_run hr1 hf) hj)⟩
  · obtain ⟨j, s1, hj, hr1, hf⟩ := hT n m' hm
    exact ⟨j, _, cLTS_run hr1 hf, hp⟩

end safecc.Compiler
