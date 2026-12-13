-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Machine

/-!
# Behaviours of transition systems, and forward simulation

Every language of the compiler pipeline is given a small-step semantics as
a deterministic transition system with faults (`LTS`). This module defines
the observable behaviour of such a system and proves the theorem every
compiler pass relies on (`FwdSim.preserves`): a forward simulation from a
source that does not fail into a target whose trace only grows fixes the
target's behaviour completely. It terminates exactly when the source does,
with the same exit status and trace; otherwise both diverge with the same
trace prefixes; and the target does not fail.

See `docs/planning/04-compiler.md`.
-/

namespace safecc.Compiler

open safecc.C

/-- A deterministic transition system with faults: a step function, final
states with their exit status, and the observable events so far, oldest
first. Final states do not step. -/
structure LTS where
  S : Type
  step : S → Except Fault S
  final : S → Option Int
  events : S → List Event

namespace LTS

variable (L : LTS)

/-- Take at most `n` steps, stopping at a final state. -/
def run : Nat → L.S → Except Fault L.S
  | 0, s => .ok s
  | n + 1, s =>
    match L.final s with
    | some _ => .ok s
    | none =>
      match L.step s with
      | .ok s' => run n s'
      | .error f => .error f

/-- The system never faults from `s`. -/
def Safe (s : L.S) : Prop := ∀ n f, L.run n s ≠ .error f

/-- From `s`, the system reaches a final state with status `v` and trace
`tr`. -/
def Terminates (s : L.S) (v : Int) (tr : List Event) : Prop :=
  ∃ n s', L.run n s = .ok s' ∧ L.final s' = some v ∧ L.events s' = tr

/-- From `s`, the system runs forever without faulting. -/
def Diverges (s : L.S) : Prop :=
  ∀ n, ∃ s', L.run n s = .ok s' ∧ L.final s' = none

/-- From `s`, the system produces a trace that starts with `tr`. -/
def Observes (s : L.S) (tr : List Event) : Prop :=
  ∃ n s', L.run n s = .ok s' ∧ tr <+: L.events s'

/-- Steps only append to the trace. -/
def EventsGrow : Prop := ∀ s s', L.step s = .ok s' → L.events s <+: L.events s'

variable {L}

theorem run_final {s : L.S} {v : Int} (h : L.final s = some v) (n : Nat) : L.run n s = .ok s := by
  cases n <;> simp [run, h]

theorem run_succ {s s' : L.S} (h : L.final s = none) (hs : L.step s = .ok s') (n : Nat) :
    L.run (n + 1) s = L.run n s' := by
  simp [run, h, hs]

theorem run_add (a b : Nat) (s : L.S) :
    L.run (a + b) s =
      (match L.run a s with
       | .ok s' => L.run b s'
       | .error f => .error f) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    cases hf : L.final s with
    | some v => simp [run, hf, run_final hf]
    | none =>
      cases h : L.step s with
      | ok s' => simp [run, hf, h, ih]
      | error f => simp [run, hf, h]

theorem run_add_ok {a b : Nat} {s s' : L.S} (h : L.run a s = .ok s') :
    L.run (a + b) s = L.run b s' := by
  rw [run_add, h]

theorem run_mono_final {a b : Nat} {s s' : L.S} {v : Int} (h : L.run a s = .ok s')
    (hf : L.final s' = some v) (hab : a ≤ b) : L.run b s = .ok s' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [run_add_ok h, run_final hf]

theorem run_mono_error {a b : Nat} {s : L.S} {f : Fault} (h : L.run a s = .error f)
    (hab : a ≤ b) : L.run b s = .error f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [run_add, h]

/-- In a system whose trace only grows, a state reached later has a longer
trace. -/
theorem run_events_mono (hg : L.EventsGrow) {a b : Nat} {s x y : L.S}
    (hx : L.run a s = .ok x) (hy : L.run b s = .ok y) (hab : a ≤ b) :
    L.events x <+: L.events y := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [run_add_ok hx] at hy
  clear hx hab
  induction c generalizing x with
  | zero => cases hy; exact List.prefix_refl _
  | succ c ih =>
    cases hf : L.final x with
    | some v => rw [run_final hf] at hy; cases hy; exact List.prefix_refl _
    | none =>
      cases h : L.step x with
      | ok x' =>
        rw [run_succ hf h] at hy
        exact (hg x x' h).trans (ih hy)
      | error f => simp [run, hf, h] at hy

/-- If a run of `b` steps ends in a non-final state, every shorter run ends
in a non-final state too. -/
theorem run_nonfinal_before {a b : Nat} {s y : L.S} (hy : L.run b s = .ok y)
    (hyf : L.final y = none) (hab : a ≤ b) : ∃ x, L.run a s = .ok x ∧ L.final x = none := by
  cases hx : L.run a s with
  | error f => rw [run_mono_error hx hab] at hy; cases hy
  | ok x =>
    cases hxf : L.final x with
    | none => exact ⟨x, rfl, hxf⟩
    | some v => rw [run_mono_final hx hxf hab] at hy; cases hy; simp_all

/-- A system that does not fault either terminates or diverges. -/
theorem Safe.terminates_or_diverges {s : L.S} (hs : L.Safe s) :
    (∃ v tr, L.Terminates s v tr) ∨ L.Diverges s := by
  by_cases h : ∃ n s', L.run n s = .ok s' ∧ L.final s' ≠ none
  · obtain ⟨n, s', hr, hf⟩ := h
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hf
    exact Or.inl ⟨v, L.events s', n, s', hr, hv, rfl⟩
  · refine Or.inr fun n => ?_
    cases hr : L.run n s with
    | error f => exact absurd hr (hs n f)
    | ok s' =>
      refine ⟨s', rfl, ?_⟩
      cases hf : L.final s' with
      | none => rfl
      | some v => exact absurd ⟨n, s', hr, by simp [hf]⟩ h

theorem Terminates.unique {s : L.S} {v w : Int} {tr tr' : List Event}
    (h1 : L.Terminates s v tr) (h2 : L.Terminates s w tr') : v = w ∧ tr = tr' := by
  obtain ⟨n, x, hx, hxf, rfl⟩ := h1
  obtain ⟨m, y, hy, hyf, rfl⟩ := h2
  rcases Nat.le_total n m with h | h
  · rw [run_mono_final hx hxf h] at hy; cases hy; simp_all
  · rw [run_mono_final hy hyf h] at hx; cases hx; simp_all

theorem Terminates.not_diverges {s : L.S} {v : Int} {tr : List Event}
    (h : L.Terminates s v tr) (hd : L.Diverges s) : False := by
  obtain ⟨n, x, hx, hxf, _⟩ := h
  obtain ⟨y, hy, hyf⟩ := hd n
  rw [hx] at hy; cases hy; simp_all

theorem Terminates.safe {s : L.S} {v : Int} {tr : List Event} (h : L.Terminates s v tr) :
    L.Safe s := by
  obtain ⟨n, x, hx, hxf, _⟩ := h
  intro m f hm
  rcases Nat.le_total m n with hmn | hmn
  · rw [run_mono_error hm hmn] at hx; cases hx
  · rw [run_mono_final hx hxf hmn] at hm; cases hm

theorem Diverges.safe {s : L.S} (h : L.Diverges s) : L.Safe s := by
  intro n f hn
  obtain ⟨x, hx, _⟩ := h n
  rw [hn] at hx; cases hx

end LTS

/-- A forward simulation from `A` into `B`. Every step of `A` from a state
related to `b` is matched by at least one step of `B`, or by none if the
measure decreases. Related states agree on the trace, and on finality and
exit status unless the source is stuck: it neither ends nor steps, so a
safe run never reaches it, and a later pass may relate it to a state that
ends. -/
structure FwdSim (A B : LTS) where
  R : A.S → B.S → Prop
  measure : A.S → Nat
  final : ∀ {a b}, R a b → ((A.final a).isSome ∨ ∃ a', A.step a = .ok a') →
    B.final b = A.final a
  events : ∀ {a b}, R a b → B.events b = A.events a
  step : ∀ {a b a'}, R a b → A.final a = none → A.step a = .ok a' →
    (∃ n b', B.run (n + 1) b = .ok b' ∧ R a' b') ∨ (measure a' < measure a ∧ R a' b)

namespace FwdSim

variable {A B : LTS} (sim : FwdSim A B)

/-- Every state a run of `A` reaches is related to a state a run of `B`
reaches. -/
theorem reach {n : Nat} {a a' : A.S} {b : B.S} (hab : sim.R a b) (h : A.run n a = .ok a') :
    ∃ m b', B.run m b = .ok b' ∧ sim.R a' b' := by
  induction n generalizing a b with
  | zero => cases h; exact ⟨0, b, rfl, hab⟩
  | succ n ih =>
    cases hf : A.final a with
    | some v => rw [LTS.run_final hf] at h; cases h; exact ⟨0, b, rfl, hab⟩
    | none =>
      cases hs : A.step a with
      | error f => simp [LTS.run, hf, hs] at h
      | ok a1 =>
        rw [LTS.run_succ hf hs] at h
        rcases sim.step hab hf hs with ⟨k, b1, hb1, hr⟩ | ⟨_, hr⟩
        · obtain ⟨m, b', hb', hr'⟩ := ih hr h
          exact ⟨k + 1 + m, b', by rw [LTS.run_add_ok hb1, hb'], hr'⟩
        · exact ih hr h

/-- If `A` diverges, related runs of `B` get arbitrarily long. -/
theorem beyond : ∀ (m k : Nat) (a : A.S) (b : B.S), sim.measure a = k → sim.R a b →
    A.Diverges a → ∃ n m' a' b', m ≤ m' ∧ A.run n a = .ok a' ∧ B.run m' b = .ok b' ∧
      sim.R a' b' := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro a b hk hab hd
  cases m with
  | zero => exact ⟨0, 0, a, b, Nat.le_refl _, rfl, rfl, hab⟩
  | succ m =>
    obtain ⟨a0, ha0, hf⟩ := hd 0
    cases ha0
    have h1 := hd 1
    cases hs : A.step a with
    | error f => obtain ⟨_, h, _⟩ := h1; simp [LTS.run, hf, hs] at h
    | ok a1 =>
      have hd1 : A.Diverges a1 := fun n => by
        obtain ⟨x, hx, hxf⟩ := hd (n + 1)
        rw [LTS.run_succ hf hs] at hx
        exact ⟨x, hx, hxf⟩
      rcases sim.step hab hf hs with ⟨j, b1, hb1, hr⟩ | ⟨hlt, hr⟩
      · by_cases hle : m + 1 ≤ j + 1
        · exact ⟨1, j + 1, a1, b1, hle, by rw [LTS.run_succ hf hs]; rfl, hb1, hr⟩
        · obtain ⟨n, m', a', b', hm', ha', hb', hr'⟩ :=
            ihm (m + 1 - (j + 1)) (by omega) _ a1 b1 rfl hr hd1
          exact ⟨n + 1, j + 1 + m', a', b', by omega, by rw [LTS.run_succ hf hs]; exact ha',
            by rw [LTS.run_add_ok hb1, hb'], hr'⟩
      · obtain ⟨n, m', a', b', hm', ha', hb', hr'⟩ :=
          ihk (sim.measure a1) (by omega) a1 b rfl hr hd1
        exact ⟨n + 1, m', a', b', hm', by rw [LTS.run_succ hf hs]; exact ha', hb', hr'⟩

theorem terminates {a : A.S} {b : B.S} (hab : sim.R a b) {v : Int} {tr : List Event}
    (h : A.Terminates a v tr) : B.Terminates b v tr := by
  obtain ⟨n, a', ha', hf, he⟩ := h
  obtain ⟨m, b', hb', hr⟩ := sim.reach hab ha'
  exact ⟨m, b', hb', by rw [sim.final hr (.inl (by rw [hf]; rfl)), hf],
    by rw [sim.events hr, he]⟩

theorem diverges {a : A.S} {b : B.S} (hab : sim.R a b) (h : A.Diverges a) : B.Diverges b := by
  intro m
  obtain ⟨n, m', a', b', hm, ha', hb', hr⟩ := sim.beyond m _ a b rfl hab h
  have hb'f : B.final b' = none := by
    obtain ⟨x, hx, hxf⟩ := h n
    rw [ha'] at hx; cases hx
    have hst : ∃ a'', A.step a' = .ok a'' := by
      obtain ⟨y, hy, -⟩ := h (n + 1)
      rw [LTS.run_add_ok ha'] at hy
      cases hs : A.step a' with
      | ok a'' => exact ⟨a'', rfl⟩
      | error f => simp [LTS.run, hxf, hs] at hy
    rw [sim.final hr (.inr hst), hxf]
  exact LTS.run_nonfinal_before hb' hb'f hm

/-- **Forward simulation and determinism fix the target's behaviour.** If
the source does not fault, neither does the target; it terminates exactly
when the source does, with the same status and trace; it diverges exactly
when the source does; and it produces the same trace prefixes. -/
theorem preserves (hg : B.EventsGrow) {a : A.S} {b : B.S} (hab : sim.R a b) (hs : A.Safe a) :
    B.Safe b ∧
    (∀ v tr, A.Terminates a v tr ↔ B.Terminates b v tr) ∧
    (A.Diverges a ↔ B.Diverges b) ∧
    (∀ tr, A.Observes a tr ↔ B.Observes b tr) := by
  have hsafe : B.Safe b := by
    rcases hs.terminates_or_diverges with ⟨v, tr, ht⟩ | hd
    · exact (sim.terminates hab ht).safe
    · exact (sim.diverges hab hd).safe
  refine ⟨hsafe, fun v tr => ⟨sim.terminates hab, fun hb => ?_⟩,
    ⟨sim.diverges hab, fun hb => ?_⟩, fun tr => ⟨fun ⟨n, a', ha', hp⟩ => ?_, fun hb => ?_⟩⟩
  · rcases hs.terminates_or_diverges with ⟨w, tr', ht⟩ | hd
    · obtain ⟨rfl, rfl⟩ := LTS.Terminates.unique (sim.terminates hab ht) hb
      exact ht
    · exact (hb.not_diverges (sim.diverges hab hd)).elim
  · rcases hs.terminates_or_diverges with ⟨w, tr', ht⟩ | hd
    · exact ((sim.terminates hab ht).not_diverges hb).elim
    · exact hd
  · obtain ⟨m, b', hb', hr⟩ := sim.reach hab ha'
    exact ⟨m, b', hb', by rw [sim.events hr]; exact hp⟩
  · obtain ⟨m, y, hy, hp⟩ := hb
    rcases hs.terminates_or_diverges with ⟨v, tr', ht⟩ | hd
    · obtain ⟨n, a', ha', haf, _⟩ := ht
      obtain ⟨k, b', hb', hr⟩ := sim.reach hab ha'
      have hbf : B.final b' = some v := by rw [sim.final hr (.inl (by rw [haf]; rfl)), haf]
      refine ⟨n, a', ha', ?_⟩
      rw [← sim.events hr]
      rcases Nat.le_total m k with hmk | hmk
      · exact hp.trans (LTS.run_events_mono hg hy hb' hmk)
      · rw [LTS.run_mono_final hb' hbf hmk] at hy; cases hy; exact hp
    · obtain ⟨n, m', a', b', hm, ha', hb', hr⟩ := sim.beyond m _ a b rfl hab hd
      exact ⟨n, a', ha', by
        rw [← sim.events hr]; exact hp.trans (LTS.run_events_mono hg hy hb' hm)⟩

end FwdSim


namespace LTS

/-! ## Projected traces

A target may observe less than its source: the hardware sees only the
accesses that reach a device (`Interp.deviceEvents`). A forward simulation
into it is one from the source with its trace projected (`mapEvents`); the
lemmas below give the behaviours of that system from the source's. -/

/-- The system with its trace mapped by `π`. -/
def mapEvents (L : LTS) (π : List Event → List Event) : LTS :=
  { L with events := fun s => π (L.events s) }

variable {L : LTS} {π : List Event → List Event}

theorem run_mapEvents (n : Nat) (s : L.S) : (L.mapEvents π).run n s = L.run n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hf : (L.mapEvents π).final = L.final := rfl
    have hs : (L.mapEvents π).step = L.step := rfl
    simp only [run, hf, hs]
    cases L.final s with
    | some _ => rfl
    | none =>
      cases L.step s with
      | ok s' => exact ih s'
      | error f => rfl

theorem safe_mapEvents {s : L.S} : (L.mapEvents π).Safe s ↔ L.Safe s := by
  simp only [Safe, run_mapEvents]
  exact Iff.rfl

theorem diverges_mapEvents {s : L.S} : (L.mapEvents π).Diverges s ↔ L.Diverges s := by
  simp only [Diverges, run_mapEvents]
  rfl

theorem terminates_mapEvents {s : L.S} {v : Int} {tr : List Event} :
    (L.mapEvents π).Terminates s v tr ↔ ∃ tr0, L.Terminates s v tr0 ∧ π tr0 = tr := by
  constructor
  · rintro ⟨n, s', hr, hf, he⟩
    exact ⟨L.events s', ⟨n, s', by rw [← run_mapEvents]; exact hr, hf, rfl⟩, he⟩
  · rintro ⟨_, ⟨n, s', hr, hf, rfl⟩, rfl⟩
    exact ⟨n, s', by rw [run_mapEvents]; exact hr, hf, rfl⟩

theorem observes_mapEvents {s : L.S} {tr : List Event} :
    (L.mapEvents π).Observes s tr ↔ ∃ n s', L.run n s = .ok s' ∧ tr <+: π (L.events s') := by
  simp only [Observes, run_mapEvents]
  rfl

/-! ## Traps

A checked semantics makes some faults defined: where a step fails with a
fault the system *traps* on, it moves to a state of its own choosing (a
final one, with the trap's status) instead of failing. A simulation whose
target fails with a trap fault whenever its source does lifts to the
checked systems (`FwdSim.withTraps`). -/

/-- `L` with the faults `trap` selects made defined: where a step of `L`
from `s` fails with the fault `f` and `trap s f` is a state, the system
moves there. -/
def withTraps (L : LTS) (trap : L.S → Fault → Option L.S) : LTS :=
  { L with step := fun s =>
      match L.step s with
      | .ok s' => .ok s'
      | .error f =>
        match trap s f with
        | some t => .ok t
        | none => .error f }

variable {trap : L.S → Fault → Option L.S}

theorem withTraps_step_ok {s s' : L.S} (h : L.step s = .ok s') :
    (L.withTraps trap).step s = .ok s' := by
  simp only [withTraps, h]

theorem withTraps_step_trap {s t : L.S} {f : Fault} (h : L.step s = .error f)
    (ht : trap s f = some t) : (L.withTraps trap).step s = .ok t := by
  simp only [withTraps, h, ht]

/-- A run of `L` that does not fail is a run of the checked system. -/
theorem run_withTraps_ok {n : Nat} {s s' : L.S} (h : L.run n s = .ok s') :
    (L.withTraps trap).run n s = .ok s' := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    cases hfs : L.final s with
    | some v =>
      rw [run_final hfs] at h
      cases h
      exact run_final (L := L.withTraps trap) hfs (n + 1)
    | none =>
      cases hs : L.step s with
      | error f => simp [run, hfs, hs] at h
      | ok s1 =>
        rw [run_succ hfs hs] at h
        exact (run_succ (L := L.withTraps trap) hfs (withTraps_step_ok hs) n).trans (ih h)

/-- The trace of the checked system only grows if that of `L` does and a
trap keeps it. -/
theorem withTraps_eventsGrow (hg : L.EventsGrow)
    (ht : ∀ s f t, trap s f = some t → L.events s <+: L.events t) :
    (L.withTraps trap).EventsGrow := by
  intro s s' h
  show L.events s <+: L.events s'
  cases hs : L.step s with
  | ok s1 =>
    rw [withTraps_step_ok hs] at h
    have e := Except.ok.inj h
    subst e
    exact hg s s1 hs
  | error f =>
    cases htr : trap s f with
    | some t =>
      rw [withTraps_step_trap hs htr] at h
      have e := Except.ok.inj h
      subst e
      exact ht s f t htr
    | none => simp [withTraps, hs, htr] at h

end LTS

namespace FwdSim

variable {A B : LTS}

/-- A simulation lifts to the checked systems when the target traps
wherever the source does: from a state related to one in which the source
fails with a trap fault, the target reaches a state in which it fails with
a trap fault too, and the states the two traps lead to are related. -/
def withTraps (sim : FwdSim A B) (ta : A.S → Fault → Option A.S)
    (tb : B.S → Fault → Option B.S)
    (keep : ∀ {a b f a'}, sim.R a b → A.final a = none → A.step a = .error f →
      ta a f = some a' → ∃ n b1 f' b', B.run n b = .ok b1 ∧ B.final b1 = none ∧
        B.step b1 = .error f' ∧ tb b1 f' = some b' ∧ sim.R a' b') :
    FwdSim (A.withTraps ta) (B.withTraps tb) where
  R := sim.R
  measure := sim.measure
  final := fun {a b} hab h => by
    show B.final b = A.final a
    cases hfa : A.final a with
    | some v => rw [← hfa]; exact sim.final hab (.inl (by rw [hfa]; rfl))
    | none =>
      rcases h with h | ⟨a', h⟩
      · rw [show (A.withTraps ta).final a = A.final a from rfl, hfa] at h; cases h
      · cases hs : A.step a with
        | ok a1 => rw [← hfa]; exact sim.final hab (.inr ⟨a1, hs⟩)
        | error f =>
          cases htr : ta a f with
          | none => simp [LTS.withTraps, hs, htr] at h
          | some a2 =>
            obtain ⟨n, b1, f', b', hr, hf1, -, -, -⟩ := keep hab hfa hs htr
            cases hfb : B.final b with
            | none => rfl
            | some v =>
              rw [LTS.run_final hfb] at hr
              cases hr
              rw [hfb] at hf1
              cases hf1
  events := sim.events
  step := fun {a b a'} hab hfa h => by
    have hfa' : A.final a = none := hfa
    cases hs : A.step a with
    | ok a1 =>
      rw [LTS.withTraps_step_ok hs] at h
      have e := Except.ok.inj h
      subst e
      rcases sim.step hab hfa' hs with ⟨n, b', hb', hr⟩ | hst
      · exact .inl ⟨n, b', LTS.run_withTraps_ok hb', hr⟩
      · exact .inr hst
    | error f =>
      cases htr : ta a f with
      | none => simp [LTS.withTraps, hs, htr] at h
      | some a2 =>
        rw [LTS.withTraps_step_trap hs htr] at h
        have e := Except.ok.inj h
        subst e
        obtain ⟨n, b1, f', b', hr, hf1, hs1, ht1, hr'⟩ := keep hab hfa' hs htr
        refine .inl ⟨n, b', ?_, hr'⟩
        rw [LTS.run_add_ok (LTS.run_withTraps_ok hr)]
        exact (LTS.run_succ (L := B.withTraps tb) hf1 (LTS.withTraps_step_trap hs1 ht1) 0)

end FwdSim

end safecc.Compiler
