-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Frame

/-!
# Running to a state that satisfies a condition

`Ends m σ Q` says that the program `m`, run in the state `σ`, ends well,
with a result and a state that satisfy `Q`. Its rules follow the
structure of the program (`Ends.bind`, `Ends.read`, `Ends.write`,
`Ends.pure`), use what is known of a part (`Ends.readOnly`, `Ends.frame`,
`Ends.of_run`), and cover a loop with an invariant (`Ends.forIn_inv`).

This suits long programs whose exact final state does not matter, such
as the model's reset: the proof walks the program (`ends_walk`), the
state grows as a chain of register writes, and only the condition `Q`
is checked on it at the end. Reads of the state are rewritten as they are
met (`read_write_same`, `read_write_ne`), so the chain does not nest.
-/

set_option autoImplicit false

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- `m`, run in `σ`, ends with a result and a state that satisfy `Q`. -/
def Ends {α : Type} (m : SailM α) (σ : SState) (Q : α → SState → Prop) : Prop :=
  ∃ a σ', run m σ = .ok (a, σ') ∧ Q a σ'

namespace Ends

theorem pure {α : Type} {a : α} {σ : SState} {Q : α → SState → Prop} (h : Q a σ) :
    Ends (Pure.pure a) σ Q := ⟨a, σ, rfl, h⟩

theorem bind {α β : Type} {x : SailM α} {f : α → SailM β} {σ : SState} {Q : β → SState → Prop}
    (h : Ends x σ (fun a σ1 => Ends (f a) σ1 Q)) : Ends (x >>= f) σ Q := by
  obtain ⟨a, σ1, h1, b, σ2, h2, hq⟩ := h
  exact ⟨b, σ2, by rw [run_bind, h1]; exact h2, hq⟩

theorem read {σ : SState} {r : Register} {Q : RegisterType r → SState → Prop} (h : Q (σ.read r) σ) :
    Ends (readReg r) σ Q := ⟨_, σ, rfl, h⟩

/-- `read`, with the value read in a form of the caller's choice. -/
theorem read' {σ : SState} {r : Register} {Q : RegisterType r → SState → Prop} {v : RegisterType r}
    (hv : σ.read r = v) (h : Q v σ) : Ends (readReg r) σ Q := by
  subst hv; exact read h

theorem write {σ : SState} {r : Register} {v : RegisterType r} {Q : PUnit → SState → Prop}
    (h : Q () (σ.write r v)) : Ends (writeReg r v) σ Q := ⟨(), _, rfl, h⟩

theorem readOnly {α : Type} {m : SailM α} {σ : SState} {Q : α → SState → Prop} (hm : ReadOnly m)
    (h : ∀ a, Q a σ) : Ends m σ Q := by
  obtain ⟨a, ha⟩ := hm.run_eq σ
  exact ⟨a, σ, ha, h a⟩

theorem frame {α : Type} {m : SailM α} {ws : List Register} {σ : SState} {Q : α → SState → Prop}
    (hm : Frame ws m) (hn : ws.all (fun r => !isX r) = true) (h : ∀ a τ, Q a (σ.put τ ws)) : Ends m σ Q := by
  obtain ⟨a, τ, ha⟩ := hm.put hn σ
  exact ⟨a, _, ha, h a τ⟩

theorem of_run {α : Type} {m : SailM α} {σ σ' : SState} {a : α} {Q : α → SState → Prop}
    (hm : run m σ = .ok (a, σ')) (h : Q a σ') : Ends m σ Q := ⟨a, σ', hm, h⟩

/-- A loop with an invariant `J` of the index, the accumulator and the
state: if every iteration yields and moves `J` to the next index, the
loop ends with `J` at an index past its range. -/
theorem forIn_inv {β : Type} {r : IntRange} {f : Int → β → SailM (ForInStep β)} {b : β} {σ : SState}
    {Q : β → SState → Prop} (J : Int → β → SState → Prop) (h0 : J r.start b σ)
    (hstep : ∀ i b σ, i ∈ r → J i b σ →
      Ends (f i b) σ (fun s σ' => ∃ b', s = .yield b' ∧ J (i + r.step) b' σ'))
    (hQ : ∀ i b σ, J i b σ → i ∉ r → (i - r.start) % r.step = 0 → Q b σ) : Ends (forIn r b f) σ Q := by
  show Ends (IntRange.forIn'.loop r (fun i _ b => f i b) b r.start _) σ Q
  suffices key : ∀ b i hs σ, J i b σ → Ends (IntRange.forIn'.loop r (fun i _ b => f i b) b i hs) σ Q from
    key _ _ _ _ h0
  intro b i hs
  induction b, i, hs using IntRange.forIn'.loop.induct r with
  | case1 b i hs hi ih =>
    intro σ hJ
    obtain ⟨_, σ', hr, b', rfl, hJ'⟩ := hstep i b σ hi hJ
    obtain ⟨b'', σ'', h, hq⟩ := ih b' σ' hJ'
    refine ⟨b'', σ'', ?_, hq⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hi), run_bind, hr]
    exact h
  | case2 b i hs hi =>
    intro σ hJ
    refine ⟨b, σ, ?_, hQ i b σ hJ hi hs⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hi)]
    rfl


theorem ite_true {α : Type} {c : Prop} [Decidable c] {a b : SailM α} {σ : SState} {Q : α → SState → Prop}
    (hc : c) (h : Ends a σ Q) : Ends (if c then a else b) σ Q := by
  split <;> first | exact h | contradiction

theorem ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailM α} {σ : SState} {Q : α → SState → Prop}
    (hc : ¬c) (h : Ends b σ Q) : Ends (if c then a else b) σ Q := by
  split <;> first | exact h | contradiction

end Ends

/-- Walk a straight-line program: binds, register reads and writes, and
conditions on the model's configuration. Reads of the state are reduced
as they are met, so that the state stays a chain of writes. -/
macro "ends_walk" : tactic =>
  `(tactic| repeat' (first
    | with_reducible apply Ends.bind
    | (with_reducible apply Ends.read';
       · first
         | (conv => lhs; simp (config := {decide := true}) only [read_write_same, read_write_ne])
         | exact rfl)
    | with_reducible apply Ends.write
    | with_reducible apply Ends.pure
    | (with_reducible apply Ends.ite_true; · simp [hartSupports])
    | (with_reducible apply Ends.ite_false; · simp [hartSupports])
    | (intro _)))


/-- Use a frame: the program writes at most the registers of `fr`. -/
macro "ends_frame " t:term : tactic =>
  `(tactic| (refine Ends.frame $t (by decide) ?_; intro _ _; simp only [SState.put]))

end SailBridge
