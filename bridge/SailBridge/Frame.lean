-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Eval
import SailBridge.State

/-!
# Programs that change little

Many functions of the model only read registers, or write one or two
registers that are not integer registers. Their exact results do not
matter to a proof about a step, only what they leave alone:
- `ReadOnly m`: `m` runs to some result and leaves the state alone;
- `Frame ws m`: `m` runs to some result and changes no register outside
  `ws`, no integer register and no memory.

`Frame.put` gives the state a framed program ends in: the one it started
in, with the registers `ws` replaced (`SState.put`). `Frame.forIn` frames
a loop.

The tactics `read_only` and `frame` prove these by the structure of the
program, unfolding the functions it calls (`sail_unfold`); this does not
case-split on the values the program computes, which would multiply the
cases. `Frame.single` turns a frame with one register into the form a
symbolic evaluation uses: `run m σ = .ok (a, σ.write r v)` for some `a`
and `v`.
-/

namespace SailBridge

open Sail Sail.ArchSem LeanRV64D LeanRV64D.Functions

/-- A program of the model that reads registers at most: it runs to a
result and leaves the state alone. -/
@[irreducible] def ReadOnly {α : Type} (m : SailM α) : Prop := ∀ σ, ∃ a, run m σ = .ok (a, σ)

namespace ReadOnly

theorem def_ {α : Type} {m : SailM α} : ReadOnly m ↔ ∀ σ, ∃ a, run m σ = .ok (a, σ) := by
  unfold ReadOnly; rfl

theorem run_eq {α : Type} {m : SailM α} (h : ReadOnly m) (σ : SState) : ∃ a, run m σ = .ok (a, σ) :=
  def_.mp h σ

theorem pure {α : Type} (a : α) : ReadOnly (Pure.pure a : SailM α) := def_.mpr fun _ => ⟨a, rfl⟩

theorem freePure {α : Type} (a : α) : ReadOnly (FreeM.pure a : SailM α) := def_.mpr fun _ => ⟨a, rfl⟩

theorem readReg (r : Register) : ReadOnly (LeanRV64D.readReg r) := def_.mpr fun σ => ⟨σ.read r, rfl⟩

theorem bind {α β : Type} {x : SailM α} {f : α → SailM β} (hx : ReadOnly x) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (x >>= f) := by
  refine def_.mpr fun σ => ?_
  obtain ⟨a, ha⟩ := hx.run_eq σ
  obtain ⟨b, hb⟩ := (hf a).run_eq σ
  exact ⟨b, by rw [run_bind, ha]; exact hb⟩

theorem ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α} (ha : ReadOnly a) (hb : ReadOnly b) :
    ReadOnly (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem andM {x y : SailM Bool} (hx : ReadOnly x) (hy : ReadOnly y) : ReadOnly (x <&&> y) := by
  refine def_.mpr fun σ => ?_
  obtain ⟨a, ha⟩ := hx.run_eq σ
  obtain ⟨b, hb⟩ := hy.run_eq σ
  rw [run_andM, ha]
  cases a
  · exact ⟨false, rfl⟩
  · exact ⟨b, hb⟩

theorem orM {x y : SailM Bool} (hx : ReadOnly x) (hy : ReadOnly y) : ReadOnly (x <||> y) := by
  refine def_.mpr fun σ => ?_
  obtain ⟨a, ha⟩ := hx.run_eq σ
  obtain ⟨b, hb⟩ := hy.run_eq σ
  rw [run_orM, ha]
  cases a
  · exact ⟨b, hb⟩
  · exact ⟨true, rfl⟩

end ReadOnly

open Lean Elab Tactic Meta in
/-- Unfold the function at the head of the program in a goal `ReadOnly m`,
and reduce what that makes reducible. -/
elab "sail_unfold" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``SailBridge.ReadOnly 2 do throwError "sail_unfold: not a ReadOnly goal"
  let m := t.appArg!
  let some n := m.getAppFn.constName? | throwError "sail_unfold: no head constant"
  let r ← Meta.unfold t n
  if r.expr == t then throwError "sail_unfold: cannot unfold {n}"
  let g' ← applySimpResultToTarget g t r
  replaceMainGoal [g']

open Lean Elab Tactic Meta in
/-- `sail_unfold` for a goal `Frame ws m`. -/
elab "sail_unfold_frame" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity `SailBridge.Frame 3 do throwError "sail_unfold_frame: not a Frame goal"
  let m := t.appArg!
  let some n := m.getAppFn.constName? | throwError "sail_unfold_frame: no head constant"
  let r ← Meta.unfold t n
  if r.expr == t then throwError "sail_unfold_frame: cannot unfold {n}"
  let g' ← applySimpResultToTarget g t r
  replaceMainGoal [g']

/-- Prove `ReadOnly m` by the structure of `m`. -/
macro "read_only" : tactic =>
  `(tactic| repeat' (first
    | exact ReadOnly.pure _ | exact ReadOnly.freePure _ | exact ReadOnly.readReg _
    | apply ReadOnly.bind | apply ReadOnly.andM | apply ReadOnly.orM | apply ReadOnly.ite
    | split
    | simp only [currentlyEnabled, hartSupports]
    | (sail_unfold <;> try simp only [])
    | (intro _)))

/-- A program of the model that writes at most the registers `ws`, none of
them an integer register: it runs to a result, and the integer
registers, the memory and every other register keep their values. -/
@[irreducible] def Frame {α : Type} (ws : List Register) (m : SailM α) : Prop :=
  ∀ σ, ∃ a σ', run m σ = .ok (a, σ') ∧ σ'.x = σ.x ∧ σ'.mem = σ.mem ∧ ∀ r, r ∉ ws → σ'.regs r = σ.regs r

namespace Frame

theorem def_ {α : Type} {ws : List Register} {m : SailM α} :
    Frame ws m ↔ ∀ σ, ∃ a σ', run m σ = .ok (a, σ') ∧ σ'.x = σ.x ∧ σ'.mem = σ.mem ∧
      ∀ r, r ∉ ws → σ'.regs r = σ.regs r := by
  unfold Frame; rfl

theorem of_readOnly {α : Type} {ws : List Register} {m : SailM α} (h : ReadOnly m) : Frame ws m := by
  refine def_.mpr fun σ => ?_
  obtain ⟨a, ha⟩ := h.run_eq σ
  exact ⟨a, σ, ha, rfl, rfl, fun _ _ => rfl⟩

theorem pure {α : Type} {ws : List Register} (a : α) : Frame ws (Pure.pure a : SailM α) :=
  of_readOnly (ReadOnly.pure a)

theorem freePure {α : Type} {ws : List Register} (a : α) : Frame ws (FreeM.pure a : SailM α) :=
  of_readOnly (ReadOnly.freePure a)

theorem readReg {ws : List Register} (r : Register) : Frame ws (LeanRV64D.readReg r) :=
  of_readOnly (ReadOnly.readReg r)

theorem writeReg {ws : List Register} (r : Register) (v : RegisterType r)
    (hr : ∀ σ : SState, σ.write r v = σ.setReg r v) (hw : r ∈ ws) :
    Frame ws (LeanRV64D.writeReg r v) := by
  refine def_.mpr fun σ => ⟨(), σ.setReg r v, ?_, rfl, rfl, fun r' hr' => ?_⟩
  · show Except.ok ((), σ.write r v) = _
    rw [hr]
  · simp only [SState.setReg]
    split
    · rename_i h; subst h; exact absurd hw hr'
    · rfl

theorem bind {α β : Type} {ws : List Register} {x : SailM α} {f : α → SailM β}
    (hx : Frame ws x) (hf : ∀ a, Frame ws (f a)) : Frame ws (x >>= f) := by
  refine def_.mpr fun σ => ?_
  obtain ⟨a, σ1, h1, x1, m1, r1⟩ := def_.mp hx σ
  obtain ⟨b, σ2, h2, x2, m2, r2⟩ := def_.mp (hf a) σ1
  refine ⟨b, σ2, ?_, x2.trans x1, m2.trans m1, fun r hr => (r2 r hr).trans (r1 r hr)⟩
  rw [run_bind, h1]; exact h2

theorem ite {α : Type} {ws : List Register} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : Frame ws a) (hb : Frame ws b) : Frame ws (if c then a else b) := by
  split
  · exact ha
  · exact hb

end Frame

/-- Prove `Frame ws m` by the structure of `m`. -/
macro "frame" : tactic =>
  `(tactic| repeat' (first
    | exact Frame.pure _ | exact Frame.freePure _ | exact Frame.readReg _
    | (apply Frame.writeReg _ _ (fun _ => rfl) (by simp))
    | apply Frame.bind | apply Frame.ite
    | (apply Frame.of_readOnly; read_only)
    | split
    | simp only [currentlyEnabled, hartSupports]
    | (sail_unfold_frame <;> try simp only [])
    | (intro _)))

/-- A program that may write register `r` only. -/
theorem Frame.single {α : Type} {r : Register} {m : SailM α} (h : Frame [r] m)
    (hr : ∀ (σ : SState) v, σ.write r v = σ.setReg r v) (σ : SState) :
    ∃ a v, run m σ = .ok (a, σ.write r v) := by
  obtain ⟨a, σ', h1, hx, hm, hregs⟩ := Frame.def_.mp h σ
  refine ⟨a, σ'.regs r, ?_⟩
  rw [h1, hr]
  congr
  obtain ⟨x', regs', mem'⟩ := σ'
  obtain ⟨x, regs, mem⟩ := σ
  simp only at hx hm hregs
  subst hx hm
  simp only [SState.setReg, SState.mk.injEq, true_and, and_true]
  funext r'
  by_cases e : r = r'
  · subst e; simp
  · simp only [e, ↓reduceDIte]
    exact hregs r' (by simp; exact Ne.symm e)

/-- `run` of an `if`. -/
theorem run_ite {α : Type} (c : Prop) [Decidable c] (a b : SailM α) (σ : SState) :
    run (if c then a else b) σ = if c then run a σ else run b σ := by
  split <;> rfl

/-- `σ` with the registers `ws` taken from `τ`. -/
def SState.put (σ τ : SState) : List Register → SState
  | [] => σ
  | r :: rs => (σ.write r (τ.read r)).put τ rs

theorem put_eq (ws : List Register) : ∀ (σ τ : SState), (∀ r ∈ ws, NonX r) → τ.x = σ.x → τ.mem = σ.mem →
    (∀ r, r ∉ ws → τ.regs r = σ.regs r) → σ.put τ ws = τ := by
  induction ws with
  | nil =>
    intro σ τ _ hx hm hr
    obtain ⟨x, regs, mem⟩ := σ
    obtain ⟨x', regs', mem'⟩ := τ
    simp only at hx hm hr
    subst hx hm
    have : regs' = regs := funext fun r => hr r (by simp)
    subst this
    rfl
  | cons r rs ih =>
    intro σ τ hn hx hm hr
    obtain ⟨hw, hrd⟩ := hn r (by simp)
    show (σ.write r (τ.read r)).put τ rs = τ
    rw [hw, hrd]
    refine ih _ τ (fun r' h' => hn r' (by simp [h'])) hx hm (fun r' h' => ?_)
    simp only [SState.setReg]
    split
    · rename_i e; subst e; rfl
    · rename_i e
      exact hr r' (by simp [h', Ne.symm e])

/-- A program that writes at most the registers `ws` ends in the state it
started in, but for those registers. -/
theorem Frame.put {α : Type} {ws : List Register} {m : SailM α} (h : Frame ws m)
    (hn : ws.all (fun r => !isX r) = true) (σ : SState) : ∃ a τ, run m σ = .ok (a, σ.put τ ws) := by
  obtain ⟨a, σ', h1, hx, hm, hregs⟩ := Frame.def_.mp h σ
  exact ⟨a, σ', by rw [h1, put_eq ws σ σ' (nonX_list ws hn) hx hm hregs]⟩

/-- A loop whose every iteration writes at most the registers `ws` does so
too. -/
theorem Frame.forIn {β : Type} {ws : List Register} (r : IntRange) (b : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ i b, Frame ws (f i b)) : Frame ws (forIn r b f) := by
  show Frame ws (IntRange.forIn'.loop r (fun i _ b => f i b) b r.start _)
  suffices key : ∀ b' i hs, Frame ws (IntRange.forIn'.loop r (fun i _ b => f i b) b' i hs) from key _ _ _
  intro b' i hs
  induction b', i, hs using IntRange.forIn'.loop.induct r with
  | case1 b' i hs hi ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hi)]
    refine Frame.bind (hf i b') (fun s => ?_)
    cases s with
    | done b => exact Frame.pure b
    | yield b => exact ih b
  | case2 b' i hs hi =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hi)]
    exact Frame.pure _

end SailBridge
