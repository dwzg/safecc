-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SailBridge.Interp

/-!
# Evaluating model programs symbolically

The proofs about the model evaluate its programs on a state that is only
partly known, by rewriting: `run_bind`, `runE_bind` and the lemmas here
split a program at its first effect, and `simp` reduces the conditions
that are known. Two kinds of condition need help:
- comparisons of constants of the model's enumerations, such as
  `Privilege.Machine == Privilege.User`. Their `BEq` instances are
  derived, so `simp` has no lemma for them; `reduceGroundBEq` evaluates a
  comparison of two closed terms by reduction (a definitional step, so
  it adds nothing to what a proof trusts);
- Sail's short-circuit operators `<&&>` and `<||>` (`andM`, `orM`), which
  `run_andM` and `run_orM` split like a bind.

`reduceRunReg` evaluates register reads and writes, and
`run_forIn_yield` loops whose iterations change nothing. The tactic
`sail_eval` applies all of these.
-/

namespace SailBridge

open Lean Meta in
/-- Evaluate `a == b` and `a != b` for closed `a` and `b`, by reduction to
`true` or `false`. -/
dsimproc_decl reduceGroundBEq ((_ : Bool)) := fun e => do
  unless e.isAppOfArity ``BEq.beq 4 || e.isAppOfArity ``bne 4 do return .continue
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  let r ← withDefault <| whnf e
  if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then return .done r
  return .continue

open Lean Meta in
/-- `run (readReg r) σ` is `.ok (σ.read r, σ)`, and `run (writeReg r v) σ`
is `.ok ((), σ.write r v)`, by definition. The lemmas `run_readReg` say
the same, but `simp` cannot use them where the program's type is the
register's type reduced (`SailM Privilege` rather than
`SailM (RegisterType .cur_privilege)`); this rewrites by definition
whatever the type. -/
dsimproc_decl reduceRunReg (run _ _) := fun e => do
  unless e.isAppOfArity ``SailBridge.run 3 do return .continue
  let α := e.getArg! 0
  let m := e.getArg! 1
  let σ := e.getArg! 2
  let fn := m.getAppFn
  let st := mkConst ``SState
  let mk (β v : Expr) : Expr :=
    mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero]) (mkConst ``Stop)
      (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) β st)
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) β st v σ)
  if fn.isConstOf (modelNs ++ `readReg) || fn.isConstOf ``Sail.ArchSem.PreSail.readReg then
    return .done (mk α (mkApp2 (mkConst ``SState.read) σ m.appArg!))
  if fn.isConstOf (modelNs ++ `writeReg) || fn.isConstOf ``Sail.ArchSem.PreSail.writeReg then
    let σ' := mkApp3 (mkConst ``SState.write) σ m.appFn!.appArg! m.appArg!
    return .done (mkApp3 (mkConst ``Except.ok [Level.zero, Level.zero]) (mkConst ``Stop)
      (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) α st)
      (mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) α st (mkConst ``PUnit.unit [Level.one]) σ'))
  return .continue

open_model

theorem run_freeM_pure {α : Type} (a : α) (σ : SState) :
    run (FreeM.pure a : SailM α) σ = .ok (a, σ) := rfl

theorem except_map_ok {ε α β : Type} (f : α → β) (a : α) :
    Except.map (ε := ε) f (.ok a) = .ok (f a) := rfl

theorem run_andM (x y : SailM Bool) (σ : SState) :
    run (x <&&> y) σ = (run x σ).bind (fun p => if p.1 then run y p.2 else .ok (false, p.2)) := by
  simp only [andM, run_bind]
  cases run x σ with
  | error _ => rfl
  | ok p => cases p with | mk b σ' => cases b <;> rfl

theorem run_orM (x y : SailM Bool) (σ : SState) :
    run (x <||> y) σ = (run x σ).bind (fun p => if p.1 then .ok (true, p.2) else run y p.2) := by
  simp only [orM, run_bind]
  cases run x σ with
  | error _ => rfl
  | ok p => cases p with | mk b σ' => cases b <;> rfl

theorem runE_andM {ρ : Type} (x y : SailME ρ Bool) (σ : SState) :
    runE (x <&&> y) σ = (runE x σ).bind (fun p => match p.1 with
      | .ok b => if b then runE y p.2 else .ok (.ok false, p.2)
      | .error r => .ok (.error r, p.2)) := by
  simp only [andM, runE_bind]
  cases runE x σ with
  | error _ => rfl
  | ok p =>
    obtain ⟨r, σ'⟩ := p
    cases r with
    | error _ => rfl
    | ok b => cases b <;> rfl

theorem runE_orM {ρ : Type} (x y : SailME ρ Bool) (σ : SState) :
    runE (x <||> y) σ = (runE x σ).bind (fun p => match p.1 with
      | .ok b => if b then .ok (.ok true, p.2) else runE y p.2
      | .error r => .ok (.error r, p.2)) := by
  simp only [orM, runE_bind]
  cases runE x σ with
  | error _ => rfl
  | ok p =>
    obtain ⟨r, σ'⟩ := p
    cases r with
    | error _ => rfl
    | ok b => cases b <;> rfl

/-- A loop over an `IntRange` (Sail's `foreach`, bounds included) whose
every iteration yields its accumulator unchanged and leaves the state
alone returns its initial accumulator. -/
theorem runE_forIn_yield {ρ β : Type} (r : IntRange) (b : β) (f : Int → β → SailME ρ (ForInStep β))
    (σ : SState) (hf : ∀ i, i ∈ r → runE (f i b) σ = .ok (.ok (.yield b), σ)) :
    runE (forIn r b f) σ = .ok (.ok b, σ) := by
  let LHS := fun b' i hs => runE (IntRange.forIn'.loop r (fun i _ b => f i b) b' i hs) σ = .ok (.ok b, σ)
  show runE (IntRange.forIn'.loop r (fun i _ b => f i b) b r.start _) σ = _
  suffices key : ∀ b' i hs, b' = b → LHS b' i hs by exact key b _ _ rfl
  intro b' i hs hb
  induction b', i, hs using IntRange.forIn'.loop.induct r with
  | case1 b' i hs hi ih =>
    subst hb
    dsimp only [LHS] at *
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hi), runE_bind, hf i hi]
    exact ih _ rfl
  | case2 b' i hs hi =>
    subst hb
    dsimp only [LHS] at *
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hi)]
    rfl

/-- `runE_forIn_yield` for `SailM`. -/
theorem run_forIn_yield {β : Type} (r : IntRange) (b : β) (f : Int → β → SailM (ForInStep β))
    (σ : SState) (hf : ∀ i, i ∈ r → run (f i b) σ = .ok (.yield b, σ)) :
    run (forIn r b f) σ = .ok (b, σ) := by
  let LHS := fun b' i hs => run (IntRange.forIn'.loop r (fun i _ b => f i b) b' i hs) σ = .ok (b, σ)
  show run (IntRange.forIn'.loop r (fun i _ b => f i b) b r.start _) σ = _
  suffices key : ∀ b' i hs, b' = b → LHS b' i hs by exact key b _ _ rfl
  intro b' i hs hb
  induction b', i, hs using IntRange.forIn'.loop.induct r with
  | case1 b' i hs hi ih =>
    subst hb
    dsimp only [LHS] at *
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hi), run_bind, hf i hi]
    exact ih _ rfl
  | case2 b' i hs hi =>
    subst hb
    dsimp only [LHS] at *
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hi)]
    rfl

/-- Evaluate a model program symbolically: split it at its effects, and
reduce what the given lemmas and hypotheses decide. -/
macro "sail_eval" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let notId := Lean.mkIdent (modelNs ++ `not)
  `(tactic| simp (config := {decide := true}) only [runE_bind, runE_lift, runE_pure, runE_throw,
      run_bind, run_pure, run_freeM_pure, run_andM, run_orM, runE_andM, runE_orM, run_SailME_run, except_bind_ok, except_map_ok,
      reduceGroundBEq, reduceRunReg, ↓reduceIte, Bool.false_eq_true, Bool.or_false, Bool.false_or,
      Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_true, Bool.true_or,
      Bool.not_true, Bool.not_false, $notId:ident, $ls,*])

end SailBridge
