-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Raw

/-!
# The raw machine: the trace only grows

Every action of the raw machine (`safecc.Compiler.Raw`) keeps the events
recorded so far (§5.1.2.3p6) and adds at most one: as for the C semantics
(`safecc.C.Interp.Grows`), the trace of a run only grows, which
`safecc.Compiler.FwdSim.preserves` requires of the target of a simulation.
-/

namespace safecc.Compiler.Raw

open safecc.C (Ident CType IntKind)

/-- The action `x` keeps the events so far. (A structure, so that tactics
do not unfold it.) -/
structure RG {α : Type} (x : Act α) : Prop where
  prop : ∀ M a M', x M = .ok (a, M') → M.events <:+ M'.events

theorem rg_pure {α : Type} (a : α) : RG (pure a : Act α) :=
  ⟨fun M b M' h => by cases h; exact List.suffix_refl _⟩

theorem rg_throw {α : Type} (f : safecc.C.Fault) : RG (throw f : Act α) :=
  ⟨fun M b M' h => by cases h⟩

theorem rg_get : RG (get : Act Mem) :=
  ⟨fun M b M' h => by cases h; exact List.suffix_refl _⟩

theorem rg_bind {α β : Type} {x : Act α} {f : α → Act β} (hx : RG x) (hf : ∀ a, RG (f a)) :
    RG (x >>= f) := by
  constructor
  intro M b M' h
  have e : (x >>= f) M = (match x M with
      | .ok (a, M1) => f a M1
      | .error e => .error e) := by
    show (do let (a, M1) ← x M; f a M1) = _
    cases x M <;> rfl
  rw [e] at h
  revert h
  cases hx' : x M with
  | error e => intro h; cases h
  | ok p => intro h; exact (hx.prop _ _ _ hx').trans ((hf _).prop _ _ _ h)

theorem rg_modify {f : Mem → Mem} (hf : ∀ M, M.events <:+ (f M).events) :
    RG (modify f : Act PUnit) :=
  ⟨fun M b M' h => by cases h; exact hf M⟩

theorem rg_stuck {α : Type} (msg : String) : RG (stuck msg : Act α) := rg_throw _

theorem rg_foldlM {α β : Type} (l : List α) (b : β) {f : β → α → Act β}
    (hf : ∀ b a, RG (f b a)) : RG (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact rg_pure _
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact rg_bind (hf b a) ih

theorem rg_forIn {α β : Type} (l : List α) (b : β) {f : α → β → Act (ForInStep β)}
    (hf : ∀ a b, RG (f a b)) : RG (forIn l b f) := by
  induction l generalizing b with
  | nil => exact rg_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine rg_bind (hf a b) fun r => ?_
    cases r with
    | done b => exact rg_pure _
    | yield b => exact ih b

@[simp] theorem write_events (M : Mem) (a : Nat) (bs : List UInt8) :
    (M.write a bs).events = M.events := rfl

@[simp] theorem kill_events (M : Mem) (id : Nat) : (M.kill id).events = M.events := rfl

@[simp] theorem foldl_kill_events (M : Mem) (ids : List Nat) :
    (ids.foldl Mem.kill M).events = M.events := by
  induction ids generalizing M with
  | nil => rfl
  | cons id ids ih => simp [List.foldl_cons, ih]

/-- One step of an `RG` proof. -/
syntax "rg_step" : tactic

macro_rules | `(tactic| rg_step) => `(tactic| assumption)
macro_rules | `(tactic| rg_step) => `(tactic| split)
macro_rules | `(tactic| rg_step) => `(tactic| intro)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible apply rg_bind)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_get)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_stuck _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_throw _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_pure _)
macro_rules | `(tactic| rg_step) => `(tactic|
  (apply rg_modify; intro M; first | exact List.suffix_refl _ | exact List.suffix_cons _ _ | exact List.suffix_append _ _ |
    simp only [write_events, foldl_kill_events]; exact List.suffix_refl _))

/-- Prove `RG` for a `do` block of actions known to keep events. -/
macro "rgrows" : tactic => `(tactic| repeat' rg_step)

section Actions

/-! The actions serve every language from the raw machine's on. -/

variable {B : Type} (ctx : safecc.C.Ctx B)

theorem rg_sizeAlignOf (t : CType) : RG (sizeAlignOf ctx t) := by unfold sizeAlignOf; rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_sizeAlignOf _ _)

theorem rg_sizeAt (t : CType) (a : Nat) : RG (sizeAt ctx t a) := by unfold sizeAt; rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_sizeAt _ _ _)

theorem rg_access (a n : Nat) : RG (access a n) := by unfold access; rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_access _ _)

theorem rg_loadVal (t : CType) (a : Nat) : RG (loadVal ctx t a) := by unfold loadVal; rgrows
theorem rg_storeVal (t : CType) (a : Nat) (v : Val) : RG (storeVal ctx t a v) := by
  unfold storeVal; rgrows
theorem rg_volatileLoad (k : IntKind) (a : Nat) : RG (volatileLoad ctx k a) := by
  unfold volatileLoad; rgrows
theorem rg_volatileStore (k : IntKind) (a : Nat) (v : Val) : RG (volatileStore ctx k a v) := by
  unfold volatileStore; rgrows
theorem rg_volatileRead (t : CType) (a : Nat) : RG (volatileRead ctx t a) := by
  unfold volatileRead; split
  · exact rg_volatileLoad _ _ _
  · unfold stuck; rgrows
theorem rg_volatileWrite (t : CType) (a : Nat) (v : Val) : RG (volatileWrite ctx t a v) := by
  unfold volatileWrite; split
  · exact rg_volatileStore _ _ _ _
  · unfold stuck; rgrows

theorem rg_allocObject (s a : Nat) : RG (allocObject s a) := by
  constructor
  intro M r M' h
  unfold allocObject at h
  have e : ∀ {β : Type} (f : Mem → Act β), (get >>= f) M = f M M := fun _ => rfl
  rw [e] at h
  revert h
  cases hm : M.alloc s a with
  | none => intro h; cases h
  | some p =>
    obtain ⟨M2, id, base⟩ := p
    intro h
    cases h
    unfold Mem.alloc at hm
    dsimp only at hm
    split at hm
    · cases hm; exact List.suffix_refl _
    · cases hm

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_loadVal _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_storeVal _ _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_volatileRead _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_volatileWrite _ _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_allocObject _ _)

theorem rg_allocObjects (env : Env) (decls : List (Ident × CType)) :
    RG (allocObjects ctx env decls) := by
  unfold allocObjects
  apply rg_foldlM
  rgrows

theorem rg_killAll (ids : List Nat) : RG (killAll ids) := by unfold killAll; rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_allocObjects _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_killAll _)

theorem rg_closeScopes : ∀ (k : Nat) (env : Env) (sc : List Scope), RG (closeScopes k env sc)
  | 0, _, _ => rg_pure _
  | _ + 1, _, [] => rg_stuck _
  | k + 1, _, (ids, env) :: sc => by
    simp only [closeScopes]
    exact rg_bind (rg_killAll ids) fun _ => rg_closeScopes k env sc

theorem rg_lookupVar (env : Env) (x : Ident) : RG (lookupVar ctx env x) := by
  unfold lookupVar; rgrows
theorem rg_funcVal (f : Ident) : RG (funcVal ctx f) := by unfold funcVal; rgrows
theorem rg_pushFrame (f : safecc.C.Fun B) : RG (pushFrame ctx f) := by
  constructor
  intro M u M' h
  unfold pushFrame at h
  have e : ∀ {β : Type} (f : Mem → Act β), (get >>= f) M = f M M := fun _ => rfl
  rw [e] at h
  by_cases hc : ctx.platform.frameRoom < M.frames + ctx.platform.frame f.name
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h
    cases h
    exact List.suffix_refl _

theorem rg_popFrame (f : safecc.C.Fun B) : RG (popFrame ctx f) := by
  unfold popFrame; exact rg_modify fun _ => List.suffix_refl _

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_pushFrame _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_popFrame _ _)

theorem rg_lookupFun (a : Nat) : RG (lookupFun ctx a) := by unfold lookupFun; rgrows

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_closeScopes _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_lookupVar _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_funcVal _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_lookupFun _ _)

theorem rg_eval (env : Env) (r : Regs) (o : Sel.Op) : RG (Op.eval ctx env r o) := by
  cases o <;> simp only [Op.eval] <;> rgrows

theorem rg_callee (r : Regs) (f : Flat.Callee) : RG (callee ctx r f) := by
  cases f <;> unfold callee <;> rgrows

theorem rg_bindParams (ps : List (Ident × CType)) (vs : List Val) :
    RG (bindParams ctx ps vs) := by
  unfold bindParams
  refine rg_bind (rg_allocObjects ctx _ _) fun r => ?_
  refine rg_bind (rg_forIn _ _ fun _ _ => ?_) fun _ => rg_pure _
  rgrows

theorem rg_leaveFun (fd : safecc.C.Fun B) (ids : List Nat) (t : Option Val) :
    RG (leaveFun ctx fd ids t) := by
  unfold leaveFun; rgrows

end Actions

macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_eval _ _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_callee _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_bindParams _ _ _)
macro_rules | `(tactic| rg_step) => `(tactic| with_reducible exact rg_leaveFun _ _ _ _)

variable (ctx : safecc.C.Ctx Sel.Graph)

theorem rg_step (s : State) : RG (step ctx s) := by
  match s with
  | .run a regs stk =>
    simp only [step]
    split
    · rgrows
    · rename_i i _
      cases i with
      | op o s => cases o <;> simp only <;> rgrows
      | _ => simp only; rgrows
  | .call .. => simp only [step]; rgrows
  | .ret _ [] => simp only [step]; rgrows
  | .ret _ (a :: k) => simp only [step]; rgrows

theorem lts_eventsGrow : (lts ctx).EventsGrow := by
  intro s s' h
  exact List.reverse_prefix.mpr ((rg_step ctx s.1).prop _ _ _ h)

end safecc.Compiler.Raw
