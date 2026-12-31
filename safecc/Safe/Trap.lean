-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Act
import safecc.Compiler.Checked

/-!
# The safe profile: where the arithmetic operators are applied

A step of the C machine applies an arithmetic operator where it is
undefined (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4) only when the
operand that completes it arrives at the operator's frame, which is where
the checked semantics ends the program (`safecc.Compiler.frameTraps`):
`step_traps`. No other action of the machine has one of these undefined
behaviours.

This holds for every program, in the profile or not.
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (State Frame)
open safecc.Compiler (frameTraps)

/-- A memory operation has none of the arithmetic operators' undefined
behaviours. (A structure, so that tactics do not unfold it.) -/
structure PlainE {α : Type} (x : Except UB α) : Prop where
  ub : ∀ u, x = .error u → arith u = false

/-- An action has one of the arithmetic operators' undefined behaviours
only if `T` holds. (A structure, so that tactics do not unfold it.) -/
structure Plain (T : Prop) {α : Type} (x : Act α) : Prop where
  ub : ∀ m u, x m = .error (.ub u) → arith u = true → T

variable {T : Prop} {α β : Type}

theorem plainE_ok (a : α) : PlainE (.ok a : Except UB α) := ⟨fun _ h => by cases h⟩

theorem plainE_pure (a : α) : PlainE (pure a : Except UB α) := ⟨fun _ h => by cases h⟩

theorem plainE_error {u : UB} (h : arith u = false) : PlainE (.error u : Except UB α) :=
  ⟨fun _ e => by cases e; exact h⟩

theorem plainE_bind {x : Except UB α} {f : α → Except UB β} (hx : PlainE x)
    (hf : ∀ a, PlainE (f a)) : PlainE (x >>= f) := by
  constructor
  intro u h
  cases hx' : x with
  | error e =>
    rw [hx'] at h
    cases h
    exact hx.ub _ hx'
  | ok a =>
    rw [hx'] at h
    exact (hf a).ub _ h

theorem plain_pure (a : α) : Plain T (pure a : Act α) := ⟨fun _ _ h => by cases h⟩

theorem plain_throw_ub {u : UB} (h : arith u = false) : Plain T (throw (.ub u) : Act α) :=
  ⟨fun _ _ e ha => by cases e; rw [h] at ha; cases ha⟩

theorem plain_stuck (msg : String) : Plain T (stuck msg : Act α) := ⟨fun _ _ h => by cases h⟩

theorem plain_oom : Plain T (throw .outOfMemory : Act α) := ⟨fun _ _ h => by cases h⟩

theorem plain_get : Plain T (get : Act Mem) := ⟨fun _ _ h => by cases h⟩

theorem plain_set (m : Mem) : Plain T (set m : Act PUnit) := ⟨fun _ _ h => by cases h⟩

theorem plain_modify (f : Mem → Mem) : Plain T (modify f : Act PUnit) :=
  ⟨fun _ _ h => by cases h⟩

theorem plain_liftUB {x : Except UB α} (h : PlainE x) : Plain T (liftUB x) := by
  constructor
  intro m u e ha
  cases hx : x with
  | ok a => rw [hx] at e; cases e
  | error u' =>
    rw [hx] at e
    cases e
    rw [h.ub _ hx] at ha
    cases ha

theorem plain_bind {x : Act α} {f : α → Act β} (hx : Plain T x) (hf : ∀ a, Plain T (f a)) :
    Plain T (x >>= f) := by
  constructor
  intro m u h ha
  have e : (x >>= f) m = (match x m with
      | .ok (a, m1) => f a m1
      | .error e => .error e) := by
    show (do let (a, m1) ← x m; f a m1) = _
    cases x m <;> rfl
  rw [e] at h
  revert h
  cases hx' : x m with
  | error e => intro h; cases h; exact hx.ub _ _ hx' ha
  | ok p => intro h; exact (hf _).ub _ _ h ha

theorem plain_forIn (l : List α) (b : β) {f : α → β → Act (ForInStep β)}
    (hf : ∀ a b, Plain T (f a b)) : Plain T (forIn l b f) := by
  induction l generalizing b with
  | nil => exact plain_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine plain_bind (hf a b) fun r => ?_
    cases r with
    | done b => exact plain_pure _
    | yield b => exact ih b

theorem plain_foldlM (l : List α) (b : β) {f : β → α → Act β}
    (hf : ∀ b a, Plain T (f b a)) : Plain T (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact plain_pure _
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact plain_bind (hf b a) ih

/-- One step of a `Plain` or `PlainE` proof. Lemmas proved below add
rules. -/
syntax "plain_step" : tactic

macro_rules | `(tactic| plain_step) => `(tactic| assumption)
macro_rules | `(tactic| plain_step) => `(tactic| split)
macro_rules | `(tactic| plain_step) => `(tactic| intro)
macro_rules | `(tactic| plain_step) => `(tactic| dsimp only)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible apply plainE_bind)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_ok _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_pure _)
macro_rules | `(tactic| plain_step) => `(tactic| (with_reducible apply plainE_error); rfl)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible apply plain_bind)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible apply plain_liftUB)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_get)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_set _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_modify _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_stuck _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_oom)
macro_rules | `(tactic| plain_step) => `(tactic| (with_reducible apply plain_throw_ub); rfl)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_pure _)

/-- Prove `Plain` or `PlainE` for a `do` block built from actions known to
be plain. -/
macro "plain" : tactic => `(tactic| repeat' plain_step)

/-! ## Memory operations -/

theorem plainE_check (m : Mem) (p : Pointer) (n a : Nat) : PlainE (m.check p n a) := by
  unfold Mem.check; plain

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_check _ _ _ _)

theorem plainE_loadBytes (m : Mem) (p : Pointer) (n a : Nat) : PlainE (m.loadBytes p n a) := by
  unfold Mem.loadBytes; plain

theorem plainE_storeBytes (m : Mem) (p : Pointer) (bs : List MemByte) (a : Nat) :
    PlainE (m.storeBytes p bs a) := by
  unfold Mem.storeBytes; plain

theorem plainE_byteValues (bs : List MemByte) : PlainE (Mem.byteValues bs) := by
  induction bs with
  | nil => exact plainE_ok _
  | cons b bs ih =>
    cases b with
    | uninit | indet => exact plainE_error rfl
    | byte v p =>
      unfold Mem.byteValues
      exact plainE_bind ih fun _ => plainE_pure _

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_byteValues _)

theorem plainE_decodeInt (dm : DataModel) (k : IntKind) (bs : List MemByte) :
    PlainE (Mem.decodeInt dm k bs) := by
  unfold Mem.decodeInt; plain

theorem plainE_decodePtr (m : Mem) (bs : List MemByte) : PlainE (m.decodePtr bs) := by
  unfold Mem.decodePtr; plain

theorem plainE_objectOf (m : Mem) (p : Pointer) : PlainE (m.objectOf p) := by
  unfold Mem.objectOf; plain

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_objectOf _ _)

theorem plainE_ptrAdd (m : Mem) (p : Pointer) (n : Int) (s : Nat) : PlainE (m.ptrAdd p n s) := by
  unfold Mem.ptrAdd; plain

theorem plainE_ptrDiff (m : Mem) (p q : Pointer) (s : Nat) : PlainE (m.ptrDiff p q s) := by
  unfold Mem.ptrDiff; plain

theorem plainE_ptrRel (m : Mem) (p q : Pointer) : PlainE (m.ptrRel p q) := by
  unfold Mem.ptrRel; plain

theorem plainE_move (w : Nat) (m : Mem) (p : Pointer) (n : Int) (s : Nat) : PlainE (m.move w p n s) := by
  unfold Mem.move
  split
  · plain
  · exact plainE_ptrAdd ..

theorem plainE_dist (m : Mem) (p q : Pointer) (s : Nat) : PlainE (m.dist p q s) := by
  unfold Mem.dist
  dsimp only
  split
  · plain
  · exact plainE_ptrDiff ..

theorem plainE_order (m : Mem) (p q : Pointer) : PlainE (m.order p q) := by
  unfold Mem.order
  split
  · plain
  · exact plainE_ptrRel ..

theorem plainE_ptrEq (m : Mem) (p q : Pointer) : PlainE (m.ptrEq p q) := by
  unfold Mem.ptrEq; plain

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_loadBytes _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_storeBytes _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_decodeInt _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_decodePtr _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_ptrAdd _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_ptrDiff _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_ptrRel _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_move _ _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_dist _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_order _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_ptrEq _ _ _)

theorem plainE_decodeIntVal (dm : DataModel) (k : IntKind) (bs : List MemByte) :
    PlainE (decodeIntVal dm k bs) := by
  unfold decodeIntVal
  split
  · exact plainE_ok _
  · cases h : Mem.decodeInt dm k bs with
    | ok x => exact plainE_ok _
    | error u => exact plainE_error ((plainE_decodeInt dm k bs).ub _ h)

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plainE_decodeIntVal _ _ _)

/-! ## Primitive actions -/

variable {B : Type} (ctx : Ctx B)

theorem plain_sizeAlignOf (t : CType) : Plain T (sizeAlignOf ctx t) := by
  unfold sizeAlignOf; plain
theorem plain_tagInt (x : Int) (t : ByteTag) : Plain T (tagInt x t) := by unfold tagInt; plain
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_tagInt _ _)
theorem plain_asPromInt (v : Value) : Plain T (asPromInt v) := by unfold asPromInt; plain
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_asPromInt _)
theorem plain_asIntFor (k : IntKind) (v : Value) : Plain T (asIntFor k v) := by
  unfold asIntFor asInt; plain
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_asIntFor _ _)
theorem plain_opLeft (dm : DataModel) (ck : IntKind) (v : Value) : Plain T (opLeft dm ck v) := by
  unfold opLeft; plain
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_opLeft _ _ _)
theorem plain_asInt (v : Value) : Plain T (asInt v) := by unfold asInt; plain
theorem plain_asIntOf (k : IntKind) (v : Value) : Plain T (asIntOf k v) := by
  unfold asIntOf; plain
theorem plain_asPtr (v : Value) : Plain T (asPtr v) := by unfold asPtr; plain
theorem plain_caseCheck (dm : DataModel) (cs : List Int) (v : Value) :
    Plain T (caseCheck dm cs v) := by unfold caseCheck; plain

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_sizeAlignOf _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_asInt _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_asIntOf _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_asPtr _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_caseCheck _ _ _)

theorem plain_loadVal (t : CType) (p : Pointer) : Plain T (loadVal ctx t p) := by
  unfold loadVal; plain
theorem plain_storeVal (t : CType) (p : Pointer) (v : Value) : Plain T (storeVal ctx t p v) := by
  unfold storeVal; plain
theorem plain_truth (v : Value) : Plain T (truth v) := by unfold truth; plain

theorem plain_exposeAddr (p : Pointer) : Plain T (exposeAddr p) :=
  ⟨fun _ _ h => by cases h⟩

theorem plain_allocObject (s a : Nat) (init : List MemByte) : Plain T (allocObject s a init) := by
  unfold allocObject; plain

theorem plain_emit (ev : Event) : Plain T (emit ev) := plain_modify _

theorem plain_emitAccess (ev : Nat → Nat → Int → Event) (a s : Nat) (x : Int) :
    Plain T (emitAccess ctx ev a s x) := plain_modify _

theorem plain_killAll (ids : List AllocId) : Plain T (killAll ids) := plain_modify _

theorem plain_pushFrame (f : Fun B) : Plain T (pushFrame ctx f) := by
  unfold pushFrame; plain

theorem plain_popFrame (f : Fun B) : Plain T (popFrame ctx f) := plain_modify _

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_loadVal _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_storeVal _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_truth _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_exposeAddr _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_allocObject _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_emit _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_emitAccess _ _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_killAll _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_pushFrame _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_popFrame _ _)

theorem plain_castVal (dst : CType) (v : Value) : Plain T (castVal ctx dst v) := by
  unfold castVal; plain

theorem plain_allocObjects (env : Env) (decls : List (Ident × CType)) :
    Plain T (allocObjects ctx env decls) := by
  unfold allocObjects
  apply plain_foldlM
  plain

theorem plain_lookupFun (p : Pointer) : Plain T (lookupFun ctx p) := by unfold lookupFun; plain
theorem plain_lookupVar (env : Env) (x : Ident) : Plain T (lookupVar ctx env x) := by
  unfold lookupVar; plain
theorem plain_memberPtr (p : Pointer) (k : CompositeKind) (tag f : String) :
    Plain T (memberPtr ctx p k tag f) := by unfold memberPtr; plain
theorem plain_constVal (k : IntKind) (v : Int) : Plain T (constVal ctx k v) := by
  unfold constVal; plain
theorem plain_funcVal (f : Ident) : Plain T (funcVal ctx f) := by unfold funcVal; plain
theorem plain_lnotVal (v : Value) : Plain T (lnotVal v) := by unfold lnotVal; plain
theorem plain_truthVal (v : Value) : Plain T (truthVal v) := by unfold truthVal; plain
theorem plain_cmpVal (op : DataModel.CmpOp) (k : IntKind) (a : Int) (v : Value) :
    Plain T (cmpVal op k a v) := by unfold cmpVal; plain
theorem plain_ptrCmpVal (op : DataModel.CmpOp) (p : Pointer) (v : Value) :
    Plain T (ptrCmpVal op p v) := by unfold ptrCmpVal; plain
theorem plain_ptrAddVal (elem : CType) (p : Pointer) (v : Value) :
    Plain T (ptrAddVal ctx elem p v) := by unfold ptrAddVal; plain
theorem plain_ptrDiffVal (elem : CType) (p : Pointer) (v : Value) :
    Plain T (ptrDiffVal ctx elem p v) := by unfold ptrDiffVal; plain
theorem plain_assignVal (t : CType) (p : Pointer) (v : Value) :
    Plain T (assignVal ctx t p v) := by unfold assignVal; plain
theorem plain_loadInt (k : IntKind) (p : Pointer) : Plain T (loadInt ctx k p) := by
  unfold loadInt; plain
theorem plain_loadPtr (elem : CType) (p : Pointer) : Plain T (loadPtr ctx elem p) := by
  unfold loadPtr; plain
theorem plain_ptrAssignAddVal (elem : CType) (post : Bool) (p old : Pointer) (v : Value) :
    Plain T (ptrAssignAddVal ctx elem post p old v) := by unfold ptrAssignAddVal; plain
theorem plain_bindParams (fty fdty : CType) (params : List (Ident × CType)) (args : List Value) :
    Plain T (bindParams ctx fty fdty params args) := by
  unfold bindParams
  repeat' (first | apply plain_forIn | exact plain_allocObjects _ _ _ | plain_step)

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_lookupFun _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_bindParams _ _ _ _ _)

theorem plain_enterFun (fty : CType) (fv : Value) (args : List Value) :
    Plain T (enterFun ctx fty fv args) := by unfold enterFun; plain
theorem plain_retCheck (t : CType) (v : Value) : Plain T (retCheck t v) := by
  unfold retCheck; plain
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_retCheck _ _)

theorem plain_leaveFun (fd : Fun B) (ids : List AllocId) (o : Outcome) :
    Plain T (leaveFun ctx fd ids o) := by unfold leaveFun; plain
theorem plain_volatileLoad (k : IntKind) (p : Pointer) : Plain T (volatileLoad ctx k p) := by
  unfold volatileLoad; plain
theorem plain_volatileStore (k : IntKind) (p : Pointer) (v : Value) :
    Plain T (volatileStore ctx k p v) := by unfold volatileStore; plain
theorem plain_volatileRead (t : CType) (p : Pointer) : Plain T (volatileRead ctx t p) := by
  unfold volatileRead; split
  · exact plain_volatileLoad ctx _ _
  · unfold volatilePtrLoad; plain
  · plain
theorem plain_volatileWrite (t : CType) (p : Pointer) (v : Value) :
    Plain T (volatileWrite ctx t p v) := by
  unfold volatileWrite; split
  · exact plain_volatileStore ctx _ _ _
  · unfold volatilePtrStore; plain
  · plain
theorem plain_switchTarget (dm : DataModel) (body : Stmt) (v : Value) :
    Plain T (switchTarget dm body v) := by unfold switchTarget; plain
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_lookupVar _ _ _)

theorem plain_uninitVar (env : Env) (x : Ident) (t : CType) :
    Plain T (uninitVar ctx env x t) := by unfold uninitVar uninitAt; plain

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_castVal _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_allocObjects _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_memberPtr _ _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_constVal _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_funcVal _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_lnotVal _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_truthVal _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_cmpVal _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_ptrCmpVal _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_ptrAddVal _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_ptrDiffVal _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_assignVal _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_loadInt _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_loadPtr _ _ _)
macro_rules
  | `(tactic| plain_step) => `(tactic| with_reducible exact plain_ptrAssignAddVal _ _ _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_enterFun _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_leaveFun _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_volatileRead _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_volatileWrite _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_switchTarget _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact plain_uninitVar _ _ _ _)

/-! ## The arithmetic operators -/

/-- An operator applied where it is undefined is not `ok`. -/
theorem notOk_of_error {x : Except UB α} {u : UB} (h : x = .error u) : (!x.isOk) = true := by
  rw [h]; rfl

/-- Unary minus overflows only on the operand the checked semantics traps
on (§6.5.3.3p3, §6.5p5). -/
theorem plain_unopVal (op : UnOp) (k : IntKind) (v : Value) :
    Plain (frameTraps ctx.dm v (.unopF op k) = true) (unopVal ctx op k v) := by
  constructor
  intro m u h ha
  cases v with
  | int k' x =>
    by_cases hk : k' = k
    · subst hk
      cases op with
      | bnot => simp [unopVal, asIntOf_ok, bind, StateT.bind, Except.bind, pure, StateT.pure,
          Except.pure] at h
      | neg =>
        cases hn : ctx.dm.neg k' x with
        | ok r => simp [unopVal, asIntOf_ok, hn, liftUB, bind, StateT.bind, Except.bind, pure,
            StateT.pure, Except.pure] at h
        | error u' => simp [frameTraps, hn, Except.isOk, Except.toBool]
    · have : unopVal ctx op k (.int k' x) m = .error (.stuck "operand of the wrong kind (§6.3.1.8)") := by
        simp [unopVal, asIntOf, hk, stuck, bind, StateT.bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw, StateT.lift]
      rw [this] at h; cases h
  | missing => cases h; cases ha
  | byte _ _ _ => cases h
  | ptr _ => cases h
  | agg _ => cases h
  | void => cases h

theorem plain_bind_of {x : Act α} {f : α → Act β} (hx : Plain T x)
    (hf : ∀ a m m', x m = .ok (a, m') → Plain T (f a)) : Plain T (x >>= f) := by
  constructor
  intro m u h ha
  rw [safecc.C.Machine.Act_bind_apply] at h
  revert h
  cases hx' : x m with
  | error e => intro h; cases h; exact hx.ub _ _ hx' ha
  | ok p => intro h; exact (hf _ _ _ hx').ub _ _ h ha

theorem plain_liftUB_of {x : Except UB α} (h : ∀ u, x = .error u → T) : Plain T (liftUB x) := by
  constructor
  intro m u e _
  cases hx : x with
  | ok a => rw [hx] at e; cases e
  | error u' => exact h _ hx

/-- The right operand of a binary operator of kind `k` is an integer of
kind `k`, or of any kind if the operator is a shift (§6.3.1.8,
§6.5.7p3). -/
theorem operand_inv {op : DataModel.ArithOp} {k : IntKind} {v : Value} {m m' : Mem} {b : Int}
    (h : (if op.isShift then asPromInt v else asIntOf k v) m = .ok (b, m')) :
    ∃ kb, v = .int kb b ∧ (op.isShift || decide (kb = k)) = true := by
  cases hs : op.isShift with
  | true =>
    simp only [hs, ↓reduceIte] at h
    cases v <;> cases h
    exact ⟨_, rfl, rfl⟩
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases v with
    | int kb y =>
      unfold asIntOf at h
      by_cases hk : kb = k
      · simp only [hk, ↓reduceIte] at h
        cases h
        exact ⟨kb, rfl, by simp [hk]⟩
      · simp only [hk, ↓reduceIte] at h
        cases h
    | _ => cases h

/-- A binary operator is undefined only on the operands the checked
semantics traps on (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4). -/
theorem plain_binopVal (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) :
    Plain (frameTraps ctx.dm v (.binop2F op k a) = true) (binopVal ctx op k a v) := by
  unfold binopVal
  refine plain_bind_of (by plain) fun b m m' hb => ?_
  obtain ⟨kb, rfl, hok⟩ := operand_inv hb
  refine plain_bind (plain_liftUB_of fun u hu => ?_) fun _ => plain_pure _
  show ((op.isShift || decide (kb = k)) && !(ctx.dm.arith op k a b).isOk) = true
  rw [hok, hu]; rfl

/-- The operator of a compound assignment is undefined only on the
operands the checked semantics traps on (§6.5.16.2p3). -/
theorem plain_assignOpVal (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
    (p : Pointer) (old v : Value) :
    Plain (frameTraps ctx.dm v (.assignOp3F lk op ck post p old) = true)
      (assignOpVal ctx lk op ck post p old v) := by
  unfold assignOpVal
  refine plain_bind_of (by plain) fun o m0 m1 ho => ?_
  obtain ⟨ho, -⟩ := Compiler.Kit.opLeft_ok ho
  refine plain_bind_of (by plain) fun b m m' hb => ?_
  obtain ⟨kb, rfl, hok⟩ := operand_inv hb
  refine plain_bind (plain_liftUB_of fun u hu => ?_) fun _ => by plain
  simp only [frameTraps, ho]
  rw [hok, hu]; rfl

/-! ## The machine -/

/-- The states the checked semantics ends the program at: a value arrives
at a frame whose operator is undefined on it (`frameTraps`). -/
def Traps (dm : DataModel) : State → Prop
  | .retRv v (fr :: _) => frameTraps dm v fr = true
  | _ => False

theorem traps_unopVal (op : UnOp) (k : IntKind) (v : Value) (c : Machine.Cont) :
    Plain (Traps ctx.dm (.retRv v (.unopF op k :: c))) (unopVal ctx op k v) :=
  plain_unopVal ctx op k v

theorem traps_binopVal (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value)
    (c : Machine.Cont) :
    Plain (Traps ctx.dm (.retRv v (.binop2F op k a :: c))) (binopVal ctx op k a v) :=
  plain_binopVal ctx op k a v

theorem traps_assignOpVal (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
    (p : Pointer) (old v : Value) (c : Machine.Cont) :
    Plain (Traps ctx.dm (.retRv v (.assignOp3F lk op ck post p old :: c)))
      (assignOpVal ctx lk op ck post p old v) :=
  plain_assignOpVal ctx lk op ck post p old v

macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact traps_unopVal _ _ _ _ _)
macro_rules | `(tactic| plain_step) => `(tactic| with_reducible exact traps_binopVal _ _ _ _ _ _)
macro_rules
  | `(tactic| plain_step) => `(tactic| with_reducible exact traps_assignOpVal _ _ _ _ _ _ _ _ _)

theorem step_plain (ctx : Ctx Stmt) (s : State) :
    Plain (Traps ctx.dm s) (Machine.step ctx s) := by
  unfold Machine.step; plain

/-- A step of the C machine applies an arithmetic operator where it is
undefined only in a state the checked semantics ends the program at. -/
theorem step_traps {ctx : Ctx Stmt} {s : State} {m : Mem} {u : UB}
    (h : Machine.step ctx s m = .error (.ub u)) (ha : arith u = true) : Traps ctx.dm s :=
  (step_plain ctx s).ub m u h ha

end safecc.Safe
