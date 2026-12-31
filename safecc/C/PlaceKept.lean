-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Events

/-!
# No evaluation changes the allocation oracle

The platform gives the memory its allocation oracle (`Mem.place`, §6.2.4p2:
the addresses of the objects are the implementation's), and nothing that a
program does changes it: proved for each primitive action (`Fixes`), and
from those for the evaluation functions of the interpreter
(`callFun_place`). An oracle is a function, so that two memories have the
same one cannot be decided, but proved.
-/

namespace safecc.C.Interp

theorem storeBytes_place {m m' : Mem} {p : Pointer} {bs : List MemByte} {a : Nat}
    (h : m.storeBytes p bs a = .ok m') : m'.place = m.place := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals cases h
  rfl

theorem alloc_place {m m' : Mem} {kind : AllocKind} {size align : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (h : m.alloc kind size align ro init = some (m', id)) :
    m'.place = m.place := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h <;> cases h
  rfl

theorem foldl_kill_place (m : Mem) (ids : List AllocId) : (ids.foldl Mem.kill m).place = m.place := by
  induction ids generalizing m with
  | nil => rfl
  | cons id ids ih => simp only [List.foldl_cons, ih]; rfl

/-- The action `x` leaves the oracle of the memory as it is. (A structure, so
that tactics do not unfold it.) -/
structure Fixes {α : Type} (x : Act α) : Prop where
  ext : ∀ m a m', x m = .ok (a, m') → m'.place = m.place

theorem fixes_pure {α : Type} (a : α) : Fixes (pure a : Act α) := by
  constructor; intro m b m' h; cases h; exact rfl

theorem fixes_throw {α : Type} (f : Fault) : Fixes (throw f : Act α) := by
  constructor; intro m b m' h; cases h

theorem fixes_get : Fixes (get : Act Mem) := by
  constructor; intro m b m' h; cases h; exact rfl

theorem fixes_bind {α β : Type} {x : Act α} {f : α → Act β} (hx : Fixes x)
    (hf : ∀ a, Fixes (f a)) : Fixes (x >>= f) := by
  constructor; intro m b m' h
  have : (x >>= f) m = (match x m with
      | .ok (a, m1) => f a m1
      | .error e => .error e) := by
    show (do let (a, m1) ← x m; f a m1) = _
    cases x m <;> rfl
  rw [this] at h
  revert h
  cases hx' : x m with
  | error e => intro h; cases h
  | ok p => intro h; exact ((hf _).ext _ _ _ h).trans (hx.ext _ _ _ hx')

theorem fixes_liftUB {α : Type} (x : Except UB α) : Fixes (liftUB x) := by
  unfold liftUB; split
  · exact fixes_pure _
  · exact fixes_throw _

theorem fixes_stuck {α : Type} (msg : String) : Fixes (stuck msg : Act α) := fixes_throw _

/-- Reading the memory, then setting it to a memory with the same oracle. -/
theorem fixes_get_set {α : Type} {f : Mem → Act α}
    (h : ∀ m a m', f m m = .ok (a, m') → m'.place = m.place) : Fixes (get >>= f) := by
  constructor; intro m a m' hm; exact h m a m' hm

theorem fixes_set_same {m0 : Mem} {g : Except UB Mem}
    (hg : ∀ m', g = .ok m' → m'.place = m0.place) :
    ∀ a m', (Interp.liftUB g >>= fun x => (set x : Act Unit)) m0 = .ok (a, m') →
      m'.place = m0.place := by
  intro a m' h
  revert h
  unfold Interp.liftUB
  cases hgv : g with
  | error e => intro h; cases h
  | ok m2 => intro h; cases h; exact hg _ hgv

theorem fixes_modify_same {f : Mem → Mem} (hf : ∀ m, (f m).place = m.place) :
    Fixes (modify f : Act Unit) := by
  constructor; intro m a m' h; cases h; exact hf m

theorem fixes_forIn {α β : Type} (l : List α) (b : β) {f : α → β → Act (ForInStep β)}
    (hf : ∀ a b, Fixes (f a b)) : Fixes (forIn l b f) := by
  induction l generalizing b with
  | nil => exact fixes_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine fixes_bind (hf a b) fun r => ?_
    cases r with
    | done b => exact fixes_pure _
    | yield b => exact ih b

theorem fixes_foldlM {α β : Type} (l : List α) (b : β) {f : β → α → Act β}
    (hf : ∀ b a, Fixes (f b a)) : Fixes (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact fixes_pure _
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact fixes_bind (hf b a) ih

/-- One step of a `Fixes` proof. Lemmas proved below add rules. -/
syntax "fixes_step" : tactic

macro_rules | `(tactic| fixes_step) => `(tactic| assumption)
macro_rules | `(tactic| fixes_step) => `(tactic| split)
macro_rules | `(tactic| fixes_step) => `(tactic| intro)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible apply fixes_bind)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_get)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_liftUB _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_stuck _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_throw _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_pure _)

/-- Prove `Fixes` for a `do` block built from actions known to keep the oracle. -/
macro "fixes" : tactic => `(tactic| repeat' fixes_step)

section
variable {B : Type} (ctx : Ctx B)

theorem fixes_sizeAlignOf (t : CType) : Fixes (sizeAlignOf ctx t) := by unfold sizeAlignOf; fixes
theorem fixes_tagInt (x : Int) (t : ByteTag) : Fixes (tagInt x t) := by unfold tagInt; fixes
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_tagInt _ _)
theorem fixes_asInt (v : Value) : Fixes (asInt v) := by unfold asInt; fixes
theorem fixes_asPromInt (v : Value) : Fixes (asPromInt v) := by unfold asPromInt; fixes
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_asPromInt _)
theorem fixes_asIntFor (k : IntKind) (v : Value) : Fixes (asIntFor k v) := by
  unfold asIntFor asInt; fixes
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_asIntFor _ _)
theorem fixes_opLeft (dm : DataModel) (ck : IntKind) (v : Value) : Fixes (opLeft dm ck v) := by
  unfold opLeft; fixes
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_opLeft _ _ _)
theorem fixes_asIntOf (k : IntKind) (v : Value) : Fixes (asIntOf k v) := by
  unfold asIntOf; fixes
theorem fixes_caseCheck (dm : DataModel) (cs : List Int) (v : Value) :
    Fixes (caseCheck dm cs v) := by unfold caseCheck; fixes
theorem fixes_asPtr (v : Value) : Fixes (asPtr v) := by unfold asPtr; fixes

macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_sizeAlignOf _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_asInt _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_asIntOf _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_caseCheck _ _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_asPtr _)

theorem fixes_loadVal (t : CType) (p : Pointer) : Fixes (loadVal ctx t p) := by
  unfold loadVal; fixes


/-- Store a memory computed from the current one with the same oracle. -/
theorem fixes_store {f : Mem → Except UB Mem} (hf : ∀ m m', f m = .ok m' → m'.place = m.place) :
    Fixes (get >>= fun m => Interp.liftUB (f m) >>= fun x => (set x : Act Unit)) := by
  constructor
  intro m a m' h
  exact fixes_set_same (hf m) a m' h

macro_rules | `(tactic| fixes_step) => `(tactic|
  (apply fixes_store; intro _ _ h; exact storeBytes_place h))

theorem fixes_storeVal (t : CType) (p : Pointer) (v : Value) : Fixes (storeVal ctx t p v) := by
  unfold storeVal; fixes

theorem fixes_truth (v : Value) : Fixes (truth v) := by unfold truth; fixes

theorem fixes_regVal (t : CType) (v : Value) : Fixes (regVal ctx t v) := by
  unfold regVal encodeVal decodeVal; fixes

macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_loadVal _ _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_storeVal _ _ _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_truth _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_regVal _ _ _)

theorem fixes_exposeAddr (p : Pointer) : Fixes (exposeAddr p) := by
  constructor
  intro m a m' h
  cases h
  split
  · exact rfl
  · exact rfl

theorem fixes_allocObject (s a : Nat) (init : List MemByte) : Fixes (allocObject s a init) := by
  constructor
  intro m r m' h
  unfold allocObject at h
  have e : ∀ {β : Type} (f : Mem → Act β), (get >>= f) m = f m m := fun _ => rfl
  rw [e] at h
  revert h
  cases hm : m.alloc AllocKind.object s a false init with
  | none => intro h; cases h
  | some p =>
    obtain ⟨m2, id⟩ := p
    intro h
    cases h
    exact alloc_place hm

macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_exposeAddr _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_allocObject _ _ _)

theorem fixes_castVal (dst : CType) (v : Value) : Fixes (castVal ctx dst v) := by
  unfold castVal; fixes

theorem fixes_allocObjects (env : Env) (decls : List (Ident × CType)) :
    Fixes (allocObjects ctx env decls) := by
  unfold allocObjects
  apply fixes_foldlM
  fixes

theorem fixes_killAll (ids : List AllocId) : Fixes (killAll ids) :=
  fixes_modify_same fun _ => foldl_kill_place _ _

theorem fixes_emit (ev : Event) : Fixes (emit ev) := by
  constructor
  intro m a m' h
  cases h
  rfl

theorem fixes_emitAccess (ev : Nat → Nat → Int → Event) (a s : Nat) (x : Int) :
    Fixes (emitAccess ctx ev a s x) := by
  constructor
  intro m a m' h
  cases h
  rfl

macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_castVal _ _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_allocObjects _ _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_killAll _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_emit _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_emitAccess _ _ _ _ _)

theorem fixes_pushFrame (f : Fun B) : Fixes (pushFrame ctx f) := by
  unfold pushFrame
  apply fixes_get_set
  intro m a m' h
  by_cases hc : ctx.platform.frameRoom < m.frames + ctx.platform.frame f.name
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h
    cases h
    exact rfl

theorem fixes_popFrame (f : Fun B) : Fixes (popFrame ctx f) :=
  fixes_modify_same fun _ => rfl

macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_pushFrame _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_popFrame _ _)

theorem fixes_lookupFun (p : Pointer) : Fixes (lookupFun ctx p) := by unfold lookupFun; fixes
theorem fixes_lookupVar (env : Env) (x : Ident) : Fixes (lookupVar ctx env x) := by
  unfold lookupVar; fixes
theorem fixes_memberPtr (p : Pointer) (k : CompositeKind) (tag f : String) :
    Fixes (memberPtr ctx p k tag f) := by unfold memberPtr; fixes
theorem fixes_constVal (k : IntKind) (v : Int) : Fixes (constVal ctx k v) := by
  unfold constVal; fixes
theorem fixes_funcVal (f : Ident) : Fixes (funcVal ctx f) := by unfold funcVal; fixes
theorem fixes_unopVal (op : UnOp) (k : IntKind) (v : Value) : Fixes (unopVal ctx op k v) := by
  unfold unopVal; fixes
theorem fixes_lnotVal (v : Value) : Fixes (lnotVal v) := by unfold lnotVal; fixes
theorem fixes_truthVal (v : Value) : Fixes (truthVal v) := by unfold truthVal; fixes
theorem fixes_binopVal (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) :
    Fixes (binopVal ctx op k a v) := by unfold binopVal; fixes
theorem fixes_cmpVal (op : DataModel.CmpOp) (k : IntKind) (a : Int) (v : Value) :
    Fixes (cmpVal op k a v) := by
  unfold cmpVal; fixes
theorem fixes_ptrCmpVal (op : DataModel.CmpOp) (p : Pointer) (v : Value) :
    Fixes (ptrCmpVal op p v) := by unfold ptrCmpVal; fixes
theorem fixes_ptrAddVal (elem : CType) (p : Pointer) (v : Value) :
    Fixes (ptrAddVal ctx elem p v) := by unfold ptrAddVal; fixes
theorem fixes_ptrDiffVal (elem : CType) (p : Pointer) (v : Value) :
    Fixes (ptrDiffVal ctx elem p v) := by unfold ptrDiffVal; fixes
theorem fixes_assignVal (t : CType) (p : Pointer) (v : Value) : Fixes (assignVal ctx t p v) := by
  unfold assignVal; fixes
theorem fixes_loadInt (k : IntKind) (p : Pointer) : Fixes (loadInt ctx k p) := by
  unfold loadInt; fixes
theorem fixes_loadPtr (elem : CType) (p : Pointer) : Fixes (loadPtr ctx elem p) := by
  unfold loadPtr; fixes
theorem fixes_assignOpVal (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
    (p : Pointer) (old v : Value) : Fixes (assignOpVal ctx lk op ck post p old v) := by
  unfold assignOpVal; fixes
theorem fixes_ptrAssignAddVal (elem : CType) (post : Bool) (p old : Pointer) (v : Value) :
    Fixes (ptrAssignAddVal ctx elem post p old v) := by unfold ptrAssignAddVal; fixes
theorem fixes_bindParams (fty fdty : CType) (params : List (Ident × CType)) (args : List Value) :
    Fixes (bindParams ctx fty fdty params args) := by
  unfold bindParams
  repeat' (first | apply fixes_forIn | fixes_step)

macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_lookupFun _ _)
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_bindParams _ _ _ _ _)

theorem fixes_enterFun (fty : CType) (fv : Value) (args : List Value) :
    Fixes (enterFun ctx fty fv args) := by unfold enterFun; fixes
theorem fixes_retCheck (t : CType) (v : Value) : Fixes (retCheck t v) := by
  unfold retCheck; fixes
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_retCheck _ _)

theorem fixes_leaveFun (fd : Fun B) (ids : List AllocId) (o : Outcome) :
    Fixes (leaveFun ctx fd ids o) := by unfold leaveFun; fixes
theorem fixes_volatileLoad (k : IntKind) (p : Pointer) : Fixes (volatileLoad ctx k p) := by
  unfold volatileLoad; fixes
theorem fixes_volatileStore (k : IntKind) (p : Pointer) (v : Value) :
    Fixes (volatileStore ctx k p v) := by unfold volatileStore; fixes
theorem fixes_volatileRead (t : CType) (p : Pointer) : Fixes (volatileRead ctx t p) := by
  unfold volatileRead; split
  · exact fixes_volatileLoad _ _ _
  · unfold volatilePtrLoad; fixes
  · unfold stuck; fixes
theorem fixes_volatileWrite (t : CType) (p : Pointer) (v : Value) :
    Fixes (volatileWrite ctx t p v) := by
  unfold volatileWrite; split
  · exact fixes_volatileStore _ _ _ _
  · unfold volatilePtrStore; fixes
  · unfold stuck; fixes
theorem fixes_switchTarget (dm : DataModel) (body : Stmt) (v : Value) :
    Fixes (switchTarget dm body v) := by
  unfold switchTarget; fixes
macro_rules | `(tactic| fixes_step) => `(tactic| with_reducible exact fixes_lookupVar _ _ _)

theorem fixes_uninitVar (env : Env) (x : Ident) (t : CType) : Fixes (uninitVar ctx env x t) := by
  unfold uninitVar uninitAt; fixes

end

/-- `Fixes`, for an evaluation. -/
def Keep {α : Type} (c : M α) : Prop := ∀ m a m', c m = .ok (a, m') → m'.place = m.place

theorem keep_pure {α : Type} (a : α) : Keep (pure a) := by intro m b m' h; cases h; rfl

theorem keep_throw {α : Type} (e : Stop) : Keep (throw e : M α) := by intro m b m' h; cases h

theorem keep_act {α : Type} {x : Act α} (h : Fixes x) : Keep (act x) := by
  intro m a m' hx
  unfold act at hx
  cases hv : x m with
  | error e => rw [hv] at hx; cases hx
  | ok r => rw [hv] at hx; cases hx; exact h.ext _ _ _ hv

theorem keep_bind {α β : Type} {c : M α} {d : α → M β} (h : Keep c) (hd : ∀ a, Keep (d a)) :
    Keep (c >>= d) := by
  intro m b m2 hx
  have hx : (do let (a, m') ← c m; d a m') = .ok (b, m2) := hx
  cases hc : c m with
  | error e => rw [hc] at hx; cases hx
  | ok r => rw [hc] at hx; exact (hd _ _ _ _ hx).trans (h _ _ _ hc)

/-- The evaluation functions of the interpreter keep the oracle. -/
structure KeepAll (ctx : Ctx Stmt) (fuel : Nat) : Prop where
  lv : ∀ env e, Keep (evalLv ctx env fuel e)
  rv : ∀ env e, Keep (evalRv ctx env fuel e)
  args : ∀ env es, Keep (evalArgs ctx env fuel es)
  call : ∀ fty fv vs, Keep (callFun ctx fuel fty fv vs)
  stmt : ∀ env s tgt, Keep (execStmt ctx env fuel s tgt)

variable {ctx : Ctx Stmt}

theorem keepAll_zero : KeepAll ctx 0 where
  lv _ _ := by rw [evalLv]; exact keep_throw _
  rv _ _ := by rw [evalRv]; exact keep_throw _
  args _ _ := by rw [evalArgs]; exact keep_throw _
  call _ _ _ := by rw [callFun]; exact keep_throw _
  stmt _ _ _ := by rw [execStmt]; exact keep_throw _

set_option hygiene false in
macro "keep" : tactic => `(tactic| repeat' (first
  | with_reducible exact keep_pure _ | with_reducible exact keep_throw _ | with_reducible exact keep_act (fixes_volatileRead _ _ _)
  | with_reducible exact ih.lv _ _ | with_reducible exact ih.rv _ _ | with_reducible exact ih.args _ _ | with_reducible exact ih.call _ _ _
  | with_reducible exact ih.stmt _ _ _
  | with_reducible exact keep_act (fixes_stuck _)
  | with_reducible exact keep_act (fixes_asPtr _) | with_reducible exact keep_act (fixes_truth _) | with_reducible exact keep_act (fixes_asIntOf _ _)
  | with_reducible exact keep_act (fixes_killAll _) | with_reducible exact keep_act (fixes_lnotVal _) | with_reducible exact keep_act (fixes_truthVal _)
  | with_reducible exact keep_act (fixes_cmpVal _ _ _ _) | with_reducible exact keep_act (fixes_ptrCmpVal _ _ _)
  | with_reducible exact keep_act (fixes_switchTarget _ _ _)
  | with_reducible exact keep_act (fixes_lookupVar _ _ _)
  | with_reducible exact keep_act (fixes_memberPtr _ _ _ _ _)
  | with_reducible exact keep_act (fixes_constVal _ _ _)
  | with_reducible exact keep_act (fixes_loadVal _ _ _)
  | with_reducible exact keep_act (fixes_funcVal _ _)
  | with_reducible exact keep_act (fixes_unopVal _ _ _ _)
  | with_reducible exact keep_act (fixes_binopVal _ _ _ _ _)
  | with_reducible exact keep_act (fixes_ptrAddVal _ _ _ _)
  | with_reducible exact keep_act (fixes_ptrDiffVal _ _ _ _)
  | with_reducible exact keep_act (fixes_castVal _ _ _)
  | with_reducible exact keep_act (fixes_assignVal _ _ _ _)
  | with_reducible exact keep_act (fixes_loadInt _ _ _)
  | with_reducible exact keep_act (fixes_loadPtr _ _ _)
  | with_reducible exact keep_act (fixes_assignOpVal _ _ _ _ _ _ _ _)
  | with_reducible exact keep_act (fixes_ptrAssignAddVal _ _ _ _ _ _)
  | with_reducible exact keep_act (fixes_volatileWrite _ _ _ _)
  | with_reducible exact keep_act (fixes_enterFun _ _ _ _)
  | with_reducible exact keep_act (fixes_leaveFun _ _ _ _)
  | with_reducible exact keep_act (fixes_allocObjects _ _ _)
  | with_reducible exact keep_act (fixes_uninitVar _ _ _ _)
  | with_reducible refine keep_bind ?_ (fun _ => ?_)
  | split))

theorem keepAll_lv {fuel : Nat} (ih : KeepAll ctx fuel) (env : Env) (e : Expr) :
    Keep (evalLv ctx env (fuel + 1) e) := by
  rw [evalLv.eq_def]
  dsimp only
  keep

theorem keepAll_rv {fuel : Nat} (ih : KeepAll ctx fuel) (env : Env) (e : Expr) :
    Keep (evalRv ctx env (fuel + 1) e) := by
  rw [evalRv.eq_def]
  dsimp only
  keep

theorem keepAll_args {fuel : Nat} (ih : KeepAll ctx fuel) (env : Env) (es : List Expr) :
    Keep (evalArgs ctx env (fuel + 1) es) := by
  rw [evalArgs.eq_def]
  dsimp only
  keep

theorem keepAll_call {fuel : Nat} (ih : KeepAll ctx fuel) (fty : CType) (fv : Value) (vs : List Value) :
    Keep (callFun ctx (fuel + 1) fty fv vs) := by
  rw [callFun.eq_def]
  dsimp only
  keep

theorem keepAll_stmt {fuel : Nat} (ih : KeepAll ctx fuel) (env : Env) (st : Stmt) (tgt : Option Label) :
    Keep (execStmt ctx env (fuel + 1) st tgt) := by
  rw [execStmt.eq_def]
  dsimp only
  keep

theorem keepAll : ∀ fuel, KeepAll ctx fuel
  | 0 => keepAll_zero
  | fuel + 1 =>
    have ih := keepAll fuel
    ⟨keepAll_lv ih, keepAll_rv ih, keepAll_args ih, keepAll_call ih, keepAll_stmt ih⟩

/-- **A call leaves the allocation oracle as it is.** -/
theorem callFun_place {fuel : Nat} {fty : CType} {fv : Value} {vs : List Value} {m m' : Mem} {v : Value}
    (h : callFun ctx fuel fty fv vs m = .ok (v, m')) : m'.place = m.place :=
  (keepAll fuel).call fty fv vs m v m' h

end safecc.C.Interp
