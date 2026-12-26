-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp
import safecc.C.Events

/-!
# A run without an observable event does not depend on the input

What a device answers (`Platform.input`, §6.7.3p7) matters only to a
volatile read, which is an observable event (§5.1.2.3p6). So an evaluation
that adds no event gives the same, whatever the devices answer
(`callFun_input`): proved for all the evaluation functions of the
interpreter together, by induction on the fuel (`quietAll`).
-/

namespace safecc.C.Interp

/-- `c` only adds events, and where it gives a value and adds none, `c'`
gives the same. -/
def Quiet {α : Type} (c c' : M α) : Prop :=
  ∀ m a m', c m = .ok (a, m') → m.events <:+ m'.events ∧ (m'.events = m.events → c' m = .ok (a, m'))

theorem quiet_pure {α : Type} (a : α) : Quiet (pure a) (pure a) := by
  intro m b m' h
  cases h
  exact ⟨List.suffix_refl _, fun _ => rfl⟩

theorem quiet_throw {α : Type} {c' : M α} (e : Stop) : Quiet (throw e) c' := by
  intro m b m' h; cases h

theorem quiet_act {α : Type} {x : Act α} (h : Grows x) : Quiet (act x) (act x) := by
  intro m a m' hx
  refine ⟨?_, fun _ => hx⟩
  unfold act at hx
  cases hv : x m with
  | error e => rw [hv] at hx; cases hx
  | ok r => rw [hv] at hx; cases hx; exact h.prop hv

theorem quiet_bind {α β : Type} {c c' : M α} {d d' : α → M β} (h : Quiet c c') (hd : ∀ a, Quiet (d a) (d' a)) :
    Quiet (c >>= d) (c' >>= d') := by
  intro m b m2 hx
  have hx : (do let (a, m') ← c m; d a m') = .ok (b, m2) := hx
  show _ ∧ (_ → (do let (a, m') ← c' m; d' a m') = _)
  cases hc : c m with
  | error e => rw [hc] at hx; cases hx
  | ok r =>
    obtain ⟨a, m1⟩ := r
    rw [hc] at hx
    obtain ⟨h1, h2⟩ := h m a m1 hc
    obtain ⟨h3, h4⟩ := hd a m1 b m2 hx
    refine ⟨h1.trans h3, fun he => ?_⟩
    have e1 : m1.events = m.events :=
      (h1.eq_of_length (Nat.le_antisymm h1.length_le (by rw [← he]; exact h3.length_le))).symm
    rw [h2 e1]
    exact h4 (by rw [he, e1])

/-- `x` adds an event. -/
structure Adds {α : Type} (x : Act α) : Prop where
  lt : ∀ m a m', x m = .ok (a, m') → m.events.length < m'.events.length

theorem adds_right {α β : Type} {x : Act α} {f : α → Act β} (hx : Grows x) (hf : ∀ a, Adds (f a)) :
    Adds (x >>= f) := by
  constructor; intro m b m' h
  have h : (do let (a, m1) ← x m; f a m1) = .ok (b, m') := h
  cases hv : x m with
  | error e => rw [hv] at h; cases h
  | ok r =>
    rw [hv] at h
    exact Nat.lt_of_le_of_lt (hx.prop hv).length_le ((hf _).lt _ _ _ h)

theorem adds_left {α β : Type} {x : Act α} {f : α → Act β} (hx : Adds x) (hf : ∀ a, Grows (f a)) :
    Adds (x >>= f) := by
  constructor; intro m b m' h
  have h : (do let (a, m1) ← x m; f a m1) = .ok (b, m') := h
  cases hv : x m with
  | error e => rw [hv] at h; cases h
  | ok r =>
    rw [hv] at h
    exact Nat.lt_of_lt_of_le (hx.lt _ _ _ hv) ((hf _).prop h).length_le

theorem adds_throw {α : Type} (f : Fault) : Adds (throw f : Act α) := by
  constructor; intro m b m' h; cases h

theorem adds_emit (ev : Event) : Adds (emit ev) := by
  constructor; intro m b m' h; cases h; simp

/-- A volatile read is an event (§5.1.2.3p6). -/
theorem adds_volatileLoad (ctx : Ctx Stmt) (k : IntKind) (p : Pointer) : Adds (volatileLoad ctx k p) := by
  unfold volatileLoad
  repeat' (first
    | with_reducible exact adds_throw _
    | with_reducible exact adds_left (adds_emit _) fun _ => grows_pure _
    | with_reducible refine adds_right (grows_sizeAlignOf _ _) fun _ => ?_
    | with_reducible refine adds_right (grows_loadVal _ _ _) fun _ => ?_
    | with_reducible refine adds_right (grows_asInt _) fun _ => ?_
    | with_reducible refine adds_right grows_get fun _ => ?_
    | with_reducible refine adds_right (grows_pure _) fun _ => ?_
    | with_reducible refine adds_right (grows_throw _) fun _ => ?_
    | dsimp only
    | with_reducible refine adds_right (by split <;> first | exact grows_pure _ | exact grows_throw _) fun _ => ?_
    | split
    | intro)

/-- So is one of a pointer. -/
theorem adds_volatileRead (ctx : Ctx Stmt) (t : CType) (p : Pointer) : Adds (volatileRead ctx t p) := by
  unfold volatileRead
  split
  · exact adds_volatileLoad _ _ _
  · unfold volatilePtrLoad
    refine adds_right (grows_sizeAlignOf _ _) fun _ => ?_
    refine adds_right (grows_loadVal _ _ _) fun _ => ?_
    refine adds_right (grows_asPtr _) fun _ => ?_
    exact adds_left (adds_emit _) fun _ => grows_pure _
  · exact adds_throw _

theorem quiet_vload {ctx : Ctx Stmt} {c' : M Value} {t : CType} {p : Pointer} :
    Quiet (act (volatileRead ctx t p)) c' := by
  intro m a m' hx
  refine ⟨((quiet_act (grows_volatileRead ctx t p)) m a m' hx).1, fun he => ?_⟩
  exfalso
  unfold act at hx
  cases hv : volatileRead ctx t p m with
  | error e => rw [hv] at hx; cases hx
  | ok r =>
    rw [hv] at hx
    cases hx
    have := (adds_volatileRead ctx t p).lt _ _ _ hv
    rw [he] at this
    exact absurd this (Nat.lt_irrefl _)

variable (ctx : Ctx Stmt) (I : List Event → Nat → Nat → Int)

structure QuietAll (fuel : Nat) : Prop where
  lv : ∀ env e, Quiet (evalLv ctx env fuel e) (evalLv (ctx.withInput I) env fuel e)
  rv : ∀ env e, Quiet (evalRv ctx env fuel e) (evalRv (ctx.withInput I) env fuel e)
  args : ∀ env es, Quiet (evalArgs ctx env fuel es) (evalArgs (ctx.withInput I) env fuel es)
  call : ∀ fty fv vs, Quiet (callFun ctx fuel fty fv vs) (callFun (ctx.withInput I) fuel fty fv vs)
  stmt : ∀ env s tgt, Quiet (execStmt ctx env fuel s tgt) (execStmt (ctx.withInput I) env fuel s tgt)

variable {ctx I}

theorem quiet_switchTarget {b : Stmt} {v : Value} :
    Quiet (act (switchTarget ctx.dm b v)) (act (switchTarget (ctx.withInput I).dm b v)) :=
  quiet_act (grows_switchTarget ctx.dm b v)
theorem quiet_lookupVar {x0 x1} : Quiet (act (lookupVar ctx x0 x1)) (act (lookupVar (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_lookupVar ctx x0 x1)
theorem quiet_memberPtr {x0 x1 x2 x3} : Quiet (act (memberPtr ctx x0 x1 x2 x3)) (act (memberPtr (ctx.withInput I) x0 x1 x2 x3)) :=
  quiet_act (grows_memberPtr ctx x0 x1 x2 x3)
theorem quiet_constVal {x0 x1} : Quiet (act (constVal ctx x0 x1)) (act (constVal (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_constVal ctx x0 x1)
theorem quiet_loadVal {x0 x1} : Quiet (act (loadVal ctx x0 x1)) (act (loadVal (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_loadVal ctx x0 x1)
theorem quiet_funcVal {x0} : Quiet (act (funcVal ctx x0)) (act (funcVal (ctx.withInput I) x0)) :=
  quiet_act (grows_funcVal ctx x0)
theorem quiet_unopVal {x0 x1 x2} : Quiet (act (unopVal ctx x0 x1 x2)) (act (unopVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_unopVal ctx x0 x1 x2)
theorem quiet_binopVal {x0 x1 x2 x3} : Quiet (act (binopVal ctx x0 x1 x2 x3)) (act (binopVal (ctx.withInput I) x0 x1 x2 x3)) :=
  quiet_act (grows_binopVal ctx x0 x1 x2 x3)
theorem quiet_ptrAddVal {x0 x1 x2} : Quiet (act (ptrAddVal ctx x0 x1 x2)) (act (ptrAddVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_ptrAddVal ctx x0 x1 x2)
theorem quiet_ptrDiffVal {x0 x1 x2} : Quiet (act (ptrDiffVal ctx x0 x1 x2)) (act (ptrDiffVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_ptrDiffVal ctx x0 x1 x2)
theorem quiet_castVal {x0 x1} : Quiet (act (castVal ctx x0 x1)) (act (castVal (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_castVal ctx x0 x1)
theorem quiet_assignVal {x0 x1 x2} : Quiet (act (assignVal ctx x0 x1 x2)) (act (assignVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_assignVal ctx x0 x1 x2)
theorem quiet_loadInt {x0 x1} : Quiet (act (loadInt ctx x0 x1)) (act (loadInt (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_loadInt ctx x0 x1)
theorem quiet_loadPtr {x0 x1} : Quiet (act (loadPtr ctx x0 x1)) (act (loadPtr (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_loadPtr ctx x0 x1)
theorem quiet_assignOpVal {x0 x1 x2 x3 x4 x5 x6} : Quiet (act (assignOpVal ctx x0 x1 x2 x3 x4 x5 x6)) (act (assignOpVal (ctx.withInput I) x0 x1 x2 x3 x4 x5 x6)) :=
  quiet_act (grows_assignOpVal ctx x0 x1 x2 x3 x4 x5 x6)
theorem quiet_ptrAssignAddVal {x0 x1 x2 x3 x4} : Quiet (act (ptrAssignAddVal ctx x0 x1 x2 x3 x4)) (act (ptrAssignAddVal (ctx.withInput I) x0 x1 x2 x3 x4)) :=
  quiet_act (grows_ptrAssignAddVal ctx x0 x1 x2 x3 x4)
theorem quiet_volatileWrite {x0 x1 x2} : Quiet (act (volatileWrite ctx x0 x1 x2)) (act (volatileWrite (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_volatileWrite ctx x0 x1 x2)
theorem quiet_enterFun {x0 x1 x2} : Quiet (act (enterFun ctx x0 x1 x2)) (act (enterFun (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_enterFun ctx x0 x1 x2)
theorem quiet_leaveFun {x0 x1 x2} : Quiet (act (leaveFun ctx x0 x1 x2)) (act (leaveFun (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_leaveFun ctx x0 x1 x2)
theorem quiet_allocObjects {x0 x1} : Quiet (act (allocObjects ctx x0 x1)) (act (allocObjects (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_allocObjects ctx x0 x1)
theorem quiet_uninitVar {x0 x1 x2} : Quiet (act (uninitVar ctx x0 x1 x2)) (act (uninitVar (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_uninitVar ctx x0 x1 x2)

theorem quietAll_zero : QuietAll ctx I 0 where
  lv _ _ := by rw [evalLv]; exact quiet_throw _
  rv _ _ := by rw [evalRv]; exact quiet_throw _
  args _ _ := by rw [evalArgs]; exact quiet_throw _
  call _ _ _ := by rw [callFun]; exact quiet_throw _
  stmt _ _ _ := by rw [execStmt]; exact quiet_throw _

set_option hygiene false in
macro "quiet" : tactic => `(tactic| repeat' (first
  | with_reducible exact quiet_pure _ | with_reducible exact quiet_throw _ | with_reducible exact quiet_vload
  | with_reducible exact ih.lv _ _ | with_reducible exact ih.rv _ _ | with_reducible exact ih.args _ _ | with_reducible exact ih.call _ _ _
  | with_reducible exact ih.stmt _ _ _
  | with_reducible exact quiet_act (grows_stuck _)
  | with_reducible exact quiet_act (grows_asPtr _) | with_reducible exact quiet_act (grows_truth _) | with_reducible exact quiet_act (grows_asIntOf _ _)
  | with_reducible exact quiet_act (grows_killAll _) | with_reducible exact quiet_act (grows_lnotVal _) | with_reducible exact quiet_act (grows_truthVal _)
  | with_reducible exact quiet_act (grows_cmpVal _ _ _ _) | with_reducible exact quiet_act (grows_ptrCmpVal _ _ _)
  | with_reducible exact quiet_switchTarget
  | with_reducible first
    | exact quiet_lookupVar
    | exact quiet_memberPtr
    | exact quiet_constVal
    | exact quiet_loadVal
    | exact quiet_funcVal
    | exact quiet_unopVal
    | exact quiet_binopVal
    | exact quiet_ptrAddVal
    | exact quiet_ptrDiffVal
    | exact quiet_castVal
    | exact quiet_assignVal
    | exact quiet_loadInt
    | exact quiet_loadPtr
    | exact quiet_assignOpVal
    | exact quiet_ptrAssignAddVal
    | exact quiet_volatileWrite
    | exact quiet_enterFun
    | exact quiet_leaveFun
    | exact quiet_allocObjects
    | exact quiet_uninitVar
  | with_reducible refine quiet_bind ?_ (fun _ => ?_)
  | split))

theorem quietAll_lv {fuel : Nat} (ih : QuietAll ctx I fuel) (env : Env) (e : Expr) :
    Quiet (evalLv ctx env (fuel + 1) e) (evalLv (ctx.withInput I) env (fuel + 1) e) := by
  rw [evalLv.eq_def, evalLv.eq_def]
  dsimp only
  quiet

theorem quietAll_rv {fuel : Nat} (ih : QuietAll ctx I fuel) (env : Env) (e : Expr) :
    Quiet (evalRv ctx env (fuel + 1) e) (evalRv (ctx.withInput I) env (fuel + 1) e) := by
  rw [evalRv.eq_def, evalRv.eq_def]
  dsimp only
  quiet

theorem quietAll_args {fuel : Nat} (ih : QuietAll ctx I fuel) (env : Env) (es : List Expr) :
    Quiet (evalArgs ctx env (fuel + 1) es) (evalArgs (ctx.withInput I) env (fuel + 1) es) := by
  rw [evalArgs.eq_def, evalArgs.eq_def]
  dsimp only
  quiet

theorem quietAll_call {fuel : Nat} (ih : QuietAll ctx I fuel) (fty : CType) (fv : Value) (vs : List Value) :
    Quiet (callFun ctx (fuel + 1) fty fv vs) (callFun (ctx.withInput I) (fuel + 1) fty fv vs) := by
  rw [callFun.eq_def, callFun.eq_def]
  dsimp only
  quiet

theorem quietAll_stmt {fuel : Nat} (ih : QuietAll ctx I fuel) (env : Env) (st : Stmt) (tgt : Option Label) :
    Quiet (execStmt ctx env (fuel + 1) st tgt) (execStmt (ctx.withInput I) env (fuel + 1) st tgt) := by
  rw [execStmt.eq_def, execStmt.eq_def]
  dsimp only
  quiet

theorem quietAll : ∀ fuel, QuietAll ctx I fuel
  | 0 => quietAll_zero
  | fuel + 1 =>
    have ih := quietAll fuel
    ⟨quietAll_lv ih, quietAll_rv ih, quietAll_args ih, quietAll_call ih, quietAll_stmt ih⟩

/-- **A call that returns without an observable event** returns the same,
with the same memory, whatever the devices answer. -/
theorem callFun_input (I : List Event → Nat → Nat → Int) {fuel : Nat} {fty : CType} {fv : Value} {vs : List Value}
    {m m' : Mem} {v : Value} (h : callFun ctx fuel fty fv vs m = .ok (v, m')) (he : m'.events = m.events) :
    callFun (ctx.withInput I) fuel fty fv vs m = .ok (v, m') :=
  ((quietAll fuel).call fty fv vs m v m' h).2 he

end safecc.C.Interp
