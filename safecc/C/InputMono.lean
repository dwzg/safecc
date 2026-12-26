-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp
import safecc.C.Events

/-!
# A run without an access to a device does not depend on the input

What a device answers (`Platform.input`, §6.7.3p7) matters only to a
volatile read of one of its registers, which is an observable event (§5.1.2.3p6). So an evaluation
that adds no event of a device gives the same, whatever the devices answer
(`callFun_input`): proved for all the evaluation functions of the
interpreter together, by induction on the fuel (`quietAll`). Accesses to volatile objects in
memory are events too, but no device sees them.
-/

namespace safecc.C.Interp

/-- The events between `m` and `m'` are none of a device of the platform `pf`. -/
def NoDev (pf : Platform) (m m' : Mem) : Prop := deviceEvents pf m'.events = deviceEvents pf m.events

/-- `c` only adds events, and where it gives a value and adds none of a device, `c'`
gives the same. -/
def Quiet {α : Type} (pf : Platform) (c c' : M α) : Prop :=
  ∀ m a m', c m = .ok (a, m') → m.events <:+ m'.events ∧ (NoDev pf m m' → c' m = .ok (a, m'))

theorem deviceEvents_suffix {pf : Platform} {a b : List Event} (h : a <:+ b) : deviceEvents pf a <:+ deviceEvents pf b := by
  obtain ⟨c, rfl⟩ := h
  unfold deviceEvents
  rw [List.filterMap_append]
  exact List.suffix_append _ _

/-- If there is no event of a device in the whole, there is none in a part. -/
theorem NoDev.split {pf : Platform} {m m1 m2 : Mem} (h1 : m.events <:+ m1.events) (h2 : m1.events <:+ m2.events) (h : NoDev pf m m2) :
    NoDev pf m m1 ∧ NoDev pf m1 m2 := by
  have g1 := deviceEvents_suffix (pf := pf) h1
  have g2 := deviceEvents_suffix (pf := pf) h2
  unfold NoDev at h ⊢
  have e : deviceEvents pf m1.events = deviceEvents pf m.events :=
    (g1.eq_of_length (Nat.le_antisymm g1.length_le (by rw [← h]; exact g2.length_le))).symm
  exact ⟨e, by rw [e, h]⟩

variable {pf : Platform}

theorem quiet_pure {α : Type} (a : α) : Quiet pf (pure a) (pure a) := by
  intro m b m' h
  cases h
  exact ⟨List.suffix_refl _, fun _ => rfl⟩

theorem quiet_throw {α : Type} {c' : M α} (e : Stop) : Quiet pf (throw e) c' := by
  intro m b m' h; cases h

theorem quiet_act {α : Type} {x : Act α} (h : Grows x) : Quiet pf (act x) (act x) := by
  intro m a m' hx
  refine ⟨?_, fun _ => hx⟩
  unfold act at hx
  cases hv : x m with
  | error e => rw [hv] at hx; cases hx
  | ok r => rw [hv] at hx; cases hx; exact h.prop hv

theorem quiet_bind {α β : Type} {c c' : M α} {d d' : α → M β} (h : Quiet pf c c') (hd : ∀ a, Quiet pf (d a) (d' a)) :
    Quiet pf (c >>= d) (c' >>= d') := by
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
    obtain ⟨e1, e2⟩ := he.split h1 h3
    rw [h2 e1]
    exact h4 e2

/-- A volatile read of a register is an event of a device (§5.1.2.3p6). -/
theorem volatileLoad_dev {ctx : Ctx Stmt} {k : IntKind} {p : Pointer} {m m' m1 : Mem} {v : Value} {s a : Nat}
    (hx : volatileLoad ctx k p m = .ok (v, m')) (hs : sizeAlignOf ctx (.int k) m = .ok ((s, a), m1))
    (hd : isDeviceAccess ctx p s = true) : ¬ NoDev ctx.platform m m' := by
  intro hn
  have hm : m1 = m := by
    unfold sizeAlignOf at hs
    cases hz : sizeAlign ctx.dm ctx.tenv (.int k) with
    | none => rw [hz] at hs; cases hs
    | some r => rw [hz] at hs; cases hs; rfl
  subst hm
  have hin : inDevice ctx.platform p.addr s = true := by
    unfold isDeviceAccess at hd
    simp only [Bool.and_eq_true] at hd
    exact hd.2
  have hemit : ∀ (x : Int), ((emit (.vread p.addr s x) >>= fun _ => (pure (.int k x) : Act Value)) m1 = .ok (v, m')) → False := by
    intro x h
    cases h
    have := congrArg List.length hn
    simp [deviceEvents, hin] at this
  unfold volatileLoad at hx
  simp only [bind, StateT.bind, Except.bind, hs, hd, ite_true] at hx
  by_cases ha : a ≠ 0 ∧ p.addr % a ≠ 0
  · rw [ite_eq_left ha] at hx
    cases hx
  · rw [ite_eq_right ha] at hx
    by_cases hk : k = IntKind.bool
    · by_cases hb : deviceBits ctx.platform m1.events.reverse p.addr s ≤ 1
      · refine hemit (deviceBits ctx.platform m1.events.reverse p.addr s) ?_
        rw [← hx]
        simp only [hk, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, bind,
          Except.bind, hb, ite_true]
      · simp only [hk, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, bind,
          Except.bind, hb, ite_true, ite_false] at hx
        cases hx
    · refine hemit (ctx.dm.convert k (deviceBits ctx.platform m1.events.reverse p.addr s)) ?_
      rw [← hx]
      simp only [hk, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, bind,
        Except.bind, ite_false]

/-- A volatile read of an integer without an event of a device is one of an object in memory (§6.7.3p7), and does not ask the devices. -/
theorem quiet_volatileLoad {ctx : Ctx Stmt} {I : List Event → Nat → Nat → Int} {k : IntKind} {p : Pointer} :
    Quiet ctx.platform (act (volatileLoad ctx k p)) (act (volatileLoad (ctx.withInput I) k p)) := by
  intro m v m' hx
  have hg := (quiet_act (pf := ctx.platform) (grows_volatileRead ctx (.int k) p)) m v m' hx
  refine ⟨hg.1, fun hn => ?_⟩
  have hv : volatileLoad ctx k p m = .ok (v, m') := by
    unfold act at hx
    cases h : volatileLoad ctx k p m with
    | error e => rw [h] at hx; cases hx
    | ok r => rw [h] at hx; cases hx; rfl
  suffices h : volatileLoad (ctx.withInput I) k p m = volatileLoad ctx k p m by
    unfold act; rw [h, hv]
  cases hs : sizeAlignOf ctx (.int k) m with
  | error e =>
    have hs' : sizeAlignOf (ctx.withInput I) (.int k) m = .error e := hs
    unfold volatileLoad
    simp only [bind, StateT.bind, Except.bind, hs, hs']
  | ok r =>
    obtain ⟨⟨s, a⟩, m1⟩ := r
    have hs' : sizeAlignOf (ctx.withInput I) (.int k) m = .ok ((s, a), m1) := hs
    have hd : isDeviceAccess ctx p s = false := by
      cases hd : isDeviceAccess ctx p s with
      | false => rfl
      | true => exact absurd hn (volatileLoad_dev hv hs hd)
    have hd' : isDeviceAccess (ctx.withInput I) p s = false := hd
    unfold volatileLoad
    simp only [bind, StateT.bind, Except.bind, hs, hs', hd, hd', Bool.false_eq_true, ite_false]
    rfl

theorem quiet_vload {ctx : Ctx Stmt} {I : List Event → Nat → Nat → Int} {t : CType} {p : Pointer} :
    Quiet ctx.platform (act (volatileRead ctx t p)) (act (volatileRead (ctx.withInput I) t p)) := by
  cases t with
  | int k => exact quiet_volatileLoad
  | pointer q u => exact quiet_act (grows_volatileRead ctx (.pointer q u) p)
  | _ => exact quiet_act (grows_stuck _)

variable (ctx : Ctx Stmt) (I : List Event → Nat → Nat → Int)

structure QuietAll (fuel : Nat) : Prop where
  lv : ∀ env e, Quiet ctx.platform (evalLv ctx env fuel e) (evalLv (ctx.withInput I) env fuel e)
  rv : ∀ env e, Quiet ctx.platform (evalRv ctx env fuel e) (evalRv (ctx.withInput I) env fuel e)
  args : ∀ env es, Quiet ctx.platform (evalArgs ctx env fuel es) (evalArgs (ctx.withInput I) env fuel es)
  call : ∀ fty fv vs, Quiet ctx.platform (callFun ctx fuel fty fv vs) (callFun (ctx.withInput I) fuel fty fv vs)
  stmt : ∀ env s tgt, Quiet ctx.platform (execStmt ctx env fuel s tgt) (execStmt (ctx.withInput I) env fuel s tgt)

variable {ctx I}

theorem quiet_switchTarget {b : Stmt} {v : Value} :
    Quiet ctx.platform (act (switchTarget ctx.dm b v)) (act (switchTarget (ctx.withInput I).dm b v)) :=
  quiet_act (grows_switchTarget ctx.dm b v)
theorem quiet_lookupVar {x0 x1} : Quiet ctx.platform (act (lookupVar ctx x0 x1)) (act (lookupVar (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_lookupVar ctx x0 x1)
theorem quiet_memberPtr {x0 x1 x2 x3} : Quiet ctx.platform (act (memberPtr ctx x0 x1 x2 x3)) (act (memberPtr (ctx.withInput I) x0 x1 x2 x3)) :=
  quiet_act (grows_memberPtr ctx x0 x1 x2 x3)
theorem quiet_constVal {x0 x1} : Quiet ctx.platform (act (constVal ctx x0 x1)) (act (constVal (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_constVal ctx x0 x1)
theorem quiet_loadVal {x0 x1} : Quiet ctx.platform (act (loadVal ctx x0 x1)) (act (loadVal (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_loadVal ctx x0 x1)
theorem quiet_funcVal {x0} : Quiet ctx.platform (act (funcVal ctx x0)) (act (funcVal (ctx.withInput I) x0)) :=
  quiet_act (grows_funcVal ctx x0)
theorem quiet_unopVal {x0 x1 x2} : Quiet ctx.platform (act (unopVal ctx x0 x1 x2)) (act (unopVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_unopVal ctx x0 x1 x2)
theorem quiet_binopVal {x0 x1 x2 x3} : Quiet ctx.platform (act (binopVal ctx x0 x1 x2 x3)) (act (binopVal (ctx.withInput I) x0 x1 x2 x3)) :=
  quiet_act (grows_binopVal ctx x0 x1 x2 x3)
theorem quiet_ptrAddVal {x0 x1 x2} : Quiet ctx.platform (act (ptrAddVal ctx x0 x1 x2)) (act (ptrAddVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_ptrAddVal ctx x0 x1 x2)
theorem quiet_ptrDiffVal {x0 x1 x2} : Quiet ctx.platform (act (ptrDiffVal ctx x0 x1 x2)) (act (ptrDiffVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_ptrDiffVal ctx x0 x1 x2)
theorem quiet_castVal {x0 x1} : Quiet ctx.platform (act (castVal ctx x0 x1)) (act (castVal (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_castVal ctx x0 x1)
theorem quiet_assignVal {x0 x1 x2} : Quiet ctx.platform (act (assignVal ctx x0 x1 x2)) (act (assignVal (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_assignVal ctx x0 x1 x2)
theorem quiet_loadInt {x0 x1} : Quiet ctx.platform (act (loadInt ctx x0 x1)) (act (loadInt (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_loadInt ctx x0 x1)
theorem quiet_loadPtr {x0 x1} : Quiet ctx.platform (act (loadPtr ctx x0 x1)) (act (loadPtr (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_loadPtr ctx x0 x1)
theorem quiet_assignOpVal {x0 x1 x2 x3 x4 x5 x6} : Quiet ctx.platform (act (assignOpVal ctx x0 x1 x2 x3 x4 x5 x6)) (act (assignOpVal (ctx.withInput I) x0 x1 x2 x3 x4 x5 x6)) :=
  quiet_act (grows_assignOpVal ctx x0 x1 x2 x3 x4 x5 x6)
theorem quiet_ptrAssignAddVal {x0 x1 x2 x3 x4} : Quiet ctx.platform (act (ptrAssignAddVal ctx x0 x1 x2 x3 x4)) (act (ptrAssignAddVal (ctx.withInput I) x0 x1 x2 x3 x4)) :=
  quiet_act (grows_ptrAssignAddVal ctx x0 x1 x2 x3 x4)
theorem quiet_volatileWrite {x0 x1 x2} : Quiet ctx.platform (act (volatileWrite ctx x0 x1 x2)) (act (volatileWrite (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_volatileWrite ctx x0 x1 x2)
theorem quiet_enterFun {x0 x1 x2} : Quiet ctx.platform (act (enterFun ctx x0 x1 x2)) (act (enterFun (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_enterFun ctx x0 x1 x2)
theorem quiet_leaveFun {x0 x1 x2} : Quiet ctx.platform (act (leaveFun ctx x0 x1 x2)) (act (leaveFun (ctx.withInput I) x0 x1 x2)) :=
  quiet_act (grows_leaveFun ctx x0 x1 x2)
theorem quiet_allocObjects {x0 x1} : Quiet ctx.platform (act (allocObjects ctx x0 x1)) (act (allocObjects (ctx.withInput I) x0 x1)) :=
  quiet_act (grows_allocObjects ctx x0 x1)
theorem quiet_uninitVar {x0 x1 x2} : Quiet ctx.platform (act (uninitVar ctx x0 x1 x2)) (act (uninitVar (ctx.withInput I) x0 x1 x2)) :=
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
    Quiet ctx.platform (evalLv ctx env (fuel + 1) e) (evalLv (ctx.withInput I) env (fuel + 1) e) := by
  rw [evalLv.eq_def, evalLv.eq_def]
  dsimp only
  quiet

theorem quietAll_rv {fuel : Nat} (ih : QuietAll ctx I fuel) (env : Env) (e : Expr) :
    Quiet ctx.platform (evalRv ctx env (fuel + 1) e) (evalRv (ctx.withInput I) env (fuel + 1) e) := by
  rw [evalRv.eq_def, evalRv.eq_def]
  dsimp only
  quiet

theorem quietAll_args {fuel : Nat} (ih : QuietAll ctx I fuel) (env : Env) (es : List Expr) :
    Quiet ctx.platform (evalArgs ctx env (fuel + 1) es) (evalArgs (ctx.withInput I) env (fuel + 1) es) := by
  rw [evalArgs.eq_def, evalArgs.eq_def]
  dsimp only
  quiet

theorem quietAll_call {fuel : Nat} (ih : QuietAll ctx I fuel) (fty : CType) (fv : Value) (vs : List Value) :
    Quiet ctx.platform (callFun ctx (fuel + 1) fty fv vs) (callFun (ctx.withInput I) (fuel + 1) fty fv vs) := by
  rw [callFun.eq_def, callFun.eq_def]
  dsimp only
  quiet

theorem quietAll_stmt {fuel : Nat} (ih : QuietAll ctx I fuel) (env : Env) (st : Stmt) (tgt : Option Label) :
    Quiet ctx.platform (execStmt ctx env (fuel + 1) st tgt) (execStmt (ctx.withInput I) env (fuel + 1) st tgt) := by
  rw [execStmt.eq_def, execStmt.eq_def]
  dsimp only
  quiet

theorem quietAll : ∀ fuel, QuietAll ctx I fuel
  | 0 => quietAll_zero
  | fuel + 1 =>
    have ih := quietAll fuel
    ⟨quietAll_lv ih, quietAll_rv ih, quietAll_args ih, quietAll_call ih, quietAll_stmt ih⟩

/-- **A call that returns without an access to a device** (`NoDev`) returns the same,
with the same memory, whatever the devices answer. -/
theorem callFun_input (I : List Event → Nat → Nat → Int) {fuel : Nat} {fty : CType} {fv : Value} {vs : List Value}
    {m m' : Mem} {v : Value} (h : callFun ctx fuel fty fv vs m = .ok (v, m')) (he : NoDev ctx.platform m m') :
    callFun (ctx.withInput I) fuel fty fv vs m = .ok (v, m') :=
  ((quietAll fuel).call fty fv vs m v m' h).2 he

end safecc.C.Interp
