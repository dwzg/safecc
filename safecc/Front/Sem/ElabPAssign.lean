-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.PAssign
import safecc.Front.Sem.ElabPtr
import safecc.Front.Sem.ElabAssign

/-!
# The elaborator on assignment through an lvalue

The theorem (`elab_pasg`): for an assignment of the fragment of
`safecc.Front.Sem.PAssign`, where the surface semantics gives a value and
a memory, the core expression the elaborator gives evaluates, in the
core interpreter, to that value and that memory. As `elab_ptr`, it is a
refinement, for the elaborator without the checks of the safe profile,
in memories whose objects are no larger than the largest value of
`ptrdiff_t`.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- The core expression `ce` evaluates, with enough fuel, in every small
memory where `r` gives a value and a memory, to that value of type `t`
and that memory. -/
def MEv (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (t : CType)
    (r : Mem → Except UB (SV × Mem)) : Prop :=
  ∃ N, ∀ f, N ≤ f → ∀ m, Small dm ctx m → ∀ v m', r m = .ok (v, m') →
    Fits dm t v ∧ evalRv ctx env f ce m = .ok (toVal t v, m')

/-- The core stores the value of an object of integer type (`writeSV`). -/
theorem storeVal_sv (hc : ctx.dm = dm) {k : IntKind} {m m' : Mem} {p : Pointer} {v : SV}
    (hv : Fits dm (.int k) v) (h : writeSV dm m k p v = .ok m') :
    storeVal ctx (.int k) p (toVal (.int k) v) m = .ok ((), m') := by
  cases v with
  | int x =>
    have h : m.storeBytes p (Mem.encodeInt (dm.sizeOf k) (dm.convert k x)) (dm.sizeOf k) = .ok m' := h
    ev_simp [storeVal, toVal_int, Interp.sizeAlignOf, sizeAlign, hc, h, set, StateT.set, MonadStateOf.set]
  | byte x t =>
    have h : m.storeBytes p [Mem.tagByte x t] (dm.sizeOf k) = .ok m' := h
    ev_simp [storeVal, toVal, Interp.sizeAlignOf, sizeAlign, hc, h, hv.1, set, StateT.set, MonadStateOf.set]
  | _ => cases hv

/-- And an assignment gives what the object then holds (§6.5.16p3). -/
theorem assignVal_sv (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {m m' : Mem} {p : Pointer} {v w : SV}
    (hv : Fits dm (.int k) v) (h : writeSV dm m k p v = .ok m') (hw : readSV dm m' k p = .ok w) :
    Fits dm (.int k) w ∧ assignVal ctx (.int k) p (toVal (.int k) v) m = .ok (toVal (.int k) w, m') := by
  obtain ⟨h1, h2⟩ := loadVal_sv (ctx := ctx) hs hc hw
  refine ⟨h1, ?_⟩
  unfold assignVal
  simp only [bind, StateT.bind, Except.bind, storeVal_sv (ctx := ctx) hc hv h, h2]

/-- A compound assignment to an object of integer type (§6.5.16.2p3), given
its old value: the core's new value and memory, or its old value. -/
theorem assignOpVal_sv (hs : Sane dm) (hc : ctx.dm = dm) {lk ck kr : IntKind} {op : DataModel.ArithOp} {post : Bool}
    {m m' : Mem} {p : Pointer} {old n : SV} {x res : Int} (hck : ck.isChar = false) (hk : op.isShift = false → kr = ck)
    (ho : Fits dm (.int lk) old) (hn : old.num = .ok n) (hr : dm.arith op ck (dm.convert ck old.toInt) x = .ok res)
    (hw : writeInt dm m lk p (dm.convert lk res) = .ok m') :
    Fits dm (.int lk) (if post then old else .int (dm.convert lk res)) ∧
      assignOpVal ctx lk op ck post p (toVal (.int lk) old) (.int kr x) m =
        .ok (toVal (.int lk) (if post then old else .int (dm.convert lk res)), m') := by
  obtain ⟨y, -, hy, -, hnum, -⟩ := ho.num hn
  rw [hy] at hr
  refine ⟨by cases post <;> first | exact ho | exact dm.convert_inRange _ _ (hs.width lk), ?_⟩
  have hl : opLeft dm ck (toVal (.int lk) old) m = .ok (dm.convert ck y, m) := by
    refine Compiler.Kit.opLeft_of ?_ m
    revert hnum
    cases toVal (.int lk) old with
    | int k z => intro h; cases h; rfl
    | byte k z t =>
      cases t with
      | prov i => intro h; cases h; simp only [opLeft?, hck, Bool.false_eq_true, ite_false]
      | indet => nofun
    | _ => nofun
  have hst : storeVal ctx (.int lk) p (.int lk (dm.convert lk res)) m = .ok ((), m') :=
    storeVal_sv (v := .int (dm.convert lk res)) hc (dm.convert_inRange _ _ (hs.width lk))
      (by show writeInt dm m lk p (dm.convert lk (dm.convert lk res)) = _; rw [convert_convert hs]; exact hw)
  have hrhs : (if op.isShift then asPromInt (.int kr x) else asIntOf ck (.int kr x) : Act Int) m = .ok (x, m) := by
    cases hsh : op.isShift
    · rw [hk hsh]; simp only [Bool.false_eq_true, ite_false, asIntOf, ite_true]; rfl
    · rfl
  unfold assignOpVal
  simp only [bind, StateT.bind, Except.bind, hc, hl, hrhs, hr, liftUB, pure, StateT.pure, Except.pure, hst]
  cases post <;> rfl

theorem MEv.assign_int (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except UB SV} (h1 : LEv dm ctx env ce1 r1)
    (h2 : REv dm ctx env ce2 (.int k) r2) :
    MEv dm ctx env (.assign (.int k) ce1 ce2) (.int k) (fun m => do
      let p ← r1 m
      let v ← r2 m
      let m' ← pstore dm σ m (.int k) p.toPtr v
      let w ← lconv dm σ m' (some (.lv (.int k) {})) p
      pure (w, m')) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨N1 + N2 + 1, fun f hf m hm w m' hr => ?_⟩
  obtain ⟨p, hp, hr⟩ := mbind_ok.1 hr
  obtain ⟨v, hv, hr⟩ := mbind_ok.1 hr
  obtain ⟨m1, hm1, hr⟩ := mbind_ok.1 hr
  obtain ⟨w1, hw1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨q, rfl, hq⟩ := hN1 (f - 1) (by omega) m hm p hp
  obtain ⟨hfv, hv'⟩ := hN2 (f - 1) (by omega) m hm v hv
  obtain ⟨h1, h2⟩ := assignVal_sv (ctx := ctx) hs hc hfv hm1 ((lconv_int hw1).1 rfl)
  refine ⟨h1, ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [Nat.add_sub_cancel] at hq hv'
  simp only [bind, StateT.bind, Except.bind, hq, hv', act]
  rw [show (SV.ptr q).toPtr = q from rfl] at h2
  rw [h2]

theorem MEv.assign_ptr (hc : ctx.dm = dm) {q : Quals} {t : CType} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except UB SV} (h1 : LEv dm ctx env ce1 r1)
    (h2 : REv dm ctx env ce2 (.pointer q t) r2) :
    MEv dm ctx env (.assign (.pointer q t) ce1 ce2) (.pointer q t) (fun m => do
      let p ← r1 m
      let v ← r2 m
      let m' ← pstore dm σ m (.pointer q t) p.toPtr v
      let w ← lconv dm σ m' (some (.lv (.pointer q t) {})) p
      pure (w, m')) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨N1 + N2 + 1, fun f hf m hm w m' hr => ?_⟩
  obtain ⟨p, hp, hr⟩ := mbind_ok.1 hr
  obtain ⟨v, hv, hr⟩ := mbind_ok.1 hr
  obtain ⟨m1, hm1, hr⟩ := mbind_ok.1 hr
  obtain ⟨w1, hw1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨a, rfl, hq⟩ := hN1 (f - 1) (by omega) m hm p hp
  obtain ⟨hfv, hv'⟩ := hN2 (f - 1) (by omega) m hm v hv
  obtain ⟨b, rfl⟩ := hfv.ptr
  simp only [lconv, SV.toPtr] at hw1
  cases hx : readPtr dm m1 a with
  | error u => simp [hx, Functor.map, Except.map] at hw1
  | ok y =>
    simp only [hx, Functor.map, Except.map, Except.ok.injEq] at hw1
    subst hw1
    refine ⟨trivial, ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [evalRv]
    simp only [Nat.add_sub_cancel] at hq hv'
    simp only [pstore, SV.toPtr] at hm1
    unfold readPtr at hx
    cases h3 : m1.loadBytes a dm.sizeofPointer dm.sizeofPointer with
    | error u => simp [h3, bind, Except.bind] at hx
    | ok bs =>
      simp only [h3, bind, Except.bind] at hx
      ev_simp [hq, hv', toVal, SV.toPtr, assignVal, storeVal, loadVal, Interp.sizeAlignOf,
        sizeAlign, hc, hm1, h3, hx, set, StateT.set, MonadStateOf.set]

theorem MEv.assign_agg (hc : ctx.dm = dm) {k : CompositeKind} {tag : String} {n a : Nat}
    (hsz : sizeAlign dm σ.tags (.composite k tag) = some (n, a)) (hte : TExt σ.tags ctx.tenv)
    {ce1 ce2 : Expr} {r1 r2 : Mem → Except UB SV} (h1 : LEv dm ctx env ce1 r1)
    (h2 : REv dm ctx env ce2 (.composite k tag) r2) :
    MEv dm ctx env (.assign (.composite k tag) ce1 ce2) (.composite k tag) (fun m => do
      let p ← r1 m
      let v ← r2 m
      let m' ← pstore dm σ m (.composite k tag) p.toPtr v
      let w ← lconv dm σ m' (some (.lv (.composite k tag) {})) p
      pure (w, m')) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨N1 + N2 + 1, fun f hf m hm w m' hr => ?_⟩
  obtain ⟨p, hp, hr⟩ := mbind_ok.1 hr
  obtain ⟨v, hv, hr⟩ := mbind_ok.1 hr
  obtain ⟨m1, hm1, hr⟩ := mbind_ok.1 hr
  obtain ⟨w1, hw1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨q, rfl, hq⟩ := hN1 (f - 1) (by omega) m hm p hp
  obtain ⟨hfv, hv'⟩ := hN2 (f - 1) (by omega) m hm v hv
  cases v with
  | int _ | ptr _ | flt _ _ | byte _ _ => cases hfv
  | agg bs =>
  simp only [pstore, hsz, SV.toPtr] at hm1
  split at hm1
  · rename_i hlen
    simp only [lconv, hsz, SV.toPtr] at hw1
    cases hx : m1.loadBytes q n a with
    | error u => simp [hx, Functor.map, Except.map] at hw1
    | ok bs' =>
      simp only [hx, Functor.map, Except.map, Except.ok.injEq] at hw1
      subst hw1
      refine ⟨trivial, ?_⟩
      have hsz' : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, a) := by
        rw [hc]; exact sizeAlign_ext hte _ hsz
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [evalRv]
      simp only [Nat.add_sub_cancel] at hq hv'
      ev_simp [hq, hv', toVal, assignVal, storeVal, loadVal, Interp.sizeAlignOf, hsz', hlen, hm1,
        hx, set, StateT.set, MonadStateOf.set]
  · cases hm1

theorem MEv.assignOp (hs : Sane dm) (hc : ctx.dm = dm) {lk ck kr : IntKind}
    {op : DataModel.ArithOp} {post : Bool} {ce1 ce2 : Expr} {r1 r2 : Mem → Except UB SV}
    (h1 : LEv dm ctx env ce1 r1) (h2 : REv dm ctx env ce2 (.int kr) r2)
    (hk : op.isShift = false → kr = ck) (hck : ck.isChar = false := by nchar)
    (hkr : kr.isChar = false := by nchar) :
    MEv dm ctx env (.assignOp lk op ck post ce1 ce2) (.int lk) (fun m => do
      let p ← r1 m
      let v ← r2 m
      let old ← readSV dm m lk p.toPtr
      let _ ← old.num
      let res ← dm.arith op ck (dm.convert ck old.toInt) v.toInt
      let m' ← writeInt dm m lk p.toPtr (dm.convert lk res)
      pure (if post then old else .int (dm.convert lk res), m')) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨N1 + N2 + 1, fun f hf m hm w m' hr => ?_⟩
  obtain ⟨p, hp, hr⟩ := mbind_ok.1 hr
  obtain ⟨v, hv, hr⟩ := mbind_ok.1 hr
  obtain ⟨old, hold, hr⟩ := mbind_ok.1 hr
  obtain ⟨n, hn, hr⟩ := mbind_ok.1 hr
  obtain ⟨res, hres, hr⟩ := mbind_ok.1 hr
  obtain ⟨m1, hm1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨q, rfl, hq⟩ := hN1 (f - 1) (by omega) m hm p hp
  obtain ⟨hfv, hv'⟩ := hN2 (f - 1) (by omega) m hm v hv
  obtain ⟨x, rfl, hx⟩ := hfv.int hkr
  obtain ⟨h1, h2⟩ := loadVal_sv (ctx := ctx) hs hc hold
  obtain ⟨h3, h4⟩ := assignOpVal_sv (ctx := ctx) (post := post) hs hc hck hk h1 hn hres hm1
  refine ⟨h3, ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [Nat.add_sub_cancel] at hq hv'
  rw [show (SV.ptr q).toPtr = q from rfl] at h2 h4
  simp only [bind, StateT.bind, Except.bind, hq, hv', act, h2, toVal_int]
  rw [show Value.int kr x = .int kr (SV.int x).toInt from rfl, h4]

theorem MEv.ptrAssignAdd (hc : ctx.dm = dm) {q : Quals} {t : CType} {k : IntKind} {a : Nat}
    {post : Bool} (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a))
    {ce1 ce2 : Expr} {r1 r2 : Mem → Except UB SV} (h1 : LEv dm ctx env ce1 r1)
    (h2 : REv dm ctx env ce2 (.int k) r2) :
    MEv dm ctx env (.ptrAssignAdd t post ce1 ce2) (.pointer q t) (fun m => do
      let p ← r1 m
      pupdate dm σ m q t p.toPtr post fun m => SV.toInt <$> numR r2 m) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨N1 + N2 + 1, fun f hf m hm w m' hr => ?_⟩
  obtain ⟨p, hp, hr⟩ := mbind_ok.1 hr
  simp only [pupdate] at hr
  obtain ⟨x, hx, hr⟩ := mbind_ok.1 hr
  obtain ⟨old, hold, hr⟩ := mbind_ok.1 hr
  obtain ⟨new, hnew, hr⟩ := mbind_ok.1 hr
  obtain ⟨m1, hm1, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨b, rfl, hq⟩ := hN1 (f - 1) (by omega) m hm p hp
  cases hv : numR r2 m with
  | error u => simp [hv, Functor.map, Except.map] at hx
  | ok v =>
  simp only [hv, Functor.map, Except.map, Except.ok.injEq] at hx
  subst hx
  obtain ⟨u, hu, hv⟩ := bind_ok.1 hv
  obtain ⟨hfv, hv'⟩ := hN2 (f - 1) (by omega) m hm u hu
  obtain ⟨y, rfl, -, -, hy, -⟩ := hfv.num hv
  refine ⟨trivial, ?_⟩
  have hsz' : sizeAlign dm ctx.tenv t = some (szOf dm σ.tags t, a) := by rw [hc] at hsz; exact hsz
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [Nat.add_sub_cancel] at hq hv'
  simp only [SV.toPtr] at hold hm1
  simp only [SV.toInt_int] at hnew
  simp only [pstore, SV.toPtr] at hm1
  unfold readPtr at hold
  cases h3 : m.loadBytes b dm.sizeofPointer dm.sizeofPointer with
  | error u => simp [h3, bind, Except.bind] at hold
  | ok bs =>
    simp only [h3, bind, Except.bind] at hold
    ev_simp [hq, hv', toVal_ptr, SV.toInt_int, SV.toPtr, Interp.loadPtr, Interp.loadVal,
      Interp.sizeAlignOf, sizeAlign, hc, h3, hold, Compiler.Kit.asInt_num hy, Interp.asPtr,
      Interp.ptrAssignAddVal, hsz', hnew, Interp.storeVal, hm1, set, StateT.set, MonadStateOf.set]

theorem MEv.mono {ce : Expr} {t : CType} {r r' : Mem → Except UB (SV × Mem)}
    (h : MEv dm ctx env ce t r)
    (hr : ∀ m, Small dm ctx m → ∀ x, r' m = .ok x → r m = .ok x) : MEv dm ctx env ce t r' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf m hm v m' hv => hN f hf m hm v m' (hr m hm _ hv)⟩

theorem MEv.ptrAssignSub (hs : PSane dm) (hc : ctx.dm = dm) {q : Quals} {t : CType}
    {k : IntKind} {a : Nat} {post : Bool}
    (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a)) (hpos : 0 < szOf dm σ.tags t)
    {ce1 : Expr} {v2 : EV} {r1 r2 : Mem → Except UB SV} (ht : v2.t = .int k)
    (h1 : LEv dm ctx env ce1 r1) (h2 : REv dm ctx env v2.e (.int k) r2) :
    MEv dm ctx env (.ptrAssignAdd t post ce1 (.unop .neg (pdKind dm) (Elab.toKind (pdKind dm) v2)))
      (.pointer q t) (fun m => do
        let p ← r1 m
        pupdate dm σ m q t p.toPtr post fun m => (fun x => -x) <$> SV.toInt <$> numR r2 m) := by
  refine (MEv.ptrAssignAdd (q := q) (post := post) hc hsz h1
    (REv.neg hs.sane hc (REv.toKind hs.sane hc ht h2))).mono fun m hm x hx => ?_
  obtain ⟨p, hp, hx⟩ := mbind_ok.1 hx
  simp only [pupdate] at hx
  obtain ⟨n, hn, hx⟩ := mbind_ok.1 hx
  obtain ⟨old, hold, hx⟩ := mbind_ok.1 hx
  obtain ⟨new, hnew, hx⟩ := mbind_ok.1 hx
  cases hv : numR r2 m with
  | error u => simp [hv, Functor.map, Except.map] at hn
  | ok w =>
  simp only [hv, Functor.map, Except.map, Except.ok.injEq] at hn
  subst hn
  obtain ⟨b1, b2⟩ := move_bound hs hm hpos hnew
  have hsg := hs.signed
  have hw := hs.sane.width (pdKind dm)
  have hr : dm.inRange (pdKind dm) w.toInt := by
    unfold DataModel.inRange DataModel.minValue DataModel.maxValue
    unfold DataModel.maxValue at b1 b2
    simp only [hsg, ite_true] at b1 b2 ⊢
    omega
  have hr' : dm.inRange (pdKind dm) (-w.toInt) := by
    unfold DataModel.inRange DataModel.minValue DataModel.maxValue
    unfold DataModel.maxValue at b1 b2
    simp only [hsg, ite_true] at b1 b2 ⊢
    omega
  have hng : dm.neg (pdKind dm) w.toInt = .ok (-w.toInt) := by
    simp [DataModel.neg, DataModel.wrapOrOverflow, hsg, hr']
  have hx' : numR (fun m => ((numR r2 m).bind fun w => (.ok (.int (dm.convert (pdKind dm) w.toInt)) : Except UB SV)).bind
      fun w => (dm.neg (pdKind dm) w.toInt).map .int) m = .ok (.int (-w.toInt)) := by
    show (((numR r2 m).bind _).bind _).bind SV.num = _
    rw [hv]
    simp only [Except.bind, dm.convert_of_inRange _ _ hw hr, SV.toInt_int, hng, Except.map]
    rfl
  refine mbind_ok.2 ⟨p, hp, ?_⟩
  unfold pupdate
  refine mbind_ok.2 ⟨-w.toInt, ?_, mbind_ok.2 ⟨old, hold, hx⟩⟩
  show SV.toInt <$> numR _ m = _
  rw [hx']; rfl

/-- The checks of a modifiable lvalue (§6.5.16p2) leave the elaborator's
state as it is. -/
theorem requireModifiable_st {v : EV} {s s' : Elab.St} {u : Unit}
    (h : requireModifiable v s = .ok (u, s')) : s' = s := by
  unfold requireModifiable at h
  simp only [bind, pure, isComplete, hasConstMember, get, getThe, MonadStateOf.get] at h
  split at h
  · exact absurd h err_bind_ok
  split at h
  · exact absurd h err_bind_ok
  revert h
  generalize v.t = T
  intro h
  cases T
  case array => exact absurd h err_bind_ok
  all_goals
    simp only [StateT.bind, StateT.get, StateT.pure, bind, pure, Except.bind, Except.pure] at h
    split at h
    · exact absurd h err_bind_ok
    simp only [StateT.bind, StateT.get, StateT.pure, bind, pure, Except.bind, Except.pure] at h
    split at h
    · exact absurd h err_ok
    · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm

theorem requireModifiableE_st {e : Ast.Expr} {v : EV} {s s' : Elab.St} {u : Unit}
    (h : requireModifiableE e v s = .ok (u, s')) : s' = s := by
  unfold requireModifiableE at h
  split at h
  · cases h; rfl
  · exact requireModifiable_st h

theorem assignOpEV_int' {step : LvWay} {bway : LvWay} {pn : String} {op : DataModel.ArithOp} {post : Bool} {l r v0 : EV} {s s1 : Elab.St}
    {lk rk : IntKind} (ht : l.t = .int lk) (hb : l.bits = none) (hv : l.volatile = false)
    (hr : r.t = .int rk) (h : assignOpEV op post l r step bway pn s = .ok (v0, s1)) :
    s1 = s ∧ v0 = if op.isShift then
        { e := .assignOp lk op (s.dm.promote lk) post l.e (Elab.toKind (s.dm.promote rk) r),
          t := .int lk }
      else
        { e := .assignOp lk op (s.dm.commonKind lk rk) post l.e
            (Elab.toKind (s.dm.commonKind lk rk) r), t := .int lk } := by
  unfold assignOpEV at h
  simp only [bind, StateT.bind, Except.bind] at h
  cases hR : requireModifiable l s with
  | error e => rw [hR] at h; cases h
  | ok us =>
    obtain ⟨u, s2⟩ := us
    have := requireModifiable_st hR
    subst this
    rw [hR] at h
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, ht, hr, isFloat,
      isInt, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb, hv,
      Option.isSome_none] at h
    cases hs : op.isShift <;>
      simp [hs, StateT.bind, Except.bind, kindOf_int hr, StateT.pure, pure, Except.pure, bind] at h <;>
      exact ⟨h.2.symm, h.1.symm⟩

theorem assignOpEV_ptr {step : LvWay} {bway : LvWay} {pn : String} (hs : PSane dm) {op : DataModel.ArithOp} {post : Bool} {l r v0 : EV}
    {s s1 : Elab.St} {q : Quals} {t : CType} {rk : IntKind} (ha : PAgrees dm σ s ctx env)
    (ht : l.t = .pointer q t) (hot : objTy σ.tags t = true) (hv : l.volatile = false)
    (hr : r.t = .int rk) (hop : op = .add ∨ op = .sub)
    (h : assignOpEV op post l r step bway pn s = .ok (v0, s1)) :
    s1 = s ∧ v0 = { e := .ptrAssignAdd t post l.e (if op = .sub then
        .unop .neg (pdKind dm) (Elab.toKind (pdKind dm) r) else r.e), t := l.t } := by
  unfold assignOpEV at h
  simp only [bind, StateT.bind, Except.bind] at h
  cases hR : requireModifiable l s with
  | error e => rw [hR] at h; cases h
  | ok us =>
    obtain ⟨u, s2⟩ := us
    have := requireModifiable_st hR
    subst this
    rw [hR] at h
    have hne : (op != .add && op != .sub) = false := by rcases hop with rfl | rfl <;> rfl
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, ht, hr, isFloat,
      isInt, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hne, hv,
      objTy_isComplete hs hot s2 ha, StateT.bind
      ] at h
    rcases hop with rfl | rfl <;>
      simp [bind, Except.bind, kindOf_int hr, StateT.bind, StateT.pure, pure, Except.pure] at h <;>
      exact ⟨h.2.symm, by rw [← h.1]; simp [ha.dm, pdKind_eq, ht]⟩

theorem elab_pasg (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {n : Nat} {s s' : Elab.St}
    {t : CType} {v : EV} (ha : PAgrees dm σ s ctx env) (ht : asgTy dm σ e = some t)
    (he : elabExpr n e s = .ok (v, s')) :
    v.t = t ∧ MEv dm ctx env v.e t (fun m => asg dm σ m e) := by
  cases n with
  | zero => exact absurd he elabExpr_zero
  | succ n =>
  cases e
  case assign op l r =>
    by_cases hop : op = "="
    · subst hop
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨u2, s2⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨⟨x5, s5⟩, h5, he⟩ := bind_ok.1 he
      dsimp only at h2 h3 h4 h5 he
      have e2 := requireModifiableE_st h2
      subst e2
      have ht0 := ht
      simp only [asgTy, ↓reduceIte] at ht
      split at ht
      · rename_i k cr hpl hpr
        split at ht
        · rename_i kr hvt
          cases ht
          obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
          have ha1 := ha.keep k1
          obtain ⟨k2, -, -, t2, ev2⟩ := (elab_ptr hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
          rw [hvt] at t2 ev2
          obtain ⟨r2, hr2, t2, ev2⟩ := REv.src (some r) t2 ev2
          rw [← hr2] at h5
          rw [t1] at h5
          simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h5
          obtain ⟨rfl, rfl⟩ := h5
          unfold assignEV at he
          simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨t1, ?_⟩
          rw [t1]
          refine (MEv.assign_int (σ := σ) hs.sane hc ev1 (REv.toKindC hs.sane hc t2 ev2)).mono
            fun m _ x hx => ?_
          simp only [asg, ht0] at hx
          obtain ⟨p, hp, hx⟩ := mbind_ok.1 hx
          obtain ⟨w, hw, hx⟩ := mbind_ok.1 hx
          simp only [hp, hw, bind, Except.bind]
          exact hx
        · cases ht
      · rename_i q t' cr hpl hpr
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hvt, rfl⟩ := ht
        have hw : objTy σ.tags (.pointer q t') = true := (pty_wf l hpl).1
        obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
        have ha1 := ha.keep k1
        have nv := (elab_ptr hs hc r n ha1 hpr h3).rval_nv hs hc ha1 hpr h4
        obtain ⟨k2, -, -, t2, ev2⟩ := (elab_ptr hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
        rw [hvt] at t2 ev2
        rw [t1] at h5
        simp only [convertTo, t2, nv, compatible_ptr hw, Bool.true_or, Bool.not_true,
          Bool.and_not_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
        obtain ⟨rfl, rfl⟩ := h5
        unfold assignEV at he
        simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨t1, ?_⟩
        rw [t1]
        refine (MEv.assign_ptr (σ := σ) hc ev1 ev2).mono fun m _ x hx => ?_
        simp only [asg, ht0] at hx
        exact hx
      · rename_i k tag cr hpl hpr
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨⟨hvt, -⟩, rfl⟩ := ht
        have hw : objTy σ.tags (.composite k tag) = true := (pty_wf l hpl).1
        simp only [objTy, Option.isSome_iff_exists] at hw
        obtain ⟨ci, hci⟩ := hw
        have hsa : sizeAlign dm σ.tags (.composite k tag) = some (ci.size, ci.align) := by
          simp [sizeAlign, hci]
        obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
        have ha1 := ha.keep k1
        obtain ⟨k2, -, -, t2, ev2⟩ := (elab_ptr hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
        rw [hvt] at t2 ev2
        rw [t1] at h5
        simp only [convertTo, t2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
        obtain ⟨rfl, rfl⟩ := h5
        unfold assignEV at he
        simp only [b1, vol1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨t1, ?_⟩
        rw [t1]
        refine (MEv.assign_agg (σ := σ) hc hsa ha.ctenv ev1 ev2).mono fun m _ x hx => ?_
        simp only [asg, ht0] at hx
        exact hx
      · cases ht
    · -- `op=`
      have ht0 := ht
      simp only [asgTy, hop, ↓reduceIte] at ht
      split at ht
      · rename_i aop k cr haop hpl hpr
        split at ht
        · rename_i kr hvt
          cases ht
          rw [elabExpr] at he
          split at he <;> try contradiction
          all_goals (rename_i hx; cases hx)
          all_goals try exact absurd rfl hop
          el_simp at he
          obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
          obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
          obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
          simp only [assignArith_eq, haop] at he
          obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
          have ha1 := ha.keep k1
          obtain ⟨k2, -, -, t2, ev2⟩ := (elab_ptr hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
          rw [hvt] at t2 ev2
          obtain ⟨r2, hr2, t2, ev2⟩ := REv.src (some r) t2 ev2
          rw [← hr2] at he
          obtain ⟨rfl, rfl⟩ := assignOpEV_int' t1 b1 vol1 t2 he
          have hd : s'.dm = dm := (ha1.keep k2).dm
          cases hsh : aop.isShift
          · simp only [Bool.false_eq_true, ↓reduceIte, hd]
            refine ⟨trivial, (MEv.assignOp hs.sane hc ev1 (REv.toKind hs.sane hc t2 ev2 (commonKind_notChar ..))
              (fun _ => rfl) (commonKind_notChar ..) (commonKind_notChar ..)).mono fun m _ x hx => ?_⟩
            simp only [asg, ht0, hop, ↓reduceIte, haop, hpr, Option.map_some, hvt] at hx
            obtain ⟨p, hp, hx⟩ := mbind_ok.1 hx
            obtain ⟨⟨y, m2⟩, hu, hx⟩ := mbind_ok.1 hx
            simp only [update, hsh, Bool.false_eq_true, ↓reduceIte] at hu
            cases hpv : numR (fun m => pval dm σ m r) m with
            | error u => simp [hpv, Functor.map, Except.map, bind, Except.bind] at hu
            | ok z =>
              simp only [hpv, Functor.map, Except.map] at hu
              obtain ⟨w, hw, hu⟩ := mbind_ok.1 hu
              cases hw
              obtain ⟨old, h1', hu⟩ := mbind_ok.1 hu
              obtain ⟨res, hres, hu⟩ := mbind_ok.1 hu
              obtain ⟨m3, hm3, hu⟩ := mbind_ok.1 hu
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hu
              obtain ⟨ov, ho, hn, ht⟩ := readSV_num h1'
              rw [← hx, ← hu.1, ← hu.2]
              simp [hp, ho, hn, ht, hpv, SV.toInt_int, hres, hm3, bind, Except.bind, pure, Except.pure]
          · simp only [↓reduceIte, hd]
            refine ⟨trivial, (MEv.assignOp hs.sane hc ev1 (REv.toKind hs.sane hc t2 ev2 (promote_notChar ..))
              (fun h => by rw [hsh] at h; cases h) (promote_notChar ..) (promote_notChar ..)).mono fun m _ x hx => ?_⟩
            simp only [asg, ht0, hop, ↓reduceIte, haop, hpr, Option.map_some, hvt] at hx
            obtain ⟨p, hp, hx⟩ := mbind_ok.1 hx
            obtain ⟨⟨y, m2⟩, hu, hx⟩ := mbind_ok.1 hx
            simp only [update, hsh, ↓reduceIte] at hu
            cases hpv : numR (fun m => pval dm σ m r) m with
            | error u => simp [hpv, Functor.map, Except.map, bind, Except.bind] at hu
            | ok z =>
              simp only [hpv, Functor.map, Except.map] at hu
              obtain ⟨w, hw, hu⟩ := mbind_ok.1 hu
              cases hw
              obtain ⟨old, h1', hu⟩ := mbind_ok.1 hu
              obtain ⟨res, hres, hu⟩ := mbind_ok.1 hu
              obtain ⟨m3, hm3, hu⟩ := mbind_ok.1 hu
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hu
              obtain ⟨ov, ho, hn, ht⟩ := readSV_num h1'
              rw [← hx, ← hu.1, ← hu.2]
              simp [hp, ho, hn, ht, hpv, SV.toInt_int, hres, hm3, bind, Except.bind, pure, Except.pure]
        · cases ht
      · rename_i aop q t' cr haop hpl hpr
        split at ht
        · rename_i has
          obtain ⟨has, hot⟩ := has
          split at ht
          · rename_i kr hvt
            cases ht
            rw [elabExpr] at he
            split at he <;> try contradiction
            all_goals (rename_i hx; cases hx)
            all_goals try exact absurd rfl hop
            el_simp at he
            obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
            obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
            obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
            simp only [assignArith_eq, haop] at he
            have hw : objTy σ.tags (.pointer q t') = true := (pty_wf l hpl).1
            simp only [objTy, Bool.and_eq_true, Bool.not_eq_true'] at hw
            obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
            have ha1 := ha.keep k1
            obtain ⟨k2, -, -, t2, ev2⟩ := (elab_ptr hs hc r n ha1 hpr h3).rval hs hc ha1 hpr h4
            rw [hvt] at t2 ev2
            obtain ⟨r2, hr2, t2, ev2⟩ := REv.src (some r) t2 ev2
            rw [← hr2] at he
            obtain ⟨rfl, rfl⟩ := assignOpEV_ptr hs (ha1.keep k2) t1 hot vol1 t2 has he
            obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t' hot
            have hsz' : sizeAlign ctx.dm ctx.tenv t' = some (szOf dm σ.tags t', sz) := by
              rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz
            refine ⟨t1, ?_⟩
            rcases has with rfl | rfl
            · simp only [reduceCtorEq, ↓reduceIte]
              refine (MEv.ptrAssignAdd (q := q) hc hsz' ev1 ev2).mono fun m _ x hx => ?_
              simp only [asg, ht0, hop, ↓reduceIte, haop, hpr, Option.map_some, hvt,
                reduceCtorEq] at hx
              simpa only [Bool.false_eq_true, ↓reduceIte, id_map'] using hx
            · simp only [↓reduceIte]
              refine (MEv.ptrAssignSub (q := q) hs hc hsz' hpos t2 ev1 ev2).mono
                fun m _ x hx => ?_
              simp only [asg, ht0, hop, ↓reduceIte, haop, hpr, Option.map_some, hvt] at hx
              exact hx
          · cases ht
        · cases ht
      · cases ht
  case «prefix» dec l =>
    have ht0 := ht
    simp only [asgTy] at ht
    split at ht
    · rename_i k hpl
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
      obtain ⟨rfl, rfl⟩ := assignOpEV_int' (rk := .int) t1 b1 vol1 rfl he
      have hd : s'.dm = dm := (ha.keep k1).dm
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evk := fun K hK => REv.toKind (v := { e := .intConst .int 1, t := tInt }) (k := K) hs.sane hc
        rfl (REv.const (env := env) hc h1i) hK
      cases dec <;>
      · simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd]
        refine ⟨trivial, (MEv.assignOp hs.sane hc ev1 (evk _ (commonKind_notChar ..)) (fun _ => rfl)
          (commonKind_notChar ..) (commonKind_notChar ..)).mono
          fun m _ x hx => ?_⟩
        simp only [asg, ht0] at hx
        obtain ⟨p, hp, hx⟩ := mbind_ok.1 hx
        obtain ⟨⟨y, m2⟩, hu, hx⟩ := mbind_ok.1 hx
        simp only [update, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte] at hu
        obtain ⟨w, hw, hu⟩ := mbind_ok.1 hu
        simp only [pure, Except.pure, Except.ok.injEq] at hw
        subst hw
        obtain ⟨old, h1', hu⟩ := mbind_ok.1 hu
        obtain ⟨res, hres, hu⟩ := mbind_ok.1 hu
        obtain ⟨m3, hm3, hu⟩ := mbind_ok.1 hu
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hu
        obtain ⟨ov, ho, hn, ht⟩ := readSV_num h1'
        rw [← hx, ← hu.1, ← hu.2]
        simp [hp, ho, hn, ht, SV.toInt_int, hres, hm3, bind, Except.bind, pure, Except.pure]
    · rename_i q t' hpl
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨hot, rfl⟩ := ht
      have hw : objTy σ.tags (.pointer q t') = true := (pty_wf l hpl).1
      simp only [objTy, Bool.and_eq_true, Bool.not_eq_true'] at hw
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evc := REv.const (env := env) hc h1i
      obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t' hot
      have hsz' : sizeAlign ctx.dm ctx.tenv t' = some (szOf dm σ.tags t', sz) := by
        rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz
      cases dec
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inl rfl) he
        refine ⟨t1, ?_⟩
        simp only [reduceCtorEq, ↓reduceIte]
        refine (MEv.ptrAssignAdd (q := q) hc hsz' ev1 evc).mono fun m _ x hx => ?_
        simp only [asg, ht0, Bool.false_eq_true, ↓reduceIte] at hx
        simpa [Functor.map, Except.map, SV.toInt_int, pure, Except.pure] using hx
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inr rfl) he
        refine ⟨t1, ?_⟩
        simp only [↓reduceIte]
        refine (MEv.ptrAssignSub (q := q) (v2 := { e := .intConst .int 1, t := tInt }) hs hc hsz'
          hpos rfl ev1 evc).mono fun m _ x hx => ?_
        simp only [asg, ht0, ↓reduceIte] at hx
        simpa [Functor.map, Except.map, SV.toInt_int, pure, Except.pure] using hx
    · cases ht
  case «postfix» dec l =>
    have ht0 := ht
    simp only [asgTy] at ht
    split at ht
    · rename_i k hpl
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
      obtain ⟨rfl, rfl⟩ := assignOpEV_int' (rk := .int) t1 b1 vol1 rfl he
      have hd : s'.dm = dm := (ha.keep k1).dm
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evk := fun K hK => REv.toKind (v := { e := .intConst .int 1, t := tInt }) (k := K) hs.sane hc
        rfl (REv.const (env := env) hc h1i) hK
      cases dec <;>
      · simp only [DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte, hd]
        refine ⟨trivial, (MEv.assignOp hs.sane hc ev1 (evk _ (commonKind_notChar ..)) (fun _ => rfl)
          (commonKind_notChar ..) (commonKind_notChar ..)).mono
          fun m _ x hx => ?_⟩
        simp only [asg, ht0] at hx
        obtain ⟨p, hp, hx⟩ := mbind_ok.1 hx
        obtain ⟨⟨y, m2⟩, hu, hx⟩ := mbind_ok.1 hx
        obtain ⟨ow, how, hx⟩ := mbind_ok.1 hx
        simp only [update, DataModel.ArithOp.isShift, Bool.false_eq_true, ↓reduceIte] at hu
        obtain ⟨w, hw, hu⟩ := mbind_ok.1 hu
        simp only [pure, Except.pure, Except.ok.injEq] at hw
        subst hw
        obtain ⟨old, h1', hu⟩ := mbind_ok.1 hu
        obtain ⟨res, hres, hu⟩ := mbind_ok.1 hu
        obtain ⟨m3, hm3, hu⟩ := mbind_ok.1 hu
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hu
        obtain ⟨ov, ho, hn, ht⟩ := readSV_num h1'
        rw [ho] at how
        cases how
        rw [← hx, ← hu.2]
        simp [hp, ho, hn, ht, SV.toInt_int, hres, hm3, bind, Except.bind, pure, Except.pure]
    · rename_i q t' hpl
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
      obtain ⟨hot, rfl⟩ := ht
      have hw : objTy σ.tags (.pointer q t') = true := (pty_wf l hpl).1
      simp only [objTy, Bool.and_eq_true, Bool.not_eq_true'] at hw
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := elab_ptr hs hc l n ha hpl h1
      have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
      have evc := REv.const (env := env) hc h1i
      obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t' hot
      have hsz' : sizeAlign ctx.dm ctx.tenv t' = some (szOf dm σ.tags t', sz) := by
        rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz
      cases dec
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inl rfl) he
        refine ⟨t1, ?_⟩
        simp only [reduceCtorEq, ↓reduceIte]
        refine (MEv.ptrAssignAdd (q := q) hc hsz' ev1 evc).mono fun m _ x hx => ?_
        simp only [asg, ht0, Bool.false_eq_true, ↓reduceIte] at hx
        simpa [Functor.map, Except.map, SV.toInt_int, pure, Except.pure] using hx
      · obtain ⟨rfl, rfl⟩ := assignOpEV_ptr (rk := .int) hs (ha.keep k1) t1 hot vol1 rfl
          (Or.inr rfl) he
        refine ⟨t1, ?_⟩
        simp only [↓reduceIte]
        refine (MEv.ptrAssignSub (q := q) (v2 := { e := .intConst .int 1, t := tInt }) hs hc hsz'
          hpos rfl ev1 evc).mono fun m _ x hx => ?_
        simp only [asg, ht0, ↓reduceIte] at hx
        simpa [Functor.map, Except.map, SV.toInt_int, pure, Except.pure] using hx
    · cases ht
  all_goals simp [asgTy] at ht

end safecc.Front.Sem
