-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Words
import safecc.Front.Wide.GenVol

/-!
# The simulation: the step for expressions

One unit of fuel more for the evaluation of lvalues, values and arguments
(`Sim`, `sim_lv`, `sim_rv`, `sim_args`), given all evaluations with less.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {chk : Bool}

variable {L : Prop}
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare L {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PQ" => PostQ (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PP" => PostP (ctx := ctx) (ctx' := ctx') ({} : Loc)

omit hL in
theorem sim_zero : Sim chk L used gs ctx ctx' 0 where
  lv := fun _ _ _ _ _ h => by rw [evalLv] at h; cases h
  rv := fun _ _ _ _ _ h => by rw [evalRv] at h; cases h
  args := fun _ _ _ _ _ h => by rw [evalArgs] at h; cases h
  call := fun _ _ _ _ _ h => by rw [callFun] at h; cases h
  exec := fun _ _ _ _ _ _ h => by rw [execStmt] at h; cases h

omit hL in
/-- The step for lvalues (§6.3.2.1p1). -/
theorem sim_lv (hc : CtxR chk used gs ctx ctx') {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {env env' : Env} {e : Expr}
    {f : AllocId → AllocId} {m m' m1 : Mem} {p : Pointer} (hok : okE .ilp32 e = true)
    (hu : ∀ g ∈ callees (expr .ilp32 chk e), g ∈ used) (hg : ∀ g ∈ gensE .ilp32 e, g ∈ gs) (he : EnvR f m.allocs.length env env')
    (hr : RR f m m') (h : evalLv ctx env (n + 1) e m = .ok (p, m1)) :
    Run L (fun k => evalLv ctx' env' k (expr .ilp32 chk e)) m' (PP f m m1 p) := by
  cases e with
  | var x =>
    rw [evalLv] at h
    obtain ⟨rfl, -, q, h1, h2⟩ := lookupVar_rel hc hr he (act_ok h)
    simp only [expr]
    exact Run.succ (d := fun _ => act (lookupVar ctx' env' x)) (fun f => by rw [evalLv])
      (Run.act (.ok h1 ⟨f, h2, hr, .refl f _⟩))
  | deref e =>
    rw [evalLv] at h
    simp only [expr, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨v, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h2)
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk e) >>= fun v => act (asPtr v))
      (fun f => by rw [evalLv]) ?_
    refine Run.andThen (ih.rv hok hu hg he hr h1) ?_
    rintro w m1' ⟨f1, ⟨q, rfl, k2⟩, k3⟩
    exact .ok rfl ⟨f1, k2, k3⟩
  | member e k tg fd =>
    rw [evalLv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu hok hg ⊢
    obtain ⟨q, m2, h1, h2⟩ := bindM_ok h
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk e) >>= fun p => act (memberPtr ctx' p k tg fd))
      (fun f => by rw [evalLv]) ?_
    refine Run.andThen (ih.lv hok.2 hu hg he hr h1) ?_
    rintro q' m1' ⟨f1, k1, k3⟩
    obtain ⟨rfl, r', k4, k5⟩ := memberPtr_rel hc hok.1 k1 (act_ok h2) m1'
    exact .ok k4 ⟨f1, k5, k3⟩
  | _ => simp only [evalLv] at h; cases h

omit hL in
/-- The step for arguments (§6.5.2.2p4). -/
theorem sim_args {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {env env' : Env} {es : List Expr}
    {f : AllocId → AllocId} {m m' m1 : Mem} {vs : List Value} (hok : okEs .ilp32 es = true)
    (hu : ∀ g ∈ calleesL (exprs .ilp32 chk es), g ∈ used) (hg : ∀ g ∈ gensEs .ilp32 es, g ∈ gs) (he : EnvR f m.allocs.length env env')
    (hr : RR f m m') (h : evalArgs ctx env (n + 1) es m = .ok (vs, m1)) :
    Run L (fun k => evalArgs ctx' env' k (exprs .ilp32 chk es)) m' fun ws =>
      PQ f m m1 fun f1 => VRs f1 m1.allocs.length vs ws := by
  cases es with
  | nil =>
    rw [evalArgs] at h
    cases h
    simp only [exprs]
    exact Run.succ (d := fun _ => pure []) (fun f => by rw [evalArgs]) (Run.pure ⟨f, trivial, hr, .refl f m⟩)
  | cons e es =>
    rw [evalArgs] at h
    simp only [exprs, calleesL, okEs, gensEs, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨vs', m3, h3, h4⟩ := bindM_ok h2
    cases h4
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk e) >>= fun v =>
      evalArgs ctx' env' f (exprs .ilp32 chk es) >>= fun vs => pure (v :: vs)) (fun f => by rw [evalArgs]) ?_
    refine Run.bind (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨f1, k1, k2, k3⟩
    refine Run.bind (ih.args hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h3) ?_
    rintro ws m2' ⟨f2, k4, k5, k6⟩
    exact Run.pure ⟨f2, ⟨k1.at k6, k4⟩, k5, k3.trans k6⟩

/-- The conversion of a value to a truth value of type `int`. -/
theorem truthVal_ok {v r : Value} {m m1 : Mem} (h : truthVal v m = .ok (r, m1)) :
    ∃ b, truth v m = .ok (b, m1) ∧ r = intVal b := by
  unfold truthVal at h
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  cases h2
  exact ⟨b, h1, rfl⟩

theorem run_assoc {α β γ : Type} {c : Nat → M α} {d : Nat → α → M β} {e : Nat → β → M γ} {m : Mem}
    {P : γ → Mem → Prop} (h : Run L (fun f => (c f >>= d f) >>= e f) m P) :
    Run L (fun f => c f >>= fun a => d f a >>= e f) m P := by
  have : (fun f => c f >>= fun a => d f a >>= e f) = fun f => (c f >>= d f) >>= e f := by
    funext f; rw [bind_assoc]
  rw [this]; exact h

theorem act_bind {α β : Type} (x : Act α) (y : α → Act β) :
    (act x >>= fun a => act (y a)) = act (x >>= y) := by
  funext m
  simp only [bind, StateT.bind, Except.bind, act]
  cases x m <;> rfl

/-- The object `i` is there and has the address of `p` in it, or just past
its end. -/
def LiveAt (m : Mem) (i : AllocId) (p : Pointer) : Prop :=
  ∃ a, m.allocs[i]? = some a ∧ a.live = true ∧ a.kind = .object ∧ a.base ≤ p.addr ∧ p.addr ≤ a.base + a.size

/-- An object that is there was there. -/
theorem Grow.liveAt {m m1 : Mem} (h : Grow m m1) {i : AllocId} {p : Pointer} (hi : i < m.allocs.length)
    (hl : LiveAt m1 i p) : LiveAt m i p := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := hl
  obtain ⟨c, h6, h7, h8⟩ := h.get i _ (List.getElem?_eq_getElem hi)
  rw [h1] at h6; cases h6
  obtain ⟨h9, h10⟩ := h.old i _ b (List.getElem?_eq_getElem hi) h1
  exact ⟨_, List.getElem?_eq_getElem hi, h10 h2, h8.symm.trans h3, by rw [← h7]; exact h4, by rw [← h7, ← h9]; exact h5⟩

/-- What a volatile access asks of a pointer that has a provenance: that
its object is there (§6.5.3.2p4). -/
theorem volatile_live {p : Pointer} {s al : Nat} {m : Mem}
    (h : isDeviceAccess ctx p s = true ∨ ∃ r, m.check p s al = .ok r) (i : AllocId) (hi : p.prov = .alloc i) :
    LiveAt m i p := by
  rcases h with h | ⟨⟨j, o⟩, h⟩
  · unfold isDeviceAccess at h; rw [hi] at h; cases h
  · obtain ⟨a, ha, hp, hl, hk, hb1, hb2, -⟩ := Mem.check_some h
    rw [hi] at hp; cases hp
    exact ⟨a, ha, hl, hk, hb1, by omega⟩

theorem volatileLoad_check (hd : ctx.dm = .ilp32) {k : IntKind} {p : Pointer} {r : Value} {m m1 : Mem} (hw : m.WF)
    (h : volatileLoad ctx k p m = .ok (r, m1)) :
    ∃ s al, isDeviceAccess ctx p s = true ∨ ∃ r, m.check p s al = .ok r := by
  unfold volatileLoad at h
  obtain ⟨⟨s, al⟩, m2, h1, h'⟩ := bind_ok h
  clear h
  have h := h'
  clear h'
  obtain ⟨rfl, hsz⟩ := sizeAlignOf_ok h1
  refine ⟨s, ?_⟩
  simp only at h
  cases hda : isDeviceAccess ctx p s with
  | true => exact ⟨0, .inl rfl⟩
  | false =>
    rw [hda] at h
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨v, m3, h2, -⟩ := bind_ok h
    obtain ⟨-, -, -, s', al', bs, h4, h5, -⟩ := loadVal_src hd rfl hw h2
    have hs : s' = s := by
      rw [h4] at hsz; cases hsz; rfl
    subst hs
    unfold Mem.loadBytes at h5
    simp only [bind, Except.bind] at h5
    split at h5
    · cases h5
    · exact ⟨al', .inr ⟨_, by assumption⟩⟩

theorem volatileStore_check {k : IntKind} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : volatileStore ctx k p v m = .ok (r, m1)) :
    ∃ s al, isDeviceAccess ctx p s = true ∨ ∃ r, m.check p s al = .ok r := by
  unfold volatileStore at h
  obtain ⟨⟨s, al⟩, m2, h1, h'⟩ := bind_ok h
  clear h
  obtain ⟨rfl, hs⟩ := sizeAlignOf_ok h1
  obtain ⟨x, m3, h2, h⟩ := bind_ok h'
  clear h'
  obtain rfl : m2 = m3 := by
    unfold asIntFor at h2
    split at h2
    · exact (Compiler.Kit.asInt_ok h2).2
    · exact (Compiler.Kit.asPromInt_ok h2).2.symm
  simp only at h
  cases hda : isDeviceAccess ctx p s with
  | true => exact ⟨s, 0, .inl hda⟩
  | false =>
    rw [hda] at h
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨u, m4, h3, -⟩ := bind_ok h
    rw [storeVal_eq] at h3
    have hv : ∃ bs, encodeVal ctx (.int k) s (convTag k (ctx.dm.convert k x) v) m2 = .ok (bs, m2) := by
      cases he : encodeVal ctx (.int k) s (convTag k (ctx.dm.convert k x) v) m2 with
      | error e =>
        simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, he] at h3
        cases h3
      | ok r =>
        cases v with
        | byte k' y tg =>
          simp only [convTag, encodeVal] at he
          split at he <;> cases he
          exact ⟨_, rfl⟩
        | _ => cases he; exact ⟨_, rfl⟩
    obtain ⟨bs, hv⟩ := hv
    simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hv, get,
      getThe, MonadStateOf.get, StateT.get] at h3
    cases hb : m2.storeBytes p bs al with
    | error e => rw [hb] at h3; cases h3
    | ok m5 =>
      unfold Mem.storeBytes at hb
      simp only [bind, Except.bind] at hb
      split at hb
      · cases hb
      · exact ⟨bs.length, al, .inr ⟨_, by assumption⟩⟩

theorem volatileRead_check (hd : ctx.dm = .ilp32) {t : CType} (ht : tyOk t = true) {p : Pointer} {r : Value}
    {m m1 : Mem} (hw : m.WF) (h : volatileRead ctx t p m = .ok (r, m1)) :
    ∃ s al, isDeviceAccess ctx p s = true ∨ ∃ r, m.check p s al = .ok r := by
  cases t with
  | int k => exact volatileLoad_check hd hw h
  | pointer q0 t =>
    have h : volatilePtrLoad ctx (.pointer q0 t) p m = .ok (r, m1) := h
    rw [volatilePtrLoad_eq hd] at h
    obtain ⟨v, m2, h1, -⟩ := bind_ok h
    obtain ⟨-, -, -, s', al', bs, -, h5, -⟩ := loadVal_src hd ht hw h1
    unfold Mem.loadBytes at h5
    simp only [bind, Except.bind] at h5
    split at h5
    · cases h5
    · exact ⟨s', al', .inr ⟨_, by assumption⟩⟩
  | _ => cases h

theorem volatileWrite_check {t : CType} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : volatileWrite ctx t p v m = .ok (r, m1)) :
    ∃ s al, isDeviceAccess ctx p s = true ∨ ∃ r, m.check p s al = .ok r := by
  cases t with
  | int k => exact volatileStore_check h
  | pointer q0 t =>
    have h : volatilePtrStore ctx (.pointer q0 t) p v m = .ok (r, m1) := h
    unfold volatilePtrStore at h
    obtain ⟨⟨s, al⟩, m2, h1, h'⟩ := bind_ok h
    clear h
    obtain ⟨rfl, hs⟩ := sizeAlignOf_ok h1
    obtain ⟨r0, m3, h2, h''⟩ := bind_ok h'
    clear h'
    obtain ⟨-, rfl⟩ := asPtr_ok h2
    obtain ⟨u, m4, h3, -⟩ := bind_ok h''
    rw [storeVal_eq] at h3
    have hv : encodeVal ctx (.pointer q0 t) s (.ptr r0) m3 = .ok (Mem.encodePtr s r0, m3) := rfl
    simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hv, get,
      getThe, MonadStateOf.get, StateT.get] at h3
    cases hb : m3.storeBytes p (Mem.encodePtr s r0) al with
    | error e => rw [hb] at h3; cases h3
    | ok m5 =>
      unfold Mem.storeBytes at hb
      simp only [bind, Except.bind] at hb
      split at hb
      · cases hb
      · exact ⟨_, al, .inr ⟨_, by assumption⟩⟩
  | _ => cases h

/-- A named object has a provenance. -/
theorem var_prov (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') {env env' : Env}
    (he : EnvR f m.allocs.length env env') {e : Expr} (hx : ∃ x, expr .ilp32 chk e = .var x) {n : Nat} {p : Pointer} {m1 : Mem}
    (h : evalLv ctx env n e m = .ok (p, m1)) : p.prov ≠ .empty := by
  cases n with
  | zero => rw [evalLv] at h; cases h
  | succ n =>
    cases e with
    | var x =>
      rw [evalLv] at h
      exact (lookupVar_rel hc hr he (act_ok h)).2.1
    | deref e => obtain ⟨x, hx⟩ := hx; simp [expr] at hx
    | member e k tg fd => obtain ⟨x, hx⟩ := hx; simp [expr] at hx
    | _ => simp only [evalLv] at h; cases h

omit hL in
/-- The lvalue of a volatile access: a pointer made from the address. It
is the counterpart if the object is there. -/
theorem lv_fresh (hc : CtxR chk used gs ctx ctx') {env' : Env} {l' : Expr} {f : AllocId → AllocId} {ms m m1 : Mem}
    {p : Pointer} (h : Run L (fun k => evalLv ctx' env' k l') m (PP f ms m1 p))
    (hvar : (∃ x, l' = .var x) → p.prov ≠ .empty) :
    Run L (fun k => evalLv ctx' env' k (freshE l')) m fun q =>
      PQ f ms m1 fun f1 => (p.addr < 4294967296 ∧ q.addr = p.addr ∧ Fresh ctx p q) ∧
        ∀ i, p.prov = .alloc i → i < m1.allocs.length ∧ (LiveAt m1 i p → q.prov = .alloc (f1 i)) := by
  by_cases hx : ∃ x, l' = .var x
  · obtain ⟨x, rfl⟩ := hx
    exact h.mono fun _ _ ⟨f1, k1, k2⟩ => ⟨f1, ⟨⟨k1.lt, k1.addr, fun he => absurd he (hvar ⟨x, rfl⟩)⟩,
      fun i hi => ⟨(k1.prov i hi).1, fun _ => (k1.prov i hi).2⟩⟩, k2⟩
  have e : freshE l' = .deref (.cast U (.pointer {} .void) (addrE (.addrOf l'))) := by
    cases l' <;> first | rfl | exact absurd ⟨_, rfl⟩ hx
  rw [e]
  have h1 : Ev L ctx' env' (.addrOf l') m (PV f ms m1 (.ptr p)) := by
    refine Run.succ (d := fun f => evalLv ctx' env' f l' >>= fun p => pure (.ptr p)) (fun f => by rw [evalRv]) ?_
    exact Run.bind h fun q _ ⟨f1, k1, k2⟩ => Run.pure ⟨f1, ⟨q, rfl, k1⟩, k2⟩
  -- the address, with the object exposed
  have h2 : Ev L ctx' env' (addrE (.addrOf l')) m fun w m1' => ∃ f1 q, w = .int .uint p.addr ∧ PtrR f1 m1.allocs.length p q ∧
      Ext f ms f1 m1 ∧ ∃ m2', RR f1 m1 m2' ∧ m1' = m2'.expose (provIds q.prov) := by
    refine Ev.cast h1 ?_
    rintro w m1' ⟨f1, ⟨q, rfl, hq⟩, k1, k2⟩
    have hin : ctx'.dm.inRange .uint p.addr := by rw [hc.tc.dm, inRange_uint]; have := hq.lt; omega
    refine .ok (a := .int .uint p.addr) (m' := m1'.expose (provIds q.prov)) ?_ ⟨f1, q, rfl, hq, k2, m1', k1, rfl⟩
    show (do let a ← exposeAddr q
             if decide (ctx'.dm.inRange .uint a) then return .int .uint a
             else throw (.ub .ptrToIntRange) : Act Value) m1' = _
    simp only [bind, StateT.bind, Except.bind, exposeAddr_eq, hq.addr, hin, decide_true, ite_true]; rfl
  refine Run.succ (d := fun f => evalRv ctx' env' f (.cast U (.pointer {} .void) (addrE (.addrOf l'))) >>=
    fun v => act (asPtr v)) (fun f => by rw [evalLv]) ?_
  refine Run.andThen (P := fun w m1' => ∃ q', w = .ptr q' ∧ PQ f ms m1 (fun f1 =>
    (p.addr < 4294967296 ∧ q'.addr = p.addr ∧ Fresh ctx p q') ∧
      ∀ i, p.prov = .alloc i → i < m1.allocs.length ∧ (LiveAt m1 i p → q'.prov = .alloc (f1 i))) m1') (Ev.cast h2 ?_) ?_
  · rintro _ _ ⟨f1, q, rfl, hq, hx, m2', hr, rfl⟩
    have hr2 := hr.exposeR (provIds q.prov)
    have ha : (ctx'.dm.convert .ulong (p.addr : Int)).toNat = p.addr := by
      have := hq.lt; rw [hc.tc.dm, convUlong]; omega
    refine .ok (a := .ptr ((m2'.expose (provIds q.prov)).intToPtr p.addr)) (m' := m2'.expose (provIds q.prov))
      (by
        show Except.ok (Value.ptr (Mem.intToPtr _ (ctx'.dm.convert .ulong (p.addr : Int)).toNat), _) = _
        rw [ha]) ⟨_, rfl, f1, ⟨⟨hq.lt, intToPtr_addr _ _, fun hp s hs hdv => ?_⟩, fun i hi => ⟨(hq.prov i hi).1, fun hlive => ?_⟩⟩,
        hr2, hx⟩
    rotate_left
    · obtain ⟨a, h1, h2, h3, h4, h5⟩ := hlive
      obtain ⟨hin, hqp⟩ := hq.prov i hi
      obtain ⟨b, hb, hab⟩ := hr.mr.get i a h1
      obtain ⟨c, hc1, hc2, hc3⟩ := expose_exp (ids := provIds q.prov) hb
      have h0 : p.addr ≠ 0 := by have := hr.mr.fit0 h1 h2; omega
      unfold Mem.intToPtr
      rw [ite_eq_right h0]
      refine recover_eq hr2.mr.sep hc1 (hc3.2 (.inr (by rw [hqp]; exact List.mem_singleton.2 rfl))) ?_ ?_ ?_
      · rw [hc2]; exact hab.live.trans h2
      · rw [hc2]; show b.base ≤ _; rw [hab.base]; exact h4
      · rw [hc2]; show _ ≤ b.base + b.size; rw [hab.base, hab.size]; exact h5
    · -- a device is where no object is
      cases hp' : ((m2'.expose (provIds q.prov)).intToPtr p.addr).prov with
      | empty => rfl
      | alloc j =>
        exfalso
        unfold Mem.intToPtr at hp'
        split at hp'
        · cases hp'
        · obtain ⟨a, h1, -, h2, h4, h5⟩ := recover_some hp'
          have hfit := hr2.mr.fit j a h1 h2
          have h6 := hr2.limit; have h7 := hr2.floor'
          rcases hc.devices _ _ hs hdv with h8 | h8 <;> omega
  · rintro _ m1' ⟨q', rfl, h⟩
    exact .ok rfl h

/-- The step for values (§6.5). -/
theorem sim_rv (hc : CtxR chk used gs ctx ctx') {n : Nat} (ih : Sim chk L used gs ctx ctx' n) {env env' : Env} {e : Expr}
    {f : AllocId → AllocId} {m m' m1 : Mem} {v : Value} (hok : okE .ilp32 e = true)
    (hu : ∀ g ∈ callees (expr .ilp32 chk e), g ∈ used) (hg : ∀ g ∈ gensE .ilp32 e, g ∈ gs) (he : EnvR f m.allocs.length env env')
    (hr : RR f m m') (h : evalRv ctx env (n + 1) e m = .ok (v, m1)) :
    Ev L ctx' env' (expr .ilp32 chk e) m' (PV f m m1 v) := by
  have hsrc := hc.src n
  cases e with
  | intConst k x =>
    rw [evalRv] at h
    obtain ⟨rfl, rfl, hx⟩ := constVal_ok (act_ok h)
    rw [hc.dm] at hx
    simp only [expr] at hu ⊢
    by_cases hk : wide .ilp32 k = true
    · rw [ite_eq_left hk] at hu ⊢; exact ev_constW hc hk hx hu hr
    · rw [ite_eq_right hk]; exact Ev.const hc hx ⟨f, .int (by simpa using hk) hx, hr, .refl f _⟩
  | nullPtr t =>
    rw [evalRv] at h; cases h
    simp only [expr]
    exact Run.succ (d := fun _ => pure (.ptr .null)) (fun f => by rw [evalRv])
      (Run.pure ⟨f, ⟨.null, rfl, by decide, rfl, nofun⟩, hr, .refl f _⟩)
  | funcAddr g =>
    rw [evalRv] at h
    obtain ⟨rfl, -, w, h1, h2⟩ := funcVal_rel hc hr (act_ok h)
    simp only [expr]
    exact Run.succ (d := fun _ => act (funcVal ctx' g)) (fun f => by rw [evalRv]) (Run.act (.ok h1 ⟨f, h2, hr, .refl f _⟩))
  | load t e =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk e) >>= fun p => act (loadVal ctx' (ty .ilp32 t) p))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (ih.lv hok.2 hu hg he hr h1) ?_
    rintro q m1' ⟨f1, k1, k2, k3⟩
    obtain ⟨rfl, -, -, k4⟩ := loadVal_rel hc hok.1 k2 k1 (act_ok h2)
    exact k4.mono fun _ _ ⟨l1, l2⟩ => ⟨f1, l2, l1 ▸ k2, k3⟩
  | addrOf e =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    cases h2
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk e) >>= fun p => pure (.ptr p))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok hu hg he hr h1) ?_
    rintro q m1' ⟨f1, k1, k3⟩
    exact Run.pure ⟨f1, ⟨q, rfl, k1⟩, k3⟩
  | decay e =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    cases h2
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk e) >>= fun p => pure (.ptr p))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok hu hg he hr h1) ?_
    rintro q m1' ⟨f1, k1, k3⟩
    exact Run.pure ⟨f1, ⟨q, rfl, k1⟩, k3⟩
  | unop op k e =>
    rw [evalRv] at h
    simp only [expr, okE, gensE, Bool.and_eq_true, Bool.not_eq_true'] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    have h2 := act_ok h2
    by_cases hk : wide .ilp32 k = true
    · rw [ite_eq_left hk] at hu ⊢
      have h3 := ih.rv hok.2 (fun g h => hu g (by simp only [callF, callees, calleesL, List.mem_append]; simp [h])) hg he hr h1
      obtain ⟨rfl, -, h4⟩ := ev_unopW hc hk h2 hu h3
      cases op <;> exact h4
    · rw [ite_eq_right hk] at hu ⊢
      refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk e) >>= fun v => act (unopVal ctx' op k v))
        (fun f => by rw [evalRv]) ?_
      refine Run.andThen (ih.rv hok.2 (by simpa only [callees] using hu) hg he hr h1) ?_
      rintro w m1' ⟨f1, k1, k2⟩
      obtain ⟨rfl, -, k3, k4⟩ := unopVal_rel hc (by simpa using hk) hok.1 k1 h2 m1'
      exact .ok k3 ⟨f1, k4, k2⟩
  | lnot e =>
    rw [evalRv] at h
    simp only [expr, testE_def, callees, okE, gensE] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    have h2 := act_ok h2
    unfold lnotVal at h2
    obtain ⟨b, m3, h3, h4⟩ := bind_ok h2
    cases h4
    obtain ⟨rfl, h6⟩ := run_test hc ih hok hu hg he hr h1 h3
    refine Run.succ (d := fun f => (evalRv ctx' env' f (testE .ilp32 chk e) >>= fun v => act (truth v)) >>=
      fun b => pure (intVal !b)) (fun f => by
        rw [evalRv, bind_assoc]; congr 1; funext v
        unfold lnotVal; exact (act_bind _ _).symm) ?_
    refine Run.bind h6 ?_
    rintro _ m1' ⟨rfl, k1⟩
    exact Run.pure (k1.int fun _ _ => intVal_VR _)
  | binop op k a b =>
    by_cases hf : fastE .ilp32 chk (.binop op k a b) = true
    · obtain ⟨rfl, k', x, -, rfl, hk, hx, h1⟩ := fast_ok hc hr.mr.wf ih hf hok hg (Nat.le_refl _) h
      simp only [loW, hiW] at h1
      simp only [expr, ite_eq_left hf] at hu ⊢
      exact con_pair hc hk hx h1 hu he hr
    rw [evalRv] at h
    simp only [expr, ite_eq_right hf, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asIntOf_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    obtain ⟨c1, c2⟩ := callees_arithE hu
    obtain ⟨rfl, -, h7⟩ := ev_arithE hc (hsrc.rv hok.2 h5) (by simpa using hok.1.1.1) hok.1.1.2 (act_ok h6) hu
      ((ih.rv hok.1.2 c1 (fun g h => hg g (.inl h)) he hr h1).mono fun _ _ h => PostV.ir h)
      (fun f1 m1' hr1 hx => ih.rv hok.2 c2 (fun g h => hg g (.inr h)) (he.at hx) hr1 h5)
    exact h7
  | cmp op k a b =>
    rw [evalRv] at h
    simp only [expr, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asIntOf_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    by_cases hk : wide .ilp32 k = true
    · rw [ite_eq_left hk] at hu ⊢
      obtain ⟨rfl, y, rfl, rfl⟩ := cmpVal_ok h6
      by_cases hf : fastE .ilp32 chk a = true ∧ fastE .ilp32 chk b = true
      · rw [ite_eq_left hf] at hu ⊢
        obtain ⟨rfl, _, _, -, e1, -, hx, t1⟩ := fast_ok hc hr.mr.wf ih hf.1 hok.1.2 (fun g h => hg g (.inl h)) (Nat.le_succ n) h1
        obtain ⟨rfl, _, _, -, e2, -, hy, t2⟩ := fast_ok hc hr.mr.wf ih hf.2 hok.2 (fun g h => hg g (.inr h)) (Nat.le_succ n) h5
        cases e1; cases e2
        exact (con_cmpWords hc hk hx hy t1 t2 hu f env' m' he hr).mono fun _ _ ⟨h1, h2⟩ =>
          h2.ir (h1 ▸ .int rfl (cmp_range _ _ _))
      rw [ite_eq_right hf] at hu ⊢
      exact (ev_cmpW hc hk hu
        ((ih.rv hok.1.2 (fun g h => hu g (by simp [callF, callees, calleesL, h])) (fun g h => hg g (.inl h)) he hr h1).mono
          fun _ _ h => PostV.ir h)
        (fun f1 m1' hr1 hx => (ih.rv hok.2 (fun g h => hu g (by simp [callF, callees, calleesL, h]))
          (fun g h => hg g (.inr h)) (he.at hx) hr1 h5).mono fun _ _ h => PostV.ir h)).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
    · rw [ite_eq_right hk] at hu ⊢
      simp only [callees, List.mem_append] at hu
      have hk : wide .ilp32 k = false := by simpa using hk
      refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk a) >>= fun v1 => act (asIntOf k v1) >>= fun x =>
        evalRv ctx' env' f (expr .ilp32 chk b) >>= fun v2 => act (cmpVal op k x v2)) (fun f => by rw [evalRv]) ?_
      refine Run.bind (ih.rv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
      rintro w m1' ⟨f1, k1, k2, k3⟩
      have hch : k.isChar = false := by simpa using hok.1.1
      obtain ⟨rfl, -⟩ := k1.slim hk hch
      refine Run.bind (Run.act (P := fun y m' => y = x ∧ m' = m1') (.ok (asIntOf_self ..) ⟨rfl, rfl⟩)) ?_
      rintro _ m1' ⟨rfl, rfl⟩
      refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h5) ?_
      rintro w m2' ⟨f2, k4, k5, k6'⟩
      obtain ⟨rfl, -, k6, k7⟩ := cmpVal_rel hk hch k4 h6 m2'
      exact .ok k6 ⟨f2, k7, k5, k3.trans k6'⟩
  | ptrCmp op a b =>
    rw [evalRv] at h
    simp only [expr, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    cases ho : (op == .eq || op == .ne) with
    | true =>
      -- the addresses are compared
      rw [ho] at hu
      simp only [ite_true, addrE, callees, List.mem_append] at hu ⊢
      obtain ⟨rfl, q, rfl, rfl⟩ := ptrCmpVal_eq ho h6
      refine Run.succ (d := fun f => evalRv ctx' env' f (addrE (expr .ilp32 chk a)) >>= fun v1 => act (asIntOf .uint v1) >>=
        fun x => evalRv ctx' env' f (addrE (expr .ilp32 chk b)) >>= fun v2 => act (cmpVal op .uint x v2))
        (fun f => by rw [evalRv]; rfl) ?_
      refine Run.bind (ev_addr hc (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1)) ?_
      rintro _ m1' ⟨⟨rfl, -⟩, f1, k2, k3⟩
      refine Run.bind (Run.act (P := fun y m' => y = (x.addr : Int) ∧ m' = m1') (.ok (asIntOf_self ..) ⟨rfl, rfl⟩)) ?_
      rintro _ m1' ⟨rfl, rfl⟩
      refine Run.andThen (ev_addr hc (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h5)) ?_
      rintro _ m2' ⟨⟨rfl, -⟩, k5⟩
      refine .ok (a := .int .int (DataModel.cmp op (x.addr : Int) q.addr)) (m' := m2') ?_
        ((PostM.trans k3 k5).ir (.int rfl (cmp_range _ _ _)))
      unfold cmpVal
      simp only [bind, StateT.bind, Except.bind, asIntOf_self]; rfl
    | false =>
      rw [ho] at hu
      simp only [Bool.false_eq_true, ite_false, callees, List.mem_append] at hu ⊢
      refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk a) >>= fun v1 => act (asPtr v1) >>= fun x =>
        evalRv ctx' env' f (expr .ilp32 chk b) >>= fun v2 => act (ptrCmpVal op x v2)) (fun f => by rw [evalRv]) ?_
      refine Run.bind (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
      rintro w m1' ⟨f1, ⟨q, rfl, hq⟩, k2, k3⟩
      refine Run.bind (Run.act (P := fun y m' => y = q ∧ m' = m1') (.ok rfl ⟨rfl, rfl⟩)) ?_
      rintro _ m1' ⟨rfl, rfl⟩
      refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h5) ?_
      rintro w m2' ⟨f2, k4, k5, k6⟩
      obtain ⟨rfl, ⟨z, rfl, hz⟩, k7⟩ := ptrCmpVal_rel ho k5.mr (hq.at k6) k4 h6
      exact .ok k7 ⟨f2, .int rfl hz, k5, k3.trans k6⟩
  | ptrDiff t a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk a) >>= fun v1 => act (asPtr v1) >>= fun x =>
      evalRv ctx' env' f (expr .ilp32 chk b) >>= fun v2 => act (ptrDiffVal ctx' (ty .ilp32 t) x v2))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨f1, ⟨q, rfl, hq⟩, k2, k3⟩
    refine Run.bind (Run.act (P := fun y m' => y = q ∧ m' = m1') (.ok rfl ⟨rfl, rfl⟩)) ?_
    rintro _ m1' ⟨rfl, rfl⟩
    refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h5) ?_
    rintro w m2' ⟨f2, k4, k5, k6⟩
    obtain ⟨rfl, ⟨z, rfl, hz⟩, k7⟩ := ptrDiffVal_rel hc hok.1.1 k5.mr (hq.at k6) k4 h6
    exact .ok k7 ⟨f2, .int rfl hz, k5, k3.trans k6⟩
  | ptrAdd t a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨x, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨rfl, rfl⟩ := asPtr_ok (act_ok h3)
    obtain ⟨v2, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    -- the integer
    obtain ⟨y, hy2⟩ : ∃ y, v2.num? = some y := by
      unfold ptrAddVal at h6
      obtain ⟨y, _, h7, -⟩ := bind_ok h6
      exact ⟨y, (Compiler.Kit.asInt_ok h7).1⟩
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk a) >>= fun v1 => act (asPtr v1) >>= fun x =>
      evalRv ctx' env' f (narrowE .ilp32 false b (expr .ilp32 chk b)) >>= fun v2 => act (ptrAddVal ctx' (ty .ilp32 t) x v2))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨f1, ⟨q, rfl, hq⟩, k2, k3⟩
    refine Run.bind (Run.act (P := fun y m' => y = q ∧ m' = m1') (.ok rfl ⟨rfl, rfl⟩)) ?_
    rintro _ m1' ⟨rfl, rfl⟩
    have hub : ∀ g ∈ callees (narrowE .ilp32 false b (expr .ilp32 chk b)), g ∈ used := fun g h => hu g (.inr h)
    refine Run.andThen (ev_narrow hc (hsrc.rv hok.2 h5) hy2 hub
      (ih.rv hok.2 (callees_narrowE hub) (fun g h => hg g (.inr h)) (he.at k3) k2 h5)) ?_
    rintro w m2' ⟨⟨y', hw, -, hy⟩, f2, k4, k5⟩
    obtain ⟨rfl, -, k6⟩ := ptrAddVal_rel hc hok.1.1 k4 (hq.at k5) hw (narrow_plain hy) (fun _ e => by rw [hy2] at e; cases e; rfl) h6
    exact k6.mono fun _ _ ⟨l1, l2⟩ => ⟨f2, l1, l2 ▸ k4, k3.trans k5⟩
  | cast s d e =>
    rw [evalRv] at h
    simp only [okE, gensE, Bool.and_eq_true] at hok hg
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    by_cases hf : ∃ ks kd, s = .int ks ∧ d = .int kd ∧ (wide .ilp32 ks && !wide .ilp32 kd && fastE .ilp32 chk e) = true
    · obtain ⟨ks, kd, rfl, rfl, hf⟩ := hf
      simp only [expr, ite_eq_left hf] at hu ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
      obtain ⟨rfl, k, x, -, rfl, hk, hx, t1⟩ := fast_ok hc hr.mr.wf ih hf.2 hok.2 hg (Nat.le_succ n) h1
      have h2 := act_ok h2
      rw [castVal_int, hc.dm] at h2; cases h2
      exact (con_narrowW hc hk hf.1.2 hx t1 hu f env' m' he hr).mono fun _ _ ⟨h1, h2⟩ =>
        h2.ir (h1 ▸ .int hf.1.2 (conv_range _ _))
    rw [expr_cast hf] at hu ⊢
    exact (ev_castE hc hok.1.1 hok.1.2 (hsrc.rv hok.2 h1) (act_ok h2) hu
      (ih.rv hok.2 (callees_castE hu) hg he hr h1)).2
  | logAnd a b =>
    rw [evalRv] at h
    simp only [expr, testE_def, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨c, m3, h3, h4⟩ := bindM_ok h2
    have hua : ∀ g ∈ callees (testE .ilp32 chk a), g ∈ used := fun g h => hu g (.inl h)
    have hub : ∀ g ∈ callees (testE .ilp32 chk b), g ∈ used := fun g h => hu g (.inr h)
    obtain ⟨rfl, h5⟩ := run_test hc ih hok.1 hua (fun g h => hg g (.inl h)) he hr h1 (act_ok h3)
    refine Run.succ (d := fun f => (evalRv ctx' env' f (testE .ilp32 chk a) >>= fun v => act (truth v)) >>=
      fun b1 => if b1 then (evalRv ctx' env' f (testE .ilp32 chk b) >>= fun v => act (truth v)) >>=
        fun b2 => pure (intVal b2) else pure (intVal false)) (fun f => by
        rw [evalRv, bind_assoc]; congr 1; funext v; congr 1; funext t
        cases t
        · rfl
        · simp only [ite_true, bind_assoc]; congr 1; funext v; exact (act_bind _ _).symm) ?_
    refine Run.bind h5 ?_
    rintro _ m1' ⟨rfl, f1, k2, k3⟩
    rename_i c
    cases c with
    | false => cases h4; exact Run.pure ⟨f1, intVal_VR false, k2, k3⟩
    | true =>
      obtain ⟨v2, m4, h6, h7⟩ := bindM_ok h4
      obtain ⟨t, h8, rfl⟩ := truthVal_ok (act_ok h7)
      obtain ⟨rfl, h9⟩ := run_test hc ih hok.2 hub (fun g h => hg g (.inr h)) (he.at k3) k2 h6 h8
      refine Run.bind h9 ?_
      rintro _ m2' ⟨rfl, k5⟩
      exact Run.pure ((PostM.trans k3 k5).int fun _ _ => intVal_VR _)
  | logOr a b =>
    rw [evalRv] at h
    simp only [expr, testE_def, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨c, m3, h3, h4⟩ := bindM_ok h2
    have hua : ∀ g ∈ callees (testE .ilp32 chk a), g ∈ used := fun g h => hu g (.inl h)
    have hub : ∀ g ∈ callees (testE .ilp32 chk b), g ∈ used := fun g h => hu g (.inr h)
    obtain ⟨rfl, h5⟩ := run_test hc ih hok.1 hua (fun g h => hg g (.inl h)) he hr h1 (act_ok h3)
    refine Run.succ (d := fun f => (evalRv ctx' env' f (testE .ilp32 chk a) >>= fun v => act (truth v)) >>=
      fun b1 => if b1 then pure (intVal true) else
        (evalRv ctx' env' f (testE .ilp32 chk b) >>= fun v => act (truth v)) >>=
        fun b2 => pure (intVal b2)) (fun f => by
        rw [evalRv, bind_assoc]; congr 1; funext v; congr 1; funext t
        cases t
        · simp only [Bool.false_eq_true, ite_false, bind_assoc]; congr 1; funext v; exact (act_bind _ _).symm
        · rfl) ?_
    refine Run.bind h5 ?_
    rintro _ m1' ⟨rfl, f1, k2, k3⟩
    rename_i c
    cases c with
    | true => cases h4; exact Run.pure ⟨f1, intVal_VR true, k2, k3⟩
    | false =>
      obtain ⟨v2, m4, h6, h7⟩ := bindM_ok h4
      obtain ⟨t, h8, rfl⟩ := truthVal_ok (act_ok h7)
      obtain ⟨rfl, h9⟩ := run_test hc ih hok.2 hub (fun g h => hg g (.inr h)) (he.at k3) k2 h6 h8
      refine Run.bind h9 ?_
      rintro _ m2' ⟨rfl, k5⟩
      exact Run.pure ((PostM.trans k3 k5).int fun _ _ => intVal_VR _)
  | cond c a b =>
    rw [evalRv] at h
    simp only [expr, testE_def, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨t, m3, h3, h4⟩ := bindM_ok h2
    have huc : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used := fun g h => hu g (.inl (.inl h))
    obtain ⟨rfl, h5⟩ := run_test hc ih hok.1.1.2 huc (fun g h => hg g (.inl (.inl h))) he hr h1 (act_ok h3)
    refine Run.succ (d := fun f => (evalRv ctx' env' f (testE .ilp32 chk c) >>= fun v => act (truth v)) >>=
      fun t => evalRv ctx' env' f (if t then expr .ilp32 chk a else expr .ilp32 chk b)) (fun f => by
        rw [evalRv, bind_assoc]) ?_
    refine Run.bind h5 ?_
    rintro _ m1' ⟨rfl, f1, k2, k3⟩
    rename_i t
    cases t with
    | true => exact (ih.rv hok.1.2 (fun g h => hu g (.inl (.inr h))) (fun g h => hg g (.inl (.inr h))) (he.at k3) k2 h4).mono
                fun _ _ h => .trans k3 h
    | false => exact (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h4).mono
                 fun _ _ h => .trans k3 h
  | assign t l r =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>= fun p => evalRv ctx' env' f (expr .ilp32 chk r) >>=
      fun v => act (assignVal ctx' (ty .ilp32 t) p v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro q m1' ⟨f1, hq, k2, k3⟩
    refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h3) ?_
    rintro w m2' ⟨f2, k4, k5, k6⟩
    obtain ⟨-, -, k7⟩ := assignVal_rel hc hok.1.1.1 k5 (hq.at k6) k4 ((hsrc.rv hok.2 h3).fit hok.1.1.2)
      (act_ok h4)
    exact k7.mono fun _ _ h => .trans (k3.trans k6) h
  | comma a b =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨v1, m2, h1, h2⟩ := bindM_ok h
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk a) >>= fun _ => evalRv ctx' env' f (expr .ilp32 chk b))
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro w m1' ⟨f1, -, k2, k3⟩
    exact (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h2).mono
      fun _ _ h => .trans k3 h
  | call t g args =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨fv, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨vs, m3, h3, h4⟩ := bindM_ok h2
    refine Run.succ (d := fun f => evalRv ctx' env' f (expr .ilp32 chk g) >>= fun fv =>
      evalArgs ctx' env' f (exprs .ilp32 chk args) >>= fun vs => callFun ctx' f (ty .ilp32 t) fv vs)
      (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.rv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro fw m1' ⟨f1, k1, k2, k3⟩
    refine Run.bind (ih.args hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h3) ?_
    rintro ws m2' ⟨f2, k4, k5, k6⟩
    refine (ih.call hok.1.1.1 (k1.at k6) k4 ?_ k5 h4).mono fun _ _ h => .trans (k3.trans k6) h
    rintro r ps va rfl
    exact hsrc.args hok.2 h3 ps hok.1.1.2
  | ptrAssignAdd t post l r =>
    rw [evalRv] at h
    simp only [expr, callees, okE, gensE, Bool.and_eq_true, List.mem_append] at hu hok hg ⊢
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨old, m4, h5, h6⟩ := bindM_ok h4
    have h6 := act_ok h6
    obtain ⟨y, hy2⟩ : ∃ y, v2.num? = some y := by
      unfold ptrAssignAddVal at h6
      obtain ⟨y, _, h7, -⟩ := bind_ok h6
      exact ⟨y, (Compiler.Kit.asInt_ok h7).1⟩
    have hub : ∀ g ∈ callees (narrowE .ilp32 false r (expr .ilp32 chk r)), g ∈ used := fun g h => hu g (.inr h)
    refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>= fun p =>
      evalRv ctx' env' f (narrowE .ilp32 false r (expr .ilp32 chk r)) >>= fun v => act (loadPtr ctx' (ty .ilp32 t) p) >>=
        fun old => act (ptrAssignAddVal ctx' (ty .ilp32 t) post p old v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (ih.lv hok.1.2 (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
    rintro q m1' ⟨f1, hq, k2, k3⟩
    refine Run.bind (ev_narrow hc (hsrc.rv hok.2 h3) hy2 hub
      (ih.rv hok.2 (callees_narrowE hub) (fun g h => hg g (.inr h)) (he.at k3) k2 h3)) ?_
    rintro w m2' ⟨⟨y', hw, -, hy⟩, f2, k4, k5⟩
    -- the old pointer
    have h5 := act_ok h5
    unfold loadPtr at h5
    obtain ⟨v3, m5, h7, h8⟩ := bind_ok h5
    obtain ⟨rfl, rfl⟩ := asPtr_ok h8
    have ht' : tyOk (.pointer {} t) = true := by simpa [tyOk] using hok.1.1
    obtain ⟨rfl, -, -, k6⟩ := loadVal_rel hc ht' k4 (hq.at k5) h7
    rw [ty_ptr] at k6
    refine Run.bind (P := fun o m' => PtrR f2 m4.allocs.length old o ∧ m' = m2') (Run.act ?_) ?_
    · unfold loadPtr
      refine k6.bind ?_
      rintro w _ ⟨rfl, o, rfl, ho⟩
      exact .ok rfl ⟨ho, rfl⟩
    rintro o _ ⟨ho, rfl⟩
    obtain ⟨-, k7⟩ := ptrAssignAddVal_rel hc hok.1.1 k4 (hq.at k5) ho hw (narrow_plain hy) (fun _ e => by rw [hy2] at e; cases e; rfl) h6
    exact Run.act (k7.mono fun _ _ h => .trans (k3.trans k5) h)
  | vload k e =>
    rw [evalRv] at h
    simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    have h2 := act_ok h2
    cases hw : wideT .ilp32 k with
    | true =>
      -- the function that reads the two words gets the address
      simp only [expr, gensE, hw, ite_true, List.mem_append, List.mem_singleton] at hu hg ⊢
      obtain ⟨lk, rfl⟩ : ∃ lk, k = .int lk := by cases k <;> first | exact ⟨_, rfl⟩ | cases hw
      obtain ⟨hlink, hbody⟩ := hc.gens _ (hg _ (.inl rfl))
      obtain ⟨pf, idf, hpf, -⟩ := hlink.ptr
      have hpf : ctx'.funPtrs.lookup Gen.vld.name = some pf := hpf
      refine Run.succ (d := fun f => evalRv ctx' env' f (.funcAddr Gen.vld.name) >>= fun fv =>
        evalArgs ctx' env' f [.addrOf (expr .ilp32 chk e)] >>= fun vs =>
          callFun ctx' f (Gen.vld.ty .ilp32) fv vs) (fun f => by unfold Gen.call; rw [evalRv]) ?_
      refine Run.bind (P := fun v m1 => v = .ptr pf ∧ m1 = m') (Run.succ (d := fun _ => act (funcVal ctx' _))
        (fun f => by rw [evalRv]) (Run.act (.ok (by simp only [funcVal, hpf]; rfl) ⟨rfl, rfl⟩))) ?_
      rintro _ m' ⟨rfl, rfl⟩
      have hav : Ev L ctx' env' (.addrOf (expr .ilp32 chk e)) m' (PV f m m2 (.ptr p)) := by
        refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk e) >>= fun p => pure (.ptr p))
          (fun f => by rw [evalRv]) ?_
        refine Run.bind (ih.lv hok.2 (fun g h => hu g (by simp [Gen.call, callees, calleesL, h]))
          (fun g h => hg g (.inr h)) he hr h1) ?_
        rintro q m1' ⟨f1, k1, k3⟩
        exact Run.pure ⟨f1, ⟨q, rfl, k1⟩, k3⟩
      refine Run.bind (args1 hav) ?_
      rintro _ m1' ⟨_, rfl, f1, ⟨q, rfl, hq⟩, k2, k3⟩
      obtain ⟨pf', hpf', -, hrun⟩ := vld_call hc hw hlink hbody k2 hq h2
      rw [hpf] at hpf'; cases hpf'
      exact (hrun.strong (k2.fine (used := used) (gs := gs) (.inr
        (List.mem_map_of_mem (hg _ (.inl rfl)))) hpf _ _)).mono fun _ _ h => .trans k3 h
    | false =>
    simp only [expr, gensE, hw, Bool.false_eq_true, ite_false, callees, List.nil_append] at hu hg ⊢
    refine Run.succ (d := fun f => evalLv ctx' env' f (freshE (expr .ilp32 chk e)) >>= fun p => act (volatileRead ctx' (ty .ilp32 k) p))
      (fun f => by rw [evalRv]) ?_
    refine Run.andThen (lv_fresh hc (ih.lv hok.2 (callees_freshE hu) hg he hr h1)
      (fun hx => var_prov hc hr he hx h1)) ?_
    rintro q m1' ⟨f1, ⟨⟨hlt, had, hfr⟩, hpr⟩, k2, k3⟩
    have hq : PtrR f1 m2.allocs.length p q := ⟨hlt, had, fun i hi => ⟨(hpr i hi).1, (hpr i hi).2 (by
      obtain ⟨s, al, hck⟩ := volatileRead_check hc.dm hok.1 k2.mr.wf h2
      exact volatile_live hck i hi)⟩⟩
    exact (volatileRead_rel hc hw hok.1 k2 hq hfr h2).2.mono fun _ _ h => .trans k3 h
  | vstore k l r =>
    rw [evalRv] at h
    simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    have h4 := act_ok h4
    cases hw : wideT .ilp32 k with
    | true =>
      -- the function that writes the two words gets the address and the value
      simp only [expr, gensE, hw, ite_true, List.mem_append, List.mem_singleton] at hu hg ⊢
      obtain ⟨lk, rfl⟩ : ∃ lk, k = .int lk := by cases k <;> first | exact ⟨_, rfl⟩ | cases hw
      obtain ⟨hlink, hbody⟩ := hc.gens _ (hg _ (.inl (.inl rfl)))
      obtain ⟨pf, idf, hpf, -⟩ := hlink.ptr
      have hpf : ctx'.funPtrs.lookup Gen.vst.name = some pf := hpf
      have hkr := hsrc.rv hok.2 h3
      obtain ⟨rk, y, rfl, hrk⟩ := vstore_operand hc.dm hw (hkr.fit hok.1.1.2) h4
      refine Run.succ (d := fun f => evalRv ctx' env' f (.funcAddr Gen.vst.name) >>= fun fv =>
        evalArgs ctx' env' f [.addrOf (expr .ilp32 chk l), expr .ilp32 chk r] >>= fun vs =>
          callFun ctx' f (Gen.vst.ty .ilp32) fv vs) (fun f => by unfold Gen.call; rw [evalRv]) ?_
      refine Run.bind (P := fun v m1 => v = .ptr pf ∧ m1 = m') (Run.succ (d := fun _ => act (funcVal ctx' _))
        (fun f => by rw [evalRv]) (Run.act (.ok (by simp only [funcVal, hpf]; rfl) ⟨rfl, rfl⟩))) ?_
      rintro _ m' ⟨rfl, rfl⟩
      have hav : Ev L ctx' env' (.addrOf (expr .ilp32 chk l)) m' (PV f m m2 (.ptr p)) := by
        refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>= fun p => pure (.ptr p))
          (fun f => by rw [evalRv]) ?_
        refine Run.bind (ih.lv hok.1.2 (fun g h => hu g (by simp [Gen.call, callees, calleesL, h]))
          (fun g h => hg g (.inl (.inr h))) he hr h1) ?_
        rintro q m1' ⟨f1, k1, k3⟩
        exact Run.pure ⟨f1, ⟨q, rfl, k1⟩, k3⟩
      refine Run.bind (args2 (Q := fun v w => PQ f m m3 fun f2 => VR f2 m3.allocs.length (.ptr p) v ∧ IR rk y w)
        hav ?_) ?_
      · rintro v m1' ⟨f1, k1, k2, k3⟩
        exact (ih.rv hok.2 (fun g h => hu g (by simp [Gen.call, callees, calleesL, h])) (fun g h => hg g (.inr h))
          (he.at k3) k2 h3).mono fun w m2' ⟨f2, l1, l2, l3⟩ => ⟨f2, ⟨k1.at l3, l1⟩, l2, k3.trans l3⟩
      · rintro _ m2' ⟨_, w, rfl, f2, ⟨⟨q, rfl, hq⟩, hvw⟩, l2, l3⟩
        obtain ⟨pf', hpf', -, hrun⟩ := vst_call hc hw hrk hlink l2 hq hvw h4
        rw [hpf] at hpf'; cases hpf'
        exact (hrun.strong (l2.fine (used := used) (gs := gs) (.inr
          (List.mem_map_of_mem (hg _ (.inl (.inl rfl))))) hpf _ _)).mono fun _ _ h => .trans l3 h
    | false =>
    simp only [expr, gensE, hw, Bool.false_eq_true, ite_false, callees, List.nil_append,
      List.mem_append] at hu hg ⊢
    refine Run.succ (d := fun f => evalLv ctx' env' f (freshE (expr .ilp32 chk l)) >>= fun p =>
      evalRv ctx' env' f (expr .ilp32 chk r) >>= fun v => act (volatileWrite ctx' (ty .ilp32 k) p v)) (fun f => by rw [evalRv]) ?_
    refine Run.bind (lv_fresh hc (ih.lv hok.1.2 (callees_freshE fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1)
      (fun hx => var_prov hc hr he hx h1)) ?_
    rintro q m1' ⟨f1, ⟨⟨hlt, had, hfr⟩, hpr⟩, k2, k3⟩
    refine Run.andThen (ih.rv hok.2 (fun g h => hu g (.inr h)) (fun g h => hg g (.inr h)) (he.at k3) k2 h3) ?_
    rintro w m2' ⟨f2, k4, k5, k6⟩
    -- the object was there when the lvalue was evaluated, since it is when it is written
    have hq : PtrR f2 m3.allocs.length p q := ⟨hlt, had, fun i hi => by
      obtain ⟨g1, g2⟩ := hpr i hi
      obtain ⟨s, al, hck⟩ := volatileWrite_check h4
      refine ⟨Nat.lt_of_lt_of_le g1 k6.grow.len, ?_⟩
      rw [k6.same i g1]
      exact g2 (k6.grow.liveAt g1 (volatile_live hck i hi))⟩
    exact (volatileWrite_rel hc hw hok.1.1.1 k5 hq hfr k4 ((hsrc.rv hok.2 h3).fit hok.1.1.2) h4).2.mono
      fun _ _ h => .trans (k3.trans k6) h
  | assignOp lk op ck post l r =>
    rw [evalRv] at h
    simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨hch, hpr⟩, hokl⟩, hokr⟩ := hok
    obtain ⟨p, m2, h1, h2⟩ := bindM_ok h
    obtain ⟨v2, m3, h3, h4⟩ := bindM_ok h2
    obtain ⟨old, m4, h5, h6⟩ := bindM_ok h4
    have h5 := act_ok h5
    have h6 := act_ok h6
    have hkr := hsrc.rv hokr h3
    -- the right operand
    obtain ⟨o, z, ho, hz, -, -⟩ := assignOpVal_ok hc.dm h6
    obtain ⟨-, k', y, z', rfl, hkk, har, -⟩ := binopVal_ok hz
    rw [hc.dm] at har
    have hk'c : k'.isChar = false := by unfold promoted at hpr; rw [hkr.kind] at hpr; simpa using hpr
    by_cases hnn : wide .ilp32 lk = false ∧ wide .ilp32 ck = false
    · -- both kinds fit a register
      obtain ⟨hl, hk⟩ := hnn
      simp only [expr, hl, hk, Bool.not_false, Bool.and_self, ite_true, callees, List.mem_append] at hu ⊢
      simp only [gensE, hl, hk, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append,
        List.mem_append] at hg
      have hur : ∀ g ∈ callees (expr .ilp32 chk r), g ∈ used := by
        intro g hg'
        cases hs : op.isShift with
        | true => rw [hs] at hu; exact callees_narrowE (e := r) (fun g h => hu g (.inr h)) g hg'
        | false => rw [hs] at hu; exact hu g (.inr hg')
      refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>= fun p =>
        evalRv ctx' env' f (if op.isShift then narrowE .ilp32 chk r (expr .ilp32 chk r) else expr .ilp32 chk r) >>= fun v =>
          act (do let o ← loadVal ctx' (.int lk) p; assignOpVal ctx' lk op ck post p o v)) (fun f => by
          rw [evalRv]; congr 1; funext p; congr 1; funext v; exact act_bind _ _) ?_
      refine Run.bind (ih.lv hokl (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
      rintro q m1' ⟨f1, hq, k2, k3⟩
      have hrv0 := ih.rv hokr hur (fun g h => hg g (.inr h)) (he.at k3) k2 h3
      have hrv := hrv0.mono fun _ _ h => PostV.ir h
      refine Run.andThen (P := fun w m2' => (if op.isShift then ∀ k3 x, Value.int k' y = .int k3 x → ∃ k'', w = .int k'' x
        else IR k' y w) ∧ PM f1 m2 m3 m2') ?_ ?_
      · cases hs : op.isShift with
        | true =>
          rw [hs] at hu
          simp only [ite_true] at hu ⊢
          refine (ev_narrow hc hkr rfl (fun g h => hu g (.inr h)) hrv0).mono ?_
          rintro w m2' ⟨⟨b', -, hform, hb'⟩, h5⟩
          obtain ⟨k2, rfl⟩ := hform _ _ rfl hk'c
          refine ⟨?_, h5⟩
          rintro k3 x e
          cases e
          have hcnt : b' = y := narrow_count hs hk har hb'
          exact ⟨k2, by rw [hcnt]⟩
        | false => simp only [Bool.false_eq_true, ite_false]; exact hrv
      rintro w m2' ⟨hv, f2, k5, k6⟩
      exact (assignOpVal_rel hc hl hk hch k5 (hq.at k6) (by
        cases hs : op.isShift with
        | true => rw [hs] at hv; exact hv
        | false => rw [hs] at hv; exact hv) h5 h6).2.mono fun _ _ h => .trans (k3.trans k6) h
    · have hnn' : (!wide .ilp32 lk && !wide .ilp32 ck) = false := by
        cases hl : wide .ilp32 lk <;> cases hk : wide .ilp32 ck <;> simp_all
      have hor : (wide .ilp32 lk || wide .ilp32 ck) = true := by
        cases hl : wide .ilp32 lk <;> cases hk : wide .ilp32 ck <;> simp_all
      cases htw : twice .ilp32 chk post op ck l with
      | some g =>
        have htn : (twice .ilp32 false post op ck l).isNone = false := by rw [twice_isNone (chk := chk), htw]; rfl
        simp only [gensE, htn, Bool.and_false, Bool.false_eq_true, ite_false, List.nil_append, List.mem_append] at hg
        by_cases hf : (lk == ck && fastE .ilp32 chk (.binop op ck (.load (.int lk) l) r)) = true
        · -- the new value is computed on words
          simp only [expr, hnn', htw, Bool.false_eq_true, ite_false, ite_eq_left hf, callees, List.mem_append] at hu ⊢
          unfold twice at htw
          split at htw
          case isFalse => cases htw
          rename_i hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨rfl, hkw⟩, hfx⟩ := hcond
          rw [Bool.and_eq_true, beq_iff_eq] at hf
          obtain ⟨rfl, hf⟩ := hf
          simp only [fastE, pureE, wordsE, Bool.and_eq_true] at hf
          obtain ⟨⟨⟨-, hpr⟩, ⟨-, hwr⟩⟩, -⟩ := hf
          have hwf := hr.mr.wf
          obtain ⟨rfl, -⟩ := fixed_lv n l p hfx h1
          obtain ⟨rfl, rb⟩ := (pure_mem (chk := chk) hc.dm hc.src hwf n).2 r _ m3 hpr hokr h3
          obtain ⟨rfl, hko, hnm, -⟩ := loadVal_src hc.dm rfl hwf h5
          have hro := loadVal_range hc.dm rfl hwf h5
          obtain ⟨o0, rfl⟩ : ∃ o0, old = .int lk o0 := by
            cases old with
            | int k x => cases hko; exact ⟨x, rfl⟩
            | byte k x t => obtain ⟨h3, h4⟩ := hko; cases h3; rw [isChar_wide h4] at hkw; cases hkw
            | missing => exact absurd rfl hnm
            | _ => exact absurd rfl (hko lk)
          have hro := hro _ _ (.inl rfl)
          obtain ⟨o, z, ho, hz, hst, rfl⟩ := assignOpVal_ok hc.dm h6
          have hc1 : castVal ctx (.int lk) (.int lk o0) m4 = .ok (.int lk o, m4) :=
            Compiler.Kit.castVal_opLeft ctx (by rw [hc.dm]; exact ho) m4
          rw [castVal_int, hc.dm, DataModel.convert_of_inRange _ _ _ (width_pos lk) hro] at hc1
          cases hc1
          obtain ⟨-, k2, y', z', e1, hkk, har', e2⟩ := binopVal_ok hz
          cases e1; cases e2
          rw [hc.dm] at har'
          have hzr := DataModel.arith_inRange' _ op lk _ y z (width_pos lk) hro (fun h => hkk h ▸ rb _ _ (.inl rfl)) har'
          rw [DataModel.convert_of_inRange _ _ _ (width_pos lk) hzr] at hst ⊢
          have hlv := fun hu f env' m' he hr => ih.lv (f := f) (env' := env') (m' := m') hokl hu (fun g h => hg g (.inl h)) he hr h1
          have tb := two_bin hc ih hkw hro ⟨.load hc hkw hlv h5 (.inl rfl), .load hc hkw hlv h5 (.inr rfl)⟩ hwr hokr
            (fun g h => hg g (.inr h)) rb hkk (Nat.le_refl n) h3 har' fun h =>
              words_ok hc hwf ih r h hpr hokr (fun g h => hg g (.inr h)) (Nat.le_succ n) h3
          refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>= fun p => evalRv ctx' env' f _ >>=
            fun v => act (assignVal ctx' (ty .ilp32 (.int lk)) p v)) (fun f => by rw [evalRv]) ?_
          refine Run.bind (ih.lv hokl (fun g h => hu g (.inl h)) (fun g h => hg g (.inl h)) he hr h1) ?_
          rintro q m1' ⟨f1, hq, k2, k3⟩
          refine Run.andThen (con_pair hc hkw hzr tb (fun g h => hu g (.inr h)) (he.at k3) k2) ?_
          rintro w m2' ⟨f2, hv, l2, l3⟩
          have ha := assign_of_store hc.dm hzr l2.mr.wf hst
          obtain ⟨-, -, l4⟩ := assignVal_rel hc rfl l2 (hq.at l3) hv (fun k k' x e1 e2 => by cases e1; cases e2; exact ⟨rfl, id⟩) ha
          exact l4.mono fun _ _ h => .trans (k3.trans l3) h
        -- the left operand is evaluated twice, the second time after the right one
        simp only [expr, hnn', htw, Bool.false_eq_true, ite_false, ite_eq_right hf, callees, List.mem_append] at hu ⊢
        unfold twice at htw
        split at htw
        case isFalse => cases htw
        rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        obtain ⟨⟨rfl, hkw⟩, hfx⟩ := hcond
        have hF := swapName_some htw
        have hul : ∀ g ∈ callees (expr .ilp32 chk l), g ∈ used := fun g h => hu g (.inl h)
        have hur := fun g h => hu g (.inr h)
        have huc := callees_castE hur
        have huq : ∀ g ∈ callees (swapArg .ilp32 chk op r (expr .ilp32 chk r)), g ∈ used := fun g h =>
          huc g (by simp [callF, callees, calleesL, h])
        have hu2 : ∀ g ∈ callees (expr .ilp32 chk r), g ∈ used := callees_swapArg huq
        have hu1 : ∀ g ∈ callees (castE .ilp32 (.int lk) (.int ck) (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l))),
          g ∈ used := fun g h => huc g (by simp [callF, callees, calleesL, h])
        obtain ⟨rfl, hfix⟩ := fixed_lv n l p hfx h1
        obtain ⟨o, z, ho, hz, hst, rfl⟩ := assignOpVal_ok hc.dm h6
        obtain ⟨-, k2, y', z', e1, hkk, har', e2⟩ := binopVal_ok hz
        cases e1; cases e2
        rw [hc.dm] at har'
        let e0 : Expr := .load (.int lk) l
        let e1 : Expr := .binop op ck (.cast (.int lk) (.int ck) e0) r
        have hc1 : castVal ctx (.int ck) old m3 = .ok (.int ck o, m3) :=
          Compiler.Kit.castVal_opLeft ctx (by rw [hc.dm]; exact ho) m3
        have hc2 : castVal ctx (.int lk) (.int ck z) m3 = .ok (.int lk (DataModel.ilp32.convert lk z), m3) := by
          rw [castVal_int, hc.dm]
        refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>= fun p => evalRv ctx' env' f
          (castE .ilp32 (.int ck) (.int lk) (callF g S [swapTy op, S] [swapArg .ilp32 chk op r (expr .ilp32 chk r),
            castE .ilp32 (.int lk) (.int ck)
            (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l))])) >>=
          fun v => act (assignVal ctx' (ty .ilp32 (.int lk)) p v)) (fun f => by rw [evalRv]) ?_
        refine Run.bind (ih.lv hokl hul (fun g h => hg g (.inl h)) he hr h1) ?_
        rintro q m1' ⟨f1, hq, k2, k3⟩
        -- the right operand, then the old value: the left operand once more
        have hrv := ih.rv hokr hu2 (fun g h => hg g (.inr h)) (he.at k3) k2 h3
        have ha : Ev L ctx' env' (swapArg .ilp32 chk op r (expr .ilp32 chk r)) m1' fun w m2' =>
            (if op.isShift then ∃ n, HA (.u n) w ∧ CntR chk y n else IR k' y w) ∧ PM f1 m2 m3 m2' := by
          unfold swapArg at huq ⊢
          cases hs : op.isShift with
          | true =>
            rw [hs] at huq
            simp only [ite_true] at huq ⊢
            exact ev_count hc hkr hk'c huq hrv
          | false => simp only [Bool.false_eq_true, ite_false]; exact hrv.mono fun _ _ h => PostV.ir h
        have g2 := ev_callF2 hc (huc _ (by simp [callF, callees])) hF (Q := IR ck z) ha
          (P' := IR ck o) (m2 := m3) (fun f2 m2' hr2 hx => by
            have hold : Ev L ctx' env' (.load (ty .ilp32 (.int lk)) (expr .ilp32 chk l)) m2' (PV f2 m3 m3 old) := by
              refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>=
                fun p => act (loadVal ctx' (ty .ilp32 (.int lk)) p)) (fun f => by rw [evalRv]) ?_
              refine Run.andThen (ih.lv hokl hul (fun g h => hg g (.inl h)) (he.at (k3.trans hx)) hr2 (hfix m3)) ?_
              rintro q m2' ⟨f2, hq, l2, l3⟩
              exact (loadVal_rel hc rfl l2 hq h5).2.2.2.mono fun _ _ ⟨n1, n2⟩ => ⟨f2, n2, n1 ▸ l2, l3⟩
            obtain ⟨-, hko, -⟩ := loadVal_src hc.dm rfl hr2.mr.wf h5
            exact (ev_castE hc (e := e0) (s := .int lk) (d := .int ck) (by simp [srcOk, e0, kindOf]) rfl
              (kr_of (t := .int lk) rfl hko : KR e0 old) hc1 hu1 hold).2.mono fun _ _ h => PostV.ir h)
          (fun w1 w2 h1 h2 => by
            cases hs : op.isShift with
            | true =>
              rw [hs] at h1
              obtain ⟨n, hn, hcn⟩ := h1
              have h5 := swap_spec (wide_iff.1 hkw) htw h2.1 (by rw [hs]; nofun) har'
              rw [hs] at h5
              obtain ⟨h5, h6, h7⟩ := h5
              rw [hcn.2.1 ⟨h5, h6⟩] at hn
              exact ⟨_, _, _, h7, hn, h2.ha hkw, fun w hw =>
                .ofWide hkw (DataModel.arith_inRange' _ op ck o y z (width_pos ck) h2.1 (by rw [hs]; nofun) har') hw⟩
            | false =>
              rw [hs] at h1
              obtain rfl := hkk hs
              have h1 : IR k' y w1 := h1
              have h5 := swap_spec (wide_iff.1 hkw) htw h2.1 (fun _ => h1.1) har'
              rw [hs] at h5
              exact ⟨_, _, _, h5, h1.ha hkw, h2.ha hkw, fun w hw =>
                .ofWide hkw (DataModel.arith_inRange' _ op k' o y z (width_pos k') h2.1 (fun _ => h1.1) har') hw⟩)
        have g3 := (ev_castE hc (e := e1) (s := .int ck) (d := .int lk) (by simp [srcOk, e1, kindOf]) rfl
          (show KR e1 (.int ck z) from rfl) hc2 hur (g2.mono fun _ _ ⟨h1, h2⟩ => h2.ir h1)).2
        refine Run.andThen g3 ?_
        rintro w m2' ⟨f2, hv, l2, l3⟩
        obtain ⟨hm4, -⟩ := loadVal_src hc.dm rfl l2.mr.wf h5
        obtain rfl := hm4
        have ha := assign_of_store hc.dm (conv_range lk z) l2.mr.wf hst
        obtain ⟨-, -, l4⟩ := assignVal_rel hc rfl l2 (hq.at l3) hv (fun k k' x e1 e2 => by cases e1; cases e2; exact ⟨rfl, id⟩) ha
        exact l4.mono fun _ _ h => .trans (k3.trans l3) h
      | none =>
        -- a function gets the address and the right operand
        have hrk : rkOf r ck = k' := by unfold rkOf; rw [hkr.kind]; rfl
        simp only [expr, hnn', htw, Bool.false_eq_true, ite_false, hrk] at hu ⊢
        simp only [gensE, hor, twice_isNone (chk := chk), htw, Option.isNone_none, Bool.and_self, ite_true, hrk, List.mem_append, List.mem_singleton]
          at hg
        obtain ⟨hlink, hbody⟩ := hc.gens _ (hg _ (.inl (.inl rfl)))
        refine Run.succ (d := fun f => evalRv ctx' env' f (.funcAddr (Gen.upd lk op ck post k').name) >>= fun fv =>
          evalArgs ctx' env' f [.addrOf (expr .ilp32 chk l), expr .ilp32 chk r] >>= fun vs =>
            callFun ctx' f ((Gen.upd lk op ck post k').ty .ilp32) fv vs) (fun f => by unfold Gen.call; rw [evalRv]) ?_
        obtain ⟨pf, idf, hpf, -⟩ := hlink.ptr
        refine Run.bind (P := fun v m1 => v = .ptr pf ∧ m1 = m') (Run.succ (d := fun _ => act (funcVal ctx' _))
          (fun f => by rw [evalRv]) (Run.act (.ok (by
            have hpf : ctx'.funPtrs.lookup (Gen.upd lk op ck post k').name = some pf := hpf
            simp only [funcVal, hpf]; rfl) ⟨rfl, rfl⟩))) ?_
        rintro _ m' ⟨rfl, rfl⟩
        have hul : ∀ g ∈ callees (expr .ilp32 chk l), g ∈ used := fun g h =>
          hu g (by simp [Gen.call, callees, calleesL, h])
        have hur : ∀ g ∈ callees (expr .ilp32 chk r), g ∈ used := fun g h =>
          hu g (by simp [Gen.call, callees, calleesL, h])
        have hav : Ev L ctx' env' (.addrOf (expr .ilp32 chk l)) m' (PV f m m2 (.ptr p)) := by
          refine Run.succ (d := fun f => evalLv ctx' env' f (expr .ilp32 chk l) >>= fun p => pure (.ptr p))
            (fun f => by rw [evalRv]) ?_
          refine Run.bind (ih.lv hokl hul (fun g h => hg g (.inl (.inr h))) he hr h1) ?_
          rintro q m1' ⟨f1, k1, k3⟩
          exact Run.pure ⟨f1, ⟨q, rfl, k1⟩, k3⟩
        refine Run.bind (args2 (Q := fun v w => PQ f m m3 fun f2 => VR f2 m3.allocs.length (.ptr p) v ∧ IR k' y w)
          hav ?_) ?_
        · rintro v m1' ⟨f1, k1, k2, k3⟩
          exact (ih.rv hokr hur (fun g h => hg g (.inr h)) (he.at k3) k2 h3).mono
            fun w m2' ⟨f2, l1, l2, l3⟩ => ⟨f2, ⟨k1.at l3, l1⟩, l2, k3.trans l3⟩
        · rintro _ m2' ⟨_, w, rfl, f2, ⟨⟨q, rfl, hq⟩, hw⟩, l2, l3⟩
          obtain ⟨pf', hpf', -, hrun⟩ := upd_call hc hch hk'c hlink hbody l2 hq hw h5 h6
          have : pf' = pf := by
            have hpf : ctx'.funPtrs.lookup (Gen.upd lk op ck post k').name = some pf := hpf
            rw [hpf] at hpf'; cases hpf'; rfl
          subst this
          exact (hrun.strong (l2.fine (used := used) (gs := gs) (.inr
            (List.mem_map_of_mem (hg _ (.inl (.inl rfl))))) hpf' _ _)).mono fun _ _ h => .trans l3 h
  | var x | deref e | member e k tg fd => rw [evalRv] at h; cases h

end

end safecc.Front.Wide
