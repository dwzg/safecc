-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.ActMem

/-!
# The operations of the lowering

What the expressions that the lowering makes of an operator, a conversion
or a condition do, given what their operands do: the calls of the
functions on 64-bit integers, and the operations it leaves as they are.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {chk : Bool}

variable {L : Prop}
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

/-- What an expression of the lowered program does. -/
def Ev (L : Prop) (ctx : Ctx Stmt) (env : Env) (e : Expr) (m : Mem) (P : Value → Mem → Prop) : Prop :=
  Run L (fun k => evalRv ctx env k e) m P

theorem Ev.mono {ctx : Ctx Stmt} {env : Env} {e : Expr} {m : Mem} {P Q : Value → Mem → Prop} (h : Ev L ctx env e m P)
    (hpq : ∀ a m', P a m' → Q a m') : Ev L ctx env e m Q := Run.mono h hpq

/-- An integer and its counterpart, for which the allocations do not
matter. -/
abbrev IR (k : IntKind) (x : Int) (w : Value) : Prop := VR id 0 (.int k x) w

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc} [hL : Spare L X used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') X
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') X
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') X

theorem PostV.ir {f : AllocId → AllocId} {m m1 m1' : Mem} {k : IntKind} {x : Int} {w : Value}
    (h : PV f m m1 (.int k x) w m1') : IR k x w ∧ PM f m m1 m1' := by
  obtain ⟨f1, h1, h2, h3⟩ := h
  exact ⟨h1, f1, h2, h3⟩

theorem PostM.ir {f : AllocId → AllocId} {m m1 m1' : Mem} {k : IntKind} {x : Int} {w : Value}
    (h : PM f m m1 m1') (hw : IR k x w) : PV f m m1 (.int k x) w m1' := by
  obtain ⟨f1, h2, h3⟩ := h
  exact ⟨f1, hw, h2, h3⟩

theorem Ev.cast {env : Env} {s t : CType} {e : Expr} {m : Mem} {P Q : Value → Mem → Prop}
    (h : Ev L ctx' env e m P) (hq : ∀ v m1, P v m1 → Does L (castVal ctx' t v) m1 Q) :
    Ev L ctx' env (.cast s t e) m Q :=
  Run.succ (d := fun f => evalRv ctx' env f e >>= fun v => act (castVal ctx' t v)) (fun f => by rw [evalRv])
    (Run.andThen h hq)

theorem Ev.const {env : Env} {k : IntKind} {v : Int} {m : Mem} {P : Value → Mem → Prop} (hc : CtxR chk used gs ctx ctx')
    (h : DataModel.ilp32.inRange k v) (hp : P (.int k v) m) : Ev L ctx' env (.intConst k v) m P :=
  Run.succ (d := fun _ => act (constVal ctx' k v)) (fun f => by rw [evalRv])
    (Run.act (.ok (a := .int k v) (by simp only [constVal, hc.tc.dm, h, decide_true]; rfl) hp))

theorem args1 {env : Env} {a : Expr} {m : Mem} {P : Value → Mem → Prop} (h : Ev L ctx' env a m P) :
    Run L (fun f => evalArgs ctx' env f [a]) m fun vs m1 => ∃ v, vs = [v] ∧ P v m1 := by
  refine Run.succ (d := fun f => evalRv ctx' env f a >>= fun v => evalArgs ctx' env f [] >>= fun vs =>
    pure (v :: vs)) (fun f => by rw [evalArgs]) ?_
  refine Run.bind h fun v m1 hv => ?_
  refine Run.bind (P := fun vs m2 => vs = [] ∧ m2 = m1) (Run.succ (d := fun _ => pure []) (fun f => by rw [evalArgs])
    (Run.pure ⟨rfl, rfl⟩)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact Run.pure ⟨v, rfl, hv⟩

theorem args2 {env : Env} {a b : Expr} {m : Mem} {P : Value → Mem → Prop} {Q : Value → Value → Mem → Prop}
    (h : Ev L ctx' env a m P) (hb : ∀ v m1, P v m1 → Ev L ctx' env b m1 (Q v)) :
    Run L (fun f => evalArgs ctx' env f [a, b]) m fun vs m1 => ∃ v w, vs = [v, w] ∧ Q v w m1 := by
  refine Run.succ (d := fun f => evalRv ctx' env f a >>= fun v => evalArgs ctx' env f [b] >>= fun vs =>
    pure (v :: vs)) (fun f => by rw [evalArgs]) ?_
  refine Run.bind h fun v m1 hv => ?_
  refine Run.bind (args1 (hb v m1 hv)) ?_
  rintro _ m2 ⟨w, rfl, hw⟩
  exact Run.pure ⟨v, w, rfl, hw⟩

theorem PostM.base {f : AllocId → AllocId} {m m1 m1' : Mem} (h : PM f m m1 m1') : Fp.Base ctx' m1' := by
  obtain ⟨f1, h1, -⟩ := h; exact h1.base

/-- A call of a function of `Core.funs`. -/
theorem ev_callF (hc : CtxR chk used gs ctx ctx') {env : Env} {n : String} {t : CType} {ps : List CType}
    (hu : ("__safecc_ll_" ++ n) ∈ used) (hF : (F ("__safecc_ll_" ++ n)).isSome = true) {args : List Expr} {m : Mem}
    {f : AllocId → AllocId} {ms m1 : Mem} {P : List Value → Prop} {Q : Value → Prop}
    (h : Run L (fun k => evalArgs ctx' env k args) m fun vs m1' => P vs ∧ PM f ms m1 m1')
    (hg : ∀ vs, P vs → ∃ hs r, Gives n t ps hs r ∧ HAs hs vs ∧ ∀ w, HR r w → Q w) :
    Ev L ctx' env (callF n t ps args) m fun v m1' => Q v ∧ PM f ms m1 m1' := by
  obtain ⟨s, hF⟩ := Option.isSome_iff_exists.1 hF
  obtain ⟨p, hp, hcall⟩ := hc.calls _ hu s hF
  refine Run.succ (d := fun f => evalRv ctx' env f (.funcAddr ("__safecc_ll_" ++ n)) >>= fun fv =>
    evalArgs ctx' env f args >>= fun vs => callFun ctx' f (.function t ps false) fv vs)
    (fun f => by unfold callF; rw [evalRv]) ?_
  refine Run.bind (P := fun v m' => v = .ptr p ∧ m' = m) (Run.succ (d := fun _ => act (funcVal ctx' _))
    (fun f => by rw [evalRv]) (Run.act (.ok (by simp only [funcVal, hp]; rfl) ⟨rfl, rfl⟩))) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Run.bind h ?_
  rintro vs m1' ⟨ha, hpm⟩
  obtain ⟨hs, r, ⟨s', h1, h2, h3, h4⟩, h5, h6⟩ := hg vs ha
  rw [hF] at h1; cases h1
  rw [← h2]
  obtain ⟨f1, hr1, -⟩ := id hpm
  exact ((hcall hs vs h3 h5 m1' hpm.base).strong (hr1.fine (used := used) (gs := gs) (.inl ⟨hu, by rw [hF]; rfl⟩) hp _ _)).mono fun v m2' ⟨k1, k2⟩ => ⟨h6 v (h4 ▸ k1), hpm.dead k2⟩

theorem ev_callF1 (hc : CtxR chk used gs ctx ctx') {env : Env} {n : String} {t p : CType}
    (hu : ("__safecc_ll_" ++ n) ∈ used) (hF : (F ("__safecc_ll_" ++ n)).isSome = true) {a : Expr} {m : Mem}
    {f : AllocId → AllocId} {ms m1 : Mem} {P Q : Value → Prop}
    (h : Ev L ctx' env a m fun v m1' => P v ∧ PM f ms m1 m1')
    (hg : ∀ v, P v → ∃ h r, Gives n t [p] [h] r ∧ HA h v ∧ ∀ w, HR r w → Q w) :
    Ev L ctx' env (callF n t [p] [a]) m fun v m1' => Q v ∧ PM f ms m1 m1' :=
  ev_callF hc hu hF (P := fun vs => ∃ v, vs = [v] ∧ P v)
    ((args1 h).mono fun _ _ ⟨v, e, h1, h2⟩ => ⟨⟨v, e, h1⟩, h2⟩) fun vs ⟨v, e, hp⟩ => by
      obtain ⟨h, r, h1, h2, h3⟩ := hg v hp
      exact ⟨[h], r, h1, by rw [e]; exact ⟨h2, trivial⟩, h3⟩

theorem ev_callF2 (hc : CtxR chk used gs ctx ctx') {env : Env} {n : String} {t p q : CType}
    (hu : ("__safecc_ll_" ++ n) ∈ used) (hF : (F ("__safecc_ll_" ++ n)).isSome = true) {a b : Expr} {m : Mem}
    {f : AllocId → AllocId} {ms m1 m2 : Mem} {P P' Q : Value → Prop}
    (ha : Ev L ctx' env a m fun v m1' => P v ∧ PM f ms m1 m1')
    (hb : ∀ f1 m1', RR f1 m1 m1' → Ext f ms f1 m1 → Ev L ctx' env b m1' fun v m2' => P' v ∧ PM f1 m1 m2 m2')
    (hg : ∀ v w, P v → P' w → ∃ h h' r, Gives n t [p, q] [h, h'] r ∧ HA h v ∧ HA h' w ∧ ∀ w, HR r w → Q w) :
    Ev L ctx' env (callF n t [p, q] [a, b]) m fun v m2' => Q v ∧ PM f ms m2 m2' := by
  refine ev_callF hc hu hF (P := fun vs => ∃ v w, vs = [v, w] ∧ P v ∧ P' w) ((args2
    (Q := fun v w m2' => (P v ∧ P' w) ∧ PM f ms m2 m2') ha ?_).mono fun _ _ ⟨v, w, e, h1, h2⟩ => ⟨⟨v, w, e, h1⟩, h2⟩)
    fun vs ⟨v, w, e, hp, hp'⟩ => ?_
  · rintro v m1' ⟨h1, f1, h2, h3⟩
    exact (hb f1 m1' h2 h3).mono fun w m2' ⟨k1, k2⟩ => ⟨⟨h1, k1⟩, .trans h3 k2⟩
  · obtain ⟨h, h', r, h1, h2, h3, h4⟩ := hg v w hp hp'
    exact ⟨[h, h'], r, h1, by rw [e]; exact ⟨h2, h3, trivial⟩, h4⟩

/-! ## Simple facts on kinds and values -/

theorem KR.kind {e : Expr} {k : IntKind} {x : Int} (h : KR e (.int k x)) : kindOf e = some k := h

/-- The kind of an lvalue conversion or an assignment. -/
theorem kr_of {t : CType} {e : Expr} {v : Value} (hk : kindOf e = match t with | .int k => some k | _ => none)
    (h : KT t v) : KR e v := by
  cases v with
  | int k x => obtain rfl : t = .int k := h; exact hk
  | byte k x tg => obtain ⟨rfl, hch⟩ := h; exact ⟨hk, hch⟩
  | missing => trivial
  | _ =>
    have h : ∀ k, t ≠ .int k := h
    cases t <;> first | exact absurd rfl (h _) | exact hk

theorem KR.eq {e e' : Expr} {v : Value} (h : KR e v) (hk : kindOf e' = kindOf e) : KR e' v := by
  cases v <;> first | trivial | (show kindOf _ = _; rw [hk]; exact h) | exact ⟨hk.trans h.1, h.2⟩

theorem wideE_iff {e : Expr} {v : Value} (h : KR e v) (hm : v ≠ .missing) :
    wideE .ilp32 e = true ↔ ∃ k x, v = .int k x ∧ wide .ilp32 k = true := by
  unfold wideE
  cases v with
  | int k x => rw [h.kind]; exact ⟨fun h => ⟨k, x, rfl, h⟩, by rintro ⟨_, _, h1, h2⟩; cases h1; exact h2⟩
  | missing => exact absurd rfl hm
  | byte k x tg =>
    rw [h.1]
    simp only [isChar_wide h.2, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, h, -⟩; cases h
  | _ =>
    have : kindOf e = none := h
    rw [this]; exact ⟨nofun, by rintro ⟨_, _, h, _⟩; cases h⟩

theorem slim_of {e : Expr} {v : Value} (h : KR e v) (hw : wideE .ilp32 e = false) : Slim v := by
  rintro k x rfl
  unfold wideE at hw
  rw [h.kind] at hw; exact hw

theorem VR.ha {k : IntKind} {x : Int} {w : Value} (h : IR k x w) (hk : Wide.wide .ilp32 k = true) :
    HA (pr (rep x)) w := (h.wide hk).1.toHA

theorem rep_lo (x : Int) : ((rep x % 4294967296 : Nat) : Int) = x % 4294967296 := by unfold rep; omega

/-- The low word of a wide integer. -/
theorem ev_lo (hc : CtxR chk used gs ctx ctx') {env : Env} {a : Expr} {m : Mem} {k : IntKind} {x : Int}
    (hk : wide .ilp32 k = true) (hu : ∀ g ∈ callees (loE a), g ∈ used) {f : AllocId → AllocId} {ms m1 : Mem}
    (ha : Ev L ctx' env a m fun w m1' => IR k x w ∧ PM f ms m1 m1') :
    Ev L ctx' env (loE a) m fun w m1' => w = .int .uint (x % 4294967296) ∧ PM f ms m1 m1' := by
  refine ev_callF1 hc (hu _ (by simp [loE, callF, callees])) rfl ha fun v hv => ?_
  obtain ⟨h1, h2⟩ := un_pre (t := U) (f := fun x => .u (x % 4294967296)) (rep_lt x)
  exact ⟨_, _, ⟨_, rfl, rfl, h1, h2⟩, hv.ha hk, fun w hw => by rw [hw.1, rep_lo]⟩

/-- What `__safecc_ll_count` gives for the count `x` of a shift: its low word where it is not negative and less
than `2^32`, and otherwise 64. -/
def cntW (x : Int) : Nat := if rep x < 4294967296 then rep x else 64

/-- A wide count of a shift, as `countW` reduces it with checks. -/
theorem ev_cnt (hc : CtxR chk used gs ctx ctx') {env : Env} {a : Expr} {m : Mem} {k : IntKind} {x : Int}
    (hk : wide .ilp32 k = true) (hu : ∀ g ∈ callees (countW true a), g ∈ used) {f : AllocId → AllocId} {ms m1 : Mem}
    (ha : Ev L ctx' env a m fun w m1' => IR k x w ∧ PM f ms m1 m1') :
    Ev L ctx' env (countW true a) m fun w m1' => (w = .int .uint (cntW x) ∧ DataModel.ilp32.inRange k x) ∧
      PM f ms m1 m1' := by
  refine ev_callF1 hc (hu _ (by simp [countW, callF, callees])) rfl ha fun v hv => ?_
  obtain ⟨h1, h2⟩ := un_pre (t := U) (f := fun x => .u (if x < 4294967296 then x else 64)) (rep_lt x)
  exact ⟨_, _, ⟨_, rfl, rfl, h1, h2⟩, hv.ha hk, fun w hw => ⟨by rw [hw.1]; rfl, hv.1⟩⟩

theorem rep_zero {k : IntKind} (hk : wide .ilp32 k = true) {x : Int} (hx : DataModel.ilp32.inRange k x) :
    rep x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact rep_inj (wide_iff.1 hk) hx (by rcases wide_iff.1 hk with rfl | rfl <;> decide) (by rw [h]; rfl)
  · rintro rfl; rfl

/-- Whether a wide integer is not 0. -/
theorem ev_nz (hc : CtxR chk used gs ctx ctx') {env : Env} {a : Expr} {m : Mem} {k : IntKind} {x : Int}
    (hk : wide .ilp32 k = true) (hu : ∀ g ∈ callees (callF "nz" I [S] [a]), g ∈ used) {f : AllocId → AllocId}
    {ms m1 : Mem} (ha : Ev L ctx' env a m fun w m1' => IR k x w ∧ PM f ms m1 m1') :
    Ev L ctx' env (callF "nz" I [S] [a]) m fun w m1' => w = .int .int (if x ≠ 0 then 1 else 0) ∧ PM f ms m1 m1' := by
  refine ev_callF1 hc (hu _ (by simp [callF, callees])) rfl ha fun v hv => ?_
  obtain ⟨h1, h2⟩ := un_pre (t := I) (f := fun x => ofProp (x ≠ 0)) (rep_lt x)
  refine ⟨_, _, ⟨_, rfl, rfl, h1, h2⟩, hv.ha hk, fun w hw => ?_⟩
  rw [hw.1]
  congr 1
  exact ite_congr' (not_congr (rep_zero hk hv.1))

theorem truth_mem {v : Value} {b : Bool} {m m1 : Mem} (h : truth v m = .ok (b, m1)) : m1 = m := by
  cases v with
  | int k x => cases h; rfl
  | ptr p =>
    simp only [truth, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h
    cases he : m.ptrEq p .null with
    | error e => rw [he] at h; cases h
    | ok r => rw [he] at h; cases h; rfl
  | byte k x t => cases t <;> cases h; rfl
  | _ => cases h

omit hL in
/-- The address of a pointer, as an integer (§6.3.2.3p6). -/
theorem ev_addr (hc : CtxR chk used gs ctx ctx') {env : Env} {e' : Expr} {m : Mem} {p : Pointer} {f : AllocId → AllocId}
    {ms m1 : Mem} (he : Ev L ctx' env e' m (PV f ms m1 (.ptr p))) :
    Ev L ctx' env (addrE e') m fun w m1' => (w = .int .uint p.addr ∧ p.addr < 4294967296) ∧ PM f ms m1 m1' := by
  refine Ev.cast he ?_
  rintro w m1' ⟨f1, ⟨q, rfl, hq⟩, h1, h2⟩
  have hin : ctx'.dm.inRange .uint p.addr := by rw [hc.tc.dm, inRange_uint]; have := hq.lt; omega
  refine .ok (a := .int .uint p.addr) (m' := m1'.expose (provIds q.prov)) ?_ ⟨⟨rfl, hq.lt⟩, f1, h1.exposeR _, h2⟩
  show (do let a ← exposeAddr q
           if decide (ctx'.dm.inRange .uint a) then return .int .uint a
           else throw (.ub .ptrToIntRange) : Act Value) m1' = _
  simp only [bind, StateT.bind, Except.bind, exposeAddr_eq, hq.addr, hin, decide_true, ite_true]; rfl

/-- A scalar as a condition (§6.8.4.1p2). -/
theorem run_scalar (hc : CtxR chk used gs ctx ctx') {env : Env} {e e' : Expr} {m : Mem} {v : Value} (hkr : KR e v)
    {b : Bool} {m1 m2 : Mem} (ht : truth v m1 = .ok (b, m2)) (hu : ∀ g ∈ callees (scalarE .ilp32 e e'), g ∈ used)
    {f : AllocId → AllocId} {ms : Mem} (he : Ev L ctx' env e' m (PV f ms m1 v)) :
    m2 = m1 ∧ Run L (fun k => evalRv ctx' env k (scalarE .ilp32 e e') >>= fun w => act (truth w)) m
      fun b' m1' => b' = b ∧ PM f ms m1 m1' := by
  refine ⟨truth_mem ht, ?_⟩
  unfold scalarE at hu ⊢
  cases v with
  | int k x =>
    rw [hkr.kind] at hu ⊢
    simp only at hu ⊢
    have he' := he.mono fun _ _ h => PostV.ir h
    cases hk : wide .ilp32 k with
    | true =>
      rw [hk] at hu
      cases ht
      refine Run.andThen (ev_nz hc hk hu he') ?_
      rintro _ m1' ⟨rfl, h2⟩
      refine .ok (a := x != 0) (m' := m1') ?_ ⟨rfl, h2⟩
      by_cases hx : x = 0 <;> simp [truth, hx, pure, StateT.pure, Except.pure]
    | false =>
      refine Run.andThen he' ?_
      rintro w m1' ⟨h1, h2⟩
      exact (truth_rel h1 hk ht m1').2.mono fun b' m2' ⟨k1, k2⟩ => ⟨k1, k2 ▸ h2⟩
  | ptr p =>
    have hk : kindOf e = none := hkr
    rw [hk]
    refine Run.andThen (ev_addr hc he) ?_
    rintro _ m1' ⟨⟨rfl, -⟩, h2⟩
    refine .ok (a := decide (p.addr ≠ 0)) (m' := m1') ?_ ⟨(truth_ptr ht).2.symm, h2⟩
    by_cases hx : p.addr = 0 <;> simp [truth, hx, pure, StateT.pure, Except.pure]
  | byte k x tg =>
    rw [hkr.1]
    simp only [isChar_wide hkr.2, Bool.false_eq_true, ite_false]
    refine Run.andThen he ?_
    rintro w m1' ⟨f1, h1, h2, h3⟩
    cases tg with
    | indet => cases ht
    | prov i =>
      cases ht
      exact .ok (Compiler.Kit.truth_num (h1.num_eq (x := x) rfl nofun) m1') ⟨rfl, f1, h2, h3⟩
  | _ => cases ht

/-- An integer that the lowering reduces to a register: the count of a
shift, or the integer added to a pointer. -/
theorem ev_narrow (hc : CtxR chk used gs ctx ctx') {c2 : Bool} {env : Env} {e e' : Expr} {m : Mem} {v : Value} {x : Int}
    (hkr : KR e v) (hx : v.num? = some x) (hu : ∀ g ∈ callees (narrowE .ilp32 c2 e e'), g ∈ used)
    {f : AllocId → AllocId} {ms m1 : Mem} (he : Ev L ctx' env e' m (PV f ms m1 v)) :
    Ev L ctx' env (narrowE .ilp32 c2 e e') m fun w m1' =>
      (∃ x', w.num? = some x' ∧ (∀ k y, v = .int k y → k.isChar = false → ∃ k', w = .int k' x') ∧
        (x' = x ∨ (c2 = false ∨ 0 ≤ x ∧ x < 4294967296) ∧ x' = Int.bmod x 4294967296 ∨
          c2 = true ∧ ¬ (0 ≤ x ∧ x < 4294967296) ∧ x' = 64)) ∧ PM f ms m1 m1' := by
  unfold narrowE at hu ⊢
  cases v with
  | byte k y tg =>
    have hw : wideE .ilp32 e = false := by unfold wideE; rw [hkr.1]; exact isChar_wide hkr.2
    simp only [hw, Bool.false_eq_true, ite_false]
    refine he.mono fun w m1' ⟨f1, h1, h2, h3⟩ => ⟨⟨x, h1.num_eq hx nofun, nofun, .inl rfl⟩, f1, h2, h3⟩
  | ptr | agg | void | missing => cases hx
  | int k y =>
  cases hx
  have he := he.mono fun _ _ h => PostV.ir h
  cases hw : wideE .ilp32 e with
  | true =>
    rw [hw] at hu
    have hk : wide .ilp32 k = true := by unfold wideE at hw; rw [hkr.kind] at hw; exact hw
    cases c2 with
    | false =>
      refine Ev.cast (ev_lo hc hk (fun g hg => hu g (by simpa [callees, countW] using hg)) he) ?_
      rintro _ m1' ⟨rfl, h2⟩
      refine .ok (a := .int .int (ctx'.dm.convert .int (x % 4294967296))) (m' := m1') rfl
        ⟨⟨_, rfl, fun _ _ _ _ => ⟨_, rfl⟩, .inr (.inl ⟨.inl rfl, ?_⟩)⟩, h2⟩
      rw [hc.tc.dm, convI]
      exact Int.emod_bmod ..
    | true =>
      refine Ev.cast (ev_cnt hc hk (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
      rintro _ m1' ⟨⟨rfl, hr⟩, h2⟩
      refine .ok (a := .int .int (ctx'.dm.convert .int (cntW x))) (m' := m1') rfl
        ⟨⟨_, rfl, fun _ _ _ _ => ⟨_, rfl⟩, .inr ?_⟩, h2⟩
      have hr : -9223372036854775808 ≤ x ∧ x < 18446744073709551616 := by
        rcases wide_iff.1 hk with rfl | rfl
        · rw [inRange_llong] at hr; omega
        · rw [inRange_ullong] at hr; omega
      rw [hc.tc.dm, convI]
      by_cases hx : 0 ≤ x ∧ x < 4294967296
      · refine .inl ⟨.inr hx, ?_⟩
        rw [show (cntW x : Int) = x by unfold cntW rep; split <;> omega]
      · refine .inr ⟨rfl, hx, ?_⟩
        rw [show cntW x = 64 by unfold cntW rep; split <;> omega]; rfl
  | false =>
    refine he.mono fun w m1' ⟨h1, h2⟩ => ⟨?_, h2⟩
    have hs := slim_of hkr hw k x rfl
    exact ⟨x, h1.num (by rw [hs]; decide), fun _ _ e hc => by cases e; exact ⟨k, (h1.slim hs hc).1⟩, .inl rfl⟩

/-- Without checks, `narrowE` keeps the low word. -/
theorem narrow_plain {x x' : Int} (h : x' = x ∨ (false = false ∨ 0 ≤ x ∧ x < 4294967296) ∧ x' = Int.bmod x 4294967296 ∨
    false = true ∧ ¬ (0 ≤ x ∧ x < 4294967296) ∧ x' = 64) : x' = x ∨ x' = Int.bmod x 4294967296 :=
  h.imp_right fun h => h.elim (·.2) fun h => absurd h.1 (by decide)

/-- `narrowE` keeps the count of a shift that is defined (§6.5.7p3). -/
theorem narrow_count {op : DataModel.ArithOp} {k : IntKind} {a x x' z : Int} (hs : op.isShift = true)
    (hk : wide .ilp32 k = false) (har : DataModel.ilp32.arith op k a x = .ok z)
    (h : x' = x ∨ (chk = false ∨ 0 ≤ x ∧ x < 4294967296) ∧ x' = Int.bmod x 4294967296 ∨
      chk = true ∧ ¬ (0 ≤ x ∧ x < 4294967296) ∧ x' = 64) : x' = x := by
  have hw : DataModel.ilp32.width k ≤ 32 := by unfold wide at hk; simpa using hk
  have hx : 0 ≤ x ∧ x < 32 := by
    cases op <;> first | cases hs; done | skip
    all_goals
      simp only [DataModel.arith] at har
      split at har
      · cases har
      · omega
  rcases h with h | ⟨-, h⟩ | ⟨-, h, -⟩
  · exact h
  · rw [h]; exact bmod_id (by unfold inI32; omega)
  · omega

/-! ## Conversions -/

theorem width_dvd {k : IntKind} (hk : wide .ilp32 k = false) (hb : k ≠ .bool) :
    ∃ c : Nat, 0 < c ∧ 4294967296 = 2 ^ DataModel.ilp32.width k * c ∧ 2 ^ DataModel.ilp32.width k ∣ 4294967296 := by
  cases k <;> first
    | exact absurd rfl hb
    | (cases hk; done)
    | exact ⟨16777216, by decide, by decide, by decide⟩
    | exact ⟨65536, by decide, by decide, by decide⟩
    | exact ⟨1, by decide, by decide, by decide⟩

/-- A conversion to 32 bits or less sees the low word only (§6.3.1.3). -/
theorem convert_low {k : IntKind} (hk : wide .ilp32 k = false) (hb : k ≠ .bool) (x : Int) :
    DataModel.ilp32.convert k (x % 4294967296) = DataModel.ilp32.convert k x := by
  obtain ⟨c, -, -, hd⟩ := width_dvd hk hb
  have h1 : x % 4294967296 % ((2 ^ DataModel.ilp32.width k : Nat) : Int) =
      x % ((2 ^ DataModel.ilp32.width k : Nat) : Int) :=
    Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hd)
  unfold DataModel.convert
  simp only [hb, ite_false]
  split
  · rw [← Int.emod_bmod (x := x % 4294967296), h1, Int.emod_bmod]
  · have e : (2 : Int) ^ DataModel.ilp32.width k = ((2 ^ DataModel.ilp32.width k : Nat) : Int) := by simp
    rw [e, h1]

theorem inRange_sub {k : IntKind} (hk : wide .ilp32 k = false) {x : Int} (h : DataModel.ilp32.inRange k x) :
    (DataModel.ilp32.isSigned k = true → inI32 x) ∧
      (DataModel.ilp32.isSigned k = false → 0 ≤ x ∧ x < 4294967296) := by
  revert h
  unfold DataModel.inRange inI32
  cases k <;> first
    | (cases hk; done)
    | (simp only [DataModel.minValue, DataModel.maxValue, DataModel.isSigned, DataModel.width, DataModel.sizeOf,
        DataModel.ilp32, DataModel.charBit, ite_true, ite_false, Bool.false_eq_true]
       intro h
       constructor <;> intro hs <;> first | (cases hs; done) | omega)

theorem castVal_ptr_int {c : Ctx Stmt} {k : IntKind} (hk : k ≠ .bool) {p : Pointer} {m m1 : Mem} {r : Value}
    (h : castVal c (.int k) (.ptr p) m = .ok (r, m1)) : r = .int k p.addr ∧ exposeAddr p m = .ok (p.addr, m1) ∧
      c.dm.inRange k p.addr := by
  have e : castVal c (.int k) (.ptr p) =
      (do let a ← exposeAddr p
          if decide (c.dm.inRange k a) then return .int k a else throw (.ub .ptrToIntRange) : Act Value) := by
    cases k <;> first | rfl | exact absurd rfl hk
  rw [e] at h
  obtain ⟨a, m2, h1, h2⟩ := bind_ok h
  have he := exposeAddr_eq p m
  rw [he] at h1; cases h1
  split at h2
  · rename_i hr
    cases h2
    exact ⟨rfl, he, of_decide_eq_true hr⟩
  · cases h2

/-- The functions that extend a word. -/
theorem sext_gives {x : Int} (h : inI32 x) : Gives "sext" S [I] [.i x] (pr (rep x)) := ⟨_, rfl, rfl, h, rfl⟩
theorem zext_gives {n : Nat} (h : n < 4294967296) : Gives "zext" S [U] [.u n] (pr n) := ⟨_, rfl, rfl, h, rfl⟩

/-- An integer that fits a register, converted to a wide kind (§6.3.1.3). -/
theorem ev_ext (hc : CtxR chk used gs ctx ctx') {env : Env} {ks kd : IntKind} {e' : Expr} (hks : wide .ilp32 ks = false)
    (hkd : wide .ilp32 kd = true) {m : Mem} {x : Int} {m1 : Mem}
    (hu : ∀ g ∈ callees (if DataModel.ilp32.isSigned ks = true then
        callF "sext" S [I] [if ks == .int then e' else .cast (.int ks) I e']
      else callF "zext" S [U] [if ks == .uint then e' else .cast (.int ks) U e']), g ∈ used)
    {f : AllocId → AllocId} {ms : Mem}
    (he' : Ev L ctx' env e' m fun w m1' => (w.num? = some x ∧ DataModel.ilp32.inRange ks x ∧
      (ks.isChar = false → w = .int ks x)) ∧ PM f ms m1 m1') :
    Ev L ctx' env (if DataModel.ilp32.isSigned ks = true then
        callF "sext" S [I] [if ks == .int then e' else .cast (.int ks) I e']
      else callF "zext" S [U] [if ks == .uint then e' else .cast (.int ks) U e']) m
      (PV f ms m1 (.int kd (DataModel.ilp32.convert kd x))) := by
  have hcr := conv_range kd x
  by_cases hsg : DataModel.ilp32.isSigned ks = true
  · simp only [hsg, ite_true] at hu ⊢
    have ha : Ev L ctx' env (if ks == .int then e' else .cast (.int ks) I e') m fun w m1' =>
        (w = .int .int x ∧ inI32 x) ∧ PM f ms m1 m1' := by
      by_cases hi : ks = .int
      · subst hi
        simp only [beq_self_eq_true, ite_true]
        exact he'.mono fun w m1' ⟨⟨_, h3, h1⟩, h2⟩ => ⟨⟨h1 rfl, (inRange_sub hks h3).1 hsg⟩, h2⟩
      · have : (ks == .int) = false := by simpa using hi
        simp only [this, Bool.false_eq_true, ite_false]
        refine Ev.cast he' ?_
        rintro w m1' ⟨⟨h1, h3, -⟩, h2⟩
        have h4 := (inRange_sub hks h3).1 hsg
        refine .ok (Compiler.Kit.castVal_num rfl h1 m1') ⟨⟨?_, h4⟩, h2⟩
        rw [hc.tc.dm, convI, bmod_id h4]
    refine (ev_callF1 hc (hu _ (by simp [callF, callees])) rfl ha (Q := IR kd (DataModel.ilp32.convert kd x))
      fun v ⟨h1, h3⟩ => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
    refine ⟨_, _, sext_gives h3, ⟨_, _, h1, (bmod_id h3).symm⟩, fun w hw => .ofWide hkd hcr ?_⟩
    rw [rep_convert (wide_iff.1 hkd)]; exact hw
  · have hsg : DataModel.ilp32.isSigned ks = false := by simpa using hsg
    simp only [hsg, Bool.false_eq_true, ite_false] at hu ⊢
    have ha : Ev L ctx' env (if ks == .uint then e' else .cast (.int ks) U e') m fun w m1' =>
        (w = .int .uint x ∧ 0 ≤ x ∧ x < 4294967296) ∧ PM f ms m1 m1' := by
      by_cases hi : ks = .uint
      · subst hi
        simp only [beq_self_eq_true, ite_true]
        exact he'.mono fun w m1' ⟨⟨_, h3, h1⟩, h2⟩ => ⟨⟨h1 rfl, (inRange_sub hks h3).2 hsg⟩, h2⟩
      · have : (ks == .uint) = false := by simpa using hi
        simp only [this, Bool.false_eq_true, ite_false]
        refine Ev.cast he' ?_
        rintro w m1' ⟨⟨h1, h3, -⟩, h2⟩
        have h4 := (inRange_sub hks h3).2 hsg
        refine .ok (Compiler.Kit.castVal_num rfl h1 m1') ⟨⟨?_, h4⟩, h2⟩
        rw [hc.tc.dm, convU, Int.emod_eq_of_lt h4.1 h4.2]
    refine (ev_callF1 hc (hu _ (by simp [callF, callees])) rfl ha (Q := IR kd (DataModel.ilp32.convert kd x))
      fun v ⟨h1, h3⟩ => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
    refine ⟨_, _, zext_gives (n := x.toNat) (by omega), ⟨_, _, h1, by omega⟩, fun w hw => .ofWide hkd hcr ?_⟩
    rw [rep_convert (wide_iff.1 hkd)]
    have : rep x = x.toNat := by unfold rep; omega
    rw [this]; exact hw

/-- **A conversion** (§6.3.1.2, §6.3.1.3, §6.3.2.2, §6.3.2.3). -/
theorem ev_castE (hc : CtxR chk used gs ctx ctx') {env : Env} {s d : CType} {e e' : Expr} (hs : srcOk s d e = true)
    (hd : tyOk d = true) {m : Mem} {v r : Value} (hkr : KR e v) {m1 m2 : Mem} (hv : castVal ctx d v m1 = .ok (r, m2))
    (hu : ∀ g ∈ callees (castE .ilp32 s d e'), g ∈ used) {f : AllocId → AllocId} {ms : Mem}
    (he : Ev L ctx' env e' m (PV f ms m1 v)) :
    KR (.cast s d e) r ∧ Ev L ctx' env (castE .ilp32 s d e') m (PV f ms m2 r) := by
  -- a conversion that stays one
  have keep : ∀ (s' : CType), (∀ k, d = .int k → wide .ilp32 k = false) → (d ≠ .void → Slim v) →
      (d = .int .bool → ∀ p, v ≠ .ptr p) →
      Ev L ctx' env (.cast s' (ty .ilp32 d) e') m (PV f ms m2 r) := fun s' h1 h2 h3 => by
    refine Ev.cast he ?_
    rintro w m1' ⟨f1, k1, k2, k3⟩
    exact (castVal_rel hc hd h1 k2 k1 h2 h3 hv).mono fun _ _ h => .trans k3 h
  -- the kind of the result
  have hkind : KR (.cast s d e) r := by
    cases d with
    | int k =>
      cases v with
      | int ks x => rw [castVal_int] at hv; cases hv; rfl
      | ptr p =>
        by_cases hk : k = .bool
        · subst hk
          have e : castVal ctx (.int .bool) (.ptr p) =
            (truth (.ptr p) >>= fun b => pure (.int .bool (if b then 1 else 0)) : Act Value) := rfl
          rw [e] at hv
          obtain ⟨b, m3, h1, h2⟩ := bind_ok hv
          cases h2; rfl
        · rw [(castVal_ptr_int hk hv).1]; rfl
      | byte ks x tg =>
        rw [Compiler.Kit.castVal_int_byte] at hv
        split at hv
        · rename_i hch; cases hv; exact ⟨rfl, hch⟩
        · cases tg <;> cases hv; rfl
      | _ => cases k <;> cases hv
    | void => have : r = .void := by cases v <;> (cases hv; rfl)
              rw [this]; rfl
    | pointer q t =>
      cases v with
      | int ks x => cases hv; rfl
      | ptr p =>
        have e : castVal ctx (.pointer q t) (.ptr p) =
          (match sizeAlign ctx.dm ctx.tenv t with
          | some (_, al) =>
            if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw (.ub .misaligned) else return .ptr p
          | none => return .ptr p : Act Value) := rfl
        rw [e] at hv
        cases hz : sizeAlign ctx.dm ctx.tenv t with
        | none => rw [hz] at hv; cases hv; rfl
        | some z =>
          rw [hz] at hv
          simp only at hv
          split at hv
          · cases hv
          · cases hv; rfl
      | byte ks x tg => cases tg <;> cases hv; rfl
      | _ => cases hv
    | _ => cases v <;> cases hv
  refine ⟨hkind, ?_⟩
  -- conversion to `void`
  by_cases hdv : d = .void
  · subst hdv
    have e : castE .ilp32 s .void e' = .cast (ty .ilp32 s) .void e' := by unfold castE; rfl
    rw [e]
    have := keep (ty .ilp32 s) nofun (fun h => absurd rfl h) nofun
    rwa [show ty .ilp32 .void = .void by simp [ty]] at this
  have hmis : v ≠ .missing := by
    rintro rfl
    cases d with
    | int k => cases k <;> cases hv
    | void => exact hdv rfl
    | _ => cases hv
  cases s with
  | int ks =>
    have hse : kindOf e = some ks := by simpa [srcOk] using hs
    have hvk : (∃ x, v = .int ks x) ∨ ks.isChar = true ∧ ∃ x tg, v = .byte ks x tg := by
      cases v with
      | int k x => have := hkr.kind; rw [hse] at this; cases this; exact .inl ⟨x, rfl⟩
      | missing => exact absurd rfl hmis
      | byte k x tg =>
        obtain ⟨h1, h2⟩ := hkr
        rw [hse] at h1; cases h1
        exact .inr ⟨h2, x, tg, rfl⟩
      | _ => have h : kindOf e = none := hkr; rw [hse] at h; cases h
    rcases hvk with ⟨x, rfl⟩ | ⟨hch, x, tg, rfl⟩
    rotate_left
    · -- a value that carries a byte
      have hks : wide .ilp32 ks = false := isChar_wide hch
      cases d with
      | int kd =>
        unfold castE at hu ⊢
        simp only [hks, Bool.false_eq_true, ite_false] at hu ⊢
        by_cases hkd : wide .ilp32 kd = true
        · simp only [hkd, ite_true] at hu ⊢
          have hkc : ¬ kd.isChar = true := fun h => by rw [isChar_wide h] at hkd; cases hkd
          rw [Compiler.Kit.castVal_int_byte, ite_eq_right hkc] at hv
          cases tg with
          | indet => cases hv
          | prov i =>
            cases hv
            rw [hc.dm]
            exact ev_ext hc hks hkd hu (he.mono fun w m1' ⟨f1, h1, h2, h3⟩ =>
              ⟨⟨h1.num_eq rfl nofun, h1.2.1, fun h => by rw [hch] at h; cases h⟩, f1, h2, h3⟩)
        · have hkd : wide .ilp32 kd = false := by simpa using hkd
          simp only [hkd, Bool.false_eq_true, ite_false] at hu ⊢
          have := keep (.int ks) (fun k h => by cases h; exact hkd) (fun _ => nofun) (fun _ _ => nofun)
           
          rwa [ty_int, hkd] at this
      | pointer q t =>
        unfold castE at hu ⊢
        simp only [hks, Bool.false_eq_true, ite_false] at hu ⊢
        exact keep (.int ks) nofun (fun _ => nofun) nofun
      | void => exact absurd rfl hdv
      | _ => cases hv
    have he0 := he
    have he : Ev L ctx' env e' m fun w m1' => IR ks x w ∧ PM f ms m1 m1' := he.mono fun _ _ h => PostV.ir h
    cases d with
    | int kd =>
      rw [castVal_int, hc.dm] at hv; cases hv
      have hcr := conv_range kd x
      unfold castE at hu ⊢
      by_cases hks : wide .ilp32 ks = true
      · simp only [hks, ite_true] at hu ⊢
        by_cases hkd : wide .ilp32 kd = true
        · simp only [hkd, ite_true] at hu ⊢
          refine he.mono fun w m1' ⟨h1, h2⟩ => h2.ir (.ofWide hkd hcr ?_)
          rw [rep_convert (wide_iff.1 hkd)]; exact (h1.wide hks).1
        have hkd : wide .ilp32 kd = false := by simpa using hkd
        simp only [hkd, Bool.false_eq_true, ite_false] at hu ⊢
        by_cases hb : kd = .bool
        · subst hb
          simp only [beq_self_eq_true, ite_true] at hu ⊢
          refine Ev.cast (ev_nz hc hks (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
          rintro _ m1' ⟨rfl, h2⟩
          refine .ok (castVal_int ..) (h2.ir ?_)
          rw [hc.tc.dm]
          have : DataModel.ilp32.convert .bool (if x ≠ 0 then 1 else 0) = DataModel.ilp32.convert .bool x := by
            unfold DataModel.convert; by_cases hx : x = 0 <;> simp [hx]
          rw [this]; exact .int rfl hcr
        have hb' : (kd == .bool) = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ite_false] at hu ⊢
        by_cases hu2 : kd = .uint
        · subst hu2
          simp only [beq_self_eq_true, ite_true] at hu ⊢
          refine (ev_lo hc hks hu he).mono fun w m1' ⟨h1, h2⟩ => h2.ir ?_
          rw [h1, ← convU]; exact .int rfl hcr
        have hu2' : (kd == .uint) = false := by simpa using hu2
        simp only [hu2', Bool.false_eq_true, ite_false] at hu ⊢
        refine Ev.cast (ev_lo hc hks (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
        rintro _ m1' ⟨rfl, h2⟩
        refine .ok (castVal_int ..) (h2.ir ?_)
        rw [hc.tc.dm, convert_low hkd hb]; exact .int hkd hcr
      · have hks : wide .ilp32 ks = false := by simpa using hks
        simp only [hks, Bool.false_eq_true, ite_false] at hu ⊢
        by_cases hkd : wide .ilp32 kd = true
        · simp only [hkd, ite_true] at hu ⊢
          exact ev_ext hc hks hkd hu (he.mono fun w m1' ⟨h1, h2⟩ =>
            ⟨⟨h1.num (by rw [hks]; decide), h1.1, fun h => (h1.slim hks h).1⟩, h2⟩)
        · have hkd : wide .ilp32 kd = false := by simpa using hkd
          simp only [hkd, Bool.false_eq_true, ite_false] at hu ⊢
          have := keep (.int ks) (fun k h => by cases h; exact hkd) (fun _ k y h => by cases h; exact hks) (fun _ _ => nofun)
           
          rwa [ty_int, hkd] at this
    | pointer q t =>
      unfold castE at hu ⊢
      by_cases hks : wide .ilp32 ks = true
      · simp only [hks, ite_true] at hu ⊢
        cases hv
        refine Ev.cast (ev_lo hc hks (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
        rintro _ m1' ⟨rfl, h2⟩
        rw [ty_ptr]
        obtain ⟨f1, k1, k2⟩ := h2
        refine .ok (a := .ptr (m1'.intToPtr (ctx'.dm.convert .ulong (x % 4294967296)).toNat)) (m' := m1') rfl
          ⟨f1, ⟨_, rfl, ?_⟩, k1, k2⟩
        rw [hc.dm, hc.tc.dm, convUlong, convUlong, Int.emod_emod]
        exact intToPtr_rel k1.mr (by omega)
      · have hks : wide .ilp32 ks = false := by simpa using hks
        simp only [hks, Bool.false_eq_true, ite_false] at hu ⊢
        exact keep (.int ks) nofun (fun _ k y h => by cases h; exact hks) nofun
    | void => exact absurd rfl hdv
    | _ => cases hv
  | pointer q t =>
    have hse : kindOf e = none := by simpa [srcOk] using hs
    have hsl : Slim v := fun k x hx => by subst hx; have := hkr.kind; rw [hse] at this; cases this
    cases d with
    | int kd =>
      unfold castE at hu ⊢
      cases v with
      | ptr p =>
        by_cases hb : kd = .bool
        · subst hb
          simp only [beq_self_eq_true, ite_true] at hu ⊢
          have e : castVal ctx (.int .bool) (.ptr p) =
            (truth (.ptr p) >>= fun b => pure (.int .bool (if b then 1 else 0)) : Act Value) := rfl
          rw [e] at hv
          obtain ⟨b, m3, h1, h2⟩ := bind_ok hv
          obtain ⟨rfl, rfl⟩ := pure_ok h2
          obtain ⟨rfl, rfl⟩ := truth_ptr h1
          refine Ev.cast (ev_addr hc he) ?_
          rintro _ m1' ⟨⟨rfl, hlt⟩, h2⟩
          refine .ok (castVal_int ..) (h2.ir ?_)
          rw [hc.tc.dm]
          have : DataModel.ilp32.convert .bool (p.addr : Int) = if decide (p.addr ≠ 0) = true then 1 else 0 := by
            unfold DataModel.convert; by_cases hx : p.addr = 0 <;> simp [hx]
          rw [← this]; exact .int rfl (conv_range .bool _)
        have hb' : (kd == .bool) = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ite_false] at hu ⊢
        by_cases hkd : wide .ilp32 kd = true
        · simp only [hkd, ite_true] at hu ⊢
          obtain ⟨rfl, h1, h2⟩ := castVal_ptr_int hb hv
          rw [hc.dm] at h2
          refine (ev_callF1 hc (P := fun w => w = .int .uint p.addr ∧ p.addr < 4294967296) (Q := IR kd p.addr) (m1 := m2)
            (hu _ (by simp [callF, callees])) rfl ?_ fun w ⟨h3, h4⟩ =>
              ⟨_, _, zext_gives h4, ⟨_, _, h3, by omega⟩, fun w hw => .ofWide hkd h2 (by
                rw [rep_nat (by omega)]; exact hw)⟩).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
          refine Ev.cast he ?_
          rintro w m1' ⟨f1, ⟨q', rfl, hq⟩, k2, k3⟩
          obtain ⟨-, -, m2', h5, h6, h7⟩ := exposeAddr_rel k2 hq h1
          refine .ok (a := .int .uint p.addr) (m' := m2') ?_ ⟨⟨rfl, hq.lt⟩, f1, h6, k3.trans h7⟩
          have hin : ctx'.dm.inRange .uint p.addr := by rw [hc.tc.dm, inRange_uint]; have := hq.lt; omega
          show (do let a ← exposeAddr q'
                   if decide (ctx'.dm.inRange .uint a) then return .int .uint a
                   else throw (.ub .ptrToIntRange) : Act Value) m1' = _
          simp only [bind, StateT.bind, Except.bind, h5, hin, decide_true, ite_true]; rfl
        · have hkd : wide .ilp32 kd = false := by simpa using hkd
          simp only [hkd, Bool.false_eq_true, ite_false] at hu ⊢
          have := keep (ty .ilp32 (.pointer q t)) (fun k h => by cases h; exact hkd) (fun _ => hsl)
            (fun h => by cases h; exact absurd rfl hb)
          rwa [ty_int, hkd] at this
      | int k x => have := hkr.kind; rw [hse] at this; cases this
      | missing => exact absurd rfl hmis
      | byte => have := hkr.1; rw [hse] at this; cases this
      | _ => cases kd <;> cases hv
    | pointer q2 t2 => unfold castE at hu ⊢; exact keep _ nofun (fun _ => hsl) nofun
    | void => exact absurd rfl hdv
    | _ => cases v <;> cases hv
  | _ =>
    exact absurd (by simpa [srcOk] using hs) hdv

/-! ## The count of a shift -/

/-- What the count `x` of a shift is in the lowered program: the count, if the shift of a wide integer is defined
for it (§6.5.7p3), and with checks another one for which it is not, if it is not. -/
def CntR (chk : Bool) (x : Int) (n : Nat) : Prop :=
  n < 4294967296 ∧ (0 ≤ x ∧ x < 64 → n = x.toNat) ∧ (chk = true → n < 64 → 0 ≤ x ∧ x < 64)

omit hL in
theorem inRange_i64 {k : IntKind} {x : Int} (h : DataModel.ilp32.inRange k x) :
    -9223372036854775808 ≤ x ∧ x < 18446744073709551616 := by
  revert h
  unfold DataModel.inRange
  cases k <;> simp only [DataModel.minValue, DataModel.maxValue, DataModel.isSigned, DataModel.width, DataModel.sizeOf,
    DataModel.ilp32, DataModel.charBit, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- The count of a shift of a wide integer. -/
theorem ev_count (hc : CtxR chk used gs ctx ctx') {env : Env} {e e' : Expr} {m : Mem} {k : IntKind}
    {x : Int} (hkr : KR e (.int k x)) (hc1 : k.isChar = false) (hu : ∀ g ∈ callees (countE .ilp32 chk e e'), g ∈ used)
    {f : AllocId → AllocId} {ms m1 : Mem} (he : Ev L ctx' env e' m (PV f ms m1 (.int k x))) :
    Ev L ctx' env (countE .ilp32 chk e e') m fun w m1' => (∃ n, HA (.u n) w ∧ CntR chk x n) ∧ PM f ms m1 m1' := by
  have he : Ev L ctx' env e' m fun w m1' => IR k x w ∧ PM f ms m1 m1' := he.mono fun _ _ h => PostV.ir h
  unfold countE at hu ⊢
  cases hw : wideE .ilp32 e with
  | true =>
    rw [hw] at hu
    have hk : wide .ilp32 k = true := by unfold wideE at hw; rw [hkr.kind] at hw; exact hw
    cases chk with
    | false =>
      refine (ev_lo hc hk hu he).mono fun w m1' ⟨h1, h2⟩ => ⟨⟨_, ⟨_, _, h1, rfl⟩, ?_⟩, h2⟩
      exact ⟨by omega, by omega, nofun⟩
    | true =>
      refine (ev_cnt hc hk hu he).mono fun w m1' ⟨h1, h2⟩ => ⟨⟨_, ⟨_, _, h1.1, rfl⟩, ?_⟩, h2⟩
      have h64 := inRange_i64 h1.2
      unfold CntR cntW rep; split <;> omega
  | false =>
    have hk : wide .ilp32 k = false := slim_of hkr hw k x rfl
    have hr : DataModel.ilp32.inRange k x → CntR chk x (x % 4294967296).toNat := fun h => by
      have := inRange_sub hk h
      have h32 : -2147483648 ≤ x ∧ x < 4294967296 := by
        unfold inI32 at this
        cases hs : DataModel.ilp32.isSigned k <;> simp only [hs, forall_const, reduceCtorEq, false_implies] at this <;> omega
      exact ⟨by omega, by omega, by omega⟩
    have hc' : Ev L ctx' env (.cast (.int k) U e') m fun w m1' => (∃ n, HA (.u n) w ∧ CntR chk x n) ∧ PM f ms m1 m1' := by
      refine Ev.cast he ?_
      rintro w m1' ⟨h1, h2⟩
      refine .ok (a := .int .uint (ctx'.dm.convert .uint x)) (m' := m1') (by rw [(h1.slim hk hc1).1]; rfl)
        ⟨⟨_, ⟨_, _, rfl, ?_⟩, hr h1.1⟩, h2⟩
      rw [hc.tc.dm, convU, Int.emod_emod]
    simp only [Bool.false_eq_true, ite_false, hkr.kind]
    split
    · exact he.mono fun w m1' ⟨h1, h2⟩ => ⟨⟨_, ⟨_, x, (h1.slim hk hc1).1, rfl⟩, hr h1.1⟩, h2⟩
    · rename_i k' _ h; cases h; exact hc'
    · rename_i h; cases h

/-! ## Operators -/

theorem opName_some (op : DataModel.ArithOp) (sg : Bool) :
    (F ("__safecc_ll_" ++ opName chk op sg)).isSome = true := by cases chk <;> cases op <;> cases sg <;> rfl
theorem cmpName_some (op : DataModel.CmpOp) (sg : Bool) :
    (F ("__safecc_ll_" ++ cmpName op sg)).isSome = true := by cases op <;> cases sg <;> rfl

theorem binopVal_ok {c : Ctx Stmt} {op : DataModel.ArithOp} {k : IntKind} {a : Int} {v r : Value} {m m1 : Mem}
    (h : binopVal c op k a v m = .ok (r, m1)) : m1 = m ∧ ∃ k' b z, v = .int k' b ∧ (op.isShift = false → k' = k) ∧
      c.dm.arith op k a b = .ok z ∧ r = .int k z := by
  unfold binopVal at h
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  have hb : m2 = m ∧ ∃ k', v = .int k' b ∧ (op.isShift = false → k' = k) := by
    cases hs : op.isShift with
    | true =>
      rw [hs] at h1
      simp only [ite_true] at h1
      obtain ⟨⟨k', rfl⟩, rfl⟩ := Compiler.Kit.asPromInt_ok h1
      exact ⟨rfl, k', rfl, nofun⟩
    | false =>
      rw [hs] at h1
      simp only [Bool.false_eq_true, ite_false] at h1
      obtain ⟨rfl, rfl⟩ := asIntOf_ok h1
      exact ⟨rfl, k, rfl, fun _ => rfl⟩
  obtain ⟨rfl, k', rfl, hk⟩ := hb
  cases ha : c.dm.arith op k a b with
  | error e => simp only [ha, liftUB, bind, StateT.bind, Except.bind] at h2; cases h2
  | ok z =>
    simp only [ha, liftUB, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h2
    cases h2
    exact ⟨rfl, k', b, z, rfl, hk, ha, rfl⟩

/-- **A binary operator** (§6.5.5 to §6.5.7, §6.5.10 to §6.5.12). -/
theorem ev_arithE (hc : CtxR chk used gs ctx ctx') {env : Env} {op : DataModel.ArithOp} {k : IntKind} {e2 a' b' : Expr}
    {m : Mem} {x : Int} {v r : Value} (hkr : KR e2 v) (hch : k.isChar = false)
    (hpr : promoted e2 = true) {f : AllocId → AllocId} {ms m1 m2 m3 : Mem}
    (h : binopVal ctx op k x v m2 = .ok (r, m3))
    (hu : ∀ g ∈ callees (arithE .ilp32 chk op k a' b' e2), g ∈ used)
    (ha : Ev L ctx' env a' m fun w m1' => IR k x w ∧ PM f ms m1 m1')
    (hb : ∀ f1 m1', RR f1 m1 m1' → Ext f ms f1 m1 → Ev L ctx' env b' m1' (PV f1 m1 m2 v)) :
    m3 = m2 ∧ (∃ z, r = .int k z) ∧
      Ev L ctx' env (arithE .ilp32 chk op k a' b' e2) m (PV f ms m2 r) := by
  obtain ⟨rfl, k', b, z, rfl, hkk, har, rfl⟩ := binopVal_ok h
  refine ⟨rfl, ⟨z, rfl⟩, ?_⟩
  rw [hc.dm] at har
  have hbv := hb
  have hpr : k'.isChar = false := by unfold promoted at hpr; rw [hkr.kind] at hpr; simpa using hpr
  have hb := fun f1 m1' h h' => (hb f1 m1' h h').mono fun _ _ h => PostV.ir h
  unfold arithE at hu ⊢
  by_cases hk : wide .ilp32 k = true
  · simp only [hk, ite_true] at hu ⊢
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu ⊢
      -- the count is that of a defined shift
      have hcnt : 0 ≤ b ∧ b < 64 := by
        have hw : DataModel.ilp32.width k = 64 := by rcases wide_iff.1 hk with rfl | rfl <;> rfl
        cases op <;> first | cases hs; done | skip
        all_goals
          simp only [DataModel.arith, hw] at har
          split at har
          · cases har
          · omega
      refine (ev_callF2 hc (hu _ (by simp [callF, callees])) (opName_some _ _) ha (Q := IR k z) (fun f1 m1' hr hx =>
        (ev_count hc hkr hpr (fun g hg => hu g (by simp [callF, callees, calleesL, hg])) (hbv f1 m1' hr hx)).mono
          (Q := fun w m2' => HA (.u b.toNat) w ∧ PM f1 m1 m3 m2') fun w m2' ⟨⟨n, h1, h2⟩, h3⟩ => ⟨h2.2.1 hcnt ▸ h1, h3⟩)
        fun w1 w2 h1 h2 => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
      have := arith_spec (chk := chk) (wide_iff.1 hk) h1.1 (by rw [hs]; nofun) har
      rw [hs] at this
      simp only [ite_true] at this
      have hz := DataModel.arith_inRange' _ op k x b z (width_pos k) h1.1 (by rw [hs]; nofun) har
      exact ⟨_, _, _, this.2.2, h1.ha hk, h2, fun w hw => .ofWide hk hz hw⟩
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at hu ⊢
      obtain rfl := hkk hs
      refine (ev_callF2 hc (hu _ (by simp [callF, callees])) (opName_some _ _) ha hb (Q := IR k' z)
        fun w1 w2 h1 h2 => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
      have := arith_spec (chk := chk) (wide_iff.1 hk) h1.1 (fun _ => h2.1) har
      rw [hs] at this
      simp only [Bool.false_eq_true, ite_false] at this
      have hz := DataModel.arith_inRange' _ op k' x b z (width_pos k') h1.1 (fun _ => h2.1) har
      exact ⟨_, _, _, this, h1.ha hk, h2.ha hk, fun w hw => .ofWide hk hz hw⟩
  · have hk : wide .ilp32 k = false := by simpa using hk
    simp only [hk, Bool.false_eq_true, ite_false] at hu ⊢
    refine Run.succ (d := fun f => evalRv ctx' env f a' >>= fun v1 => act (asIntOf k v1) >>= fun x =>
      evalRv ctx' env f (if op.isShift then narrowE .ilp32 chk e2 b' else b') >>= fun v2 =>
        act (binopVal ctx' op k x v2)) (fun f => by rw [evalRv]) ?_
    refine Run.bind ha ?_
    rintro w1 m1' ⟨h1, f1, h2, h3⟩
    obtain ⟨rfl, hx⟩ := h1.slim hk hch
    refine Run.bind (Run.act (P := fun y m' => y = x ∧ m' = m1') (.ok (asIntOf_self ..) ⟨rfl, rfl⟩)) ?_
    rintro _ m1' ⟨rfl, rfl⟩
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu ⊢
      refine Run.andThen (ev_narrow hc hkr rfl (fun g hg => hu g (by simp [callees, hg])) (hbv f1 _ h2 h3)) ?_
      rintro w m2' ⟨⟨b', -, hform, hb'⟩, h5⟩
      obtain ⟨k2, rfl⟩ := hform _ _ rfl hpr
      have hcnt : b' = b := narrow_count hs hk har hb'
      subst hcnt
      obtain ⟨-, -, h6, h7⟩ := binopVal_rel (f := id) (n := 0) hc hk hch hx (w := .int k2 b')
        (by rw [hs]; simp only [ite_true]; rintro k3 y h; cases h; exact ⟨k2, rfl⟩) h m2'
      exact .ok h6 ((PostM.trans h3 h5).ir h7)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hu ⊢
      refine Run.andThen (hb f1 _ h2 h3) ?_
      rintro w m2' ⟨h4, h5⟩
      obtain ⟨-, -, h6, h7⟩ := binopVal_rel (f := id) (n := 0) hc hk hch hx (w := w) (by rw [hs]; exact h4) h m2'
      exact .ok h6 ((PostM.trans h3 h5).ir h7)

theorem cmpVal_ok {op : DataModel.CmpOp} {k : IntKind} {a : Int} {v r : Value} {m m1 : Mem}
    (h : cmpVal op k a v m = .ok (r, m1)) : m1 = m ∧ ∃ b, v = .int k b ∧ r = .int .int (DataModel.cmp op a b) := by
  unfold cmpVal at h
  obtain ⟨b, m2, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := asIntOf_ok h1
  cases h2
  exact ⟨rfl, b, rfl, rfl⟩

/-- **A comparison** (§6.5.8, §6.5.9) at a wide kind. -/
theorem ev_cmpW (hc : CtxR chk used gs ctx ctx') {env : Env} {op : DataModel.CmpOp} {k : IntKind}
    (hk : wide .ilp32 k = true) {a' b' : Expr} {m : Mem} {x y : Int} {f : AllocId → AllocId} {ms m1 m2 : Mem}
    (hu : ∀ g ∈ callees (callF (cmpName op (DataModel.ilp32.isSigned k)) I [S, S] [a', b']), g ∈ used)
    (ha : Ev L ctx' env a' m fun w m1' => IR k x w ∧ PM f ms m1 m1')
    (hb : ∀ f1 m1', RR f1 m1 m1' → Ext f ms f1 m1 → Ev L ctx' env b' m1' fun w m2' => IR k y w ∧ PM f1 m1 m2 m2') :
    Ev L ctx' env (callF (cmpName op (DataModel.ilp32.isSigned k)) I [S, S] [a', b']) m fun w m2' =>
      IR .int (DataModel.cmp op x y) w ∧ PM f ms m2 m2' :=
  ev_callF2 hc (hu _ (by simp [callF, callees])) (cmpName_some _ _) ha hb fun w1 w2 h1 h2 =>
    ⟨_, _, _, cmp_spec (wide_iff.1 hk) h1.1 h2.1, h1.ha hk, h2.ha hk, fun w hw => by
      rw [hw.1]; exact .int rfl (cmp_range _ _ _)⟩

/-- **`-` and `~`** (§6.5.3.3) at a wide kind. -/
theorem ev_unopW (hc : CtxR chk used gs ctx ctx') {env : Env} {op : UnOp} {k : IntKind} (hk : wide .ilp32 k = true)
    {a' : Expr} {m : Mem} {v r : Value} {f : AllocId → AllocId} {ms m1 m2 : Mem}
    (h : unopVal ctx op k v m1 = .ok (r, m2))
    (hu : ∀ g ∈ callees (callF (unName chk op (DataModel.ilp32.isSigned k)) S [S] [a']), g ∈ used)
    (ha : Ev L ctx' env a' m (PV f ms m1 v)) :
    m2 = m1 ∧ (∃ z, r = .int k z) ∧
      Ev L ctx' env (callF (unName chk op (DataModel.ilp32.isSigned k)) S [S] [a']) m (PV f ms m1 r) := by
  unfold unopVal at h
  obtain ⟨x, m3, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := asIntOf_ok h1
  have ha := ha.mono fun _ _ h => PostV.ir h
  rw [hc.dm] at h2
  cases op with
  | neg =>
    cases hn : DataModel.ilp32.neg k x with
    | error e => simp only [hn, liftUB, bind, StateT.bind, Except.bind] at h2; cases h2
    | ok z =>
      simp only [hn, liftUB, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h2
      cases h2
      refine ⟨rfl, ⟨z, rfl⟩, (ev_callF1 hc (hu _ (by simp [callF, callees])) (by cases chk <;> cases DataModel.ilp32.isSigned k <;> rfl) ha (Q := IR k z)
        fun w hw => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1⟩
      exact ⟨_, _, neg_spec (wide_iff.1 hk) hw.1 hn, hw.ha hk, fun w hw =>
        .ofWide hk (DataModel.wrapOrOverflow_inRange _ _ _ _ (width_pos k) hn) hw⟩
  | bnot =>
    cases h2
    refine ⟨rfl, ⟨_, rfl⟩, (ev_callF1 hc (hu _ (by simp [callF, callees])) rfl ha (Q := IR k (DataModel.ilp32.bnot k x))
      fun w hw => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1⟩
    exact ⟨_, _, bnot_spec (wide_iff.1 hk) x, hw.ha hk, fun w hw =>
      .ofWide hk (DataModel.ofBits_inRange _ _ _ (width_pos k)) hw⟩

/-- **A constant** (§6.4.4.1) of a wide kind. -/
theorem ev_constW (hc : CtxR chk used gs ctx ctx') {env : Env} {k : IntKind} (hk : wide .ilp32 k = true) {x : Int}
    (hx : DataModel.ilp32.inRange k x) (hu : ∀ g ∈ callees (constE x), g ∈ used) {f : AllocId → AllocId} {m m' : Mem}
    (hr : RR f m m') : Ev L ctx' env (constE x) m' (PV f m m (.int k x)) := by
  have hl := rep_lt x
  have e : (x % 2 ^ 64).toNat = rep x := rfl
  unfold constE at hu ⊢
  simp only [e] at hu ⊢
  have ev1 : ∀ (n : Nat) {f1 : AllocId → AllocId} {m1' : Mem}, n < 4294967296 → RR f1 m m1' →
      Ev L ctx' env (.intConst .uint (n : Nat)) m1' fun w m2' => w = .int .uint n ∧ PM f1 m m m2' :=
    fun n _ _ hn hr => Ev.const hc ((inRange_uint _).2 (by omega)) ⟨rfl, .refl hr⟩
  refine (ev_callF2 hc (hu _ (by simp [callF, callees])) rfl (ev1 (rep x % 2 ^ 32) (by omega) hr) (Q := IR k x)
    (fun f1 m1' hr1 _ => ev1 (rep x / 2 ^ 32) (by omega) hr1) ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
  rintro _ _ rfl rfl
  refine ⟨.u (rep x % 2 ^ 32), .u (rep x / 2 ^ 32), pr (rep x), ⟨_, rfl, rfl, ⟨by omega, by omega⟩, rfl⟩,
    ⟨_, _, rfl, by omega⟩, ⟨_, _, rfl, by omega⟩, fun w hw => .ofWide hk hx hw⟩

/-! ## The functions that an operation calls -/

theorem callees_castE {s d : CType} {e' : Expr} {P : Ident → Prop} (h : ∀ g ∈ callees (castE .ilp32 s d e'), P g) :
    ∀ g ∈ callees e', P g := by
  intro g hg
  apply h
  unfold castE
  split
  · simpa [callees] using hg
  · repeat' split
    all_goals simp [callF, loE, callees, calleesL, hg]
  · split <;> simp [callF, loE, callees, calleesL, hg]
  · repeat' split
    all_goals simp [callF, addrE, callees, calleesL, hg]
  · simpa [callees] using hg

theorem callees_scalarE {e e' : Expr} {P : Ident → Prop} (h : ∀ g ∈ callees (scalarE .ilp32 e e'), P g) :
    ∀ g ∈ callees e', P g := by
  intro g hg
  apply h
  unfold scalarE
  repeat' split
  all_goals simp [callF, addrE, callees, calleesL, hg]

theorem callees_freshE {l' : Expr} {P : Ident → Prop} (h : ∀ g ∈ callees (freshE l'), P g) :
    ∀ g ∈ callees l', P g := by
  intro g hg
  apply h
  cases l' <;> simpa [freshE, addrE, callees] using hg

theorem callees_narrowE {e e' : Expr} {P : Ident → Prop} (h : ∀ g ∈ callees (narrowE .ilp32 chk e e'), P g) :
    ∀ g ∈ callees e', P g := by
  intro g hg
  apply h
  unfold narrowE
  split <;> cases chk <;> simp [countW, callF, loE, callees, calleesL, hg]

theorem callees_countE {e e' : Expr} {P : Ident → Prop} (h : ∀ g ∈ callees (countE .ilp32 chk e e'), P g) :
    ∀ g ∈ callees e', P g := by
  intro g hg
  apply h
  unfold countE
  split
  · cases chk <;> simp [countW, callF, loE, callees, calleesL, hg]
  · split <;> simp [callees, hg]

theorem callees_swapArg {op : DataModel.ArithOp} {r r' : Expr} {P : Ident → Prop}
    (h : ∀ g ∈ callees (swapArg .ilp32 chk op r r'), P g) : ∀ g ∈ callees r', P g := by
  unfold swapArg at h
  split at h
  · exact callees_countE h
  · exact h

theorem callees_arithE {op : DataModel.ArithOp} {k : IntKind} {a b e2 : Expr} {P : Ident → Prop}
    (h : ∀ g ∈ callees (arithE .ilp32 chk op k a b e2), P g) :
    (∀ g ∈ callees a, P g) ∧ ∀ g ∈ callees b, P g := by
  unfold arithE at h
  split at h
  · split at h
    · exact ⟨fun g hg => h g (by simp [callF, callees, calleesL, hg]),
        callees_countE (chk := chk) (e := e2) fun g hg => h g (by simp [callF, callees, calleesL, hg])⟩
    · exact ⟨fun g hg => h g (by simp [callF, callees, calleesL, hg]),
        fun g hg => h g (by simp [callF, callees, calleesL, hg])⟩
  · split at h
    · exact ⟨fun g hg => h g (by simp [callees, hg]), callees_narrowE (chk := chk) (e := e2) fun g hg => h g (by simp [callees, hg])⟩
    · exact ⟨fun g hg => h g (by simp [callees, hg]), fun g hg => h g (by simp [callees, hg])⟩

end

end safecc.Front.Wide
