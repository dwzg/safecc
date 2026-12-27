-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Mach

/-!
# The operations of the lowering on the C machine

The frames that the lowering puts on the continuation for an operator or a
conversion, and what they do with a value of the lowered program that is related
to one of the core program (`Thru`). The lemmas are those of
`safecc.Front.Wide.Expr`, with a list of frames in the place of the expression
around the operand.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont)
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

/-! ## The frames -/

/-- The function `n` of `Core.funs` in the program. -/
def fp (c : Ctx Stmt) (n : String) : Pointer := (c.funPtrs.lookup ("__safecc_ll_" ++ n)).getD .null

/-- The frames of the argument of a call of `n`. -/
def cf1 (c : Ctx Stmt) (env : Env) (n : String) (t p : CType) : List Frame :=
  arg1 env (.function t [p] false) (fp c n)

/-- The frames that `castE` puts around its operand. -/
def castFr (c : Ctx Stmt) (env : Env) (src dst : CType) : List Frame :=
  match src, dst with
  | _, .void => [.castF .void]
  | .int ks, .int kd =>
    if wide .ilp32 ks then
      if wide .ilp32 kd then []
      else if kd == .bool then cf1 c env "nz" I S ++ [.castF (.int .bool)]
      else if kd == .uint then cf1 c env "lo" U S
      else cf1 c env "lo" U S ++ [.castF (.int kd)]
    else if wide .ilp32 kd then
      if DataModel.ilp32.isSigned ks then (if ks == .int then [] else [.castF I]) ++ cf1 c env "sext" S I
      else (if ks == .uint then [] else [.castF U]) ++ cf1 c env "zext" S U
    else [.castF dst]
  | .int ks, .pointer .. =>
    if wide .ilp32 ks then cf1 c env "lo" U S ++ [.castF (ty .ilp32 dst)] else [.castF (ty .ilp32 dst)]
  | .pointer .., .int kd =>
    if kd == .bool then [.castF U] ++ [.castF dst]
    else if wide .ilp32 kd then [.castF U] ++ cf1 c env "zext" S U else [.castF dst]
  | _, _ => [.castF (ty .ilp32 dst)]

/-- The frames of `countW`. -/
def countWFr (chk : Bool) (c : Ctx Stmt) (env : Env) : List Frame :=
  match chk with
  | true => cf1 c env "count" U S
  | false => cf1 c env "lo" U S

/-- The frames of `narrowE`. -/
def narrowFr (chk : Bool) (c : Ctx Stmt) (env : Env) (e : Expr) : List Frame :=
  if wideE .ilp32 e then countWFr chk c env ++ [.castF I] else []

/-- The frames of `countE`. -/
def countFr (chk : Bool) (c : Ctx Stmt) (env : Env) (e : Expr) : List Frame :=
  if wideE .ilp32 e then countWFr chk c env
  else match kindOf e with
    | some .uint => []
    | some _ => [.castF U]
    | none => []

/-- The frames of `scalarE`. -/
def scalarFr (c : Ctx Stmt) (env : Env) (e : Expr) : List Frame :=
  match kindOf e with
  | some k => if wide .ilp32 k then cf1 c env "nz" I S else []
  | none => [.castF U]

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare False {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-! ## What they do -/

theorem Thru.castL {c : Ctx Stmt} {fs : List Frame} {w : Value} {m : Mem} {t : CType} {P Q : Value → Mem → Prop}
    (h : Thru c fs w m P) (hq : ∀ v m1, P v m1 → Does False (castVal c t v) m1 Q) : Thru c (fs ++ [.castF t]) w m Q :=
  h.append fun v m1 hv => .cast (hq v m1 hv)

/-- A function of `Core.funs` is called. -/
theorem run_callF (hc : CtxR chk used gs ctx ctx') {n : String} {t : CType} {ps : List CType}
    (hu : ("__safecc_ll_" ++ n) ∈ used) {f : AllocId → AllocId} {ms m1 m' : Mem} (hpm : PM f ms m1 m') {hs : List HV}
    {r : HV} {vs : List Value} (hg : Gives n t ps hs r) (ha : HAs hs vs) :
    Run False (fun f => callFun ctx' f (.function t ps false) (.ptr (fp ctx' n)) vs) m' fun w m2' =>
      HR r w ∧ PM f ms m1 m2' := by
  obtain ⟨s, h1, h2, h3, h4⟩ := hg
  obtain ⟨p, hp, hcall⟩ := hc.calls _ hu s h1
  have e : fp ctx' n = p := by unfold fp; rw [hp]; rfl
  rw [e, ← h2]
  obtain ⟨f1, hr1, -⟩ := id hpm
  exact ((hcall hs vs h3 ha m' hpm.base).strong
    (hr1.fine (used := used) (gs := gs) (.inl ⟨hu, by rw [h1]; rfl⟩) hp _ _)).mono fun v m2' ⟨k1, k2⟩ =>
      ⟨h4 ▸ k1, hpm.dead k2⟩

theorem thru_callF1 (hc : CtxR chk used gs ctx ctx') {env : Env} {n : String} {t p : CType}
    (hu : ("__safecc_ll_" ++ n) ∈ used) {fs : List Frame} {w0 : Value} {m : Mem}
    {f : AllocId → AllocId} {ms m1 : Mem} {P Q : Value → Prop}
    (h : Thru ctx' fs w0 m fun v m1' => P v ∧ PM f ms m1 m1')
    (hg : ∀ v, P v → ∃ h r, Gives n t [p] [h] r ∧ HA h v ∧ ∀ w, HR r w → Q w) :
    Thru ctx' (fs ++ cf1 ctx' env n t p) w0 m fun v m1' => Q v ∧ PM f ms m1 m1' :=
  h.append fun v m1' ⟨hv, hpm⟩ => by
    obtain ⟨h, r, h1, h2, h3⟩ := hg v hv
    exact .arg1 ((run_callF hc hu hpm h1 (vs := [v]) ⟨h2, trivial⟩).mono fun w m2' ⟨k1, k2⟩ => ⟨h3 w k1, k2⟩)

/-- The low word of a wide integer. -/
theorem thru_lo (hc : CtxR chk used gs ctx ctx') {env : Env} {a : Expr} {fs : List Frame} {w0 : Value} {m : Mem} {k :
    IntKind} {x : Int}
    (hk : wide .ilp32 k = true) (hu : ∀ g ∈ callees (loE a), g ∈ used) {f : AllocId → AllocId} {ms m1 : Mem}
    (ha : Thru ctx' fs w0 m fun w m1' => IR k x w ∧ PM f ms m1 m1') :
    Thru ctx' (fs ++ cf1 ctx' env "lo" U S) w0 m fun w m1' => w = .int .uint (x % 4294967296) ∧ PM f ms m1 m1' := by
  refine thru_callF1 hc (hu _ (by simp [loE, callF, callees])) ha fun v hv => ?_
  obtain ⟨h1, h2⟩ := un_pre (t := U) (f := fun x => .u (x % 4294967296)) (rep_lt x)
  exact ⟨_, _, ⟨_, rfl, rfl, h1, h2⟩, hv.ha hk, fun w hw => by rw [hw.1, rep_lo]⟩

/-- A wide count of a shift, as `countW` reduces it with checks. -/
theorem thru_cnt (hc : CtxR chk used gs ctx ctx') {env : Env} {a : Expr} {fs : List Frame} {w0 : Value} {m : Mem} {k :
    IntKind} {x : Int}
    (hk : wide .ilp32 k = true) (hu : ∀ g ∈ callees (countW true a), g ∈ used) {f : AllocId → AllocId} {ms m1 : Mem}
    (ha : Thru ctx' fs w0 m fun w m1' => IR k x w ∧ PM f ms m1 m1') :
    Thru ctx' (fs ++ cf1 ctx' env "count" U S) w0 m fun w m1' => (w = .int .uint (cntW x) ∧ DataModel.ilp32.inRange k
        x) ∧
      PM f ms m1 m1' := by
  refine thru_callF1 hc (hu _ (by simp [countW, callF, callees])) ha fun v hv => ?_
  obtain ⟨h1, h2⟩ := un_pre (t := U) (f := fun x => .u (if x < 4294967296 then x else 64)) (rep_lt x)
  exact ⟨_, _, ⟨_, rfl, rfl, h1, h2⟩, hv.ha hk, fun w hw => ⟨by rw [hw.1]; rfl, hv.1⟩⟩

/-- Whether a wide integer is not 0. -/
theorem thru_nz (hc : CtxR chk used gs ctx ctx') {env : Env} {a : Expr} {fs : List Frame} {w0 : Value} {m : Mem} {k :
    IntKind} {x : Int}
    (hk : wide .ilp32 k = true) (hu : ∀ g ∈ callees (callF "nz" I [S] [a]), g ∈ used) {f : AllocId → AllocId}
    {ms m1 : Mem} (ha : Thru ctx' fs w0 m fun w m1' => IR k x w ∧ PM f ms m1 m1') :
    Thru ctx' (fs ++ cf1 ctx' env "nz" I S) w0 m fun w m1' => w = .int .int (if x ≠ 0 then 1 else 0) ∧ PM f ms m1 m1'
        := by
  refine thru_callF1 hc (hu _ (by simp [callF, callees])) ha fun v hv => ?_
  obtain ⟨h1, h2⟩ := un_pre (t := I) (f := fun x => ofProp (x ≠ 0)) (rep_lt x)
  refine ⟨_, _, ⟨_, rfl, rfl, h1, h2⟩, hv.ha hk, fun w hw => ?_⟩
  rw [hw.1]
  congr 1
  exact ite_congr' (not_congr (rep_zero hk hv.1))

omit hL in
/-- The address of a pointer, as an integer (§6.3.2.3p6). -/
theorem thru_addr (hc : CtxR chk used gs ctx ctx') {fs : List Frame} {w0 : Value} {m : Mem} {p : Pointer} {f : AllocId
    → AllocId}
    {ms m1 : Mem} (he : Thru ctx' fs w0 m (PV f ms m1 (.ptr p))) :
    Thru ctx' (fs ++ [.castF U]) w0 m fun w m1' => (w = .int .uint p.addr ∧ p.addr < 4294967296) ∧ PM f ms m1 m1' := by
  refine Thru.castL he ?_
  rintro w m1' ⟨f1, ⟨q, rfl, hq⟩, h1, h2⟩
  have hin : ctx'.dm.inRange .uint p.addr := by rw [hc.tc.dm, inRange_uint]; have := hq.lt; omega
  refine .ok (a := .int .uint p.addr) (m' := m1'.expose (provIds q.prov)) ?_ ⟨⟨rfl, hq.lt⟩, f1, h1.exposeR _, h2⟩
  show (do let a ← exposeAddr q
           if decide (ctx'.dm.inRange .uint a) then return .int .uint a
           else throw (.ub .ptrToIntRange) : Act Value) m1' = _
  simp only [bind, StateT.bind, Except.bind, exposeAddr_eq, hq.addr, hin, decide_true, ite_true]; rfl

/-- An integer that fits a register, converted to a wide kind (§6.3.1.3). -/
theorem thru_ext (hc : CtxR chk used gs ctx ctx') {env : Env} {ks kd : IntKind} {e' : Expr} (hks : wide .ilp32 ks =
    false)
    (hkd : wide .ilp32 kd = true) {fs : List Frame} {w0 : Value} {m : Mem} {x : Int} {m1 : Mem}
    (hu : ∀ g ∈ callees (if DataModel.ilp32.isSigned ks = true then
        callF "sext" S [I] [if ks == .int then e' else .cast (.int ks) I e']
      else callF "zext" S [U] [if ks == .uint then e' else .cast (.int ks) U e']), g ∈ used)
    {f : AllocId → AllocId} {ms : Mem}
    (he' : Thru ctx' fs w0 m fun w m1' => (w.num? = some x ∧ DataModel.ilp32.inRange ks x ∧
      (ks.isChar = false → w = .int ks x)) ∧ PM f ms m1 m1') :
    Thru ctx' (if DataModel.ilp32.isSigned ks = true then fs ++ (if ks == .int then [] else [.castF I]) ++ cf1 ctx'
        env "sext" S I
      else fs ++ (if ks == .uint then [] else [.castF U]) ++ cf1 ctx' env "zext" S U) w0 m
      (PV f ms m1 (.int kd (DataModel.ilp32.convert kd x))) := by
  have hcr := conv_range kd x
  by_cases hsg : DataModel.ilp32.isSigned ks = true
  · simp only [hsg, ite_true] at hu ⊢
    have ha : Thru ctx' (fs ++ (if ks == .int then [] else [.castF I])) w0 m fun w m1' =>
        (w = .int .int x ∧ inI32 x) ∧ PM f ms m1 m1' := by
      by_cases hi : ks = .int
      · subst hi
        simp only [beq_self_eq_true, ite_true, List.append_nil]
        exact he'.mono fun w m1' ⟨⟨_, h3, h1⟩, h2⟩ => ⟨⟨h1 rfl, (inRange_sub hks h3).1 hsg⟩, h2⟩
      · have : (ks == .int) = false := by simpa using hi
        simp only [this, Bool.false_eq_true, ite_false]
        refine Thru.castL he' ?_
        rintro w m1' ⟨⟨h1, h3, -⟩, h2⟩
        have h4 := (inRange_sub hks h3).1 hsg
        refine .ok (Compiler.Kit.castVal_num rfl h1 m1') ⟨⟨?_, h4⟩, h2⟩
        rw [hc.tc.dm, convI, bmod_id h4]
    refine (thru_callF1 hc (hu _ (by simp [callF, callees])) ha (Q := IR kd (DataModel.ilp32.convert kd x))
      fun v ⟨h1, h3⟩ => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
    refine ⟨_, _, sext_gives h3, ⟨_, _, h1, (bmod_id h3).symm⟩, fun w hw => .ofWide hkd hcr ?_⟩
    rw [rep_convert (wide_iff.1 hkd)]; exact hw
  · have hsg : DataModel.ilp32.isSigned ks = false := by simpa using hsg
    simp only [hsg, Bool.false_eq_true, ite_false] at hu ⊢
    have ha : Thru ctx' (fs ++ (if ks == .uint then [] else [.castF U])) w0 m fun w m1' =>
        (w = .int .uint x ∧ 0 ≤ x ∧ x < 4294967296) ∧ PM f ms m1 m1' := by
      by_cases hi : ks = .uint
      · subst hi
        simp only [beq_self_eq_true, ite_true, List.append_nil]
        exact he'.mono fun w m1' ⟨⟨_, h3, h1⟩, h2⟩ => ⟨⟨h1 rfl, (inRange_sub hks h3).2 hsg⟩, h2⟩
      · have : (ks == .uint) = false := by simpa using hi
        simp only [this, Bool.false_eq_true, ite_false]
        refine Thru.castL he' ?_
        rintro w m1' ⟨⟨h1, h3, -⟩, h2⟩
        have h4 := (inRange_sub hks h3).2 hsg
        refine .ok (Compiler.Kit.castVal_num rfl h1 m1') ⟨⟨?_, h4⟩, h2⟩
        rw [hc.tc.dm, convU, Int.emod_eq_of_lt h4.1 h4.2]
    refine (thru_callF1 hc (hu _ (by simp [callF, callees])) ha (Q := IR kd (DataModel.ilp32.convert kd x))
      fun v ⟨h1, h3⟩ => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
    refine ⟨_, _, zext_gives (n := x.toNat) (by omega), ⟨_, _, h1, by omega⟩, fun w hw => .ofWide hkd hcr ?_⟩
    rw [rep_convert (wide_iff.1 hkd)]
    have : rep x = x.toNat := by unfold rep; omega
    rw [this]; exact hw

/-- **A conversion** (§6.3.1.2, §6.3.1.3, §6.3.2.2, §6.3.2.3). -/
theorem thru_castE (hc : CtxR chk used gs ctx ctx') {env : Env} {s d : CType} {e e' : Expr} (hs : srcOk s d e = true)
    (hd : tyOk d = true) {w0 : Value} {m : Mem} {v r : Value} (hkr : KR e v) {m1 m2 : Mem} (hv : castVal ctx d v m1 =
        .ok (r, m2))
    (hu : ∀ g ∈ callees (castE .ilp32 s d e'), g ∈ used) {f : AllocId → AllocId} {ms : Mem}
    (h0 : PV f ms m1 v w0 m) :
    KR (.cast s d e) r ∧ Thru ctx' (castFr ctx' env s d) w0 m (PV f ms m2 r) := by
  have he : Thru ctx' [] w0 m (PV f ms m1 v) := .nil h0
  -- a conversion that stays one
  have keep : (∀ k, d = .int k → wide .ilp32 k = false) → (d ≠ .void → Slim v) →
      (d = .int .bool → ∀ p, v ≠ .ptr p) →
      Thru ctx' [.castF (ty .ilp32 d)] w0 m (PV f ms m2 r) := fun h1 h2 h3 => by
    refine Thru.castL he ?_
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
    have e : castFr ctx' env s .void = [.castF .void] := by unfold castFr; rfl
    rw [e]
    have := keep nofun (fun h => absurd rfl h) nofun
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
        unfold castE at hu; unfold castFr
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
            exact thru_ext hc hks hkd hu (he.mono fun w m1' ⟨f1, h1, h2, h3⟩ =>
              ⟨⟨h1.num_eq rfl nofun, h1.2.1, fun h => by rw [hch] at h; cases h⟩, f1, h2, h3⟩)
        · have hkd : wide .ilp32 kd = false := by simpa using hkd
          simp only [hkd, Bool.false_eq_true, ite_false] at hu ⊢
          have := keep (fun k h => by cases h; exact hkd) (fun _ => nofun) (fun _ _ => nofun)
           
          rwa [ty_int, hkd] at this
      | pointer q t =>
        unfold castE at hu; unfold castFr
        simp only [hks, Bool.false_eq_true, ite_false] at hu ⊢
        exact keep nofun (fun _ => nofun) nofun
      | void => exact absurd rfl hdv
      | _ => cases hv
    have he0 := he
    have he : Thru ctx' [] w0 m fun w m1' => IR ks x w ∧ PM f ms m1 m1' := he.mono fun _ _ h => PostV.ir h
    cases d with
    | int kd =>
      rw [castVal_int, hc.dm] at hv; cases hv
      have hcr := conv_range kd x
      unfold castE at hu; unfold castFr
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
          refine Thru.castL (thru_nz hc hks (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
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
          refine (thru_lo hc hks hu he).mono fun w m1' ⟨h1, h2⟩ => h2.ir ?_
          rw [h1, ← convU]; exact .int rfl hcr
        have hu2' : (kd == .uint) = false := by simpa using hu2
        simp only [hu2', Bool.false_eq_true, ite_false] at hu ⊢
        refine Thru.castL (thru_lo hc hks (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
        rintro _ m1' ⟨rfl, h2⟩
        refine .ok (castVal_int ..) (h2.ir ?_)
        rw [hc.tc.dm, convert_low hkd hb]; exact .int hkd hcr
      · have hks : wide .ilp32 ks = false := by simpa using hks
        simp only [hks, Bool.false_eq_true, ite_false] at hu ⊢
        by_cases hkd : wide .ilp32 kd = true
        · simp only [hkd, ite_true] at hu ⊢
          exact thru_ext hc hks hkd hu (he.mono fun w m1' ⟨h1, h2⟩ =>
            ⟨⟨h1.num (by rw [hks]; decide), h1.1, fun h => (h1.slim hks h).1⟩, h2⟩)
        · have hkd : wide .ilp32 kd = false := by simpa using hkd
          simp only [hkd, Bool.false_eq_true, ite_false] at hu ⊢
          have := keep (fun k h => by cases h; exact hkd) (fun _ k y h => by cases h; exact hks) (fun _ _ => nofun)
           
          rwa [ty_int, hkd] at this
    | pointer q t =>
      unfold castE at hu; unfold castFr
      by_cases hks : wide .ilp32 ks = true
      · simp only [hks, ite_true] at hu ⊢
        cases hv
        refine Thru.castL (thru_lo hc hks (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
        rintro _ m1' ⟨rfl, h2⟩
        rw [ty_ptr]
        obtain ⟨f1, k1, k2⟩ := h2
        refine .ok (a := .ptr (m1'.intToPtr (ctx'.dm.convert .ulong (x % 4294967296)).toNat)) (m' := m1') rfl
          ⟨f1, ⟨_, rfl, ?_⟩, k1, k2⟩
        rw [hc.dm, hc.tc.dm, convUlong, convUlong, Int.emod_emod]
        exact intToPtr_rel k1.mr (by omega)
      · have hks : wide .ilp32 ks = false := by simpa using hks
        simp only [hks, Bool.false_eq_true, ite_false] at hu ⊢
        exact keep nofun (fun _ k y h => by cases h; exact hks) nofun
    | void => exact absurd rfl hdv
    | _ => cases hv
  | pointer q t =>
    have hse : kindOf e = none := by simpa [srcOk] using hs
    have hsl : Slim v := fun k x hx => by subst hx; have := hkr.kind; rw [hse] at this; cases this
    cases d with
    | int kd =>
      unfold castE at hu; unfold castFr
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
          refine Thru.castL (thru_addr hc he) ?_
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
          refine (thru_callF1 hc (P := fun w => w = .int .uint p.addr ∧ p.addr < 4294967296) (Q := IR kd p.addr) (m1
              := m2)
            (hu _ (by simp [callF, callees])) ?_ fun w ⟨h3, h4⟩ =>
              ⟨_, _, zext_gives h4, ⟨_, _, h3, by omega⟩, fun w hw => .ofWide hkd h2 (by
                rw [rep_nat (by omega)]; exact hw)⟩).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1
          refine Thru.castL he ?_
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
          have := keep (fun k h => by cases h; exact hkd) (fun _ => hsl)
            (fun h => by cases h; exact absurd rfl hb)
          rwa [ty_int, hkd] at this
      | int k x => have := hkr.kind; rw [hse] at this; cases this
      | missing => exact absurd rfl hmis
      | byte => have := hkr.1; rw [hse] at this; cases this
      | _ => cases kd <;> cases hv
    | pointer q2 t2 => unfold castE at hu; unfold castFr; exact keep nofun (fun _ => hsl) nofun
    | void => exact absurd rfl hdv
    | _ => cases v <;> cases hv
  | _ =>
    exact absurd (by simpa [srcOk] using hs) hdv

/-- An integer that the lowering reduces to a register: the count of a
shift, or the integer added to a pointer. -/
theorem thru_narrow (hc : CtxR chk used gs ctx ctx') {c2 : Bool} {env : Env} {e e' : Expr} {w0 : Value} {m : Mem} {v :
    Value} {x : Int}
    (hkr : KR e v) (hx : v.num? = some x) (hu : ∀ g ∈ callees (narrowE .ilp32 c2 e e'), g ∈ used)
    {f : AllocId → AllocId} {ms m1 : Mem} (h0 : PV f ms m1 v w0 m) :
    Thru ctx' (narrowFr c2 ctx' env e) w0 m fun w m1' =>
      (∃ x', w.num? = some x' ∧ (∀ k y, v = .int k y → k.isChar = false → ∃ k', w = .int k' x') ∧
        (x' = x ∨ (c2 = false ∨ 0 ≤ x ∧ x < 4294967296) ∧ x' = Int.bmod x 4294967296 ∨
          c2 = true ∧ ¬ (0 ≤ x ∧ x < 4294967296) ∧ x' = 64)) ∧ PM f ms m1 m1' := by
  have he : Thru ctx' [] w0 m (PV f ms m1 v) := .nil h0
  unfold narrowE at hu
  unfold narrowFr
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
      refine Thru.castL (thru_lo hc hk (fun g hg => hu g (by simpa [callees, countW] using hg)) he) ?_
      rintro _ m1' ⟨rfl, h2⟩
      refine .ok (a := .int .int (ctx'.dm.convert .int (x % 4294967296))) (m' := m1') rfl
        ⟨⟨_, rfl, fun _ _ _ _ => ⟨_, rfl⟩, .inr (.inl ⟨.inl rfl, ?_⟩)⟩, h2⟩
      rw [hc.tc.dm, convI]
      exact Int.emod_bmod ..
    | true =>
      refine Thru.castL (thru_cnt hc hk (fun g hg => hu g (by simpa [callees] using hg)) he) ?_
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

/-- The count of a shift of a wide integer. -/
theorem thru_count (hc : CtxR chk used gs ctx ctx') {env : Env} {e e' : Expr} {w0 : Value} {m : Mem} {k : IntKind}
    {x : Int} (hkr : KR e (.int k x)) (hc1 : k.isChar = false) (hu : ∀ g ∈ callees (countE .ilp32 chk e e'), g ∈ used)
    {f : AllocId → AllocId} {ms m1 : Mem} (h0 : PV f ms m1 (.int k x) w0 m) :
    Thru ctx' (countFr chk ctx' env e) w0 m fun w m1' => (∃ n, HA (.u n) w ∧ CntR chk x n) ∧ PM f ms m1 m1' := by
  obtain ⟨hir, hpm⟩ := h0.ir
  have h64 := inRange_i64 hir.1
  have he : Thru ctx' [] w0 m fun w m1' => IR k x w ∧ PM f ms m1 m1' := .nil ⟨hir, hpm⟩
  unfold countE at hu
  unfold countFr
  cases hw : wideE .ilp32 e with
  | true =>
    rw [hw] at hu
    have hk : wide .ilp32 k = true := by unfold wideE at hw; rw [hkr.kind] at hw; exact hw
    cases chk with
    | false =>
      refine (thru_lo hc hk hu he).mono fun w m1' ⟨h1, h2⟩ => ⟨⟨_, ⟨_, _, h1, rfl⟩, ?_⟩, h2⟩
      exact ⟨by omega, by omega, nofun⟩
    | true =>
      refine (thru_cnt hc hk hu he).mono fun w m1' ⟨h1, h2⟩ => ⟨⟨_, ⟨_, _, h1.1, rfl⟩, ?_⟩, h2⟩
      unfold CntR cntW rep; split <;> omega
  | false =>
    have hk : wide .ilp32 k = false := slim_of hkr hw k x rfl
    have h1 := (hir.slim hk hc1).1
    have h32 : -2147483648 ≤ x ∧ x < 4294967296 := by
      have := inRange_sub hk hir.1
      unfold inI32 at this
      cases hs : DataModel.ilp32.isSigned k <;> simp only [hs, forall_const, reduceCtorEq, false_implies] at this
          <;> omega
    have hr : CntR chk x (x % 4294967296).toNat := ⟨by omega, by omega, by omega⟩
    simp only [Bool.false_eq_true, ite_false, hkr.kind]
    split
    · exact .nil ⟨⟨_, ⟨k, x, h1, rfl⟩, hr⟩, hpm⟩
    · refine Thru.castL (fs := []) he ?_
      rintro w m1' ⟨h1, h2⟩
      refine .ok (a := .int .uint (ctx'.dm.convert .uint x)) (m' := m1') (by rw [(h1.slim hk hc1).1]; rfl)
        ⟨⟨_, ⟨_, _, rfl, ?_⟩, hr⟩, h2⟩
      rw [hc.tc.dm, convU, Int.emod_emod]
    · rename_i h; cases h

/-! ## Operators -/

/-- The frames of the second operand of `arithE`, the first having the value `x`, in the lowered program `w1`. -/
def binFr (chk : Bool) (c : Ctx Stmt) (env : Env) (op : DataModel.ArithOp) (k : IntKind) (e2 : Expr) (x : Int)
    (w1 : Value) : List Frame :=
  if wide .ilp32 k then
    if op.isShift then countFr chk c env e2 ++
      arg2 env (.function S [S, U] false) (fp c (opName chk op (DataModel.ilp32.isSigned k))) w1
    else arg2 env (.function S [S, S] false) (fp c (opName chk op (DataModel.ilp32.isSigned k))) w1
  else (if op.isShift then narrowFr chk c env e2 else []) ++ [.binop2F op k x]

/-- **A binary operator** (§6.5.5 to §6.5.7, §6.5.10 to §6.5.12). -/
theorem thru_binop (hc : CtxR chk used gs ctx ctx') {env : Env} {op : DataModel.ArithOp} {k : IntKind} {e2 a' b' : Expr}
    {w1 w0 : Value} {m : Mem} {x : Int} {v r : Value} (hkr : KR e2 v) (hch : k.isChar = false)
    (hpr : promoted e2 = true) {f : AllocId → AllocId} {ms m2 m3 : Mem}
    (h : binopVal ctx op k x v m2 = .ok (r, m3))
    (hu : ∀ g ∈ callees (arithE .ilp32 chk op k a' b' e2), g ∈ used)
    (h1 : IR k x w1) (h0 : PV f ms m2 v w0 m) :
    m3 = m2 ∧ (∃ z, r = .int k z) ∧ Thru ctx' (binFr chk ctx' env op k e2 x w1) w0 m (PV f ms m2 r) := by
  obtain ⟨rfl, k', b, z, rfl, hkk, har, rfl⟩ := binopVal_ok h
  refine ⟨rfl, ⟨z, rfl⟩, ?_⟩
  rw [hc.dm] at har
  have hpr : k'.isChar = false := by unfold promoted at hpr; rw [hkr.kind] at hpr; simpa using hpr
  obtain ⟨h2, hpm⟩ := h0.ir
  unfold arithE at hu
  unfold binFr
  by_cases hk : wide .ilp32 k = true
  · simp only [hk, ite_true] at hu ⊢
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu ⊢
      refine (thru_count hc (e' := b') hkr hpr (fun g hg => hu g (by simp [callF, callees, calleesL, hg])) h0).append ?_
      rintro w m1' ⟨⟨n, hn, h3⟩, h4⟩
      have := arith_spec (chk := chk) (wide_iff.1 hk) h1.1 (by rw [hs]; nofun) har
      rw [hs] at this
      simp only [ite_true] at this
      obtain ⟨h5, h6, h7⟩ := this
      rw [h3.2.1 ⟨h5, h6⟩] at hn
      have hz := DataModel.arith_inRange' _ op k x b z (width_pos k) h1.1 (by rw [hs]; nofun) har
      exact .arg2 ((run_callF hc (hu _ (by simp [callF, callees])) h4 h7 (vs := [w1, w]) ⟨h1.ha hk, hn, trivial⟩).mono
        fun _ _ ⟨k1, k2⟩ => k2.ir (.ofWide hk hz k1))
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at hu ⊢
      obtain rfl := hkk hs
      have := arith_spec (chk := chk) (wide_iff.1 hk) h1.1 (fun _ => h2.1) har
      rw [hs] at this
      simp only [Bool.false_eq_true, ite_false] at this
      have hz := DataModel.arith_inRange' _ op k' x b z (width_pos k') h1.1 (fun _ => h2.1) har
      exact .arg2 ((run_callF hc (hu _ (by simp [callF, callees])) hpm this (vs := [w1, w0])
        ⟨h1.ha hk, h2.ha hk, trivial⟩).mono fun _ _ ⟨k1, k2⟩ => k2.ir (.ofWide hk hz k1))
  · have hk : wide .ilp32 k = false := by simpa using hk
    simp only [hk, Bool.false_eq_true, ite_false] at hu ⊢
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu ⊢
      refine (thru_narrow hc (e' := b') hkr rfl (fun g hg => hu g (by simp [callees, hg])) h0).append ?_
      rintro w m1' ⟨⟨b', -, hform, hb'⟩, h5⟩
      obtain ⟨k2, rfl⟩ := hform _ _ rfl hpr
      obtain rfl := narrow_count hs hk har hb'
      obtain ⟨-, -, h6, h7⟩ := binopVal_rel (f := id) (n := 0) hc hk hch h1.1 (w := .int k2 b')
        (by rw [hs]; simp only [ite_true]; rintro k3 y h; cases h; exact ⟨k2, rfl⟩) h m1'
      exact .act (fun _ => rfl) (.ok h6 (h5.ir h7))
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.nil_append]
      obtain ⟨-, -, h6, h7⟩ := binopVal_rel (f := id) (n := 0) hc hk hch h1.1 (w := w0) (by rw [hs]; exact h2) h m
      exact .act (fun _ => rfl) (.ok h6 (hpm.ir h7))

/-- The frames of the second operand of a comparison. -/
def cmpFr (c : Ctx Stmt) (env : Env) (op : DataModel.CmpOp) (k : IntKind) (x : Int) (w1 : Value) : List Frame :=
  if wide .ilp32 k then arg2 env (.function I [S, S] false) (fp c (cmpName op (DataModel.ilp32.isSigned k))) w1
  else [.cmp2F op k x]

/-- **A comparison** (§6.5.8, §6.5.9). -/
theorem thru_cmp (hc : CtxR chk used gs ctx ctx') {env : Env} {op : DataModel.CmpOp} {k : IntKind} {w1 w0 : Value}
    {m : Mem} {x : Int} {v r : Value} (hch : k.isChar = false) {f : AllocId → AllocId} {ms m2 m3 : Mem}
    (h : cmpVal op k x v m2 = .ok (r, m3))
    (hu : wide .ilp32 k = true → "__safecc_ll_" ++ cmpName op (DataModel.ilp32.isSigned k) ∈ used)
    (h1 : IR k x w1) (h0 : PV f ms m2 v w0 m) :
    m3 = m2 ∧ (∃ z, r = .int .int z) ∧ Thru ctx' (cmpFr ctx' env op k x w1) w0 m (PV f ms m2 r) := by
  obtain ⟨rfl, b, rfl, rfl⟩ := cmpVal_ok h
  refine ⟨rfl, ⟨_, rfl⟩, ?_⟩
  obtain ⟨h2, hpm⟩ := h0.ir
  unfold cmpFr
  by_cases hk : wide .ilp32 k = true
  · simp only [hk, ite_true]
    have := cmp_spec (op := op) (wide_iff.1 hk) h1.1 h2.1
    refine .arg2 ((run_callF hc (hu hk) hpm this (vs := [w1, w0]) ⟨h1.ha hk, h2.ha hk, trivial⟩).mono
      fun w _ ⟨k1, k2⟩ => k2.ir ?_)
    rw [k1.1]; exact .int rfl (cmp_range ..)
  · have hk : wide .ilp32 k = false := by simpa using hk
    simp only [hk, Bool.false_eq_true, ite_false]
    obtain ⟨-, -, h6, h7⟩ := cmpVal_rel (f := id) (n := 0) hk hch h2 h m
    exact .act (fun _ => rfl) (.ok h6 (hpm.ir h7))

/-- The frames of `-` and `~`. -/
def unFr (chk : Bool) (c : Ctx Stmt) (env : Env) (op : UnOp) (k : IntKind) : List Frame :=
  if wide .ilp32 k then cf1 c env (unName chk op (DataModel.ilp32.isSigned k)) S S else [.unopF op k]

/-- **`-` and `~`** (§6.5.3.3). -/
theorem thru_unop (hc : CtxR chk used gs ctx ctx') {env : Env} {op : UnOp} {k : IntKind} {w0 : Value}
    {m : Mem} {v r : Value} (hch : k.isChar = false) {f : AllocId → AllocId} {ms m2 m3 : Mem}
    (h : unopVal ctx op k v m2 = .ok (r, m3))
    (hu : wide .ilp32 k = true → "__safecc_ll_" ++ unName chk op (DataModel.ilp32.isSigned k) ∈ used)
    (h0 : PV f ms m2 v w0 m) :
    m3 = m2 ∧ (∃ z, r = .int k z) ∧ Thru ctx' (unFr chk ctx' env op k) w0 m (PV f ms m2 r) := by
  unfold unFr
  by_cases hk : wide .ilp32 k = true
  · simp only [hk, ite_true]
    unfold unopVal at h
    obtain ⟨x, m4, h1, h2⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := asIntOf_ok h1
    rw [hc.dm] at h2
    have he : Thru ctx' [] w0 m fun w m1' => IR k x w ∧ PM f ms m4 m1' := .nil h0.ir
    cases op with
    | neg =>
      cases hn : DataModel.ilp32.neg k x with
      | error e => simp only [hn, liftUB, bind, StateT.bind, Except.bind] at h2; cases h2
      | ok z =>
        simp only [hn, liftUB, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h2
        cases h2
        refine ⟨rfl, ⟨z, rfl⟩, (thru_callF1 hc (hu hk) he (Q := IR k z) fun w hw => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir
            h1⟩
        exact ⟨_, _, neg_spec (wide_iff.1 hk) hw.1 hn, hw.ha hk, fun w hw =>
          .ofWide hk (DataModel.wrapOrOverflow_inRange _ _ _ _ (width_pos k) hn) hw⟩
    | bnot =>
      cases h2
      refine ⟨rfl, ⟨_, rfl⟩, (thru_callF1 hc (hu hk) he (Q := IR k (DataModel.ilp32.bnot k x))
        fun w hw => ?_).mono fun _ _ ⟨h1, h2⟩ => h2.ir h1⟩
      exact ⟨_, _, bnot_spec (wide_iff.1 hk) x, hw.ha hk, fun w hw =>
        .ofWide hk (DataModel.ofBits_inRange _ _ _ (width_pos k)) hw⟩
  · have hk : wide .ilp32 k = false := by simpa using hk
    simp only [hk, Bool.false_eq_true, ite_false]
    obtain ⟨f1, k1, k2, k3⟩ := h0
    obtain ⟨rfl, hz, h6, h7⟩ := unopVal_rel hc hk hch k1 h m
    exact ⟨rfl, hz, .act (fun _ => rfl) (.ok h6 ⟨f1, h7, k2, k3⟩)⟩

/-- **A scalar as a condition** (§6.8.4.1p2). -/
theorem thru_scalar (hc : CtxR chk used gs ctx ctx') {env : Env} {e e' : Expr} {w0 : Value} {m : Mem} {v : Value}
    (hkr : KR e v) {b : Bool} {m1 m2 : Mem} (ht : truth v m1 = .ok (b, m2))
    (hu : ∀ g ∈ callees (scalarE .ilp32 e e'), g ∈ used) {f : AllocId → AllocId} {ms : Mem} (h0 : PV f ms m1 v w0 m) :
    m2 = m1 ∧ Thru ctx' (scalarFr ctx' env e) w0 m fun w m1' => truth w m1' = .ok (b, m1') ∧ PM f ms m1 m1' := by
  refine ⟨truth_mem ht, ?_⟩
  unfold scalarE at hu
  unfold scalarFr
  cases v with
  | int k x =>
    rw [hkr.kind] at hu ⊢
    simp only at hu ⊢
    cases hk : wide .ilp32 k with
    | true =>
      rw [hk] at hu
      cases ht
      refine (thru_nz hc hk hu (.nil h0.ir)).mono ?_
      rintro _ m1' ⟨rfl, h2⟩
      refine ⟨?_, h2⟩
      by_cases hx : x = 0 <;> simp [truth, hx, pure, StateT.pure, Except.pure]
    | false =>
      obtain ⟨h1, h2⟩ := h0.ir
      obtain ⟨b', m2', k1, rfl, rfl⟩ := (truth_rel h1 hk ht m).2.out
      exact .nil ⟨k1, h2⟩
  | ptr p =>
    have hk : kindOf e = none := hkr
    rw [hk]
    refine (thru_addr hc (.nil h0)).mono ?_
    rintro _ m1' ⟨⟨rfl, -⟩, h2⟩
    refine ⟨?_, h2⟩
    rw [(truth_ptr ht).2]
    by_cases hx : p.addr = 0 <;> simp [truth, hx, pure, StateT.pure, Except.pure]
  | byte k x tg =>
    rw [hkr.1]
    simp only [isChar_wide hkr.2, Bool.false_eq_true, ite_false]
    obtain ⟨f1, h1, h2, h3⟩ := h0
    cases tg with
    | indet => cases ht
    | prov i =>
      cases ht
      exact .nil ⟨Compiler.Kit.truth_num (h1.num_eq (x := x) rfl nofun) m, f1, h2, h3⟩
  | _ => cases ht

end

end safecc.Front.Wide
