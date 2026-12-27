-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachRel

/-!
# Traps of the lowered program

A function of `Core.funs` with a check, called on operands on which its operation
is undefined (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), divides 1 by 0, and
the checked semantics ends the program there (`safecc.Compiler.cChecked`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

/-- The body of a function with a check: `return 1 / okx ? e1 : e2`. -/
def Checks (fd : FunDef) (okx : Expr) : Prop := ∃ e1 e2 : Expr,
  fd.body = .block [] (.return (some (.cond (.binop .div .int (.intConst .int 1) okx) e1 e2)))

/-- `1 / 0` traps (§6.5.5p5). -/
theorem div_traps (k : Cont) : TrapSt .ilp32 (.retRv (.int .int 0) (.binop2F .div .int 1 :: k)) := ⟨_, _, _, rfl,
    by decide⟩

section
variable {c : Ctx Stmt} (hT : TC c) {G : Fns} (hG : ∀ g s, G g = some s → Calls c g s)
include hT hG

/-- **A function whose check fails traps**, with the events there were, if its call does not run out of memory. -/
theorem trap_call {fd : FunDef} {p : Pointer} {id : AllocId} (hp : c.funPtrs.lookup fd.name = some p)
    (hid : p.prov = .alloc id) (hf : c.funcs.lookup id = some fd) (hnd : (fd.params.map (·.1)).Nodup)
    {okx : Expr} (hbody : Checks fd okx)
    {hs : List HV} (hat : hs.map HV.ty = fd.params.map (·.2)) (hpt : ∀ d ∈ fd.params, okTy d.2 = true)
    {vs : List Value} (hvs : HAs hs vs) {m : Mem} (hb : Fp.Base c m)
    (hok : ok G (params fd.params hs []) okx) (hev : ev G (params fd.params hs []) okx = .i 0)
    (hno : ∀ f, callFun c f fd.type (.ptr p) vs m ≠ .error .outOfMemory) (k : Cont) :
    Traps c (.call fd.type (.ptr p) vs k, m) m.events := by
  obtain ⟨e1, e2, hbody⟩ := hbody
  rcases enter_sound hT hp hid hf hnd hat hpt hvs hb with h' | ⟨es, ids, m3, h', hr, -⟩
  · refine absurd ?_ (hno 1)
    rw [callFun]
    simp only [bind, StateT.bind, Except.bind, act, h']; rfl
  have hc1 : constVal c .int 1 m3 = .ok (.int .int 1, m3) := by
    unfold constVal; rw [hT.dm]; rfl
  obtain ⟨N, h1⟩ := ev_sound hT hG hb okx hr hok
  rcases h1 with ⟨-, e, he, h1⟩ | ⟨v, m4, h1, h2, h3⟩
  · -- the check does not run out of memory, since the call does not
    refine absurd ?_ (hno (N + 6))
    have e0 : e = .outOfMemory := by cases e <;> first | rfl | exact he.elim
    subst e0
    have h1 := h1 (N + 1) (by omega)
    rw [callFun]
    simp only [bind, StateT.bind, Except.bind, act, h', hbody]
    rw [execStmt.eq_def]
    simp only [bind, StateT.bind, Except.bind, act, allocObjects, List.foldlM_nil, pure, StateT.pure, Except.pure]
    rw [execStmt.eq_def]
    simp only [bind, StateT.bind, Except.bind]
    rw [evalRv]
    simp only [bind, StateT.bind, Except.bind, act]
    rw [evalRv]
    simp only [bind, StateT.bind, Except.bind, act]
    rw [evalRv]
    simp only [act, hc1, asIntOf_self, h1]
  · rw [hev] at h2
    obtain ⟨v', m5, h4, h5⟩ := Go.rv (c := c) (env := es) (e := okx) (m := m3) (P := fun v' m' => v' = v ∧ m' = m4)
      ⟨N, .inr ⟨v, m4, h1, rfl, rfl⟩⟩ (.binop2F .div .int 1 :: .condF es e1 e2 :: .returnF :: .blockF [] :: .retF fd
          ids :: k)
    obtain ⟨rfl, rfl⟩ := h5
    obtain rfl : v' = .int .int 0 := h2.1
    refine ⟨(.retRv (.int .int 0) (.binop2F .div .int 1 :: .condF es e1 e2 :: .returnF :: .blockF [] :: .retF fd ids
        :: k), m5),
      ?_, by rw [hT.dm]; exact div_traps _, h3.events⟩
    refine (Go.one (s' := .stmt es fd.body none (.retF fd ids :: k)) (m' := m3) ?_).go0.trans ?_
    · simp only [step, bind, StateT.bind, Except.bind, h']; rfl
    rw [hbody]
    refine (Go.one (s' := .stmt es (.return (some (.cond (.binop .div .int (.intConst .int 1) okx) e1 e2))) none
      (.blockF [] :: .retF fd ids :: k)) (m' := m3) rfl).go0.trans ?_
    refine (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans <| (Go.one rfl).go0.trans ?_
    refine (Go.one (s' := .retRv (.int .int 1) (.binop1F .div .int es okx :: .condF es e1 e2 :: .returnF :: .blockF []
        ::
      .retF fd ids :: k)) (m' := m3) ?_).go0.trans <| (Go.one rfl).go0.trans h4.go0
    simp only [step, bind, StateT.bind, Except.bind, hc1]; rfl

end

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare False {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)

omit hL in
/-- The same for a function that the lowered program calls. -/
theorem fn_traps0 (hc : CtxR chk used gs ctx ctx') {fd : FunDef} (hfd : fd ∈ Core.funs) {n : String}
    (hn : fd.name = "__safecc_ll_" ++ n) (hu : "__safecc_ll_" ++ n ∈ used) {okx : Expr} (hbody : Checks fd okx)
    {t : CType} {ps : List CType} (hty : fd.type = .function t ps false) {hs : List HV}
    (hat : hs.map HV.ty = fd.params.map (·.2)) (hok : ok F (params fd.params hs []) okx)
    (hev : ev F (params fd.params hs []) okx = .i 0) {vs : List Value} (hvs : HAs hs vs)
    {m : Mem} (hb : Fp.Base ctx' m)
    (hno : ∀ f, callFun ctx' f (.function t ps false) (.ptr (fp ctx' n)) vs m ≠ .error .outOfMemory) (k : Cont) :
    Traps ctx' (.call (.function t ps false) (.ptr (fp ctx' n)) vs k, m) m.events := by
  obtain ⟨hl, hcal⟩ := hc.callees fd hfd (hn ▸ hu)
  obtain ⟨p, id, hp, hid, hf⟩ := hl.ptr
  obtain ⟨s, hs1, hok1⟩ := specs_ok fd hfd
  have e : fp ctx' n = p := by unfold fp; rw [← hn, hp]; rfl
  let G : Fns := fun g => if g ∈ calleesS fd.body then F g else none
  have hsub : ∀ g ∈ callees okx, g ∈ calleesS fd.body := fun g hg => by
    obtain ⟨e1, e2, h⟩ := hbody
    rw [h]
    simp only [calleesS, callees, List.mem_append]
    exact .inl (.inl (.inr hg))
  obtain ⟨h1, h2⟩ := ev_congr (F := F) (G := G) (params fd.params hs []) okx fun g hg => by
    simp only [G, hsub g hg, ite_true]
  rw [e, ← hty] at hno ⊢
  refine trap_call hc.tc (G := G) (fun g s h => ?_) hp hid hf hok1.2.1 hbody hat (fun d hd => ?_) hvs hb
    (h2.1 hok) (h1 ▸ hev) hno k
  · simp only [G] at h
    split at h
    · exact hcal g ‹_› s h
    · cases h
  · have : ∀ fd ∈ Core.funs, ∀ d ∈ fd.params, okTy d.2 = true := by decide +kernel
    exact this fd hfd d hd

/-- With the room for the functions set aside, the call does not run out of memory. -/
theorem fn_traps (hc : CtxR chk used gs ctx ctx') {fd : FunDef} (hfd : fd ∈ Core.funs) {n : String}
    (hn : fd.name = "__safecc_ll_" ++ n) (hu : "__safecc_ll_" ++ n ∈ used) {okx : Expr} (hbody : Checks fd okx)
    {t : CType} {ps : List CType} (hty : fd.type = .function t ps false) {hs : List HV}
    (hat : hs.map HV.ty = fd.params.map (·.2)) (hok : ok F (params fd.params hs []) okx)
    (hev : ev F (params fd.params hs []) okx = .i 0) {vs : List Value} (hvs : HAs hs vs)
    {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') (k : Cont) :
    Traps ctx' (.call (.function t ps false) (.ptr (fp ctx' n)) vs k, m') m.events := by
  rw [← hr.mr.events]
  refine fn_traps0 hc hfd hn hu hbody hty hat hok hev hvs hr.base (fun j => ?_) k
  obtain ⟨s, hs1, -⟩ := specs_ok fd hfd
  obtain ⟨p, hp, -⟩ := hc.calls _ hu s (hn ▸ hs1)
  have e : fp ctx' n = p := by unfold fp; rw [hp]; rfl
  rw [e]
  rcases hr.fine (L := False) (used := used) (gs := gs) (.inl ⟨hu, by rw [← hn, hs1]; rfl⟩) hp (.function t ps false)
      vs with h | h
  · exact h.elim
  · exact h j

/-! ## The functions with checks -/

/-- The call of the function `n` that says whether the operation is defined, on the parameters `a` and `b`. -/
def okx2 (n a b : String) (t2 : CType) : Expr :=
  .call (.function I [S, t2] false) (.funcAddr ("__safecc_ll_" ++ n)) [.load S (.var a), .load t2 (.var b)]
def okx1 (n : String) : Expr := .call (.function I [S] false) (.funcAddr ("__safecc_ll_" ++ n)) [.load S (.var "a")]

omit hL in
/-- The function for the operator `op`, called where it is not defined. -/
theorem op_bad {op : DataModel.ArithOp} {sg : Bool} {x y : Nat} (hx : x < 18446744073709551616)
    (hy : if op.isShift then y < 4294967296 else y < 18446744073709551616) (h : ¬ okBin op sg x y) :
    ∃ fd ∈ Core.funs, fd.name = "__safecc_ll_" ++ opName true op sg ∧
      fd.type = .function S [S, if op.isShift then U else S] false ∧ ∃ okx, Checks fd okx ∧
        ([pr x, if op.isShift then .u y else pr y] : List HV).map HV.ty = fd.params.map (·.2) ∧
        ok F (params fd.params [pr x, if op.isShift then .u y else pr y] []) okx ∧
        ev F (params fd.params [pr x, if op.isShift then .u y else pr y] []) okx = .i 0 := by
  have ha : x % 4294967296 < 4294967296 := by omega
  have hb : x / 4294967296 < 4294967296 := by omega
  have ex := words_id x
  have ey := words_id y
  cases op <;> cases sg <;> simp only [okBin, not_true_eq_false] at h <;>
    simp only [DataModel.ArithOp.isShift, ite_true, Bool.false_eq_true, ite_false] at hy ⊢
  all_goals
    have hc : y % 4294967296 < 4294967296 := by omega
    have hd : y / 4294967296 < 4294967296 := by omega
  · exact ⟨Core.cadds, by simp [Core.funs], rfl, rfl, okx2 "okadd" "a" "b" S, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cadds, okx2, F_okadd, binS, pr, ha, hb, hc, hd, ex, ey, h]⟩
  · exact ⟨Core.csubs, by simp [Core.funs], rfl, rfl, okx2 "oksub" "a" "b" S, ⟨_, _, rfl⟩, rfl, by
      vc [Core.csubs, okx2, F_oksub, binS, pr, ha, hb, hc, hd, ex, ey, h]⟩
  · exact ⟨Core.cmuls, by simp [Core.funs], rfl, rfl, okx2 "okmul" "a" "b" S, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cmuls, okx2, F_okmul, binS, pr, ha, hb, hc, hd, ex, ey, h]⟩
  · exact ⟨Core.cdivu, by simp [Core.funs], rfl, rfl, okx2 "okdivu" "a" "b" S, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cdivu, okx2, F_okdivu, binS, pr, ha, hb, hc, hd, ex, ey, h]; omega⟩
  · exact ⟨Core.cdivs, by simp [Core.funs], rfl, rfl, okx2 "okdivs" "a" "b" S, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cdivs, okx2, F_okdivs, binS, pr, ha, hb, hc, hd, ex, ey, h]⟩
  · exact ⟨Core.cremu, by simp [Core.funs], rfl, rfl, okx2 "okdivu" "a" "b" S, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cremu, okx2, F_okdivu, binS, pr, ha, hb, hc, hd, ex, ey, h]; omega⟩
  · exact ⟨Core.crems, by simp [Core.funs], rfl, rfl, okx2 "okdivs" "a" "b" S, ⟨_, _, rfl⟩, rfl, by
      vc [Core.crems, okx2, F_okdivs, binS, pr, ha, hb, hc, hd, ex, ey, h]⟩
  · exact ⟨Core.cshlu, by simp [Core.funs], rfl, rfl, okx2 "okshift" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cshlu, okx2, F_okshift, shI, pr, ha, hb, hy, ex, h]⟩
  · exact ⟨Core.cshls, by simp [Core.funs], rfl, rfl, okx2 "okshl" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cshls, okx2, F_okshl, shI, pr, ha, hb, hy, ex, h]⟩
  · exact ⟨Core.cshru, by simp [Core.funs], rfl, rfl, okx2 "okshift" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.cshru, okx2, F_okshift, shI, pr, ha, hb, hy, ex, h]⟩
  · exact ⟨Core.csars, by simp [Core.funs], rfl, rfl, okx2 "okshift" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.csars, okx2, F_okshift, shI, pr, ha, hb, hy, ex, h]⟩

omit hL in
/-- The same for the difference with the operands the other way round. -/
theorem rsub_bad {x y : Nat} (hx : x < 18446744073709551616) (hy : y < 18446744073709551616)
    (h : ¬ okBin .sub true x y) : ∃ okx, Checks Core.crsubs okx ∧
      ok F (params Core.crsubs.params [pr y, pr x] []) okx ∧ ev F (params Core.crsubs.params [pr y, pr x] []) okx = .i
          0 := by
  have ha : x % 4294967296 < 4294967296 := by omega
  have hb : x / 4294967296 < 4294967296 := by omega
  have hc : y % 4294967296 < 4294967296 := by omega
  have hd : y / 4294967296 < 4294967296 := by omega
  have ex := words_id x
  have ey := words_id y
  simp only [okBin] at h
  exact ⟨okx2 "oksub" "a" "b" S, ⟨_, _, rfl⟩, by
    vc [Core.crsubs, okx2, F_oksub, binS, pr, ha, hb, hc, hd, ex, ey, h]⟩

omit hL in
theorem neg_bad {x : Nat} (hx : x < 18446744073709551616) (h : ¬ okNeg true x) : ∃ okx, Checks Core.cnegs okx ∧
    ok F (params Core.cnegs.params [pr x] []) okx ∧ ev F (params Core.cnegs.params [pr x] []) okx = .i 0 := by
  have ha : x % 4294967296 < 4294967296 := by omega
  have hb : x / 4294967296 < 4294967296 := by omega
  have ex := words_id x
  simp only [okNeg, forall_const] at h
  exact ⟨okx1 "okneg", ⟨_, _, rfl⟩, by vc [Core.cnegs, okx1, F_okneg, unS, pr, ha, hb, ex, h]⟩

omit hL in
/-- The same for the shifts with the operands the other way round. -/
theorem rsh_bad {op : DataModel.ArithOp} (hs : op.isShift = true) {sg : Bool} {g : String}
    (hg : swapName true op sg = some g) {x n : Nat} (hx : x < 18446744073709551616) (hn : n < 4294967296)
    (h : ¬ okBin op sg x n) :
    ∃ fd ∈ Core.funs, fd.name = "__safecc_ll_" ++ g ∧ fd.type = .function S [U, S] false ∧ ∃ okx, Checks fd okx ∧
      ([.u n, pr x] : List HV).map HV.ty = fd.params.map (·.2) ∧ ok F (params fd.params [.u n, pr x] []) okx ∧
      ev F (params fd.params [.u n, pr x] []) okx = .i 0 := by
  have ha : x % 4294967296 < 4294967296 := by omega
  have hb : x / 4294967296 < 4294967296 := by omega
  have ex := words_id x
  cases op <;> first | cases hs; done | skip
  all_goals cases sg <;> cases hg <;> simp only [okBin] at h
  · exact ⟨Core.crshlu, by simp [Core.funs], rfl, rfl, okx2 "okshift" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.crshlu, okx2, F_okshift, shI, pr, ha, hb, hn, ex, h]⟩
  · exact ⟨Core.crshls, by simp [Core.funs], rfl, rfl, okx2 "okshl" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.crshls, okx2, F_okshl, shI, pr, ha, hb, hn, ex, h]⟩
  · exact ⟨Core.crshru, by simp [Core.funs], rfl, rfl, okx2 "okshift" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.crshru, okx2, F_okshift, shI, pr, ha, hb, hn, ex, h]⟩
  · exact ⟨Core.crsars, by simp [Core.funs], rfl, rfl, okx2 "okshift" "a" "b" U, ⟨_, _, rfl⟩, rfl, by
      vc [Core.crsars, okx2, F_okshift, shI, pr, ha, hb, hn, ex, h]⟩

/-- What the first argument of the function of `swapName` is for the right operand `y`. -/
def SwR (chk : Bool) (op : DataModel.ArithOp) (y : Int) (h : HV) : Prop :=
  if op.isShift then ∃ n, h = .u n ∧ CntR chk y n else h = pr (rep y)

omit hL in
/-- The function of `swapName`, called where the operator is defined. -/
theorem swap_good {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {g : String}
    (hg : swapName chk op (DataModel.ilp32.isSigned k) = some g) {a b z : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : op.isShift = false → DataModel.ilp32.inRange k b)
    (h : DataModel.ilp32.arith op k a b = .ok z) {v : HV} (hv : SwR chk op b v) :
    Gives g S [swapTy op, S] [v, pr (rep a)] (pr (rep z)) := by
  have h1 := swap_spec hk hg ha hb h
  unfold SwR at hv
  cases hs : op.isShift with
  | true =>
    simp only [hs, ite_true] at h1 hv
    obtain ⟨n, rfl, hn⟩ := hv
    rw [hn.2.1 ⟨h1.1, h1.2.1⟩]; exact h1.2.2
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false] at h1 hv
    rw [hv]; exact h1

omit hL in
/-- The same where the operator is not defined. -/
theorem swap_bad {op : DataModel.ArithOp} {k : IntKind} (hk : k = .llong ∨ k = .ullong) {g : String}
    (hg : swapName true op (DataModel.ilp32.isSigned k) = some g) {a b : Int}
    (ha : DataModel.ilp32.inRange k a) (hb : op.isShift = false → DataModel.ilp32.inRange k b)
    (h : ¬ (DataModel.ilp32.arith op k a b).isOk = true) {v : HV} (hv : SwR true op b v) :
    ∃ fd ∈ Core.funs, fd.name = "__safecc_ll_" ++ g ∧ fd.type = .function S [swapTy op, S] false ∧
      ∃ okx, Checks fd okx ∧ ([v, pr (rep a)] : List HV).map HV.ty = fd.params.map (·.2) ∧
        ok F (params fd.params [v, pr (rep a)] []) okx ∧ ev F (params fd.params [v, pr (rep a)] []) okx = .i 0 := by
  have hx := rep_lt a
  have hy := rep_lt b
  unfold SwR at hv
  unfold swapTy
  cases hs : op.isShift with
  | true =>
    simp only [hs, ite_true] at hv ⊢
    obtain ⟨n, rfl, hn, h1, h2⟩ := hv
    rw [arith_ok_iff hk ha (y := n) (by
      unfold ArgR; rw [hs]; simp only [ite_true]
      exact ⟨⟨h2 rfl, fun h => by rw [h1 h]; omega⟩, fun h => by rw [h1 (h2 rfl h)]; have := h2 rfl h; omega⟩)] at h
    exact rsh_bad hs hg hx hn h
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false] at hv ⊢
    subst hv
    rw [arith_ok_iff hk ha (y := rep b) (by unfold ArgR; rw [hs]; exact ⟨hb hs, rfl⟩)] at h
    generalize DataModel.ilp32.isSigned k = sg at hg h
    have comm : (op = .add ∨ op = .mul) → ¬ okBin op sg (rep b) (rep a) := by
      rintro (rfl | rfl) <;> cases sg <;> simp only [okBin] at h ⊢ <;> first | exact h | skip
      · rwa [Int.add_comm]
      · rwa [Int.mul_comm]
    cases op <;> first | cases hs; done | cases hg; done | skip
    · have := op_bad hy (by exact hx) (comm (.inl rfl))
      cases sg <;> cases hg <;> exact this
    · cases sg with
      | false => exact absurd trivial h
      | true =>
        cases hg
        obtain ⟨okx, h1, h2, h3⟩ := rsub_bad hx hy h
        exact ⟨Core.crsubs, by simp [Core.funs], rfl, rfl, okx, h1, rfl, h2, h3⟩
    · have := op_bad hy (by exact hx) (comm (.inr rfl))
      cases sg <;> cases hg <;> exact this
    all_goals exact absurd trivial h

end

end safecc.Front.Wide
