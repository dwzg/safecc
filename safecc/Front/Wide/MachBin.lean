-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachExpr

/-!
# The simulation on the C machine: the frames of operators with two operands

First the steps from an operation of the lowering to its operand
(`push_castE` and the others), then the frames that evaluate another expression
after a value (`Ok1`).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp safecc.Compiler
open safecc.C.Machine (State Frame Cont step)
open safecc.Compiler.Kit (bind_ok pure_ok)
open Fp (callees calleesL calleesS)

variable {chk : Bool}

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} [hL : Spare False {} used gs ctx ctx']

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "O0" => Ok0 chk used gs ctx ctx'
local notation "O1" => Ok1 chk used gs ctx ctx'

/-! ## To the operand -/

omit hL in
theorem fp_lookup (hc : CtxR chk used gs ctx ctx') {n : String} (hu : "__safecc_ll_" ++ n ∈ used)
    (hF : (F ("__safecc_ll_" ++ n)).isSome = true) : ctx'.funPtrs.lookup ("__safecc_ll_" ++ n) = some (fp ctx' n) := by
  obtain ⟨s, hF⟩ := Option.isSome_iff_exists.1 hF
  obtain ⟨p, hp, -⟩ := hc.calls _ hu s hF
  unfold fp; rw [hp]; rfl

omit hL in
theorem funcVal_step {c : Ctx Stmt} {g : Ident} {p : Pointer} (hp : c.funPtrs.lookup g = some p) (env : Env) (k :
    Cont) (m : Mem) :
    step c (.rv env (.funcAddr g) k) m = .ok (.retRv (.ptr p) k, m) := by
  simp only [step, bind, StateT.bind, Except.bind, funcVal, hp]; rfl

omit hL in
/-- A call of a function of `Core.funs`, up to its first argument. -/
theorem push_call (hc : CtxR chk used gs ctx ctx') {n : String} (hu : "__safecc_ll_" ++ n ∈ used)
    (hF : (F ("__safecc_ll_" ++ n)).isSome = true) {env : Env} {t : CType} {ps : List CType} {a : Expr} {as : List Expr}
    {k : Cont} {m : Mem} : Go ctx' (.rv env (callF n t ps (a :: as)) k, m)
      (.rv env a (.arg1F env as :: .call2F (.function t ps false) (.ptr (fp ctx' n)) :: k), m) :=
  (Go.one rfl).trans <| (Go.one (funcVal_step (fp_lookup hc hu hF) _ _ _)).go0.trans <|
    (Go.one rfl).go0.trans (Go.one rfl).go0

omit hL in
theorem push_call1 (hc : CtxR chk used gs ctx ctx') {n : String} (hu : "__safecc_ll_" ++ n ∈ used)
    (hF : (F ("__safecc_ll_" ++ n)).isSome = true) {env : Env} {t p : CType} {a : Expr} {k : Cont} {m : Mem} :
    Go ctx' (.rv env (callF n t [p] [a]) k, m) (.rv env a (cf1 ctx' env n t p ++ k), m) := push_call hc hu hF

omit hL in
theorem push_cast {c : Ctx Stmt} {env : Env} {s d : CType} {a : Expr} {k : Cont} {m : Mem} :
    Go c (.rv env (.cast s d a) k, m) (.rv env a ([.castF d] ++ k), m) := Go.one rfl

omit hL in
theorem push_lo (hc : CtxR chk used gs ctx ctx') {env : Env} {a : Expr} (hu : ∀ g ∈ callees (loE a), g ∈ used)
    {k : Cont} {m : Mem} : Go ctx' (.rv env (loE a) k, m) (.rv env a (cf1 ctx' env "lo" U S ++ k), m) :=
  push_call1 hc (hu _ (by simp [loE, callF, callees])) rfl

omit hL in
/-- To the operand of a conversion. -/
theorem push_castE (hc : CtxR chk used gs ctx ctx') {env : Env} {s d : CType} {a : Expr}
    (hu : ∀ g ∈ callees (castE .ilp32 s d a), g ∈ used) {k : Cont} {m : Mem} :
    Go0 ctx' (.rv env (castE .ilp32 s d a) k, m) (.rv env a (castFr ctx' env s d ++ k), m) := by
  unfold castE at hu ⊢
  unfold castFr
  split
  · exact push_cast.go0
  · rename_i ks kd
    by_cases h1 : wide .ilp32 ks = true <;> by_cases h2 : wide .ilp32 kd = true
    · simp only [h1, h2, ite_true] at hu ⊢
      exact .refl
    · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at hu ⊢
      by_cases h3 : (kd == .bool) = true
      · simp only [h3, ite_true] at hu ⊢
        exact push_cast.go0.trans (push_call1 hc (hu _ (by simp [callF, callees])) rfl).go0
      simp only [h3, ite_false, Bool.false_eq_true] at hu ⊢
      by_cases h4 : (kd == .uint) = true
      · simp only [h4, ite_true] at hu ⊢
        exact (push_lo hc hu).go0
      simp only [h4, ite_false, Bool.false_eq_true] at hu ⊢
      exact push_cast.go0.trans (push_lo hc fun g hg => hu g (by simpa [callees] using hg)).go0
    · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at hu ⊢
      by_cases h3 : DataModel.ilp32.isSigned ks = true
      · simp only [h3, ite_true] at hu ⊢
        refine (push_call1 hc (hu _ (by simp [callF, callees])) rfl).go0.trans ?_
        by_cases h4 : (ks == .int) = true
        · simp only [h4, ite_true, List.nil_append]; exact .refl
        · simp only [h4, ite_false, Bool.false_eq_true]; exact push_cast.go0
      · simp only [h3, ite_false, Bool.false_eq_true] at hu ⊢
        refine (push_call1 hc (hu _ (by simp [callF, callees])) rfl).go0.trans ?_
        by_cases h4 : (ks == .uint) = true
        · simp only [h4, ite_true, List.nil_append]; exact .refl
        · simp only [h4, ite_false, Bool.false_eq_true]; exact push_cast.go0
    · simp only [h1, h2, ite_false, Bool.false_eq_true] at hu ⊢
      exact push_cast.go0
  · rename_i ks q t
    by_cases h1 : wide .ilp32 ks = true
    · simp only [h1, ite_true] at hu ⊢
      exact push_cast.go0.trans (push_lo hc fun g hg => hu g (by simpa [callees] using hg)).go0
    · simp only [h1, ite_false, Bool.false_eq_true] at hu ⊢
      exact push_cast.go0
  · rename_i q t kd
    by_cases h1 : (kd == .bool) = true
    · simp only [h1, ite_true] at hu ⊢
      exact push_cast.go0.trans push_cast.go0
    simp only [h1, ite_false, Bool.false_eq_true] at hu ⊢
    by_cases h2 : wide .ilp32 kd = true
    · simp only [h2, ite_true] at hu ⊢
      exact (push_call1 hc (hu _ (by simp [callF, callees])) rfl).go0.trans push_cast.go0
    · simp only [h2, ite_false, Bool.false_eq_true] at hu ⊢
      exact push_cast.go0
  · split <;> first | exact push_cast.go0 | simp_all

omit hL in
theorem push_countW (hc : CtxR chk used gs ctx ctx') {c2 : Bool} {env : Env} {a : Expr}
    (hu : ∀ g ∈ callees (countW c2 a), g ∈ used) {k : Cont} {m : Mem} :
    Go ctx' (.rv env (countW c2 a) k, m) (.rv env a (countWFr c2 ctx' env ++ k), m) := by
  cases c2 with
  | true => exact push_call1 hc (hu _ (by simp [countW, callF, callees])) rfl
  | false => exact push_lo hc hu

omit hL in
theorem push_narrow (hc : CtxR chk used gs ctx ctx') {c2 : Bool} {env : Env} {e a : Expr}
    (hu : ∀ g ∈ callees (narrowE .ilp32 c2 e a), g ∈ used) {k : Cont} {m : Mem} :
    Go0 ctx' (.rv env (narrowE .ilp32 c2 e a) k, m) (.rv env a (narrowFr c2 ctx' env e ++ k), m) := by
  unfold narrowE at hu ⊢
  unfold narrowFr
  by_cases h : wideE .ilp32 e = true
  · simp only [h, ite_true] at hu ⊢
    rw [List.append_assoc]
    exact push_cast.go0.trans (push_countW hc fun g hg => hu g (by simpa [callees] using hg)).go0
  · simp only [h, ite_false, Bool.false_eq_true]
    exact .refl

omit hL in
theorem push_count (hc : CtxR chk used gs ctx ctx') {c2 : Bool} {env : Env} {e a : Expr}
    (hu : ∀ g ∈ callees (countE .ilp32 c2 e a), g ∈ used) {k : Cont} {m : Mem} :
    Go0 ctx' (.rv env (countE .ilp32 c2 e a) k, m) (.rv env a (countFr c2 ctx' env e ++ k), m) := by
  unfold countE at hu ⊢
  unfold countFr
  by_cases h : wideE .ilp32 e = true
  · simp only [h, ite_true] at hu ⊢
    exact (push_countW hc hu).go0
  · simp only [h, ite_false, Bool.false_eq_true]
    cases hk : kindOf e with
    | none => exact .refl
    | some k0 => cases k0 <;> first | exact .refl | exact push_cast.go0

omit hL in
theorem push_scalar (hc : CtxR chk used gs ctx ctx') {env : Env} {e a : Expr}
    (hu : ∀ g ∈ callees (scalarE .ilp32 e a), g ∈ used) {k : Cont} {m : Mem} :
    Go0 ctx' (.rv env (scalarE .ilp32 e a) k, m) (.rv env a (scalarFr ctx' env e ++ k), m) := by
  unfold scalarE at hu ⊢
  unfold scalarFr
  cases hk : kindOf e with
  | none => exact push_cast.go0
  | some k0 =>
    rw [hk] at hu
    by_cases h : wide .ilp32 k0 = true
    · simp only [h, ite_true] at hu ⊢
      exact (push_call1 hc (hu _ (by simp [callF, callees])) rfl).go0
    · simp only [h, ite_false, Bool.false_eq_true]
      exact .refl

omit hL in
/-- To the first expression of a condition. -/
theorem push_test (hc : CtxR chk used gs ctx ctx') {env : Env} {c : Expr}
    (hu : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used) {k : Cont} {m : Mem} :
    Go0 ctx' (.rv env (testE .ilp32 chk c) k, m) (.rv env (tstA chk c) (tstFr chk ctx' env c ++ k), m) := by
  unfold testE tstE at hu ⊢
  unfold tstA tstFr
  by_cases hf : fastE .ilp32 chk c = true
  · simp only [ite_eq_left hf]; exact .refl
  · simp only [ite_eq_right hf] at hu ⊢; exact push_scalar hc hu

omit hL in
theorem ExpR.cond {c : Expr} (h : okE .ilp32 c = true) (hu : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used)
    (hg : ∀ g ∈ gensE .ilp32 c, g ∈ gs) : ExpR chk used gs (tstW chk c) c (tstA chk c) := by
  unfold testE tstE at hu
  unfold tstW tstA
  cases hf : fastE .ilp32 chk c with
  | true => simp only [hf, ite_true] at hu ⊢; exact .tst h hf hu hg
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false] at hu ⊢
    exact .tstN rfl ⟨h, callees_scalarE hu, hg⟩

/-! ## The left operand -/

omit hL in
/-- A frame that evaluates the expression `e2` after a value of which the action `x` makes `a`. The rest is for the
frame `φ2 a` that comes then. -/
theorem ok1_then {α : Type} {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {κ : Option IntKind}
    {W1 W : Wait} {x : Value → Act α} {φ2 : α → Frame} {env env' : Env} {e2 e2' : Expr}
    (hs : ∀ v k, step ctx (.retRv v (φ :: k)) = (do return .rv env e2 (φ2 (← x v) :: k)))
    (he : EnvR f0 m0.allocs.length env env') (h2 : ExpR chk used gs W1 e2 e2')
    (h : ∀ {f m m' v w a m1}, Ext f0 m0 f m → RR f m m' → VR f m.allocs.length v w → KO κ v → x v m = .ok (a, m1) →
      ∀ k', ∃ m1' f1 fs2, Go ctx' (.retRv w (fs ++ k'), m') (.rv env' e2' (fs2 ++ k'), m1') ∧ RR f1 m1 m1' ∧
        Ext f m f1 m1 ∧ O0 f1 m1 (φ2 a) fs2 W1 W)
    (ht : ∀ v, frameTraps ctx.dm v φ = false) : O1 f0 m0 φ fs (.val κ) W := by
  intro f m m' k k' s t h1 h3 h4
  cases h4 with
  | val hk hv =>
    refine ⟨fun s1 m1 h5 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e; rw [ht] at hf; cases hf⟩
    rw [hs] at h5
    obtain ⟨a, h6, rfl⟩ := act_step (g := fun a => .rv env e2 (φ2 a :: k)) h5
    obtain ⟨m1', f1, fs2, h7, h8, h9, h10⟩ := h h1 h3 hv hk h6 k'
    exact ⟨_, m1', f1, .inl h7, h8, h9, .rv (he.at (h1.trans h9)) h2 h10⟩

/-- The frames of the first operand of `arithE`. -/
def bin1Fr (chk : Bool) (c : Ctx Stmt) (env : Env) (op : DataModel.ArithOp) (k : IntKind) (e2 b : Expr) : List Frame :=
  if wide .ilp32 k then
    if op.isShift then [.arg1F env [countE .ilp32 chk e2 b],
      .call2F (.function S [S, U] false) (.ptr (fp c (opName chk op (DataModel.ilp32.isSigned k))))]
    else [.arg1F env [b], .call2F (.function S [S, S] false) (.ptr (fp c (opName chk op (DataModel.ilp32.isSigned k))))]
  else [.binop1F op k env (if op.isShift then narrowE .ilp32 chk e2 b else b)]

omit hL in
theorem IR.of {f : AllocId → AllocId} {n : Nat} {k : IntKind} {x : Int} {w : Value} (h : VR f n (.int k x) w) : IR k x
    w := h

/-- **The left operand of a binary operator.** -/
theorem ok_binop1 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env}
    {op : DataModel.ArithOp} {k : IntKind} {a' : Expr} {e2 : Expr} {κ : Option IntKind} {W : Wait} (hW : WK (some k) W)
    (hch : k.isChar = false) (hpr : promoted e2 = true) (h2 : EOk chk used gs e2)
    (hu : ∀ g ∈ callees (arithE .ilp32 chk op k a' (expr .ilp32 chk e2) e2), g ∈ used)
    (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.binop1F op k env e2) (bin1Fr chk ctx' env' op k e2 (expr .ilp32 chk e2)) (.val κ) W := by
  refine ok1_then (x := asIntOf k) (φ2 := fun a => .binop2F op k a) (fun _ _ => rfl) he (.val h2) (fun {f m m' v w a
      m1} h3 h4 h5 h6 h7 k' => ?_)
    fun v => by cases v <;> rfl
  obtain ⟨rfl, rfl⟩ := asIntOf_ok h7
  have h5 := IR.of h5
  refine ⟨m', f, binFr chk ctx' env' op k e2 a w, ?_, h4, .refl f _, ok_binop2 hc hW hch hpr hu h5⟩
  unfold arithE at hu
  unfold bin1Fr binFr
  by_cases hk : wide .ilp32 k = true
  · simp only [hk, ite_true] at hu ⊢
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu ⊢
      rw [List.append_assoc]
      exact (Go.one rfl).trans <| (Go.one rfl).go0.trans
        (push_count hc fun g hg => hu g (by simp [callF, callees, calleesL, hg]))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact (Go.one rfl).trans (Go.one rfl).go0
  · simp only [hk, Bool.false_eq_true, ite_false] at hu ⊢
    rw [(h5.slim (by simpa using hk) hch).1]
    have h1 : Go ctx' (.retRv (.int k a) ([.binop1F op k env' (if op.isShift = true then
        narrowE .ilp32 chk e2 (expr .ilp32 chk e2) else expr .ilp32 chk e2)] ++ k'), m')
        (.rv env' (if op.isShift = true then narrowE .ilp32 chk e2 (expr .ilp32 chk e2) else expr .ilp32 chk e2)
          (.binop2F op k a :: k'), m') := .one (by
      show (do let a ← asIntOf k (.int k a); pure _ : Act State) m' = _
      simp only [bind, StateT.bind, Except.bind, asIntOf_self]; rfl)
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu h1 ⊢
      rw [List.append_assoc]
      exact h1.trans (push_narrow hc fun g hg => hu g (by simp [callees, hg]))
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at h1 ⊢
      exact h1

/-- The frames of the first operand of a comparison. -/
def cmp1Fr (c : Ctx Stmt) (env : Env) (op : DataModel.CmpOp) (k : IntKind) (b : Expr) : List Frame :=
  if wide .ilp32 k then
    [.arg1F env [b], .call2F (.function I [S, S] false) (.ptr (fp c (cmpName op (DataModel.ilp32.isSigned k))))]
  else [.cmp1F op k env b]

/-- **The left operand of a comparison.** -/
theorem ok_cmp1 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env}
    {op : DataModel.CmpOp} {k : IntKind} {e2 : Expr} {κ : Option IntKind} {W : Wait} (hW : WK (some .int) W)
    (hch : k.isChar = false) (h2 : EOk chk used gs e2)
    (hu : wide .ilp32 k = true → "__safecc_ll_" ++ cmpName op (DataModel.ilp32.isSigned k) ∈ used)
    (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.cmp1F op k env e2) (cmp1Fr ctx' env' op k (expr .ilp32 chk e2)) (.val κ) W := by
  refine ok1_then (x := asIntOf k) (φ2 := fun a => .cmp2F op k a) (fun _ _ => rfl) he (.val h2) (fun {f m m' v w a m1}
      h3 h4 h5 h6 h7 k' => ?_)
    fun v => by cases v <;> rfl
  obtain ⟨rfl, rfl⟩ := asIntOf_ok h7
  have h5 := IR.of h5
  refine ⟨m', f, cmpFr ctx' env' op k a w, ?_, h4, .refl f _, ok_cmp2 hc hW hch hu h5⟩
  unfold cmp1Fr cmpFr
  by_cases hk : wide .ilp32 k = true
  · simp only [hk, ite_true]
    exact (Go.one rfl).trans (Go.one rfl).go0
  · simp only [hk, Bool.false_eq_true, ite_false]
    rw [(h5.slim (by simpa using hk) hch).1]
    refine .one ?_
    show (do let a ← asIntOf k (.int k a); pure _ : Act State) m' = _
    simp only [bind, StateT.bind, Except.bind, asIntOf_self]; rfl

/-! ## Pointers -/

omit hL in
theorem VR.ptr {f : AllocId → AllocId} {n : Nat} {p : Pointer} {w : Value} (h : VR f n (.ptr p) w) :
    ∃ q, w = .ptr q ∧ PtrR f n p q := h

omit hL in
/-- The frames of the operands of an equality of pointers: their addresses are compared (§6.5.9p6). -/
theorem ok_ptrEq2 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {op : DataModel.CmpOp}
    (ho : (op == .eq || op == .ne) = true) {κ : Option IntKind} {W : Wait} (hW : WK (some .int) W) {p : Pointer} :
    O0 f0 m0 (.ptrCmp2F op p) [.castF U, .cmp2F op .uint p.addr] (.val κ) W :=
  ok0_act hW (by simp) (x := ptrCmpVal op p) (fun _ _ => rfl) (fun {f m m' v w r m1} _ h2 h3 h4 h5 => by
    obtain ⟨rfl, q, rfl, rfl⟩ := ptrCmpVal_eq ho h5
    refine ⟨rfl, (thru_addr hc (.nil ⟨f, h3, h2, .refl f _⟩)).append (fs' := [.cmp2F op .uint p.addr]) ?_⟩
    rintro _ m2' ⟨⟨rfl, -⟩, k5⟩
    refine .act (fun _ => rfl) (.ok (a := .int .int (DataModel.cmp op (p.addr : Int) q.addr)) (m' := m2') ?_
      (k5.ir (.int rfl (cmp_range _ _ _))))
    unfold cmpVal
    simp only [bind, StateT.bind, Except.bind, asIntOf_self]; rfl) fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)

omit hL in
theorem ok_ptrEq1 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env}
    {op : DataModel.CmpOp} (ho : (op == .eq || op == .ne) = true) {e2 : Expr} {κ : Option IntKind} {W : Wait}
    (hW : WK (some .int) W) (h2 : EOk chk used gs e2) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.ptrCmp1F op env e2) [.castF U, .cmp1F op .uint env' (addrE (expr .ilp32 chk e2))] (.val κ) W := by
  refine ok1_then (x := asPtr) (φ2 := fun p => .ptrCmp2F op p) (fun _ _ => rfl) he (.val h2) (fun {f m m' v w p m1} h3
      h4 h5 h6 h7 k' => ?_)
    fun v => by cases v <;> rfl
  obtain ⟨rfl, rfl⟩ := asPtr_ok h7
  obtain ⟨w', m1', h8, ⟨rfl, -⟩, f1, h9, h10⟩ := (thru_addr hc (.nil ⟨f, h5, h4, .refl f _⟩)).go (by simp)
    (.cmp1F op .uint env' (addrE (expr .ilp32 chk e2)) :: k')
  refine ⟨m1', f1, [.castF U, .cmp2F op .uint p.addr], (h8.trans (Go.one ?_).go0).trans (push_cast (s := .pointer {}
      .void)).go0, h9, h10, ok_ptrEq2 hc ho hW⟩
  show (do let a ← asIntOf .uint (.int .uint p.addr); pure _ : Act State) m1' = _
  simp only [bind, StateT.bind, Except.bind, asIntOf_self]; rfl

omit hL in
theorem ok_ptrCmp1 {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env}
    {op : DataModel.CmpOp} (ho : (op == .eq || op == .ne) = false) {e2 : Expr} {κ : Option IntKind} {W : Wait}
    (hW : WK (some .int) W) (h2 : EOk chk used gs e2) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.ptrCmp1F op env e2) [.ptrCmp1F op env' (expr .ilp32 chk e2)] (.val κ) W := by
  refine ok1_then (x := asPtr) (φ2 := fun p => .ptrCmp2F op p) (fun _ _ => rfl) he (.val h2) (fun {f m m' v w p m1} h3
      h4 h5 h6 h7 k' => ?_)
    fun v => by cases v <;> rfl
  obtain ⟨rfl, rfl⟩ := asPtr_ok h7
  obtain ⟨q, rfl, hq⟩ := VR.ptr h5
  refine ⟨m', f, [.ptrCmp2F op q], .one rfl, h4, .refl f _, ?_⟩
  refine ok0_act hW (by simp) (x := ptrCmpVal op p) (fun _ _ => rfl) (fun {f m m' v w r m1} g1 h2 h3 h4 h5 => ?_)
    fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)
  obtain ⟨rfl, ⟨x, rfl, hx⟩, h6⟩ := ptrCmpVal_rel ho h2.mr (hq.at g1) h3 h5
  exact ⟨rfl, .act (fun _ => rfl) (.ok h6 ⟨f, .int rfl hx, h2, .refl f _⟩)⟩

omit hL in
/-- **Subtraction of pointers** (§6.5.6p9). -/
theorem ok_ptrDiff1 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env}
    {t : CType} (ht : tyOk t = true) {e2 : Expr} {κ : Option IntKind} {W : Wait}
    (hW : WK (some .long) W) (h2 : EOk chk used gs e2) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.ptrDiff1F t env e2) [.ptrDiff1F (ty .ilp32 t) env' (expr .ilp32 chk e2)] (.val κ) W := by
  refine ok1_then (x := asPtr) (φ2 := fun p => .ptrDiff2F t p) (fun _ _ => rfl) he (.val h2) (fun {f m m' v w p m1} h3
      h4 h5 h6 h7 k' => ?_)
    fun v => by cases v <;> rfl
  obtain ⟨rfl, rfl⟩ := asPtr_ok h7
  obtain ⟨q, rfl, hq⟩ := VR.ptr h5
  refine ⟨m', f, [.ptrDiff2F (ty .ilp32 t) q], .one rfl, h4, .refl f _, ?_⟩
  refine ok0_act hW (by simp) (x := ptrDiffVal ctx t p) (fun _ _ => rfl) (fun {f m m' v w r m1} g1 h2 h3 h4 h5 => ?_)
    fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)
  obtain ⟨rfl, ⟨x, rfl, hx⟩, h6⟩ := ptrDiffVal_rel hc ht h2.mr (hq.at g1) h3 h5
  exact ⟨rfl, .act (fun _ => rfl) (.ok h6 ⟨f, .int rfl hx, h2, .refl f _⟩)⟩

omit hL in
theorem asInt_num {v : Value} {x : Int} {m m1 : Mem} (h : asInt v m = .ok (x, m1)) : v.num? = some x ∧ m1 = m :=
  let ⟨h1, h2⟩ := Compiler.Kit.asInt_ok h; ⟨h1, h2.symm⟩

omit hL in
theorem ptrAddVal_num {c : Ctx Stmt} {t : CType} {p : Pointer} {v r : Value} {m m1 : Mem}
    (h : ptrAddVal c t p v m = .ok (r, m1)) : ∃ x, v.num? = some x := by
  unfold ptrAddVal at h
  obtain ⟨x, m2, h1, -⟩ := bind_ok h
  exact ⟨x, (asInt_num h1).1⟩

/-- **Addition of an integer to a pointer** (§6.5.6p8). -/
theorem ok_ptrAdd1 (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env}
    {t : CType} (ht : tyOk t = true) {e2 : Expr} {κ : Option IntKind} {W : Wait}
    (hW : WK none W) (h2 : EOk chk used gs e2) (hu : ∀ g ∈ callees (narrowE .ilp32 false e2 (expr .ilp32 chk e2)), g ∈
        used)
    (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.ptrAdd1F t env e2) [.ptrAdd1F (ty .ilp32 t) env' (narrowE .ilp32 false e2 (expr .ilp32 chk e2))] (.val
        κ) W := by
  refine ok1_then (x := asPtr) (φ2 := fun p => .ptrAdd2F t p) (fun _ _ => rfl) he (.val h2) (fun {f m m' v w p m1} h3
      h4 h5 h6 h7 k' => ?_)
    fun v => by cases v <;> rfl
  obtain ⟨rfl, rfl⟩ := asPtr_ok h7
  obtain ⟨q, rfl, hq⟩ := VR.ptr h5
  refine ⟨m', f, narrowFr false ctx' env' e2 ++ [.ptrAdd2F (ty .ilp32 t) q], (Go.one rfl).trans (by
    rw [List.append_assoc]; exact push_narrow hc hu), h4, .refl f _, ?_⟩
  refine ok0_act hW (by simp) (x := ptrAddVal ctx t p) (fun _ _ => rfl) (fun {f m m' v w r m1} g1 h2 h3 h4 h5 => ?_)
    fun _ _ _ _ _ => noTrap (by cases ‹Value› <;> rfl)
  obtain ⟨y, hy2⟩ := ptrAddVal_num h5
  have h6 := thru_narrow (env := env') hc (ko_iff.1 h4) hy2 hu ⟨f, h3, h2, .refl f _⟩
  have hr : m1 = m ∧ ∃ p, r = .ptr p := by
    obtain ⟨w', m1', -, ⟨y', hw, -, hy⟩, f2, k4, k5⟩ := h6 []
    obtain ⟨h7, h8, -⟩ := ptrAddVal_rel (L := False) hc ht k4 ((hq.at g1).at k5) hw (narrow_plain hy)
      (fun _ e => by rw [hy2] at e; cases e; rfl) h5
    exact ⟨h7, h8⟩
  obtain ⟨rfl, p', rfl⟩ := hr
  refine ⟨rfl, h6.append ?_⟩
  rintro w' m1' ⟨⟨y', hw, -, hy⟩, f2, k4, k5⟩
  obtain ⟨-, -, k6⟩ := ptrAddVal_rel (L := False) hc ht k4 ((hq.at g1).at k5) hw (narrow_plain hy)
    (fun _ e => by rw [hy2] at e; cases e; rfl) h5
  exact .act (fun _ => rfl) (k6.mono fun _ _ ⟨l1, l2⟩ => ⟨f2, l1, l2 ▸ k4, k5⟩)

/-! ## `&&`, `||`, `?:` and the comma -/

omit hL in
/-- A frame that waits for a value and goes on without one of its own, or gives a value. -/
theorem ok1_cond {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {κ : Option IntKind} {W : Wait}
    (h : ∀ {f m m' v w k s1 m1}, Ext f0 m0 f m → RR f m m' → VR f m.allocs.length v w → KO κ v →
      step ctx (.retRv v (φ :: k)) m = .ok (s1, m1) → ∀ k', ∃ t1 m1' f1, Go ctx' (.retRv w (fs ++ k'), m') (t1, m1') ∧
        RR f1 m1 m1' ∧ Ext f m f1 m1 ∧ Next chk used gs ctx ctx' (O0) f1 m1 m1' k k' W s1 t1)
    (ht : ∀ v, frameTraps ctx.dm v φ = false) : O1 f0 m0 φ fs (.val κ) W := by
  intro f m m' k k' s t h1 h3 h4
  cases h4 with
  | val hk hv =>
    refine ⟨fun s1 m1 h5 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e; rw [ht] at hf; cases hf⟩
    obtain ⟨t1, m1', f1, h7, h8⟩ := h h1 h3 hv hk h5 k'
    exact ⟨t1, m1', f1, .inl h7, h8⟩

/-- `ok1_cond` for a condition. -/
theorem ok1_tst {f0 : AllocId → AllocId} {m0 : Mem} {φ : Frame} {fs : List Frame} {c : Expr} {W : Wait}
    (h : ∀ {f m m' v w k s1 m1}, Ext f0 m0 f m → RR f m m' → TV chk c f m.allocs.length v w →
      step ctx (.retRv v (φ :: k)) m = .ok (s1, m1) → ∀ k', ∃ t1 m1' f1, Go ctx' (.retRv w (fs ++ k'), m') (t1, m1') ∧
        RR f1 m1 m1' ∧ Ext f m f1 m1 ∧ Next chk used gs ctx ctx' (O0) f1 m1 m1' k k' W s1 t1)
    (ht : ∀ v, frameTraps ctx.dm v φ = false) : O1 f0 m0 φ fs (tstW chk c) W := by
  intro f m m' k k' s t h1 h3 h4
  obtain ⟨v, w, rfl, rfl, htv⟩ := tst_ret h4
  refine ⟨fun s1 m1 h5 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e; rw [ht] at hf; cases hf⟩
  obtain ⟨t1, m1', f1, h7, h8⟩ := h h1 h3 htv h5 k'
  exact ⟨t1, m1', f1, .inl h7, h8⟩

/-- `&&` and `||` (§6.5.13p4, §6.5.14p4). -/
theorem ok_logic (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} (isOr : Bool)
    {e1 e2 : Expr} {W : Wait} (hW : WK (some .int) W) (h2 : okE .ilp32 e2 = true) (hg2 : ∀ g ∈ gensE .ilp32 e2, g ∈ gs)
    (hu1 : ∀ g ∈ callees (testE .ilp32 chk e1), g ∈ used)
    (hu2 : ∀ g ∈ callees (testE .ilp32 chk e2), g ∈ used) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (if isOr then .orF env e2 else .andF env e2) (tstFr chk ctx' env' e1 ++
      [if isOr then .orF env' (testE .ilp32 chk e2) else .andF env' (testE .ilp32 chk e2)])
      (tstW chk e1) W := by
  refine ok1_tst (fun {f m m' v w k s1 m1} h3 h4 h5 h7 k' => ?_) fun v => by cases isOr <;> cases v <;> rfl
  have h7 : (do let b ← truth v
                pure (if b != isOr then .rv env e2 (.truthF :: k) else .retRv (intVal b) k) : Act State) m = .ok (s1,
                    m1) := by
    cases isOr with
    | true =>
      have h7 : (do let b ← truth v; pure (if b then .retRv (intVal true) k else .rv env e2 (.truthF :: k)) : Act
          State) m =
        .ok (s1, m1) := h7
      rw [← h7]; exact congrFun (congrArg (truth v >>= ·) (funext fun b => by cases b <;> rfl)) m
    | false =>
      have h7 : (do let b ← truth v; pure (if b then .rv env e2 (.truthF :: k) else .retRv (intVal false) k) : Act
          State) m =
        .ok (s1, m1) := h7
      rw [← h7]; exact congrFun (congrArg (truth v >>= ·) (funext fun b => by cases b <;> rfl)) m
  obtain ⟨b, m2, h8, h9⟩ := bind_ok h7
  cases h9
  obtain ⟨rfl, h10⟩ := thru_test (env := env') hc h5 h4 h8 hu1
  obtain ⟨w', m1', h11, h12, f1, h13, h14⟩ := h10 ((if isOr then .orF env' (testE .ilp32 chk e2) else
    .andF env' (testE .ilp32 chk e2)) :: k')
  have h15 : Go ctx' (.retRv w ((tstFr chk ctx' env' e1 ++ [if isOr then Frame.orF env' (testE .ilp32 chk e2) else
      .andF env' (testE .ilp32 chk e2)]) ++ k'), m')
      (if b != isOr then .rv env' (testE .ilp32 chk e2) (.truthF :: k') else .retRv (intVal b) k',
          m1') := by
    rw [List.append_assoc]
    refine h11.then (.one ?_)
    cases isOr <;> cases b <;> simp only [step, Bool.false_eq_true, ite_true, ite_false, bind, StateT.bind,
      Except.bind, h12] <;> rfl
  by_cases hb : (b != isOr) = true
  · simp only [hb, ite_true] at h15 ⊢
    refine ⟨_, m1', f1, h15.trans (push_test hc hu2), h13, h14, ?_⟩
    have := Next.rv (chk := chk) (used := used) (gs := gs) (ctx := ctx) (ctx' := ctx') (Ok := O0) (m' := m1') (k := k)
        (k' := k') (he.at (h3.trans h14)) (.cond h2 hu2 hg2)
      (ok_truth (f := f1) (m := _) (env := env') hc hW hu2)
    rwa [List.append_assoc] at this
  · simp only [hb, Bool.false_eq_true, ite_false] at h15 ⊢
    exact ⟨_, m1', f1, h15, h13, h14, .ret (hW.ret rfl (intVal_VR _))⟩

omit hL in
theorem ExpR.of {e : Expr} (h : EOk chk used gs e) {W : Wait} (hW : WK (kindOf e) W) :
    ExpR chk used gs W e (expr .ilp32 chk e) := by
  cases hW with
  | val => exact .val h
  | drop => exact .drop h
  | tst hk => exact .tstN hk h

/-- `?:` (§6.5.15p4). -/
theorem ok_cond (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env}
    {c a b : Expr} {W : Wait} (ha : ExpR chk used gs W a (expr .ilp32 chk a)) (hb : ExpR chk used gs W b (expr
        .ilp32 chk b))
    (hu : ∀ g ∈ callees (testE .ilp32 chk c), g ∈ used) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.condF env a b) (tstFr chk ctx' env' c ++ [.condF env' (expr .ilp32 chk a) (expr .ilp32 chk b)])
      (tstW chk c) W := by
  refine ok1_tst (fun {f m m' v w k s1 m1} h3 h4 h5 h7 k' => ?_) fun v => by cases v <;> rfl
  have h7 : (do let t ← truth v; pure (.rv env (if t then a else b) k) : Act State) m = .ok (s1, m1) := h7
  obtain ⟨t, m2, h8, h9⟩ := bind_ok h7
  cases h9
  obtain ⟨rfl, h10⟩ := thru_test (env := env') hc h5 h4 h8 hu
  obtain ⟨w', m1', h11, h12, f1, h13, h14⟩ := h10 (.condF env' (expr .ilp32 chk a) (expr .ilp32 chk b) :: k')
  refine ⟨.rv env' (if t then expr .ilp32 chk a else expr .ilp32 chk b) k', m1', f1, ?_, h13, h14, ?_⟩
  · rw [List.append_assoc]
    refine h11.then (.one ?_)
    simp only [step, bind, StateT.bind, Except.bind, h12]; rfl
  · cases t
    · exact .rv0 (he.at (h3.trans h14)) hb
    · exact .rv0 (he.at (h3.trans h14)) ha

omit hL in
/-- The comma operator (§6.5.17p2). -/
theorem ok_comma {f0 : AllocId → AllocId} {m0 : Mem} {env env' : Env} {b : Expr} {κ : Option IntKind} {W : Wait}
    (hb : ExpR chk used gs W b (expr .ilp32 chk b)) (he : EnvR f0 m0.allocs.length env env') :
    O1 f0 m0 (.commaF env b) [.commaF env' (expr .ilp32 chk b)] (.val κ) W :=
  ok1_cond (fun {f m m' v w k s1 m1} h3 h4 h5 h6 h7 k' => by
    cases h7
    exact ⟨_, m', f, .one rfl, h4, .refl f _, .rv0 (he.at h3) hb⟩) fun v => by cases v <;> rfl

end

end safecc.Front.Wide
