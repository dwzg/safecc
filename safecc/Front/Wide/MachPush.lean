-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.MachUpd

/-!
# The simulation on the C machine: the first step of an expression

Where the core program starts to evaluate an expression, the lowered program gets
to the evaluation of the same operand, with the frames of the operation on its
continuation (`rv_push`, `lv_push`).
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
local notation "PV" => PostV (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "O0" => Ok0 chk used gs ctx ctx'
local notation "O1" => Ok1 chk used gs ctx ctx'

/-- The two programs are in related states after a step from `(s, m)` to `(s1, m1)`. -/
def Pushed (chk : Bool) (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt) (f : AllocId → AllocId) (W : Wait)
    (k k' : Cont) (a a1 b : State × Mem) : Prop :=
  ∃ t1 m1' f1, Adv ctx' a a1 b (t1, m1') ∧ R (ctx := ctx) (ctx' := ctx') {} f1 a1.2 m1' ∧ Ext f a.2 f1 a1.2 ∧
    Next chk used gs ctx ctx' (Ok1 chk used gs ctx ctx') f1 a1.2 m1' k k' W a1.1 t1

omit hL in
/-- To the evaluation of an operand. -/
theorem Pushed.rv {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') {env env' : Env}
    (he : EnvR f m.allocs.length env env') {W W1 : Wait} {k k' : Cont} {s t : State} {a a' : Expr} {φ : Frame} {fs :
        List Frame}
    (h : ExpR chk used gs W1 a a') (hg : Go ctx' (t, m') (.rv env' a' (fs ++ k'), m')) (hf : O1 f m φ fs W1 W) :
    Pushed chk used gs ctx ctx' f W k k' (s, m) (.rv env a (φ :: k), m) (t, m') :=
  ⟨_, m', f, .inl hg, hr, .refl f m, .rv he h hf⟩

omit hL in
/-- To the evaluation of a place. -/
theorem Pushed.lv {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') {env env' : Env}
    (he : EnvR f m.allocs.length env env') {W W1 : Wait} {k k' : Cont} {s t : State} {a : Expr} {φ : Frame} {fs : List
        Frame}
    (h : EOk chk used gs a) (hw : LvW chk ctx' env' W1 a) (hg : Go ctx' (t, m') (.lv env' (expr .ilp32 chk a) (fs ++
        k'), m'))
    (hf : O1 f m φ fs W1 W) : Pushed chk used gs ctx ctx' f W k k' (s, m) (.lv env a (φ :: k), m) (t, m') :=
  ⟨_, m', f, .inl hg, hr, .refl f m, .lv he h hw hf⟩

omit hL in
theorem castFr_go {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') {env env' : Env}
    (he : EnvR f m.allocs.length env env') {W : Wait} {k k' : Cont} {s d : CType} {e a' : Expr}
    (h : ExpR chk used gs (.val (kindOf e)) e a') (hg : Go0 ctx' (.rv env' (castE .ilp32 s d a') k', m') (.rv env' a'
        (castFr ctx' env' s d ++ k'), m'))
    (hf : O1 f m (.castF d) (castFr ctx' env' s d) (.val (kindOf e)) W) :
    Pushed chk used gs ctx ctx' f W k k' (.rv env (.cast s d e) k, m) (.rv env e (.castF d :: k), m)
      (.rv env' (castE .ilp32 s d a') k', m') := by
  refine ⟨.rv env' a' (castFr ctx' env' s d ++ k'), m', f, ?_, hr, .refl f m, .rv he h hf⟩
  by_cases hne : castFr ctx' env' s d = []
  · obtain ⟨ks, kd, rfl, rfl, h1, h2⟩ := castFr_nil hne
    refine .inr ⟨?_, ?_⟩
    · rw [hne]; simp only [castE, h1, h2, ite_true, List.nil_append]
    · show 2 * casts e + (wt k + 1) < 2 * (casts e + 1) + wt k
      omega
  · refine .inl (hg.go fun e => ?_)
    injection e with e _
    injection e with _ _ e
    have := congrArg List.length e
    rw [List.length_append] at this
    exact hne (List.eq_nil_of_length_eq_zero (by omega))

/-! ## Compound assignment -/

/-- The first step of a compound assignment; `post'` is that of the lowered program, which may differ from the one of
    the
core program where the value is not used (`unused`). -/
theorem push_asg (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m') {env env' : Env}
    (he : EnvR f m.allocs.length env env') {W : Wait} {k k' : Cont} {lk ck : IntKind} {op : DataModel.ArithOp} {post
        post' : Bool}
    {l r : Expr} (h : EOk chk used gs (.assignOp lk op ck post' l r)) (hW : WK (some lk) W)
    (hpost : post' = post ∨ (post' = false ∧ W = .drop ∧ (wide .ilp32 lk || wide .ilp32 ck) = true)) :
    Pushed chk used gs ctx ctx' f W k k' (.rv env (.assignOp lk op ck post l r) k, m)
      (.lv env l (.assignOp1F lk op ck post env r :: k), m) (.rv env' (expr .ilp32 chk (.assignOp lk op ck post' l r))
          k', m') := by
  obtain ⟨hok, hu, hg⟩ := h
  simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨hch, hpr⟩, hokl⟩, hokr⟩ := hok
  by_cases hnn : wide .ilp32 lk = false ∧ wide .ilp32 ck = false
  · -- both kinds fit a register
    obtain ⟨hl, hk⟩ := hnn
    obtain rfl : post' = post := hpost.resolve_right fun h => by simp [hl, hk] at h
    simp only [expr, hl, hk, Bool.not_false, Bool.and_self, ite_true, callees, List.mem_append] at hu ⊢
    simp only [gensE, hl, hk, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append,
      List.mem_append] at hg
    have hur : ∀ g ∈ callees (expr .ilp32 chk r), g ∈ used := by
      intro g hg'
      cases hs : op.isShift with
      | true => rw [hs] at hu; exact callees_narrowE (e := r) (fun g h => hu g (.inr h)) g hg'
      | false => rw [hs] at hu; exact hu g (.inr hg')
    exact .lv hr he ⟨hokl, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩ .lval (.one rfl)
      (ok_asgN hc hl hk hch hpr hW ⟨hokr, hur, fun g h => hg g (.inr h)⟩ (fun g h => hu g (.inr h)) he)
  have hnn' : (!wide .ilp32 lk && !wide .ilp32 ck) = false := by
    cases hl : wide .ilp32 lk <;> cases hk : wide .ilp32 ck <;> simp_all
  have hor : (wide .ilp32 lk || wide .ilp32 ck) = true := by
    cases hl : wide .ilp32 lk <;> cases hk : wide .ilp32 ck <;> simp_all
  cases htw : twice .ilp32 chk post' op ck l with
  | some g =>
    simp only [expr, hnn', htw, Bool.false_eq_true, ite_false, callees, List.mem_append] at hu ⊢
    have htn : (twice .ilp32 false post' op ck l).isNone = false := by rw [twice_isNone (chk := chk), htw]; rfl
    simp only [gensE, htn, Bool.and_false, Bool.false_eq_true, ite_false, List.nil_append, List.mem_append] at hg
    unfold twice at htw
    split at htw
    case isFalse => cases htw
    rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨⟨rfl, hkw⟩, hfx⟩ := hcond
    have hur := fun g h => hu g (.inr h)
    refine .lv hr he ⟨hokl, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩ (.fix hfx) ?_
      (ok_asgS hc hkw htw (l := l) hpr hW (hpost.imp Eq.symm (·.2.1))
        ⟨hokr, callees_swapArg (chk := chk) (op := op) (r := r) fun g h =>
          callees_castE hur g (by simp [callF, callees, calleesL, h]), fun g h => hg g (.inr h)⟩ hur he)
    exact .one rfl
  | none =>
    simp only [expr, hnn', htw, Bool.false_eq_true, ite_false] at hu ⊢
    simp only [gensE, hor, twice_isNone (chk := chk), htw, Option.isNone_none, Bool.and_self, ite_true, List.mem_append,
      List.mem_singleton] at hg
    have hgm := hg _ (.inl (.inl rfl))
    obtain ⟨pf, idf, hpf, -⟩ := (hc.gens _ hgm).1.ptr
    have hpf : ctx'.funPtrs.lookup (Gen.upd lk op ck post' (rkOf r ck)).name = some pf := hpf
    refine .lv hr he ⟨hokl, fun g h => hu g (by simp [Gen.call, callees, calleesL, h]), fun g h => hg g (.inl (.inr
        h))⟩ .lval ?_
      (ok_asgF hc hch hpr hW (hpost.imp id (·.2.1)) ⟨hokr, fun g h => hu g (by simp [Gen.call, callees, calleesL, h]),
        fun g h => hg g (.inr h)⟩ hgm hpf he)
    exact (Go.one rfl).trans <| (Go.one (funcVal_step hpf _ _ _)).go0.trans <| (Go.one rfl).go0.trans <|
      (Go.one rfl).go0.trans (Go.one rfl).go0

/-! ## Places -/

omit hL in
theorem fix_var {env' : Env} {x : Ident} {q : Pointer} {m' : Mem}
    (h : lookupVar ctx' env' x m' = .ok (q, m')) {p : Pointer} : Fix ctx' env' (.var x) p q := fun m k => by
  have h' : lookupVar ctx' env' x m = .ok (q, m) := by
    unfold lookupVar at h ⊢
    cases hl : (env'.lookup x <|> ctx'.globals.lookup x) with
    | none => rw [hl] at h; cases h
    | some q' => rw [hl] at h; cases h; rfl
  exact (Go.one (by simp only [step, bind, StateT.bind, Except.bind, h']; rfl)).go0

omit hL in
/-- A member of a place that is the same at any time is one (§6.5.2.3p3). -/
theorem ok_memberFix (hc : CtxR chk used gs ctx ctx') {f0 : AllocId → AllocId} {m0 : Mem} {kd : CompositeKind} {tg fld
    : String}
    (ht : tg ≠ tag) {env' : Env} {l' : Expr} : O0 f0 m0 (.memberF kd tg fld) [.memberF kd tg fld] (.lvp (Fix ctx' env'
        l'))
      (.lvp (Fix ctx' env' (.member l' kd tg fld))) := by
  intro f m m' k k' s t h1 h2 h3
  cases h3 with
  | @lvp _ p q hq hfix =>
    refine ⟨fun s1 m1 h4 => ?_, fun _ ⟨v', φ', k2, e, hf⟩ => by cases e⟩
    obtain ⟨r, h5, rfl⟩ := act_step (x := memberPtr ctx _ kd tg fld) (g := fun p => .retLv p k) h4
    have h6 := fun m' => (memberPtr_rel hc ht hq h5 m').2
    obtain ⟨rfl, r', h7, h8⟩ := memberPtr_rel hc ht hq h5 m'
    refine ⟨.retLv r' k', m', f, .inl (.one ?_), h2, .refl f _, .ret (.lvp h8 fun m2 k2 => ?_)⟩
    · simp only [step, List.cons_append, List.nil_append, bind, StateT.bind, Except.bind, h7]; rfl
    · obtain ⟨r2, h9, h10⟩ := h6 m2
      have : r2 = r' := by
        have e : ∀ m2 m3 : Mem, ∀ {a b : Pointer}, memberPtr ctx' q kd tg fld m2 = .ok (a, m2) →
            memberPtr ctx' q kd tg fld m3 = .ok (b, m3) → a = b := fun m2 m3 {a b} h h' => by
          unfold memberPtr at h h'
          cases hl : memberOffset? ctx'.tenv kd tg fld with
          | none => rw [hl] at h; cases h
          | some z => rw [hl] at h h'; cases h; cases h'; rfl
        exact e _ _ h9 h7
      subst this
      refine (Go.one rfl).go0.trans <| (hfix _ _).trans (Go.one ?_).go0
      simp only [step, bind, StateT.bind, Except.bind, h9]; rfl

omit hL in
/-- **The first step of a place** (§6.3.2.1p1). -/
theorem lv_push (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {env env' :
    Env}
    (he : EnvR f m.allocs.length env env') {W : Wait} {k k' : Cont} {e : Expr} (h : EOk chk used gs e) (hw : LvW chk
        ctx' env' W e)
    {s1 : State} (hs : step ctx (.lv env e k) m = .ok (s1, m1)) :
    Pushed chk used gs ctx ctx' f W k k' (.lv env e k, m) (s1, m1) (.lv env' (expr .ilp32 chk e) k', m') := by
  obtain ⟨hok, hu, hg⟩ := h
  cases e with
  | var x =>
    obtain ⟨p, h5, rfl⟩ := act_step (x := lookupVar ctx env x) (g := fun p => .retLv p k) hs
    obtain ⟨rfl, hp, q, h6, h7⟩ := lookupVar_rel hc hr he h5
    refine ⟨.retLv q k', m', f, .inl (.one ?_), hr, .refl f _, .ret ?_⟩
    · simp only [expr, step, bind, StateT.bind, Except.bind, h6]; rfl
    · cases hw with
      | lval => exact .lval h7
      | obj => exact .lvp h7 hp
      | fix => simp only [expr]; exact .lvp h7 (fix_var h6)
  | deref e =>
    cases hs
    simp only [okE, expr, callees, gensE] at hok hu hg ⊢
    cases hw with
    | lval => exact .rv hr he (.val ⟨hok, hu, hg⟩) (.one rfl) ok_deref.one
    | obj h => obtain ⟨x, h⟩ := h; simp [expr] at h
    | fix h => cases h
  | member e kd tg fld =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, bne_iff_ne] at hok hu hg ⊢
    cases hw with
    | lval => exact .lv hr he ⟨hok.2, hu, hg⟩ .lval (.one rfl) (ok_member hc hok.1).one
    | obj h => obtain ⟨x, h⟩ := h; simp [expr] at h
    | fix h =>
      simp only [expr]
      exact .lv hr he ⟨hok.2, hu, hg⟩ (.fix (by simpa [fixedLv] using h)) (.one rfl) (ok_memberFix hc hok.1).one
  | _ => cases hs

/-! ## Values -/

omit hL in
theorem push_arith (hc : CtxR chk used gs ctx ctx') {env : Env} {op : DataModel.ArithOp} {k : IntKind} {a b e2 : Expr}
    (hu : ∀ g ∈ callees (arithE .ilp32 chk op k a b e2), g ∈ used) {K : Cont} {m : Mem} :
    Go ctx' (.rv env (arithE .ilp32 chk op k a b e2) K, m) (.rv env a (bin1Fr chk ctx' env op k e2 b ++ K), m) := by
  unfold arithE at hu ⊢
  unfold bin1Fr
  by_cases hk : wide .ilp32 k = true
  · simp only [hk, ite_true] at hu ⊢
    cases hs : op.isShift with
    | true =>
      simp only [hs, ite_true] at hu ⊢
      exact push_call hc (hu _ (by simp [callF, callees])) (opName_some ..)
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at hu ⊢
      exact push_call hc (hu _ (by simp [callF, callees])) (opName_some ..)
  · simp only [hk, Bool.false_eq_true, ite_false]
    exact .one rfl

omit hL in
theorem kindOf_ty {t : CType} : (∀ e, kindOf (.load t e) = kt t) ∧ (∀ l r, kindOf (.assign t l r) = kt t) ∧
    (∀ e, kindOf (.vload t e) = kt t) ∧ (∀ l r, kindOf (.vstore t l r) = kt t) := by
  cases t <;> exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **The first step of a value** (§6.5), but for calls. -/
theorem rv_push (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {env env' :
    Env}
    (he : EnvR f m.allocs.length env env') {W : Wait} {k k' : Cont} {e : Expr} (h : EOk chk used gs e) (hW : WK
        (kindOf e) W)
    (hcall : ∀ t g as, e ≠ .call t g as) {s1 : State} (hs : step ctx (.rv env e k) m = .ok (s1, m1)) :
    Pushed chk used gs ctx ctx' f W k k' (.rv env e k, m) (s1, m1) (.rv env' (expr .ilp32 chk e) k', m') := by
  have h0 := h
  obtain ⟨hok, hu, hg⟩ := h
  cases e with
  | intConst ik x =>
    obtain ⟨v, h5, rfl⟩ := act_step (x := constVal ctx ik x) (g := fun v => .retRv v k) hs
    obtain ⟨rfl, rfl, hx⟩ := constVal_ok h5
    rw [hc.dm] at hx
    simp only [expr] at hu ⊢
    by_cases hw : wide .ilp32 ik = true
    · rw [ite_eq_left hw] at hu ⊢
      obtain ⟨w, m1', h6, f1, h7, h8, h9⟩ := Go.rv (ev_constW (L := False) hc hw hx hu hr) k'
      exact ⟨_, m1', f1, .inl h6, h8, h9, .ret (hW.ret rfl h7)⟩
    · rw [ite_eq_right hw]
      refine ⟨.retRv (.int ik x) k', m', f, .inl (.one ?_), hr, .refl f _, .ret (hW.ret rfl (.int (by simpa using hw)
          hx))⟩
      simp only [step, bind, StateT.bind, Except.bind, constVal, hc.tc.dm, hx, decide_true, ite_true]; rfl
  | nullPtr t =>
    cases hs
    refine ⟨.retRv (.ptr .null) k', m', f, .inl (.one rfl), hr, .refl f _, .ret (hW.ret rfl ⟨.null, rfl, ?_⟩)⟩
    exact ⟨by decide, rfl, nofun⟩
  | var x | deref e | member e kd tg fld => cases hs
  | load t e =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true] at hok hu hg ⊢
    exact .lv hr he ⟨hok.2, hu, hg⟩ .lval (.one rfl) (ok_load hc hok.1 (kindOf_ty.1 e ▸ hW)).one
  | addrOf e | decay e =>
    cases hs
    simp only [okE, expr, callees, gensE] at hok hu hg ⊢
    exact .lv hr he ⟨hok, hu, hg⟩ .lval (.one rfl) (ok_addr hW).one
  | funcAddr g =>
    obtain ⟨v, h5, rfl⟩ := act_step (x := funcVal ctx g) (g := fun v => .retRv v k) hs
    obtain ⟨rfl, h6, w, h7, h8⟩ := funcVal_rel hc hr h5
    refine ⟨.retRv w k', m', f, .inl (.one ?_), hr, .refl f _, .ret (hW.ret (ko_iff.2 h6) h8)⟩
    simp only [expr, step, bind, StateT.bind, Except.bind, h7]; rfl
  | unop op ik e =>
    cases hs
    simp only [okE, expr, gensE, Bool.and_eq_true, Bool.not_eq_true'] at hok hu hg ⊢
    have key : wide .ilp32 ik = true → "__safecc_ll_" ++ unName chk op (DataModel.ilp32.isSigned ik) ∈ used := fun h
        => by
      rw [ite_eq_left h] at hu; exact hu _ (by simp [callF, callees])
    have hue : ∀ g ∈ callees (expr .ilp32 chk e), g ∈ used := fun g hg => by
      split at hu
      · exact hu g (by simp [callF, callees, calleesL, hg])
      · exact hu g (by simpa [callees] using hg)
    refine .rv hr he (.val ⟨hok.2, hue, hg⟩) ?_ (ok_unop hc (env := env') (κ := kindOf e) hW hok.1 key).one
    unfold unFr
    by_cases hw : wide .ilp32 ik = true
    · simp only [hw, ite_true]
      exact push_call1 hc (key hw) (by cases chk <;> cases op <;> cases DataModel.ilp32.isSigned ik <;> rfl)
    · simp only [hw, Bool.false_eq_true, ite_false]; exact .one rfl
  | lnot e =>
    cases hs
    simp only [okE, expr, callees, gensE] at hok hu hg ⊢
    exact .rv hr he (.val ⟨hok, callees_scalarE hu, hg⟩) ((Go.one rfl).trans (by
      rw [List.append_assoc]; exact push_scalar hc hu)) (ok_lnot hc hW hu).one
  | binop op ik a b =>
    cases hs
    simp only [okE, expr, gensE, Bool.and_eq_true, Bool.not_eq_true', List.mem_append] at hok hu hg ⊢
    obtain ⟨⟨⟨hch, hpr⟩, hoa⟩, hob⟩ := hok
    obtain ⟨hua, hub⟩ := callees_arithE hu
    exact .rv hr he (.val ⟨hoa, hua, fun g h => hg g (.inl h)⟩) (push_arith hc hu)
      (ok_binop1 hc hW hch hpr ⟨hob, hub, fun g h => hg g (.inr h)⟩ hu he)
  | cmp op ik a b =>
    cases hs
    simp only [okE, expr, gensE, Bool.and_eq_true, Bool.not_eq_true', List.mem_append] at hok hu hg ⊢
    obtain ⟨⟨hch, hoa⟩, hob⟩ := hok
    have key : wide .ilp32 ik = true → "__safecc_ll_" ++ cmpName op (DataModel.ilp32.isSigned ik) ∈ used := fun h => by
      rw [ite_eq_left h] at hu; exact hu _ (by simp [callF, callees])
    have hua : ∀ g ∈ callees (expr .ilp32 chk a), g ∈ used := fun g hg => by
      split at hu
      · exact hu g (by simp [callF, callees, calleesL, hg])
      · exact hu g (by simp [callees, hg])
    have hub : ∀ g ∈ callees (expr .ilp32 chk b), g ∈ used := fun g hg => by
      split at hu
      · exact hu g (by simp [callF, callees, calleesL, hg])
      · exact hu g (by simp [callees, hg])
    refine .rv hr he (.val ⟨hoa, hua, fun g h => hg g (.inl h)⟩) ?_ (ok_cmp1 hc hW hch ⟨hob, hub, fun g h => hg g
        (.inr h)⟩ key he)
    unfold cmp1Fr
    by_cases hw : wide .ilp32 ik = true
    · simp only [hw, ite_true]; exact push_call hc (key hw) (cmpName_some ..)
    · simp only [hw, Bool.false_eq_true, ite_false]; exact .one rfl
  | ptrCmp op a b =>
    cases hs
    simp only [okE, expr, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    cases ho : (op == .eq || op == .ne) with
    | true =>
      simp only [ho, ite_true, callees, addrE, List.mem_append] at hu ⊢
      exact .rv hr he (.val ⟨hok.1, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩) ((Go.one rfl).trans (Go.one
          rfl).go0)
        (ok_ptrEq1 hc ho hW ⟨hok.2, fun g h => hu g (.inr h), fun g h => hg g (.inr h)⟩ he)
    | false =>
      simp only [ho, Bool.false_eq_true, ite_false, callees, List.mem_append] at hu ⊢
      exact .rv hr he (.val ⟨hok.1, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩) (.one rfl)
        (ok_ptrCmp1 ho hW ⟨hok.2, fun g h => hu g (.inr h), fun g h => hg g (.inr h)⟩ he)
  | ptrAdd t a b =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    have hub : ∀ g ∈ callees (narrowE .ilp32 false b (expr .ilp32 chk b)), g ∈ used := fun g h => hu g (.inr h)
    exact .rv hr he (.val ⟨hok.1.2, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩) (.one rfl)
      (ok_ptrAdd1 hc hok.1.1 hW ⟨hok.2, callees_narrowE hub, fun g h => hg g (.inr h)⟩ hub he)
  | ptrDiff t a b =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    exact .rv hr he (.val ⟨hok.1.2, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩) (.one rfl)
      (ok_ptrDiff1 hc hok.1.1 hW ⟨hok.2, fun g h => hu g (.inr h), fun g h => hg g (.inr h)⟩ he)
  | cast s d e =>
    cases hs
    simp only [okE, expr, gensE, Bool.and_eq_true] at hok hu hg ⊢
    exact castFr_go hr he (.val ⟨hok.2, callees_castE hu, hg⟩) (push_castE hc hu) (ok_cast hc hok.1.1 hok.1.2 hW hu).one
  | logAnd a b =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    have hua := fun g h => hu g (.inl h)
    have hub := fun g h => hu g (.inr h)
    exact .rv hr he (.val ⟨hok.1, callees_scalarE hua, fun g h => hg g (.inl h)⟩) ((Go.one rfl).trans (by
      rw [List.append_assoc]; exact push_scalar hc hua))
      (ok_logic hc false hW ⟨hok.2, callees_scalarE hub, fun g h => hg g (.inr h)⟩ hua hub he)
  | logOr a b =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    have hua := fun g h => hu g (.inl h)
    have hub := fun g h => hu g (.inr h)
    exact .rv hr he (.val ⟨hok.1, callees_scalarE hua, fun g h => hg g (.inl h)⟩) ((Go.one rfl).trans (by
      rw [List.append_assoc]; exact push_scalar hc hua))
      (ok_logic hc true hW ⟨hok.2, callees_scalarE hub, fun g h => hg g (.inr h)⟩ hua hub he)
  | cond c a b =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, beq_iff_eq, List.mem_append] at hok hu hg ⊢
    obtain ⟨⟨⟨hkk, hoc⟩, hoa⟩, hob⟩ := hok
    have huc := fun g h => hu g (.inl (.inl h))
    have hWa : WK (kindOf a) W := by rw [kindOf] at hW; exact hW
    exact .rv hr he (.val ⟨hoc, callees_scalarE huc, fun g h => hg g (.inl (.inl h))⟩) ((Go.one rfl).trans (by
      rw [List.append_assoc]; exact push_scalar hc huc))
      (ok_cond hc (.of ⟨hoa, fun g h => hu g (.inl (.inr h)), fun g h => hg g (.inl (.inr h))⟩ hWa)
        (.of ⟨hob, fun g h => hu g (.inr h), fun g h => hg g (.inr h)⟩ (hkk ▸ hWa)) huc he)
  | assign t l r =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    exact .lv hr he ⟨hok.1.2, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩ .lval (.one rfl)
      (ok_assign1 hc hok.1.1.1 (kindOf_ty.2.1 l r ▸ hW) ⟨hok.2, fun g h => hu g (.inr h), fun g h => hg g (.inr h)⟩
          hok.1.1.2 he)
  | assignOp lk op ck post l r =>
    cases hs
    exact push_asg hc hr he h0 hW (.inl rfl)
  | ptrAssignAdd t post l n =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    have hub : ∀ g ∈ callees (narrowE .ilp32 false n (expr .ilp32 chk n)), g ∈ used := fun g h => hu g (.inr h)
    exact .lv hr he ⟨hok.1.2, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩ .lval (.one rfl)
      (ok_ptrAssign hc hok.1.1 hW ⟨hok.2, callees_narrowE hub, fun g h => hg g (.inr h)⟩ hub he)
  | vload t e =>
    cases hs
    simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [expr, gensE, hok.1.1, Bool.false_eq_true, ite_false, callees, List.nil_append] at hu hg ⊢
    exact .lv hr he ⟨hok.2, callees_freshE hu, hg⟩ (plW_ok e) ((Go.one rfl).trans (by
      rw [List.append_assoc]; exact push_fresh)) (ok_vload hc hok.1.1 hok.1.2 (kindOf_ty.2.2.1 e ▸ hW)).one
  | vstore t l r =>
    cases hs
    simp only [okE, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [expr, gensE, hok.1.1.1.1, Bool.false_eq_true, ite_false, callees, List.nil_append, List.mem_append] at hu hg ⊢
    exact .lv hr he ⟨hok.1.2, callees_freshE fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩ (plW_ok l) ((Go.one rfl).trans (by
      rw [List.append_assoc]; exact push_fresh))
      (ok_vstore hc hok.1.1.1.1 hok.1.1.1.2 (kindOf_ty.2.2.2 l r ▸ hW) ⟨hok.2, fun g h => hu g (.inr h), fun g h => hg
          g (.inr h)⟩
        hok.1.1.2 he)
  | comma a b =>
    cases hs
    simp only [okE, expr, callees, gensE, Bool.and_eq_true, List.mem_append] at hok hu hg ⊢
    have hWb : WK (kindOf b) W := by rw [kindOf] at hW; exact hW
    exact .rv hr he (.val ⟨hok.1, fun g h => hu g (.inl h), fun g h => hg g (.inl h)⟩) (.one rfl)
      (ok_comma (.of ⟨hok.2, fun g h => hu g (.inr h), fun g h => hg g (.inr h)⟩ hWb) he)
  | call t g as => exact absurd rfl (hcall t g as)

end

end safecc.Front.Wide
