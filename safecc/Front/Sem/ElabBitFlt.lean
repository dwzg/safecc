-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPure

/-!
# A floating value assigned to a bit-field

`E1 = E2` and `E1 op= E2` where `E1` is a bit-field and `E2` has a floating
type (§6.5.16.1p2, §6.5.16.2p3): the core expression that the elaborator gives
stores the value that the surface semantics says (`bfRhs`, `qbfUpdF`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- What `bfAsgF` asks of an assignment to a bit-field. -/
theorem bfAsgF_some {o : Option BitF} {c : Option Cl} {aop : Option DataModel.ArithOp} {kq : IntKind}
    (h : bfAsgF dm σ o c aop = some kq) :
    ∃ b k cr ps, o = some b ∧ c = some cr ∧ cr.vt = .float k ∧ scratchPtr σ = some ps ∧
      kq = bfKind dm b.kind b.width ∧
      ∀ a, aop = some a → (∃ f, FArith.of a = some f) ∧ ∃ pf, stashPtr σ k = some pf := by
  unfold bfAsgF at h
  split at h
  · rename_i b k hk
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    rw [Bool.and_eq_true] at hc
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hc.1
    obtain ⟨cr, rfl, hvt⟩ := fltOf_some hk
    refine ⟨b, k, cr, ps, rfl, rfl, hvt, hps, rfl, ?_⟩
    rintro a rfl
    have h2 := hc.2
    simp only [Bool.and_eq_true] at h2
    exact ⟨Option.isSome_iff_exists.1 h2.1, Option.isSome_iff_exists.1 h2.2⟩
  · cases h

theorem fltOf_vt {cr : Cl} {k : FloatKind} (h : cr.vt = .float k) : fltOf (some cr) = some k := by
  simp [fltOf, h]

theorem fltOf_int {cr : Cl} {k : IntKind} (h : cr.vt = .int k) : fltOf (some cr) = none := by
  simp [fltOf, h]

/-- The value of a floating type converted to an integer type is a number of that
type (§6.3.1.4p1, §6.3.1.2). -/
theorem QR.fltN {ce : Expr} {k : IntKind} {k' : FloatKind} {st : FpStore}
    {r : Mem → Except Err (SV × Mem × BFoot)} (hs : Sane dm)
    (h : QR dm ctx env ce (.int k) (fpConv dm st (.int k) (.float k') r)) :
    QN dm ctx env ce k (qmap (fpConv dm st (.int k) (.float k') r) fun _ w => .ok (.int (dm.convert k w.toInt))) := by
  intro m hm v m' fp hv
  obtain ⟨u, hu, hv⟩ := qmap_ok hv
  cases hv
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ hu
  obtain ⟨v1, m1, -, h2⟩ := fpConv_ok hu
  rcases h2 with ⟨h2, -⟩ | ⟨o, x, -, -, rfl⟩
  · simp [convOp, SV.cst] at h2
  · cases x with
    | flt => exact absurd hf (by simp [FVal.sv, Fits])
    | int z =>
      have hz : dm.inRange k z := hf
      have e : dm.convert k z = z := dm.convert_of_inRange _ _ (hs.width _) hz
      refine ⟨z, by simp only [FVal.sv, SV.toInt_int, e], hm', .int k z, rfl, fun _ => rfl, N, fun f hf => ?_⟩
      simpa [FVal.sv, toVal, SV.toInt] using hN f hf

/-- As `QR.stash`, for a value of the floating type `k` kept in the elaborator's
own object for one (`Elab.stashF`). -/
theorem QR.stashFl {k : FloatKind} {pf : Pointer} {st : Expr → Expr} {rd y E : Expr} {t : CType}
    (hS : Stashes dm ctx env k pf st rd) {R : Mem → Except Err (SV × Mem × BFoot)}
    {F : SV → BFoot → Mem → Except Err (SV × Mem × BFoot)} (hq : QR dm ctx env y (.float k) R)
    (hE : ∀ (b : Nat) (fr : BFoot), b < 2 ^ (8 * fltSize k) → QR dm ctx env E t (F (.flt k b) fr)) :
    QR dm ctx env (.comma (st y) E) t (fun m => do
      let (v, m1, fr) ← R m
      let m2 ← lift (Sem.stash dm k m1 pf v.toBits)
      F v fr m2) := by
  intro m hm w m' fp h
  obtain ⟨⟨v, m1, fr⟩, h0, h⟩ := qbind_ok.1 h
  obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
  replace h2 := lift_eq_ok.1 h2
  obtain ⟨hfv, hm1, N0, hN0⟩ := hq m hm _ _ _ h0
  obtain ⟨b, rfl, hb⟩ := hfv.flt
  obtain ⟨hm2, -, u, N, hN⟩ := hS.keep hm hm1 hb hN0 h2
  obtain ⟨hf, hm', N', hN'⟩ := hE b fr hb m2 hm2 w m' fp h
  refine ⟨hf, hm', max N N' + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact evalRv_comma (hN g (by omega)) (hN' g (by omega))

theorem fpBin_mono {st s1 s2 : FpStore} {k : FloatKind} {op : Nat → Nat → FOp} {t1 t2 : CType}
    {r1 r2 r1' r2' : Mem → Except Err (SV × Mem × BFoot)} {m : Mem} {x : SV × Mem × BFoot}
    (h1 : ∀ m y, r1 m = .ok y → r1' m = .ok y) (h2 : ∀ m y, r2 m = .ok y → r2' m = .ok y)
    (h : fpBin dm st s1 s2 k op t1 t2 r1 r2 m = .ok x) : fpBin dm st s1 s2 k op t1 t2 r1' r2' m = .ok x := by
  obtain ⟨w, m', fp⟩ := x
  obtain ⟨v1, m1, f1, v2, m2, f2, x, e1, e2, hc, e3, rfl, rfl⟩ := fpBin_ok h
  refine qbind_ok.2 ⟨_, fpConv_sub (h1 m) e1, qbind_ok.2 ⟨_, fpConv_sub (h2 m1) e2, ?_⟩⟩
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  exact qbind_ok.2 ⟨_, runOp_ok.2 ⟨_, e3, rfl⟩, rfl⟩

/-- **The new value of a bit-field in `E1 op= E2` with a floating `E2`**
(`qbfNewF`, §6.5.16.2p3): what the elaborator computes from the value `cur` of the
bit-field and the value it kept, which `rd` reads. -/
theorem QR.newF (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {aop : DataModel.ArithOp} {k : FloatKind}
    {f : FArith} {s6 s7 s' : Elab.St} {b1 cur : EV} {x rd : Expr} {st : Expr → Expr} {b : BitF} {pf : Pointer}
    {rk : IntKind} (hct : cur.t = .int rk) (ha : PAgrees dm σ s6 ctx env) (hf : FArith.of aop = some f) (hfl : fcVal dm l = none)
    (hS : Stashes dm ctx env k pf st rd)
    (h7 : Elab.fpArith aop { e := Elab.toKind b.kind cur, t := .int b.kind }
      { e := rd, t := .float k } none none s6 = .ok (b1, s7))
    (h8 : convertTo (.int b.kind) b1 "assignment" s7 = .ok (x, s')) {R1 : Mem → Except Err (SV × Mem × BFoot)}
    (hcur : QR dm ctx env cur.e (.int rk) R1) (hn1 : ∀ m v m' f, R1 m = .ok (v, m', f) → ∃ x, v = .int x) :
    PKeeps s6 s' ∧ ∀ (y : Nat) (fr : BFoot), y < 2 ^ (8 * fltSize k) →
      QN dm ctx env x b.kind (qmap (qbfNewF dm σ b pf l r (binOf aop) k R1 (.flt k y) fr)
        fun _ w => .ok (.int (dm.convert b.kind w.toInt))) := by
  have qc := QR.toKindC (k := b.kind) hs.sane hc hct hcur
  have key := fun (y : Nat) (fr : BFoot) (hy : y < 2 ^ (8 * fltSize k)) =>
    fpCalc_run (l := l) (r := r) hs hc ha (t := .int b.kind) (tr := .float k) rfl (.inl ⟨_, rfl⟩) rfl rfl hf hfl
      qc (hS.read hy fr) h7 h8
  refine ⟨(key 0 {} (Nat.two_pow_pos _)).1, fun y fr hy => ?_⟩
  have hq := (key y fr hy).2
  rw [ptrConvRun_flt _ rfl rfl] at hq
  refine (QR.fltN hs.sane hq).mono fun m _ v m' fp hv => ⟨fp, ?_⟩
  obtain ⟨u, hu, hv⟩ := qmap_ok hv
  refine qmap_of ?_ hv
  unfold qbfNewF at hu
  rw [ptrConvRun_flt _ rfl rfl] at hu
  refine fpConv_sub (fun z hz => qnum_sub (fun z hz => fpBin_mono (fun m1 y1 h1 => ?_) (fun m1 y1 h1 => ?_) hz) hz) hu
  · obtain ⟨v1, m2, f1⟩ := y1
    obtain ⟨u1, hu1, hv1⟩ := qmap_ok h1
    cases hv1
    obtain ⟨z, rfl⟩ := hn1 _ _ _ _ hu1
    refine qnum_of (qmap_of (v := .int z) ?_ rfl) rfl
    unfold qnumFor
    split
    · exact hu1
    · exact qnum_of hu1 rfl
  · obtain ⟨v1, m2, f1⟩ := y1
    unfold keptF at h1
    obtain ⟨z, hz, h1⟩ := qbind_ok.1 h1
    split at h1
    · rename_i hzb
      cases h1
      exact qnum_of (qbind_ok.2 ⟨z, hz, by simp only [show z = (y : Int) from hzb, ↓reduceIte]; rfl⟩) rfl
    · simp [throw, throwThe, MonadExceptOf.throw] at h1

/-! ## The elaborator -/

/-- An assignment to a bit-field that the elaborator accepts has a new value. -/
theorem bitAssign_new {s s' : Elab.St} {vb v : EV} {k : CompositeKind} {tag rn : String} {c : Bool}
    {b : BitF} {new : EV → Elab.E Expr} {core : Ident} {qt : QType} {st simple : Bool}
    {o : Option Ast.Expr} {pl : Option Ident} {st0 : Expr} {first : Bool} (hd : s.dm = dm)
    (hfix : pl = none → fixedLv vb.e = true) (hvol : vb.volatile = false)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st))
    (h : bitAssign (bitEV vb k tag rn c b o) new false simple pl (some st0) first s = .ok (v, s')) :
    ∃ ve s2, new ⟨(bitRV dm (bfVia pl (.member vb.e k tag rn)) b).e, .int (bitKind dm b.kind b.width), false,
      false, false, false, false, false, none, none, none⟩ s = .ok (ve, s2) := by
  cases hnew : new ⟨(bitRV dm (bfVia pl (.member vb.e k tag rn)) b).e, .int (bitKind dm b.kind b.width), false,
      false, false, false, false, false, none, none, none⟩ s with
  | ok p => exact ⟨p.1, p.2, rfl⟩
  | error x =>
    exfalso
    unfold bitAssign at h
    cases pl with
    | none =>
      have hcond : fixedLv (.member vb.e k tag rn) = true := by simpa only [fixedLv] using hfix rfl
      simp only [bitRV, bfVia] at hnew
      simp [bitEV, hcond, hvol, hd, scratchVar, lookupId, hsc, bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
        Except.bind, hnew] at h
    | some c =>
      simp only [bitRV, bfVia] at hnew
      cases first <;>
      simp [bitEV, hvol, hd, scratchVar, lookupId, hsc, bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
        Except.bind, hnew] at h

/-- The elaborator on `E1 op= E2` where `E1` is a bit-field and `E2` has a
floating type (`Elab.fpAssignOp`): the value of `E2` is kept, and the bit-field
gets the new value `x`, computed from its value and what is kept. -/
theorem assignOpEV_bitF (hs : PSane dm) (hc : ctx.dm = dm) {step bway : LvWay} {pn : String} {o : Option Ast.Expr}
    {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) {vb : EV} {kc : CompositeKind} {tag rn : String}
    {b : BitF} {aop : DataModel.ArithOp} {r v : EV} {k : FloatKind} {core : Ident} {qt : QType}
    {st0 : Bool} {pl : Option Ident} {pf : Pointer} (hpf : stashPtr σ k = some pf)
    (hfix : pl = none → fixedLv vb.e = true) (hvol : vb.volatile = false)
    (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hsc : s.ids.findSome? (·.lookup scratchName) = some (.var core qt st0))
    (ht : r.t = .float k) {c : Bool} (hpl : bitPlace (bitEV vb kc tag rn c b o) bway pn s = .ok (pl, s))
    (he : assignOpEV aop false (bitEV vb kc tag rn c b o) r step bway pn s = .ok (v, s')) :
    ∃ st rd b1 s7 x, Stashes dm ctx env k pf st rd ∧
      fpArith aop { e := toKind b.kind (bitCur dm (bfVia pl (.member vb.e kc tag rn)) b), t := .int b.kind }
        { e := rd, t := .float k } none none s = .ok (b1, s7) ∧
      convertTo (.int b.kind) b1 "assignment" s7 = .ok (x, s') ∧
      v = ⟨stashOrd (bway == .before) (st r.e) (placeExpr pl (.member vb.e kc tag rn))
        (bfStoreExpr dm (bfVia pl (.member vb.e kc tag rn)) core x b.bit b.width b.kind),
        .int (bitKind dm b.kind b.width), false, false, false, false, false, false, none, none, none⟩ := by
  have e1 : (bitEV vb kc tag rn c b o).t = .int b.kind := rfl
  have e2 : (bitEV vb kc tag rn c b o).bits = some (b.bit, b.width) := rfl
  unfold assignOpEV at he
  obtain ⟨u, s1, h1, he1⟩ := st_bind_ok.1 he
  clear he
  have e3 := requireModifiable_st h1
  subst e3
  obtain ⟨u2, s2, h2, he2⟩ := st_bind_ok.1 he1
  clear he1
  cases h2
  simp only [e1, ht, isFloat, isInt, Bool.false_or, Bool.and_self, ↓reduceIte] at he2
  unfold fpAssignOp at he2
  simp only [e1, e2, Option.isSome_some, ↓reduceIte] at he2
  obtain ⟨T, s3, h3, he3⟩ := st_bind_ok.1 he2
  clear he2
  rw [commonType_flt (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl, rfl⟩) (.inr ⟨_, rfl⟩)] at h3
  cases h3
  simp only [fcomTy] at he3
  obtain ⟨res, s4, h4, he4⟩ := st_bind_ok.1 he3
  clear he3
  obtain ⟨rfl, st, rd, rfl, hS⟩ := stashF_ok hs hc ha hpf h4
  simp only at he4
  obtain ⟨u5, s5, h5, he5⟩ := st_bind_ok.1 he4
  clear he4
  cases h5
  obtain ⟨y, s6, h6, he6⟩ := st_bind_ok.1 he5
  clear he5
  have h6' : y = r.e ∧ s6 = s4 := by
    unfold arithConvC at h6
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
      Except.bind, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h6
    exact ⟨h6.1.symm, h6.2.symm⟩
  obtain ⟨rfl, rfl⟩ := h6'
  obtain ⟨pl', s7, h7, he7⟩ := st_bind_ok.1 he6
  clear he6
  rw [hpl] at h7
  cases h7
  obtain ⟨ve, s8, hnew⟩ := bitAssign_new ha.dm hfix hvol hsc he7
  rw [bitAssign_upd ha.dm hfix hvol hsw hsc hnew] at he7
  simp only [Except.ok.injEq, Prod.mk.injEq] at he7
  obtain ⟨rfl, rfl⟩ := he7
  obtain ⟨b1, s9, h8, h9⟩ := st_bind_ok.1 hnew
  exact ⟨st, rd, b1, s9, ve, hS, h8, h9, rfl⟩

/-- A value of a floating type is a number. -/
theorem QR.fltNum {ce : Expr} {k : FloatKind} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.float k) r) : QR dm ctx env ce (.float k) (qnum r) := by
  intro m hm v m' fp hv
  obtain ⟨u, hu, hn⟩ := qnum_ok hv
  have hh := h m hm _ _ _ hu
  obtain ⟨b, rfl, -⟩ := hh.1.flt
  cases hn
  exact hh

theorem fcVal_bfL {l : Ast.Expr} {b : BitF} (h : bfL dm σ l = some b) : fcVal dm l = none := by
  obtain ⟨e, arrow, f, ce, k, tag, q, rfl, -⟩ := bfL_some h
  rfl

/-- What `qrun` does for `l op= r` on a bit-field, where `r` has a floating type. -/
theorem qrun_bitUpdF {op : String} {l r : Ast.Expr} {b : BitF} {ps pf : Pointer} {aop : DataModel.ArithOp}
    {k : FloatKind} (hq : ∀ t q, qty dm σ l ≠ some (.lv t q)) (hb : bfL dm σ l = some b)
    (hp : scratchPtr σ = some ps) (ho : compoundOf op = some aop) (hk : fltOf (qty dm σ r) = some k)
    (hpf : stashPtr σ k = some pf) (m : Mem) :
    qrun dm σ m (.assign op l r) = qbfUpdF dm σ (bfWay (nfId σ) l r) b ps pf (placeFor σ l r) l r (binOf aop) k
      (fun m => qbase dm σ m l) (fun m => qrun dm σ m l)
      (fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) m := by
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, bfL_bfLV hb, hp, ho, hk, hpf]

set_option maxHeartbeats 800000 in
/-- **`E1 op= E2` where `E1` is a bit-field and `E2` has a floating type**
(§6.5.16.2p3): the core expression stores the value that `qbfUpdF` says. -/
theorem elab_bfUpdF (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {op : String} {l r : Ast.Expr} {aop : DataModel.ArithOp} {kq : IntKind} {v : EV}
    {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) (hop : ¬ op = "=") (haop : compoundOf op = some aop)
    (hq : bfAsgF dm σ (bfTo σ l r (bfL dm σ l)) (qty dm σ r) (some aop) = some kq)
    (he : elabExpr (n + 1) (.assign op l r) s = .ok (v, s')) :
    QRes dm σ ctx env (.assign op l r) s v s' (.rv (.int kq)) := by
  obtain ⟨b, k, cr, ps, hbt, hpr, hcr, hpsσ, rfl, hfl⟩ := bfAsgF_some hq
  obtain ⟨⟨f, hf⟩, pf, hpf⟩ := hfl _ rfl
  obtain ⟨hbl, hway, hpl'⟩ := bfTo_some hbt
  rw [elabExpr] at he
  split at he <;> try contradiction
  all_goals (rename_i hx; cases hx)
  all_goals try exact absurd rfl hop
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
  simp only [assignArith_eq, haop] at he
  obtain ⟨vb, kc, tag, rn, tr, c0, o0, k1, rfl, hrn, evb, volb, htw, hpl, hqty, hw0, hwk,
    hsw, hj⟩ := elab_bfL hs hc ih ha hbl h1
  have hkind := bitKind_bfKind dm b.kind b.width
  have ha1 := ha.keep k1
  obtain ⟨k2, -, -, t2, ev2⟩ := (ih r n (by omega) ha1 hpr h3).rval hs hc ha1 hpr h4
  rw [hcr] at t2 ev2
  have ha2 := ha1.keep k2
  obtain ⟨core, qt, st0, hfind, -, -, -, hcore⟩ := ha2.obj _ _ _ _ (scratchPtr_ids hpsσ)
  obtain ⟨r2, hr2, t2, ev2⟩ := QR.src (some r) t2 ev2
  rw [← hr2] at he
  replace he : assignOpEV aop false (bitEV vb kc tag rn c0 b o0) r2 (formWay (nfVar s4) l r)
    (bfWay (nfVar s4) l r) (placeNm (formWay (nfVar s4) l r) r) s4 = .ok (v, s') := by
    rw [placeNm_nv (b := vb.volatile && false) (by simp)]; exact he
  rw [bfWay_mono (nfVar_of ha2) hway, placeNm_of ha2 (formWay_of_bfWay hway)] at he
  have hrun := qrun_bitUpdF hqty hbl hpsσ haop (hpr ▸ fltOf_vt hcr) hpf
  have ev2' : QR dm ctx env r2.e (.float k) (fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) :=
    ev2.fltNum.mono fun m _ x m' fp hx => ⟨fp, by rw [qrun_qconvN] at hx; exact hx⟩
  rcases bfWay_cases hway with ⟨hbb, hW⟩ | ⟨hbb, hW⟩
  · obtain ⟨rfl, hfix, freeb, qu, hty, hR1⟩ := htw hbb
    rw [hW] at he
    obtain ⟨st, rd, b1, s7, x, hS, h7, h8, rfl⟩ := assignOpEV_bitF hs hc ha2 hpf (fun _ => hfix) volb hsw hfind t2 rfl he
    have hcur := bfCur_qr hs hc ha freeb volb hkind (ih _ n (by omega) ha hty h1)
    obtain ⟨k3, hnew⟩ := QR.newF (r := r) hs hc rfl ha2 hf (fcVal_bfL hbl) hS h7 h8 hcur (bfL_int hbl hbb)
    refine ⟨(k1.trans k2).trans k3, rfl, rfl, rfl, by rw [hkind], ?_⟩
    rw [← hkind]
    refine (QR.stashFl hS ev2' (F := fun y fr => qbfStoreR dm b ps (fun m => qbase dm σ m l)
      (qbfNewF dm σ b pf l r (binOf aop) k (fun m => qrun dm σ m l) y fr)) fun y fr hy =>
      QR.bfStore hs hc qu evb hcore hw0 hwk hsw hj (hnew y fr hy)).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
    rw [hrun, hW] at hx
    exact hx
  · obtain ⟨c1, pp, hpp, hbp, hplace⟩ := bitPlace_place ha2 (hpl'.resolve_left (by simp [hbb]))
      (l := bitEV vb kc tag rn c0 b o0) volb
    replace hpp : placeFor σ l r = some pp := hpp
    obtain ⟨st, rd, b1, s7, x, hS, h7, h8, rfl⟩ := assignOpEV_bitF (pl := some c1) hs hc ha2 hpf nofun volb hsw hfind t2
      (hbp _ hW) he
    have hnew := fun (q : Pointer) (hq : q.addr < 2 ^ (8 * dm.sizeofPointer)) =>
      QR.newF (r := r) hs hc rfl ha2 hf (fcVal_bfL hbl) hS h7 h8
        (QR.bfGet (b := atPlace b) hs hc (placed_quiet pp q) (QL.via hc hplace hq) hw0 hwk hsw hj)
        (fun _ _ _ _ h => qbfGet_int h)
    refine ⟨(k1.trans k2).trans (hnew .null (Nat.two_pow_pos _)).1, rfl, rfl, rfl, by rw [hkind], ?_⟩
    rw [← hkind]
    have hst := fun (q : Pointer) (hq : q.addr < 2 ^ (8 * dm.sizeofPointer)) (y : Nat) (fr : BFoot)
        (hy : y < 2 ^ (8 * fltSize k)) =>
      QR.bfStore (b := atPlace b) (lv := bfVia (some c1) (.member vb.e kc tag rn)) hs hc (placed_quiet pp q)
        (QL.via hc hplace hq) hcore hw0 hwk hsw hj
        ((hnew q hq).2 y fr hy)
    rcases hW with hW | hW <;> rw [hW]
    · refine (QR.stashFl hS ev2' (F := fun y fr => qbfPlaced dm b pp (fun m => qbase dm σ m l) fr fun q =>
        qbfStoreR dm (atPlace b) ps q (qbfNewF dm σ b pf l r (binOf aop) k (qbfGet dm (atPlace b) q) y fr))
        fun y fr hy => QR.place hc hplace evb (fun q hq => hst q hq y fr hy) fr).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
      rw [hrun, hW, hpp] at hx
      exact hx
    · refine (QR.placeL hc hplace evb (R2 := fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r))
        (keep := fun m y => stash dm k m pf y.toBits)
        (K := fun y fr q => qbfStoreR dm (atPlace b) ps q
          (qbfNewF dm σ b pf l r (binOf aop) k (qbfGet dm (atPlace b) q) y fr))
        fun q hq => QR.stashFl hS ev2' (F := fun y fr => qbfStoreR dm (atPlace b) ps (placed dm pp q)
          (qbfNewF dm σ b pf l r (binOf aop) k (qbfGet dm (atPlace b) (placed dm pp q)) y fr))
          fun y fr hy => hst q hq y fr hy).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
      rw [hrun, hW, hpp] at hx
      exact hx

/-- What `qrun` does for `l = r` on a bit-field, by the way `w` in which the
implementation finds it, `p` being its object for the address. -/
def bitAsgRun (dm : DataModel) (σ : PEnv) (w : LvWay) (p : Option Pointer) (ps : Pointer) (b : BitF) (l : Ast.Expr)
    (R : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  match w, p with
  | .after, some pp => qbfStoreP dm b ps pp (fun m => qbase dm σ m l) R
  | .before, some pp => qbfStoreL dm b ps pp (fun m => qbase dm σ m l) R
  | _, _ => qbfStoreR dm b ps (fun m => qbase dm σ m l) R

theorem qrun_bitAsg {l r : Ast.Expr} {b : BitF} {ps : Pointer} {w : LvWay} (hq : ∀ t q, qty dm σ l ≠ some (.lv t q))
    (hb : bfL dm σ l = some b) (hp : scratchPtr σ = some ps) (hw : bfWay (nfId σ) l r = w) (m : Mem) :
    qrun dm σ m (.assign "=" l r) =
      bitAsgRun dm σ w (placeFor σ l r) ps b l (bfRhs dm σ b r (qty dm σ r) fun m => qrun dm σ m r >>= qconvN dm σ (qty dm σ r)) m := by
  subst hw
  conv => lhs; unfold qrun
  split
  · rename_i h; exact absurd h (hq _ _)
  · simp only [hb, bfL_bfLV hb, hp, show compoundOf "=" = none from rfl, ↓reduceIte, bitAsgRun]
    cases bfWay (nfId σ) l r <;> cases placeFor σ l r <;> rfl

/-- The store of a value in a bit-field (§6.5.16.1p2), which the core expression
`ve` gives as `R` says (`bitAsgRun`). -/
theorem bitAsg_ok (hs : PSane dm) (hc : ctx.dm = dm) {l r : Ast.Expr} {b : BitF} {ps : Pointer} {s2 s' : Elab.St}
    {vb v : EV} {kc : CompositeKind} {tag rn : String} {c0 : Bool} {o0 : Option Ast.Expr} {ve : Expr}
    {P : String → Option Bool} {R : Mem → Except Err (SV × Mem × BFoot)} (ha2 : PAgrees dm σ s2 ctx env)
    (hbl : bfL dm σ l = some b) (hpsσ : scratchPtr σ = some ps) (hway : bfWay (nfId σ) l r ≠ .none)
    (hP : ∀ x b, nfId σ x = some b → P x = some b)
    (evb : QL dm ctx env (.member vb.e kc tag rn) (qoff dm b.off fun m => qbase dm σ m l)) (volb : vb.volatile = false)
    (htw : bfBase l = true → o0 = none ∧ fixedLv vb.e = true ∧ Quiet (fun m => qbase dm σ m l))
    {pn : String} (hpl : bfBase l = true ∨ (placeAt σ pn).isSome = true)
    (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind) (hsw : b.bit % 8 + b.width ≤ dm.width .ullong)
    (hj : ((b.bit / 8 + bfCount b.bit b.width : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt))))
    (he : assignEV (bitEV vb kc tag rn c0 b o0) ve (bfWay P l r) pn s2 = .ok (v, s')) :
    s' = s2 ∧ v = { e := v.e, t := .int (bitKind dm b.kind b.width) } ∧
      QR dm ctx env v.e (.int (bitKind dm b.kind b.width)) (bitAsgRun dm σ (bfWay (nfId σ) l r) (placeAt σ pn) ps b l R) := by
  obtain ⟨core, qt, st, hfind, -, -, -, hcore⟩ := ha2.obj _ _ _ _ (scratchPtr_ids hpsσ)
  rw [bfWay_mono hP hway] at he
  rcases bfWay_cases hway with ⟨hbb, hW⟩ | ⟨hbb, hW⟩
  · obtain ⟨rfl, hfix, qu⟩ := htw hbb
    rw [hW, assignEV_fixed ha2.dm hfix volb hsw hfind] at he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨rfl, rfl, ?_⟩
    rw [hW]
    exact QR.bfStore hs hc qu evb hcore hw0 hwk hsw hj hv
  · obtain ⟨c1, pp, hpp, hbp, hplace⟩ := bitPlace_place ha2 (hpl.resolve_left (by simp [hbb]))
      (l := bitEV vb kc tag rn c0 b o0) volb
    rw [assignEV_place ha2.dm volb hsw hfind (hbp _ hW)] at he
    simp only [Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨rfl, rfl, ?_⟩
    unfold bitAsgRun
    rw [hpp]
    rcases hW with hW | hW <;> rw [hW]
    · exact QR.bfStoreP hs hc hplace hcore evb hw0 hwk hsw hj hv
    · exact QR.bfStoreL hs hc hplace hcore evb hw0 hwk hsw hj hv

end safecc.Front.Sem
