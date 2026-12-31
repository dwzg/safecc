-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabInit
import safecc.Front.Sem.ElabPure
import safecc.Front.Sem.ElabVol
import safecc.Front.Sem.LTab

/-!
# The stores of an initializer

The assignments the elaborator makes of the initializer of an object
with automatic storage duration (`Elab.autoStores`), each evaluated as a
void expression, store what the surface semantics stores (`lleaves`,
`lzeros`, §6.7.9p11, p17, p19, p21): in the statements of a declaration,
and in the expression a compound literal is (§6.5.2.5p4), which
evaluates them one after the other and designates the object.

The elaborator's correctness on the expressions of the list is an
hypothesis here (`ElabBelow`), as the list may be that of a compound
literal in the expression it is proved of.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} {K : Nat}

theorem map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {y : β} (h : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> simp_all [Except.map]

/-- The core expression `ce`, evaluated as a void expression (§6.8.3p2),
changes the memory as `F` says, where `F` gives a result. -/
def EffP (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (F : Mem → Except Err Mem) :
    Prop :=
  ∀ m, Small dm ctx m → ∀ m', F m = .ok m' →
    Small dm ctx m' ∧ ∃ N, ∀ f, N ≤ f → ∃ x, evalRv ctx env f ce m = .ok (x, m')

theorem EffP.congr {ce : Expr} {F G : Mem → Except Err Mem} (h : EffP dm ctx env ce F)
    (e : ∀ m, G m = F m) : EffP dm ctx env ce G :=
  fun m hm m' hx => h m hm m' (by rw [← e]; exact hx)

/-- The store of the core assignment `ce`, as `lstore` says. -/
theorem storeP_of {ce : Expr} {t : CType} {r1 r2 : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t (qstore dm σ t false r1 r2 (fun m2 p v => do
        let m' ← pstore dm σ m2 t p (match t with
          | .int k => v.conv dm k
          | _ => v)
        let w ← lconv dm σ m' (some (.lv t {})) (.ptr p)
        pure (w, m')))) : EffP dm ctx env ce fun m => lstore dm σ m t r1 r2 := by
  refine fun m hm m' hx => ?_
  unfold lstore at hx
  obtain ⟨⟨w, m1, fp⟩, hq, rfl⟩ := map_ok hx
  obtain ⟨-, hsm, N, hN⟩ := h m hm w m1 fp hq
  exact ⟨hsm, N, fun f hf => ⟨_, hN f hf⟩⟩

/-- The core of a store of an initializer of the fragment in the object
that the core lvalue `lv` designates, as `r1` says. -/
theorem elabStore_ok (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {t : CType} {e : Ast.Expr} {lv : Expr}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ t e = true) (hot : objTy σ.tags t = true)
    (hl : QL dm ctx env lv r1)
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    {w : String} (h3 : convertTo t { v with src := some e } w s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ ∀ {W}, Same W → EffP dm ctx env (.assign t lv val)
      fun m => lstore dm σ m t r1 (W (ptrConvRun dm (σ.fpAt dm e) t (qty dm σ e) fun m => qval dm σ m e)) := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  have nv := ev.rval_nv hs hc ha hq h2
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have hmap : (some cl).map Cl.vt = some cl.vt := rfl
  by_cases hfl : cnv t cl.vt = true
  · -- a conversion between arithmetic types, one of them a floating type
    obtain ⟨k5, q5⟩ := convertTo_cnv hs hc (ha.keep k2) hq hfl hot t2 ev2 h3
    rw [hq] at q5
    refine ⟨k2.trans k5, fun hW => storeP_of ?_⟩
    cases t with
    | int k =>
      refine (QR.assign_int (σ := σ) hs.sane hc hl ((q5.argConv hs).sameMap hW)).mono fun m _ x m' fp hx => ⟨fp, ?_⟩
      simpa [qstore_qmap, argConv] using hx
    | float k => exact QR.assign_flt (σ := σ) hs hc hot hl (q5.same hW)
    | _ => cases hfl
  replace hfl : cnv t cl.vt = false := by simpa using hfl
  rw [convertTo_src (by rw [t2]; exact cnv_flt hfl)] at h3
  cases t <;> rcases hvt : cl.vt <;> simp only [hvt] at hok hfl <;> (try cases hok) <;> (try cases hfl) <;> (try exact (cnv_no hok hfl).elim)
  · rw [hvt] at t2 ev2 hmap
    rw [ptrConvRun_int _ hmap]
    simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    refine ⟨k2, fun hW => storeP_of ?_⟩
    refine (QR.assign_int (σ := σ) hs.sane hc hl ((QR.toKindC hs.sane hc t2 ev2).sameMap hW)).mono
      fun m _ x m' fp hx => ⟨fp, ?_⟩
    simpa [qstore_qmap] using hx
  · -- a null pointer constant (§6.3.2.3p3)
    rw [hvt] at t2 ev2 hmap
    rw [ptrConvRun_nullc _ hmap]
    obtain ⟨rfl, ev3⟩ := QR.nullConvert hs hc (ha.keep k2) t2 l2 f2 (NVOk.int nv t2) ev2 h3
    refine ⟨k2, fun hW => storeP_of ((QR.assign_ptr (σ := σ) hc hl (ev3.sameMap hW)).mono
      fun m _ x m' fp hx => ⟨fp, ?_⟩)⟩
    simpa [qstore_qmap, pstore, SV.toPtr_ptr] using hx
  · -- a pointer, converted as if by assignment (§6.5.16.1p1)
    rw [hvt] at t2 ev2
    obtain ⟨rfl, ev3⟩ := QR.ptrConvert hc hq (ha.keep k2) nv hvt t2 ev2 hok
      (fun h => nv_voidNull hs.sane ha.ice h1 h2 nv (by simpa using h)) (objTy_ptee' hot) h3
    rw [hq] at ev3
    exact ⟨k2, fun hW => storeP_of (QR.assign_ptr (σ := σ) hc hl (ev3.same hW))⟩
  · rename_i k tag k' tag'
    rw [ptrConvRun_nptr _ hmap (by rw [hvt]; rfl) (by simp) (by simp)]
    simp only [beq_iff_eq] at hok
    rw [hok] at hvt
    rw [hvt] at t2 ev2
    simp only [objTy, Option.isSome_iff_exists] at hot
    obtain ⟨ci, hci⟩ := hot
    have hsa : sizeAlign dm σ.tags (.composite k tag) = some (ci.size, ci.align) := by
      simp [sizeAlign, hci]
    simp only [convertTo, t2, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact ⟨k2, fun hW => storeP_of (QR.assign_agg (σ := σ) hc hsa ha.ctenv hl (ev2.same hW))⟩

/-- The core null pointer constant of a pointer type (§6.3.2.3p3). -/
theorem QR.nullPtr {q : Quals} {t : CType} :
    QR dm ctx env (.nullPtr (.pointer q t)) (.pointer q t) (fun m => .ok (.ptr .null, m, {})) := by
  refine fun m hm v m' fp hv => ?_
  simp only [Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl, rfl⟩ := hv
  refine ⟨trivial, hm, 1, fun f hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]; simp [toVal, SV.toPtr, pure, StateT.pure, Except.pure]

/-- Zero converts to zero (§6.3.1.3p1). -/
theorem convert_zero (k : IntKind) : dm.convert k 0 = 0 := by
  unfold DataModel.convert; split <;> simp

/-- The zero store of an element the list leaves out (§6.7.9p10, p21). -/
theorem zeroP (hs : PSane dm) (hc : ctx.dm = dm) {st : FpStore} (hst : StoreOk ctx st) {elem : CType} {lv : Expr}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} (hsc : scalarTy elem = true)
    (hl : QL dm ctx env lv r1) :
    EffP dm ctx env (.assign elem lv (zeroE elem))
      fun m => lstore dm σ m elem r1 (lzeroRun dm st elem) := by
  cases elem with
  | int k =>
    refine storeP_of ((QR.assign_int (σ := σ) hs.sane hc hl
      (QR.const hc ⟨minValue_le_zero k, ?_⟩)).mono fun m _ x m' fp hx => ⟨fp, ?_⟩)
    · unfold DataModel.maxValue
      split
      · have : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
        omega
      · have : (0 : Int) < 2 ^ dm.width k := Int.pow_pos (by decide)
        omega
    · have e : (fun m => (Except.ok (SV.int 0, m, ({} : BFoot)) : Except Err (SV × Mem × BFoot))) =
          qmap (fun m => .ok (.int 0, m, {})) fun _ v => .ok (v.conv dm k) := by
        funext m; simp [qmap, SV.conv, convert_zero, SV.toInt_int]; rfl
      rw [e, qstore_qmap]
      rw [lzeroRun_nld dm (by simp)] at hx
      simpa [lzero] using hx
  | pointer q t =>
    exact storeP_of ((QR.assign_ptr (σ := σ) hc hl QR.nullPtr).mono
      fun m _ x m' fp hx => ⟨fp, by rw [lzeroRun_nld dm (by simp)] at hx; simpa [lzero] using hx⟩)
  | float k =>
    have hk : fragFlt k = true := hsc
    by_cases hkl : k = .longDouble
    · subst hkl
      have h0 := (QR.ldConst (env := env) (ctx := ctx) hs hc (b := 0) (by decide)).mono
        (r' := lzeroRun dm st (.float .longDouble)) fun m _ w m' fp hw => ⟨fp, by
          obtain ⟨⟨w', m1⟩, h2, hw⟩ := qbind_ok.1 hw
          exact qbind_ok.2 ⟨_, runOp_le hst h2, hw⟩⟩
      exact storeP_of (QR.assign_flt (σ := σ) hs hc hk hl h0)
    have hrep : ∃ rk, zeroE (.float k) = .intConst rk (0 : Nat) ∧ Elab.Fp.repr k = some rk := by
      cases k <;> first | exact ⟨_, rfl, rfl⟩ | exact absurd rfl hkl
    obtain ⟨rk, hz, hrep⟩ := hrep
    rw [hz]
    exact storeP_of ((QR.assign_flt (σ := σ) hs hc hk hl (QR.fltConst hs hc hrep (Nat.two_pow_pos _))).mono
      fun m _ x m' fp hx => ⟨fp, by
        rw [lzeroRun_nld dm (fun h => hkl (CType.float.inj h))] at hx
        simpa [lzero] using hx⟩)
  | _ => simp [scalarTy] at hsc

/-- The store of a character of a string literal that initializes an
array (§6.7.9p14): the core stores the character converted to the type
of the element. -/
theorem chrP (hs : PSane dm) (hc : ctx.dm = dm) {k : IntKind} {lv : Expr}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv r1) (v : Int) :
    EffP dm ctx env (.assign (.int k) lv (.intConst k (dm.convert k v)))
      fun m => lstore dm σ m (.int k) r1 fun m => .ok (.int v, m, {}) := by
  refine storeP_of ((QR.assign_int (σ := σ) hs.sane hc hl
    (QR.const hc (dm.convert_inRange _ _ (hs.sane.width k)))).mono
    fun m _ x m' fp hx => ⟨fp, ?_⟩)
  have e : (fun m => (Except.ok (SV.int (dm.convert k v), m, ({} : BFoot)) :
      Except Err (SV × Mem × BFoot))) =
      qmap (fun m => .ok (.int v, m, {})) fun _ w => .ok (w.conv dm k) := by
    funext m; simp [qmap, SV.conv, SV.toInt_int]; rfl
  rw [e, qstore_qmap]
  simpa [SV.conv, SV.toInt_int, convert_convert hs.sane] using hx

/-- The value of an expression that initializes an integer (§6.7.9p11):
converted to its type as by assignment (§6.5.16.1p2). -/
theorem elabVal_int (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {k : IntKind} {e : Ast.Expr}
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ (.int k) e = true)
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo (.int k) { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ QR dm ctx env val (.int k)
      (qmap (ptrConvRun dm (σ.fpAt dm e) (.int k) (qty dm σ e) fun m => qval dm σ m e) fun _ w => .ok (w.conv dm k)) := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  obtain ⟨k2, -, -, t2, ev2⟩ := ev.rval hs hc ha hq h2
  by_cases hfl : cnv (.int k) cl.vt = true
  · obtain ⟨k5, q5⟩ := convertTo_cnv hs hc (ha.keep k2) hq hfl (show objTy σ.tags (.int k) = true from rfl) t2 ev2 h3
    rw [hq] at q5
    exact ⟨k2.trans k5, q5.argConv hs⟩
  replace hfl : cnv (.int k) cl.vt = false := by simpa using hfl
  rw [convertTo_src (by rw [t2]; exact cnv_flt hfl)] at h3
  rcases hvt : cl.vt <;> simp only [hvt] at hok hfl <;> (try cases hok) <;> (try cases hfl) <;> (try exact (cnv_no hok hfl).elim)
  rw [ptrConvRun_int _ (by rw [Option.map_some, hvt])]
  rw [hvt] at t2 ev2
  simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  exact ⟨k2, QR.toKindC hs.sane hc t2 ev2⟩

/-- A core expression statement runs as the surface semantics of its
expression says (§6.8.3p2). -/
theorem exprP_of {ce : Expr} {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce t r) : EffP dm ctx env ce fun m => (r m).map (·.2.1) := by
  refine fun m hm m' hx => ?_
  obtain ⟨⟨w, m1, fp⟩, hq, rfl⟩ := map_ok hx
  obtain ⟨-, hsm, N, hN⟩ := h m hm w m1 fp hq
  exact ⟨hsm, N, fun f hf => ⟨_, hN f hf⟩⟩

/-- The core of the initialization of a volatile object of integer type
that the core lvalue `lv` designates, as `r1` says (§6.7.9p11, §6.7.3p7): one
store, as `lstoreI` says. -/
theorem elabStoreV_ok {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (ihE : ElabBelow dm σ ctx env K) {k : IntKind} {e : Ast.Expr} {lv : Expr} {r1 : Mem → Except Err (SV × Mem × BFoot)}
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ (.int k) e = true)
    (hl : QL dm ctx env lv r1)
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo (.int k) { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ ∀ {W}, Same W → EffP dm ctx env (.vstore (.int k) lv val) fun m => lstoreI dm σ true m (.int k) r1
      (W (ptrConvRun dm (σ.fpAt dm e) (.int k) (qty dm σ e) fun m => qval dm σ m e)) := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have hmap : (some cl).map Cl.vt = some cl.vt := rfl
  by_cases hfl : cnv (.int k) cl.vt = true
  · obtain ⟨k5, q5⟩ := convertTo_cnv hs hc (ha.keep k2) hq hfl (by rfl) t2 ev2 h3
    rw [hq] at q5
    refine ⟨k2.trans k5, fun {W} hW => (exprP_of (QR.vstore (σ := σ) hs.sane hc ha.dev hl (q5.same hW))).congr fun m => ?_⟩
    simp only [lstoreI, hq]
  replace hfl : cnv (.int k) cl.vt = false := by simpa using hfl
  rw [convertTo_src (by rw [t2]; exact cnv_flt hfl)] at h3
  rcases hvt : cl.vt <;> simp only [hvt] at hok hfl <;> (try cases hok) <;> (try cases hfl) <;> (try exact (cnv_no hok hfl).elim)
  rw [hvt] at t2 ev2
  simp only [convertTo, t2, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  refine ⟨k2, fun {W} hW => exprP_of ((QR.vstore (σ := σ) hs.sane hc ha.dev hl ((QR.toKindC hs.sane hc t2 ev2).sameMap hW)).mono
    (r' := qstore dm σ (.int k) false r1
      (W (ptrConvRun dm (σ.fpAt dm e) (.int k) (some cl) fun m => qval dm σ m e)) (vasgn dm σ k))
    fun m _ x m' fp hx => ?_) |>.congr fun m => ?_⟩
  · rw [ptrConvRun_int _ (by rw [Option.map_some, hvt])] at hx
    exact vasgn_conv hs.sane hx
  · simp only [lstoreI, hq]

/-- `elabStoreV_ok` for a volatile object of pointer type, as `lstoreI` says. -/
theorem elabStoreVP_ok {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (ihE : ElabBelow dm σ ctx env K) {q : Quals} {u : CType} {e : Ast.Expr} {lv : Expr} {r1 : Mem → Except Err (SV × Mem × BFoot)}
    {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ (.pointer q u) e = true)
    (hot : objTy σ.tags (.pointer q u) = true)
    (hl : QL dm ctx env lv r1)
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo (.pointer q u) { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ ∀ {W}, Same W → EffP dm ctx env (.vstore (.pointer q u) lv val) fun m => lstoreI dm σ true m (.pointer q u) r1
      (W (ptrConvRun dm (σ.fpAt dm e) (.pointer q u) (qty dm σ e) fun m => qval dm σ m e)) := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  have nv := ev.rval_nv hs hc ha hq h2
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have hmap : (some cl).map Cl.vt = some cl.vt := rfl
  rcases hvt : cl.vt with _ | ka | _ | ⟨r', b⟩ | _ | _ | _ <;> simp only [hvt] at hok <;> (try cases hok) <;>
    rw [convertTo_src (by rw [t2, hvt]; rfl)] at h3
  · -- a null pointer constant (§6.3.2.3p3)
    rw [hvt] at t2 ev2 hmap
    obtain ⟨rfl, ev3⟩ := QR.nullConvert hs hc (ha.keep k2) t2 l2 f2 (NVOk.int nv t2) ev2 h3
    refine ⟨k2, fun {W} hW => exprP_of ((QR.vstoreP (σ := σ) hc hl (ev3.sameMap hW)).mono
      (r' := qstore dm σ (.pointer q u) false r1
        (W (ptrConvRun dm (σ.fpAt dm e) (.pointer q u) (some cl) fun m => qval dm σ m e))
        (vasgnP dm σ (.pointer q u)))
      fun m _ x m' fp hx => ⟨fp, ?_⟩) |>.congr fun m => ?_⟩
    · rw [ptrConvRun_nullc _ hmap] at hx
      have hv : ∀ m2 p2 v2, vasgnP dm σ (.pointer q u) m2 p2 (.ptr v2.toPtr) =
          vasgnP dm σ (.pointer q u) m2 p2 v2 := fun _ _ _ => by simp only [vasgnP, vseen, pstore, SV.toPtr_ptr]
      simpa [qstore_qmap, hv] using hx
    · simp only [lstoreI, hq]
  · -- a pointer, converted as if by assignment (§6.5.16.1p1)
    rw [hvt] at t2 ev2
    obtain ⟨rfl, ev3⟩ := QR.ptrConvert hc hq (ha.keep k2) nv hvt t2 ev2 hok
      (fun h => nv_voidNull hs.sane ha.ice h1 h2 nv (by simpa using h)) (objTy_ptee' hot) h3
    refine ⟨k2, fun {W} hW => (exprP_of (QR.vstoreP (σ := σ) hc hl (ev3.same hW))).congr fun m => ?_⟩
    simp only [lstoreI, hq]

/-- `elabStoreV_ok` for a volatile object of floating type, as `lstoreI` says. -/
theorem elabStoreVF_ok {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm)
    (ihE : ElabBelow dm σ ctx env K) {k : FloatKind} {rk : IntKind} (hk : Elab.Fp.repr k = some rk) {e : Ast.Expr}
    {lv : Expr} {r1 : Mem → Except Err (SV × Mem × BFoot)} {s1 s2 s3 s4 : Elab.St} {v0 v : EV} {val : Expr}
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ (.float k) e = true)
    (hl : QL dm ctx env lv r1)
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo (.float k) { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ ∀ {W}, Same W → EffP dm ctx env (.vstore (.int rk) lv val) fun m => lstoreI dm σ true m (.float k) r1
      (W (ptrConvRun dm (σ.fpAt dm e) (.float k) (qty dm σ e) fun m => qval dm σ m e)) := by
  unfold linitOk at hok
  rcases hq : qty dm σ e with _ | cl <;> simp only [hq] at hok
  · cases hok
  have ev := ihE e n hn ha hq h1
  obtain ⟨k2, l2, f2, t2, ev2⟩ := ev.rval hs hc ha hq h2
  have hft : fltConv (.float k) cl.vt = true := by
    rcases hvt : cl.vt <;> simp only [hvt] at hok <;> first | rfl | cases hok
  obtain ⟨k5, q5⟩ := convertTo_fp hs hc (ha.keep k2) hq hft
    (show objTy σ.tags (.float k) = true by cases k <;> first | rfl | cases hk) t2 ev2 h3
  rw [hq] at q5
  refine ⟨k2.trans k5, fun {W} hW => (exprP_of (QR.vstoreF (σ := σ) hs hc hk hl (q5.same hW))).congr fun m => ?_⟩
  simp only [lstoreI, hq]

/-- The core of a store of an initializer of the fragment in the object, volatile if `vol`, that the
core lvalue `lv` designates, as `r1` says (`elabStore_ok`, `lstoreI`). -/
theorem elabStoreI_ok {K : Nat} (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {t : CType}
    {e : Ast.Expr} {lv : Expr} {r1 : Mem → Except Err (SV × Mem × BFoot)} {s1 s2 s3 s4 : Elab.St} {v0 v : EV}
    {val : Expr} (vol : Bool) (hv : vol = true → volSet t = true)
    (ha : PAgrees dm σ s1 ctx env) (hok : linitOk dm σ t e = true) (hot : objTy σ.tags t = true)
    (hl : QL dm ctx env lv r1)
    {n : Nat} (hn : n < K) (h1 : elabExpr n e s1 = .ok (v0, s2)) (h2 : rval v0 s2 = .ok (v, s3))
    (h3 : convertTo t { v with src := some e } "initialization" s3 = .ok (val, s4)) :
    PKeeps s1 s4 ∧ ∀ {W}, Same W → EffP dm ctx env (setStore t vol lv val)
      fun m => lstoreI dm σ vol m t r1 (W (ptrConvRun dm (σ.fpAt dm e) t (qty dm σ e) fun m => qval dm σ m e)) := by
  have hn' := fun (W : _) (hW : Same W) => (elabStore_ok hs hc ihE ha hok hot hl hn h1 h2 h3).2 hW
  have hk := (elabStore_ok hs hc ihE ha hok hot hl hn h1 h2 h3).1
  cases vol with
  | false =>
    refine ⟨hk, fun {W} hW => ?_⟩
    rw [setStore_nv]
    exact hn' W hW
  | true =>
    replace hv := hv rfl
    cases t with
    | int k => exact elabStoreV_ok hs hc ihE ha hok hl hn h1 h2 h3
    | pointer q u => exact elabStoreVP_ok hs hc ihE ha hok hot hl hn h1 h2 h3
    | float k => cases k <;> first
        | exact elabStoreVF_ok hs hc ihE rfl ha hok hl hn h1 h2 h3
        | cases hv
    | _ => exact ⟨hk, fun {W} hW => hn' W hW⟩

/-- The zero of a scalar that a list leaves out, of an object that is volatile if `vol`
(§6.7.9p21, `zeroP`). -/
theorem zeroPI (hs : PSane dm) (hc : ctx.dm = dm) {st : FpStore} (hst : StoreOk ctx st)
    (hdv : DevOk σ.pf ctx.platform) {vol : Bool} {elem : CType} {lv : Expr}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} (hsc : scalarTy elem = true) (hv : vol = true → volSet elem = true)
    (hl : QL dm ctx env lv r1) :
    EffP dm ctx env (setStore elem vol lv (zeroE elem))
      fun m => lstoreI dm σ vol m elem r1 (lzeroRun dm st elem) := by
  cases vol with
  | false => rw [setStore_nv]; exact zeroP hs hc hst hsc hl
  | true =>
    replace hv := hv rfl
    cases elem with
    | int k =>
      have h0 := dm.convert_inRange k 0 (hs.sane.width k)
      rw [convert_zero] at h0
      exact exprP_of ((QR.vstore (σ := σ) hs.sane hc hdv hl (QR.const hc h0)).mono
        fun m _ x m' fp hx => ⟨fp, by rw [lzeroRun_nld dm (by simp)] at hx; simpa [lzero] using hx⟩)
    | pointer q t =>
      exact exprP_of ((QR.vstoreP (σ := σ) hc hl QR.nullPtr).mono
        fun m _ x m' fp hx => ⟨fp, by rw [lzeroRun_nld dm (by simp)] at hx; simpa [lzero] using hx⟩)
    | float k =>
      cases k <;> first
        | exact exprP_of ((QR.vstoreF (σ := σ) hs hc rfl hl (QR.fltConst hs hc rfl (Nat.two_pow_pos _))).mono
            fun m _ x m' fp hx => ⟨fp, by rw [lzeroRun_nld dm (by simp)] at hx; simpa [lzero] using hx⟩)
        | cases hv
    | _ => simp [scalarTy] at hsc

/-- The store of a character of a string literal in an array that is volatile if `vol` (§6.7.9p14,
`chrP`). -/
theorem chrPI (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) (vol : Bool) {k : IntKind} {lv : Expr}
    {r1 : Mem → Except Err (SV × Mem × BFoot)} (hl : QL dm ctx env lv r1) (v : Int) :
    EffP dm ctx env (setStore (.int k) vol lv (.intConst k (dm.convert k v)))
      fun m => lstoreI dm σ vol m (.int k) r1 fun m => .ok (.int v, m, {}) := by
  cases vol with
  | false => rw [setStore_nv]; exact chrP hs hc hl v
  | true =>
    refine exprP_of ((QR.vstore (σ := σ) hs.sane hc hdv hl
      (QR.const hc (dm.convert_inRange _ _ (hs.sane.width k)))).mono fun m _ x m' fp hx => ?_)
    have e : (fun m => (Except.ok (SV.int (dm.convert k v), m, ({} : BFoot)) :
        Except Err (SV × Mem × BFoot))) =
        qmap (fun m => .ok (.int v, m, {})) fun _ w => .ok (w.conv dm k) := by
      funext m; simp [qmap, SV.conv, SV.toInt_int]; rfl
    rw [e]
    exact vasgn_conv hs.sane hx

/-- The zero stores of the scalars a list leaves out (§6.7.9p10, p21):
each runs as `lzerosI` says. -/
theorem SLeaves.effP (hs : PSane dm) (hc : ctx.dm = dm) (hst : StoreOk ctx σ.fst)
    (hdv : DevOk σ.pf ctx.platform) {vol : Bool} {core : Ident} {p : Pointer}
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p) {zs ws}
    (h : SLeaves dm σ ctx env (.var core) zs ws) (hv : vol = true → ∀ z ∈ ws, volSet z.2.1 = true) :
    ∃ Z : List (Expr × (Mem → Except Err Mem)),
      Z.map (·.1) = zs.map (fun z => (setStore z.2.1 vol z.2.2 (zeroE z.2.1))) ∧
      (∀ x ∈ Z, EffP dm ctx env x.1 x.2) ∧
      ∀ m, Z.foldlM (fun m x => x.2 m) m = lzerosI dm σ vol p ws m := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, fun m => rfl⟩
  | @cons z w zs ws e1 e2 e3 e4 _ ih =>
    obtain ⟨Z, f1, f2, f3⟩ := ih fun h z hz => hv h z (List.mem_cons_of_mem _ hz)
    refine ⟨((setStore z.2.1 vol z.2.2 (zeroE z.2.1)),
      fun m => lstoreI dm σ vol m w.2.1 (lat dm σ p w.2.2) (lzeroRun dm σ.fst w.2.1)) :: Z,
      by simp [f1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [e2]
        exact zeroPI hs hc hst hdv e4 (fun h => hv h w (List.mem_cons_self ..)) (e3.1 _ (QL.var hp))
      · exact f2 x hx
    · intro m
      obtain ⟨o, u, path⟩ := w
      simp only [List.foldlM_cons, lzerosI]
      cases lstoreI dm σ vol m u (lat dm σ p path) (lzeroRun dm σ.fst u) with
      | error _ => rfl
      | ok m1 => exact f3 m1

theorem lzerosI_false (p : Pointer) : ∀ (zs : List (Nat × CType × List LStep)) (m : Mem),
    lzerosI dm σ false p zs m = lzeros dm σ p zs m
  | [], _ => rfl
  | (_, t, path) :: zs, m => by
    simp only [lzerosI, lzeros, lstoreI, lzerosI_false p zs]

/-- The steps to a subobject change nothing, and lead to the same subobject in each
memory with the same allocations (§6.5.2.1p2, §6.5.2.3p3). -/
theorem Quiet.lat (p : Pointer) (path : List LStep) : Quiet (Sem.lat dm σ p path) := by
  have key : ∀ (path : List LStep) {r : Mem → Except Err (SV × Mem × BFoot)}, Quiet r →
      Quiet (path.foldl (lstep dm σ) r) := by
    intro path
    induction path with
    | nil => exact fun h => h
    | cons st path ih =>
      intro r h
      rw [List.foldl_cons]
      refine ih ?_
      cases st with
      | mem o => simp only [lstep]; exact h.qmap fun _ _ _ _ _ => rfl
      | elem t i =>
        simp only [lstep]
        exact h.qbin (Quiet.pure _) fun m M rd v w hM => by
          simp only [padd, hM.move]
  exact key path (Quiet.pure _)

/-- A path whose last step is to a member leads to an address of the address space
(§6.5.2.3p3). -/
theorem lat_mem {p : Pointer} {pre : List LStep} {o : Nat} {m m' : Mem} {v : SV} {f : BFoot}
    (h : lat dm σ p (pre ++ [.mem o]) m = .ok (v, m', f)) :
    ∃ q : Pointer, v = .ptr q ∧ q.addr < 2 ^ (8 * dm.sizeofPointer) := by
  unfold lat at h
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lstep] at h
  obtain ⟨u, -, hu⟩ := qmap_ok h
  cases hu
  exact ⟨_, rfl, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- The number of a value converted to the kind `k` of a bit-field. -/
theorem QR.convN {ce : Expr} {k : IntKind} {R : Mem → Except Err (SV × Mem × BFoot)}
    (h : QR dm ctx env ce (.int k) (qmap R fun _ w => .ok (w.conv dm k))) :
    QN dm ctx env ce k (qmap (qnum R) fun _ w => .ok (.int (dm.convert k w.toInt))) := by
  refine h.toQN.mono fun m _ v m' fp hv => ⟨fp, ?_⟩
  obtain ⟨u, hu, hv⟩ := qmap_ok hv
  cases hv
  obtain ⟨w, hw, hn⟩ := qnum_ok hu
  exact qnum_of (qmap_of hw rfl) (SV.num_conv hn).2

/-- The store of a leaf of a bit-field, of a member of an object (§6.7.9p17,
§6.7.2.1p10): the core runs `bfStoreExpr` as `qbfStore` stores. -/
theorem bfLeafP (hs : PSane dm) (hc : ctx.dm = dm) {core sc : Ident} {p ps : Pointer}
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p)
    (hsc : (env.lookup sc <|> ctx.globals.lookup sc) = some ps) {lv val : Expr}
    {path : List LStep} (hlv : LvAtQ dm σ ctx env (.var core) lv path)
    {pre : List LStep} {o : Nat} (hpre : path = pre ++ [.mem o])
    {bit w : Nat} {k : IntKind} (hw0 : 0 < w) (hwk : w ≤ dm.width k)
    (hsw : bit % 8 + w ≤ dm.width .ullong)
    (hj : ((bit / 8 + bfCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    {R : Mem → Except Err (SV × Mem × BFoot)}
    (hv : QR dm ctx env val (.int k) (qmap R fun _ w => .ok (w.conv dm k))) :
    EffP dm ctx env (bfStoreExpr dm lv sc val bit w k) fun m =>
      (qbfStoreR dm ⟨0, bit, w, k⟩ ps (lat dm σ p path) (qnum R) m).map (·.2.1) := by
  have hl : QL dm ctx env lv (qoff dm (⟨0, bit, w, k⟩ : BitF).off (lat dm σ p path)) := by
    refine (hlv _ (QL.var hp)).mono fun m _ v m' fp hv => ⟨fp, ?_⟩
    obtain ⟨u, hu, hv⟩ := qmap_ok hv
    rw [hpre] at hu
    obtain ⟨q, rfl, hq⟩ := lat_mem hu
    rw [← hpre] at hu
    have e : q.addr % 2 ^ (8 * dm.sizeofPointer) = q.addr := Nat.mod_eq_of_lt hq
    simp only [SV.toPtr_ptr, Nat.add_zero, e, Except.ok.injEq] at hv
    subst hv
    exact hu
  exact exprP_of (QR.bfStore (b := ⟨0, bit, w, k⟩) hs hc (Quiet.lat p path) hl hsc hw0 hwk hsw hj hv.convN)

/-- The stores of the leaves of a list (§6.7.9p17): each runs as
`lleaves` says; a leaf of a bit-field through the implementation's own
object `sc` (§6.7.2.1p10). -/
theorem Leaves.effP (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {core sc : Ident} {p : Pointer}
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p) {S S' : Elab.St}
    {ls : List Leaf} {sls : List LLeaf} (h : Leaves dm σ ctx env K (.var core) S ls sls S')
    (ha : PAgrees dm σ S ctx env)
    (hbf : ∀ sl ∈ sls, sl.pk = none → sl.bf.isSome = true →
      ∃ ps, scratchPtr σ = some ps ∧ (env.lookup sc <|> ctx.globals.lookup sc) = some ps) :
    ∃ L : List (Expr × (Mem → Except Err Mem)),
      L.map (·.1) = (ls.filter fun l => l.pick.isNone).map
        (fun l => (leafStore dm sc l)) ∧
      (∀ x ∈ L, EffP dm ctx env x.1 x.2) ∧
      ∀ m, L.foldlM (fun m x => x.2 m) m = lleaves dm σ p sls m := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, fun m => rfl⟩
  | skip k _ ih => exact ih (ha.keep k) hbf
  | pick hp' e2 _ _ _ _ _ ih =>
    obtain ⟨L, f1, f2, f3⟩ := ih ha fun sl hsl => hbf sl (List.mem_cons_of_mem _ hsl)
    exact ⟨L, by simp [hp', f1], f2, fun m => by simp only [lleaves, e2]; exact f3 m⟩
  | @leaf S1 S2 S3 S4 S5 l ls sl sls n v0 v hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 _ _ ih =>
    have hok : linitOk dm σ sl.ty sl.e = true := by
      simp only [lok, Bool.and_eq_true] at e9; exact e9.2
    have hv : lval dm σ sl = fun m => qval dm σ m sl.e := by
      funext m; simp [lval, e11]
    rcases hbs : sl.bf with _ | ⟨bit, w⟩
    · obtain ⟨k, hr⟩ := elabStore_ok hs hc ihE ha hok e10 (e8.1 _ (QL.var hp)) hnK e1 e2 e3
      replace hr := hr Same.id
      obtain ⟨L, f1, f2, f3⟩ := ih (ha.keep k) fun sl hsl => hbf sl (List.mem_cons_of_mem _ hsl)
      refine ⟨((.assign l.ty l.lv l.val),
        fun m => lstore dm σ m sl.ty (lat dm σ p sl.path)
          (ptrConvRun dm (σ.fpAt dm sl.e) sl.ty (qty dm σ sl.e) fun m => qval dm σ m sl.e)) :: L,
        by simp [e6, f1, leafStore, e7, hbs], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [e5]; exact hr.congr fun _ => rfl
        · exact f2 x hx
      · intro m
        simp only [List.foldlM_cons, lleaves, hv, e12, hbs, lleafRun, e11, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte]
        cases lstore dm σ m sl.ty (lat dm σ p sl.path)
          (ptrConvRun dm (σ.fpAt dm sl.e) sl.ty (qty dm σ sl.e) fun m => qval dm σ m sl.e) with
        | error _ => rfl
        | ok m1 => exact f3 m1
    · obtain ⟨kk, hty, hw0, hwk, hsw, hj, pre, o, hpre⟩ := e13 bit w hbs
      obtain ⟨ps, hps, hsc⟩ := hbf sl (List.mem_cons_self ..) e12 (by simp [hbs])
      rw [hty] at hok
      obtain ⟨k, hval⟩ := elabVal_int hs hc ihE ha hok hnK e1 e2 (hty ▸ e3)
      obtain ⟨L, f1, f2, f3⟩ := ih (ha.keep k) fun sl hsl => hbf sl (List.mem_cons_of_mem _ hsl)
      have hP := bfLeafP (σ := σ) hs hc hp hsc e8.1 hpre hw0 hwk hsw hj hval
      refine ⟨((bfStoreExpr dm l.lv sc l.val bit w kk), fun m =>
        (qbfStoreR dm ⟨0, bit, w, kk⟩ ps (lat dm σ p sl.path)
          (qnum (ptrConvRun dm (σ.fpAt dm sl.e) (.int kk) (qty dm σ sl.e) fun m => qval dm σ m sl.e)) m).map
          (·.2.1)) :: L, by simp [e6, f1, leafStore, e7, hbs, e5, hty], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hP
        · exact f2 x hx
      · intro m
        simp only [List.foldlM_cons, lleaves, hv, e12, hbs, hty, hps, lleafRun, e11, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
        cases qbfStoreR dm ⟨0, bit, w, kk⟩ ps (lat dm σ p sl.path)
          (qnum (ptrConvRun dm (σ.fpAt dm sl.e) (.int kk) (qty dm σ sl.e) fun m => qval dm σ m sl.e)) m with
        | error _ => rfl
        | ok x => exact f3 x.2.1
  | @chr S1 S2 l ls sl sls k v e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 _ _ ih =>
    obtain ⟨L, f1, f2, f3⟩ := ih ha fun sl hsl => hbf sl (List.mem_cons_of_mem _ hsl)
    have hv : lval dm σ sl = fun m => .ok (.int v, m, {}) := by
      funext m; simp [lval, e1]
    refine ⟨((.assign l.ty l.lv l.val),
      fun m => lstore dm σ m sl.ty (lat dm σ p sl.path) fun m => .ok (.int v, m, {})) :: L,
      by simp [e6, f1, leafStore, e7], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [e5, e2, e3]; exact chrP hs hc (e8.1 _ (QL.var hp)) v
      · exact f2 x hx
    · intro m
      simp only [List.foldlM_cons, lleaves, hv, e9, e10, lleafRun, e1, Option.isSome_some, ↓reduceIte]
      cases lstore dm σ m sl.ty (lat dm σ p sl.path) (fun m => .ok (.int v, m, {})) with
      | error _ => rfl
      | ok m1 => exact f3 m1

/-- As `Leaves.effP`, for a volatile object, of whose bit-fields the list sets none: each store
runs as `lleavesV` says. -/
theorem Leaves.effPV (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K) {core : Ident} {p : Pointer}
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p) {S S' : Elab.St}
    {ls : List Leaf} {sls : List LLeaf} (h : Leaves dm σ ctx env K (.var core) S ls sls S')
    (ha : PAgrees dm σ S ctx env) (hv : ∀ sl ∈ sls, sl.pk = none → volSet sl.ty = true) :
    ∃ L : List (Expr × (Mem → Except Err Mem)),
      L.map (·.1) = (ls.filter fun l => l.pick.isNone).map (fun l => setStore l.ty true l.lv l.val) ∧
      (∀ x ∈ L, EffP dm ctx env x.1 x.2) ∧
      ∀ m, L.foldlM (fun m x => x.2 m) m = lleavesV dm σ p sls m := by
  induction h with
  | nil => exact ⟨[], rfl, by simp, fun m => rfl⟩
  | skip k _ ih => exact ih (ha.keep k) hv
  | pick hp' e2 _ _ _ _ _ ih =>
    obtain ⟨L, f1, f2, f3⟩ := ih ha fun sl hsl => hv sl (List.mem_cons_of_mem _ hsl)
    exact ⟨L, by simp [hp', f1], f2, fun m => by simp only [lleavesV, e2]; exact f3 m⟩
  | @leaf S1 S2 S3 S4 S5 l ls sl sls n v0 v hnK e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 _ _ ih =>
    have hok : linitOk dm σ sl.ty sl.e = true := by
      simp only [lok, Bool.and_eq_true] at e9; exact e9.2
    have hvl : lval dm σ sl = fun m => qval dm σ m sl.e := by
      funext m; simp [lval, e11]
    obtain ⟨k, hr⟩ := elabStoreI_ok hs hc ihE true (fun _ => hv sl (List.mem_cons_self ..) e12) ha hok e10
      (e8.1 _ (QL.var hp)) hnK e1 e2 e3
    replace hr := hr Same.id
    obtain ⟨L, f1, f2, f3⟩ := ih (ha.keep k) fun sl hsl => hv sl (List.mem_cons_of_mem _ hsl)
    refine ⟨((setStore l.ty true l.lv l.val),
      fun m => lstoreI dm σ true m sl.ty (lat dm σ p sl.path)
        (ptrConvRun dm (σ.fpAt dm sl.e) sl.ty (qty dm σ sl.e) fun m => qval dm σ m sl.e)) :: L,
      by simp [e6, f1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [e5]; exact hr.congr fun _ => rfl
      · exact f2 x hx
    · intro m
      simp only [List.foldlM_cons, lleavesV, hvl, e12, lleafRun, e11, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      cases lstoreI dm σ true m sl.ty (lat dm σ p sl.path)
        (ptrConvRun dm (σ.fpAt dm sl.e) sl.ty (qty dm σ sl.e) fun m => qval dm σ m sl.e) with
      | error _ => rfl
      | ok m1 => exact f3 m1
  | @chr S1 S2 l ls sl sls k v e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 _ _ ih =>
    obtain ⟨L, f1, f2, f3⟩ := ih ha fun sl hsl => hv sl (List.mem_cons_of_mem _ hsl)
    have hvl : lval dm σ sl = fun m => .ok (.int v, m, {}) := by
      funext m; simp [lval, e1]
    refine ⟨((setStore l.ty true l.lv l.val),
      fun m => lstoreI dm σ true m sl.ty (lat dm σ p sl.path) fun m => .ok (.int v, m, {})) :: L,
      by simp [e6, f1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [e5, e2, e3]; exact chrPI hs hc ha.dev true (e8.1 _ (QL.var hp)) v
      · exact f2 x hx
    · intro m
      simp only [List.foldlM_cons, lleavesV, hvl, e9, lleafRun, e1, Option.isSome_some, ↓reduceIte]
      cases lstoreI dm σ true m sl.ty (lat dm σ p sl.path) (fun m => .ok (.int v, m, {})) with
      | error _ => rfl
      | ok m1 => exact f3 m1

/-- The leaves of bit-fields: those of the surface semantics, of the
fragment (`BitOk`). -/
theorem Leaves.bitInfo {lv0 : Expr} {s s' : Elab.St} {ls : List Leaf} {sls : List LLeaf}
    (h : Leaves dm σ ctx env K lv0 s ls sls s') :
    ∀ l ∈ ls, ∀ bit w, l.bits = some (bit, w) → ∃ sl ∈ sls, sl.bf = some (bit, w) ∧
      l.pick = none ∧ sl.pk = none ∧ l.ty = sl.ty ∧ BitOk dm sl ∧ LvAt dm σ ctx env lv0 l.lv sl.path := by
  induction h with
  | nil => simp
  | pick _ _ _ _ e5 _ _ ih =>
    intro l hl bit w hb
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e5] at hb; cases hb
    · obtain ⟨sl, hsl, r⟩ := ih l hl bit w hb
      exact ⟨sl, List.mem_cons_of_mem _ hsl, r⟩
  | leaf _ _ _ _ _ e5 e6 e7 e8 _ _ _ e12 e13 _ _ ih =>
    intro l hl bit w hb
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, List.mem_cons_self .., e7 ▸ hb, e6, e12, e5, e13, e8⟩
    · obtain ⟨sl, hsl, r⟩ := ih l hl bit w hb
      exact ⟨sl, List.mem_cons_of_mem _ hsl, r⟩
  | chr _ _ _ _ _ _ e7 _ _ _ _ _ ih =>
    intro l hl bit w hb
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e7] at hb; cases hb
    · obtain ⟨sl, hsl, r⟩ := ih l hl bit w hb
      exact ⟨sl, List.mem_cons_of_mem _ hsl, r⟩
  | skip _ _ ih => exact ih

/-- A scalar type of the compound literals of the fragment. -/
def LitScalar (t : CType) : Prop :=
  (∃ k, t = .int k) ∨ (∃ q a, t = .pointer q a) ∨ ∃ k, t = .float k ∧ fragFlt k = true

/-- The initializer of a compound literal of the fragment: one expression
in braces, for a scalar (§6.7.9p11). -/
theorem initObject_lit {x : Ast.Expr} {b : Bool} : ∀ (n : Nat) {t : CType} {lv : Expr}
    {s s' : Elab.St} {r : List Leaf × Nat}, LitScalar t →
    initObject n t 0 lv (.list [.mk [] (.expr x)] b) s = .ok (r, s') →
    ∃ n' v0 s1 v s2 val, n' < n ∧ elabExpr n' x s = .ok (v0, s1) ∧ rval v0 s1 = .ok (v, s2) ∧
      convertTo t { v with src := some x } "initialization" s2 = .ok (val, s') ∧
      r = ([{ off := 0, ty := t, lv := lv, val := val, src := some x }], 0)
  | 0, _, _, _, _, _, _, h => by rw [initObject] at h; exact absurd h err_ok
  | 1, _, _, _, _, _, _, h => by
    rw [initObject] at h
    rotate_left
    all_goals try (intros; subst_vars; rename_i ht; rcases ht with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> cases h; done)
    rw [initObject] at h
    exact absurd h err_ok
  | n + 2, t, lv, s, s', r, ht, h => by
    rw [initObject] at h
    rotate_left
    all_goals try (intros; subst_vars; rcases ht with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> cases h; done)
    rw [initObject] at h
    rotate_left
    all_goals try (intros; subst_vars; rcases ht with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩ <;> cases h; done)
    simp only [bind, StateT.bind, Except.bind] at h
    obtain ⟨⟨v0, s1⟩, h2, h1⟩ := bind_ok.1 h
    obtain ⟨⟨v, s2⟩, h3, h1⟩ := bind_ok.1 h1
    obtain ⟨⟨val, s4⟩, h4, h1⟩ := bind_ok.1 h1
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨n, v0, s1, v, s2, val, by omega, h2, h3, h4, rfl⟩

/-- The initialization of the object of a compound literal of the
fragment: the value stored in it, as by assignment (§6.7.9p11). -/
theorem autoStores_lit {x : Ast.Expr} {t : CType} {c' : Qual} {core : Ident} {val : Expr} {s s' : Elab.St}
    {r : List Expr × CType} (ht : LitScalar t) (hcv : c'.volatile = false)
    (h : autoStores { ty := t, const := c'.const, volatile := c'.volatile } (.var core)
      [{ off := 0, ty := t, lv := .var core, val := val, src := some x }] 0 s = .ok (r, s')) :
    r = ([.assign t (.var core) val], t) ∧ s' = s := by
  unfold autoStores at h
  rw [hcv] at h
  revert h
  rcases ht with ⟨k, rfl⟩ | ⟨q, a, rfl⟩ | ⟨k, rfl, -⟩ <;> intro h <;>
    simp [resolveUnions, completeArray, bind, StateT.bind, Except.bind, pure, StateT.pure,
      Except.pure, assignEV_plain, List.forIn_cons, List.forIn_nil] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, rfl⟩

theorem unbraceAt_exprs {t : CType} {items : List Ast.InitItem} {b : Bool} {x : Ast.Expr}
    (h : x ∈ initExprs (unbraceAt t (.list items b))) : x ∈ itemExprs items := by
  unfold unbraceAt at h
  split at h
  · exact h
  · exact h
  · unfold unbrace at h
    split at h
    · rename_i i b' he
      cases he
      simpa [itemExprs_cons, itemExprs] using h
    · exact h

/-- The stores the elaborator makes for an object of the type `t` that an
initializer list of the fragment initializes (§6.7.9p10, p17–p21): each
evaluates as its function of the memory says, and one after the other
they initialize the object at `p` as `linitI` says, or `linitV` for a volatile one. -/
theorem listStores (hs : PSane dm) (hc : ctx.dm = dm) (ihE : ElabBelow dm σ ctx env K)
    {t T : CType} {c : Qual} {core : Ident} {p : Pointer} {leaves : List Leaf} {used : Nat}
    {sls : List LLeaf} {s0 s1 s2 : Elab.St} {es : List Expr} {items : List Ast.InitItem} {b : Bool}
    (ha : PAgrees dm σ s0 ctx env) (hio : linitIOk dm σ t (.list items b) = true)
    (hsl : lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel t 0 [] (.list items b) = some sls)
    (hL : Leaves dm σ ctx env K (.var core) s0 leaves sls s1)
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p)
    (hvo : c.volatile = true → linitVOk dm σ t (.list items b) = true)
    (hAS : autoStores { ty := t, const := c.const, volatile := c.volatile } (.var core) leaves used s1 = .ok ((es, T), s2)) :
    s2 = s1 ∧ T = t ∧ es ≠ [] ∧ ∃ L : List (Expr × (Mem → Except Err Mem)),
      L.map (·.1) = es ∧ (∀ x ∈ L, EffP dm ctx env x.1 x.2) ∧
      ∀ m, L.foldlM (fun m x => x.2 m) m =
        if c.volatile then linitV dm σ m t p (.list items b) else linitI dm σ m t p (.list items b) := by
  have hsl' := hsl
  have hio' := hio
  simp only [linitIOk, Bool.and_eq_true] at hio'
  obtain ⟨⟨hag, hagg⟩, hls⟩ := hio'
  have hagg' : (∃ e len, t = .array e len) ∨ (∃ k tag, t = .composite k tag) := by
    revert hagg; cases t <;> simp
  rw [hsl] at hls
  simp only [Bool.and_eq_true] at hls
  obtain ⟨⟨⟨hne, hpkok⟩, hall⟩, hwh⟩ := hls
  have k1 := hL.keeps hs hc ihE ha
  have ha1 := ha.keep k1
  -- the leaves that are not overridden (§6.7.9p19)
  replace hL := hL.over hs hc ihE ha σ.tags
  replace hAS := autoStores_eover hAS
  rw [ha1.dm, ha1.tenv] at hAS
  obtain ⟨hcons, hpk, hpk0⟩ := hL.pickOk hpkok
  -- the implementation's own object, for the bit-fields (§6.7.2.1p10)
  obtain ⟨sc, hscp⟩ : ∃ sc, ∀ ps, scratchPtr σ = some ps →
      (∃ qt st, s1.ids.findSome? (·.lookup scratchName) = some (.var sc qt st)) ∧
      (env.lookup sc <|> ctx.globals.lookup sc) = some ps := by
    rcases hps : scratchPtr σ with _ | ps
    · exact ⟨default, fun _ h => by cases h⟩
    · obtain ⟨c', qt, st, hfind, -, -, -, hcore⟩ := ha1.obj _ _ _ _ (scratchPtr_ids hps)
      exact ⟨c', fun ps' h' => by cases h'; exact ⟨⟨qt, st, hfind⟩, hcore⟩⟩
  have hsome : ∀ sl ∈ lover dm σ.tags sls, sl.pk = none → sl.bf.isSome = true →
      ∃ ps, scratchPtr σ = some ps := by
    intro sl hsl _ hb
    have := List.all_eq_true.1 hall sl hsl
    rcases hbf : sl.bf with _ | ⟨bit, w⟩
    · simp [hbf] at hb
    · simp only [hbf, Bool.and_eq_true] at this
      exact Option.isSome_iff_exists.1 this.2
  have hbit : ∀ l ∈ eover dm σ.tags leaves, ∀ bit w, l.bits = some (bit, w) → l.pick = none ∧
      (∃ k, l.ty = .int k ∧ bit % 8 + w ≤ dm.width .ullong) ∧
      fixedLv l.lv = true ∧
      ∃ qt st, s1.ids.findSome? (·.lookup scratchName) = some (.var sc qt st) := by
    intro l hl bit w hb
    obtain ⟨sl, hsl, hbf, hpk', hspk, hty, hbo, hlv⟩ := hL.bitInfo l hl bit w hb
    obtain ⟨k, hk, -, -, hsw, -, -⟩ := hbo bit w hbf
    obtain ⟨ps, hps⟩ := hsome sl hsl hspk (by simp [hbf])
    exact ⟨hpk', ⟨k, hty.trans hk, hsw⟩, hlv.2.2 rfl, (hscp ps hps).1⟩
  -- what a volatile object needs (`linitVOk`)
  have hvo1 : c.volatile = true → ∀ sl ∈ lover dm σ.tags sls, sl.pk = none → sl.bf = none ∧ volSet sl.ty = true := by
    intro hv sl hsl hpn
    have := hvo hv
    simp only [linitVOk, hsl', Bool.and_eq_true, List.all_eq_true] at this
    simpa [hpn] using this.1 sl hsl
  have hvo2 : c.volatile = true → ∀ z ∈ (lscalars dm σ.tags (lpick (lover dm σ.tags sls)) lfuel t 0 []).filter
      (fun z => !lcovers dm σ.tags (lover dm σ.tags sls) z.1 z.2.1), volSet z.2.1 = true := by
    intro hv z hz
    have := hvo hv
    simp only [linitVOk, hsl', Bool.and_eq_true, List.all_eq_true] at this
    exact this.2 z hz
  have hvl : c.volatile = true → ∀ l ∈ eover dm σ.tags leaves, l.pick = none → l.bits = none ∧ volSet l.ty = true := by
    intro hv l hl hn
    have hm : (l.off, l.ty, l.bits) ∈ ((lover dm σ.tags sls).filter fun l => l.pk.isNone).map
        fun l => (l.off, l.ty, l.bf) := by
      rw [← hL.bits]
      exact List.mem_map_of_mem (f := fun l : Leaf => (l.off, l.ty, l.bits)) (List.mem_filter.2 ⟨hl, by simp [hn]⟩)
    obtain ⟨sl, hsl, e⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at e
    obtain ⟨hsl, hpn⟩ := List.mem_filter.1 hsl
    rw [← e.2.1, ← e.2.2]
    exact hvo1 hv sl hsl (by simpa using hpn)
  obtain ⟨hs2, hT, zb, zs, hZB, hZS, hes⟩ :=
    autoStores_gen hs hc ha1 hag (Nat.le_refl _) hagg' hbit hcons hpk hpk0 hL.bits
      (fun l hl hn => by
        obtain ⟨a, h, -⟩ := objTy_size hs _ ha1.pos _ (hL.objs l hl hn)
        rw [h]; rfl)
      (fun l hl hn he => by
        have hm : (l.off, l.ty) ∈ ((lover dm σ.tags sls).filter fun l => l.pk.isNone).map fun l => (l.off, l.ty) := by
          rw [← hL.vals]
          exact List.mem_map_of_mem (f := fun l : Leaf => (l.off, l.ty))
            (List.mem_filter.2 ⟨hl, by simp [hn]⟩)
        obtain ⟨sl, hsl, e⟩ := List.mem_map.1 hm
        simp only [Prod.mk.injEq] at e
        obtain ⟨hsl, hpn⟩ := List.mem_filter.1 hsl
        simp only [lwholeOk, Bool.and_eq_true, List.all_eq_true] at hwh
        have := hwh.1 sl (lover_sub hsl)
        rw [e.2, he] at this
        simp at this hpn
        simp [hpn] at this) hvl hvo2 hAS
  simp only at hT hes
  obtain ⟨ZB, b1, b2, b3⟩ := hZB.effP (vol := false) hs hc ha.fst ha.dev hp (by simp)
  simp only [setStore_nv] at b1
  obtain ⟨Z, z1, z2, z3⟩ := hZS.effP hs hc ha.fst ha.dev hp hvo2
  obtain ⟨L, l1, l2, l3⟩ : ∃ L : List (Expr × (Mem → Except Err Mem)),
      L.map (·.1) = ((eover dm σ.tags leaves).filter fun l => l.pick.isNone).map (leafStoreV dm c.volatile sc) ∧
      (∀ x ∈ L, EffP dm ctx env x.1 x.2) ∧
      ∀ m, L.foldlM (fun m x => x.2 m) m =
        if c.volatile then lleavesV dm σ p (lover dm σ.tags sls) m else lleaves dm σ p (lover dm σ.tags sls) m := by
    cases hv : c.volatile with
    | true => exact hL.effPV hs hc ihE hp ha fun sl hsl hn => (hvo1 hv sl hsl hn).2
    | false =>
      exact hL.effP (sc := sc) hs hc ihE hp ha fun sl hsl h1 h2 => by
        obtain ⟨ps, hps⟩ := hsome sl hsl h1 h2
        exact ⟨ps, hps, (hscp ps hps).2⟩
  have hLne : L ≠ [] := by
    intro hL0
    have := congrArg List.length l1
    have h2 := congrArg List.length hL.vals
    simp only [hL0, List.map_nil, List.length_nil, List.length_map] at this h2
    rw [← this] at h2
    obtain ⟨l, hl, hn⟩ := List.any_eq_true.1 hne
    have : l ∈ (lover dm σ.tags sls).filter fun l => l.pk.isNone := List.mem_filter.2 ⟨hl, hn⟩
    rw [List.length_eq_zero_iff.1 h2.symm] at this
    cases this
  have hmap : (ZB ++ Z ++ L).map (·.1) = es := by
    rw [List.map_append, List.map_append, b1, z1, l1, hes]
  refine ⟨hs2, hT, ?_, ZB ++ Z ++ L, hmap, fun y hy => ?_, fun m => ?_⟩
  · rw [← hmap]; simp [hLne]
  · rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact b2 y hy
      · exact z2 y hy
    · exact l2 y hy
  rw [List.foldlM_append, List.foldlM_append, b3, lzerosI_false]
  cases hv : c.volatile <;>
    simp only [linitI, linitV, hsl', Bool.false_eq_true, ↓reduceIte] <;>
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at l3 z3
  all_goals
    cases lzeros dm σ p _ m with
    | error _ => rfl
    | ok m1 =>
      simp only [bind, Except.bind]
      rw [z3]
      try rw [lzerosI_false]
      split
      · rfl
      · exact l3 _

/-- The core expression of a compound literal (§6.5.2.5p4, p5): the
stores of its initializer one after the other, then the address of its
object, which the literal designates. -/
theorem QR.stores {t : CType} {core : Ident} {p : Pointer}
    (hp : (env.lookup core <|> ctx.globals.lookup core) = some p) :
    ∀ L : List (Expr × (Mem → Except Err Mem)), (∀ x ∈ L, EffP dm ctx env x.1 x.2) →
      QR dm ctx env ((L.map (·.1)).foldr (fun st acc => Expr.comma st acc) (.addrOf (.var core)))
        (.pointer {} t) fun m =>
          (L.foldlM (fun (m : Mem) (x : Expr × (Mem → Except Err Mem)) => x.2 m) m).map
            fun m' => (.ptr p, m', {})
  | [], _ => (QR.addrOf (QL.var hp)).mono fun m _ v m' fp h => ⟨fp, by
      simpa [pure, Except.pure, Except.map] using h⟩
  | a :: L, h => by
    have h1 : QD dm ctx env a.1 fun m => (a.2 m).map fun m' => (.int 0, m', {}) := by
      intro m hm v m' fp hv
      obtain ⟨m1, h1, h2⟩ := map_ok hv
      simp only [Prod.mk.injEq] at h2
      obtain ⟨-, rfl, -⟩ := h2
      exact h a List.mem_cons_self m hm m1 h1
    refine (QR.comma h1 (QR.stores hp L fun x hx => h x (List.mem_cons_of_mem _ hx))).mono
      fun m _ v m' fp hv => ?_
    simp only [List.foldlM_cons, bind, Except.bind] at hv ⊢
    cases ha : a.2 m with
    | error _ => simp [ha, Except.map] at hv
    | ok m1 =>
      simp only [ha] at hv
      obtain ⟨m2, h2, h3⟩ := map_ok hv
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      exact ⟨_, by simp [Except.map, qseq, h2, bind, Except.bind, pure, Except.pure]; rfl⟩

/-- The classification of a compound literal of the fragment: its object
is in scope, and the list may initialize it. -/
theorem qty_lit {specs : List Ast.Spec} {d : Ast.Declarator} {items : List Ast.InitItem} {b : Bool}
    {c : Cl} (h : qty dm σ (.compound (.mk specs d) items b) = some c) :
    ∃ y t q p, d.name? = some y ∧ σ.ids y = some (.obj t q p) ∧ c = .lv t q ∧
      objTy σ.tags t = true ∧ linitIOk dm σ t (unbraceAt t (.list items b)) = true ∧
      q.volatile = false := by
  simp only [qty] at h
  split at h
  · rename_i t q p hb
    split at h
    · rename_i ho
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
      cases h
      obtain ⟨y, hy, hid⟩ := Option.bind_eq_some_iff.1 hb
      refine ⟨y, t, q, p, hy, hid, rfl, ho.1.1, ?_, ho.1.2⟩
      rw [← linitIOkQ_eq (Q := tabE none (qtyTab dm σ items))]
      · exact ho.2
      · intro x hx
        rw [qtyTab_eq]
        exact tabE_map _ _ (unbraceAt_exprs hx)
    · cases h
  · cases h

/-- What a compound literal of the fragment evaluates to: its object,
initialized as by a declaration (§6.5.2.5p4, `linitI`). -/
theorem qrun_lit {specs : List Ast.Spec} {d : Ast.Declarator} {items : List Ast.InitItem} {b : Bool}
    {y : String} {t : CType} {q : Qual} {p : Pointer} (hy : d.name? = some y)
    (hid : σ.ids y = some (.obj t q p)) {m m' : Mem} {v : SV} {fp : BFoot}
    (h : qrun dm σ m (.compound (.mk specs d) items b) = .ok (v, m', fp)) :
    v = .ptr p ∧ linitI dm σ m t p (unbraceAt t (.list items b)) = .ok m' := by
  simp only [qrun, hy, Option.bind_some, hid] at h
  obtain ⟨⟨m1, f⟩, h1, h2⟩ := qbind_ok.1 h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  refine ⟨rfl, linitF_ok (fun x hx => ?_) (fun x hx => ?_) h1⟩
  · rw [qtyTab_eq]; exact tabE_map _ _ (unbraceAt_exprs hx)
  · rw [qrunTab_eq]; exact tabE_map _ (fun e m => qval dm σ m e) (unbraceAt_exprs hx)

/-- **The elaborator is correct on compound literals** (§6.5.2.5), where
it is on the expressions of their lists: the core expression stores the
values of the list in the object and designates it. -/
theorem elab_lit (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat}
    (ihE : ElabBelow dm σ ctx env n)
    {specs : List Ast.Spec} {d : Ast.Declarator} {items : List Ast.InitItem} {b : Bool}
    {s s' : Elab.St} {c : Cl} {v : EV} (ha : PAgrees dm σ s ctx env)
    (ht : qty dm σ (.compound (.mk specs d) items b) = some c)
    (he : elabExpr (n + 1) (.compound (.mk specs d) items b) s = .ok (v, s')) :
    QRes dm σ ctx env (.compound (.mk specs d) items b) s v s' c := by
  obtain ⟨y, t, q, p, hy, hid, rfl, hot, hio, hqv⟩ := qty_lit ht
  obtain ⟨core, qt, st, hfind, h1, h2, h3, hcore⟩ := ha.obj _ _ _ _ hid
  have hlook : lookupId y s = .ok (some (.var core qt st), s) := by
    simp [lookupId, hfind, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, pure, StateT.pure, Except.pure]
  rw [elabExpr] at he
  el_simp at he
  simp only [hy, StateT.bind] at he
  obtain ⟨⟨r0, s0⟩, h0, he⟩ := bind_ok.1 he
  rw [hlook] at h0
  cases h0
  cases st with
  | true => exact absurd he err_ok
  | false =>
  dsimp only at he
  obtain ⟨⟨⟨leaves, used⟩, s1⟩, e1, he⟩ := bind_ok.1 he
  obtain ⟨⟨⟨es, ty⟩, s2⟩, e2, he⟩ := bind_ok.1 he
  simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hqt : qt = { ty := t, const := q.const, volatile := q.volatile } := by
    obtain ⟨a, b, c⟩ := qt; simp only at h1 h2 h3; subst h1 h2 h3; rfl
  subst hqt
  dsimp only at e1 e2 ⊢
  -- what the stores do
  suffices hS : PKeeps s s2 ∧ ty = t ∧ ∃ L : List (Expr × (Mem → Except Err Mem)),
      L.map (·.1) = es ∧ (∀ x ∈ L, EffP dm ctx env x.1 x.2) ∧
      ∀ m, L.foldlM (fun m x => x.2 m) m = linitI dm σ m t p (unbraceAt t (.list items b)) by
    obtain ⟨hk, rfl, L, rfl, hL, hF⟩ := hS
    refine ⟨hk, rfl, rfl, rfl, rfl, rfl, rfl, ?_, .nld (by rw [hqv]; exact ldVol_nv)⟩
    refine (QL.deref (q := {}) (t := ty) (QR.stores hcore L hL)).mono fun m _ w m' fp hw => ?_
    obtain ⟨rfl, hi⟩ := qrun_lit hy hid hw
    exact ⟨{}, by rw [hF, hi]; rfl⟩
  by_cases hsc : LitScalar t
  · -- a scalar: one expression in braces (§6.7.9p11)
    have hub : unbraceAt t (.list items b) = unbrace (.list items b) := by
      rcases hsc with ⟨k, rfl⟩ | ⟨q', a, rfl⟩ | ⟨k, rfl, -⟩ <;> rfl
    rw [hub] at hio ⊢
    obtain ⟨x, rfl⟩ : ∃ x, items = [.mk [] (.expr x)] := by
      unfold unbrace at hio
      split at hio
      · rename_i i b' he
        simp only [Ast.Init.list.injEq] at he
        obtain ⟨rfl, -⟩ := he
        cases i with
        | expr x => exact ⟨x, rfl⟩
        | list is b2 =>
          rcases hsc with ⟨k, rfl⟩ | ⟨q', a, rfl⟩ | ⟨k, rfl, -⟩ <;> simp [linitIOk] at hio
      · rcases hsc with ⟨k, rfl⟩ | ⟨q', a, rfl⟩ | ⟨k, rfl, -⟩ <;> simp [linitIOk] at hio
    have hok : linitOk dm σ t x = true := by
      simpa only [unbrace, linitIOk] using hio
    obtain ⟨n', v0, s4, v1, s5, val, hn', f1, f2, f3, hr⟩ := initObject_lit n hsc e1
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hr, rfl⟩ := autoStores_lit (c' := q) hsc hqv e2
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hk, hE⟩ := elabStore_ok hs hc ihE ha hok hot (QL.var hcore) hn' f1 f2 f3
    replace hE := hE Same.settled
    refine ⟨hk, rfl, [(_, fun m => lstore dm σ m ty (fun m => .ok (.ptr p, m, {}))
      (settled (ptrConvRun dm (σ.fpAt dm x) ty (qty dm σ x) fun m => qval dm σ m x)))], rfl, fun y hy => ?_, fun m => ?_⟩
    · rw [List.mem_singleton.1 hy]; exact hE
    · simp only [List.foldlM_cons, List.foldlM_nil, unbrace, linitI, linit]
      cases lstore dm σ m ty _ _ <;> rfl
  · -- a list for an aggregate or union
    have hub : unbraceAt t (.list items b) = .list items b := by
      cases t with
      | int k => exact absurd (.inl ⟨k, rfl⟩) hsc
      | pointer q' a => exact absurd (.inr (.inl ⟨q', a, rfl⟩)) hsc
      | float k => exact absurd (.inr (.inr ⟨k, rfl, hot⟩)) hsc
      | array => rfl
      | composite => rfl
      | _ =>
        unfold unbraceAt at hio
        revert hio
        dsimp only
        unfold unbrace
        split
        · rename_i i b' he
          cases i <;> simp [linitIOk, linitOk, objTy] at *
        · simp [linitIOk]
    rw [hub] at hio ⊢
    have hio' := hio
    simp only [linitIOk, Bool.and_eq_true] at hio'
    obtain ⟨⟨hag, -⟩, hls⟩ := hio'
    split at hls
    rotate_left
    · cases hls
    rename_i sls hsl
    have hL := (flat_claims hs hc ihE (.var core) n (Nat.le_refl n)).1 (max n lfuel) (by omega) lfuel t 0
      (.var core) [] _ _ _ _ sls ha hag LvAt.nil (lobj_mono_le (by omega) hsl) e1
    obtain ⟨rfl, rfl, -, L, l1, l2, l3⟩ := listStores (c := q) hs hc ihE ha hio hsl hL hcore (by simp [hqv]) e2
    simp only [hqv, Bool.false_eq_true, ↓reduceIte] at l3
    exact ⟨hL.keeps hs hc ihE ha, rfl, L, l1, l2, l3⟩

end safecc.Front.Sem
