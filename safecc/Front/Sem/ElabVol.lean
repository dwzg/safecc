-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPure

/-!
# The elaborator on assignments to volatile objects

A simple assignment to a volatile object of integer type is one volatile
access of the core language (`vstore`), and a compound assignment, an
increment or a decrement two: one that reads the object and one that writes
it (`Elab.volatileOnce`, §6.7.3p7). Here is that they do what the surface
semantics says (`vasgn`, `qvupd`): the same accesses, recorded in the same
order in the memory, and the same value.

An lvalue that may have effects is evaluated once, before the right operand, and
its address is kept (`Elab.volatilePlace`, `volatilePlace_ok`). The elaborator
evaluates any other twice, once for the store and once for
the read, and the semantics once. Both are the same as the lvalue has no
side effect, a volatile access among them (`qrun_quiet`), and nothing
happens between the two evaluations. The old value, the value of a postfix
operator, is computed from the new one (`post_old`), so that no object has
to keep it.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-! ### The old value from the new one -/

/-- The usual arithmetic conversions of an operand and an `int` (§6.3.1.8)
give the promoted type of the operand. -/
theorem commonKind_int (k : IntKind) : dm.commonKind k .int = dm.promote k := by
  have hi : dm.promote .int = .int := by simp [DataModel.promote]
  have hp : dm.promote k = .int ∨ dm.promote k = .uint ∨ dm.promote k = .long ∨ dm.promote k = .ulong ∨
      dm.promote k = .llong ∨ dm.promote k = .ullong := by
    by_cases h : dm.RangeLE k .int <;> cases k <;> simp [DataModel.promote, IntKind.rank, h]
  unfold DataModel.commonKind
  rw [hi]
  rcases hp with h | h | h | h | h | h <;> rw [h] <;> simp [DataModel.isSigned, IntKind.rank]

/-- The conversion to an integer type of the width `w` depends on the value
modulo `2 ^ w` only (§6.3.1.3). -/
theorem convert_congr {k : IntKind} (hk : k ≠ .bool) {x y : Int}
    (h : x % (2 : Int) ^ dm.width k = y % (2 : Int) ^ dm.width k) : dm.convert k x = dm.convert k y := by
  unfold DataModel.convert
  simp only [hk, ↓reduceIte]
  split
  · unfold Int.bmod
    have : ((2 ^ dm.width k : Nat) : Int) = (2 : Int) ^ dm.width k := by simp
    simp only [this, h]
  · exact h

/-- What a value converted to `k` is modulo `2 ^ w` (§6.3.1.3). -/
theorem convert_emod {k : IntKind} (hk : k ≠ .bool) (x : Int) :
    dm.convert k x % (2 : Int) ^ dm.width k = x % (2 : Int) ^ dm.width k := by
  unfold DataModel.convert
  simp only [hk, ↓reduceIte]
  split
  · have : ((2 ^ dm.width k : Nat) : Int) = (2 : Int) ^ dm.width k := by simp
    rw [← this]
    exact Int.bmod_emod
  · exact Int.emod_emod _ _

/-- The width of an integer type but `_Bool` is a multiple of 8. -/
theorem width_eight (hs : Sane dm) {k : IntKind} (hk : k ≠ .bool) : ∃ n, dm.width k = 8 * (n + 1) := by
  have h := hs.pos k
  refine ⟨dm.sizeOf k - 1, ?_⟩
  cases k <;> first | exact absurd rfl hk | (simp only [DataModel.width, DataModel.charBit]; omega)

/-- **The old value of `E++` and `E--` from the new one**: subtracting 1
from it, or adding it, and converting the result gives the value the object
had (§6.5.2.4p2), and is defined where the operation is. For an object of
type `_Bool` it is not so (§6.3.1.2p1). -/
theorem post_old (hs : Sane dm) {k : IntKind} (hk : k ≠ .bool) {old res : Int} {add : Bool}
    (hr : dm.inRange k old)
    (h : arithE dm (if add then .add else .sub) k .int old 1 = .ok res) :
    ∃ r, arithE dm (if add then .sub else .add) k .int (dm.convert k res) 1 = .ok r ∧
      dm.convert k r = old := by
  have hck : dm.promote k ≠ .bool := by
    by_cases h : dm.RangeLE k .int <;> cases k <;> simp_all [DataModel.promote, IntKind.rank]
  have hrl := hs.promote k
  have e : ∀ op : DataModel.ArithOp, op.isShift = false → ∀ x, arithE dm op k .int x 1 =
      dm.arith op (dm.promote k) (dm.convert (dm.promote k) x) (dm.convert (dm.promote k) 1) := by
    intro op ho x
    simp only [arithE, ho, Bool.false_eq_true, ↓reduceIte, commonKind_int]
  rw [e _ (by cases add <;> rfl)] at h ⊢
  generalize dm.promote k = c at *
  obtain ⟨a, ha⟩ := width_eight hs hk
  obtain ⟨b, hb⟩ := width_eight hs hck
  have pa : (2 : Int) ^ dm.width k = 256 * 2 ^ (8 * a) := by
    rw [ha, show 8 * (a + 1) = 8 * a + 8 by omega, Int.pow_add]; omega
  have pb : (2 : Int) ^ dm.width c = 256 * 2 ^ (8 * b) := by
    rw [hb, show 8 * (b + 1) = 8 * b + 8 by omega, Int.pow_add]; omega
  have pa' : (2 : Int) ^ (dm.width k - 1) = 128 * 2 ^ (8 * a) := by
    rw [ha, show 8 * (a + 1) - 1 = 8 * a + 7 by omega, Int.pow_add]; omega
  have pb' : (2 : Int) ^ (dm.width c - 1) = 128 * 2 ^ (8 * b) := by
    rw [hb, show 8 * (b + 1) - 1 = 8 * b + 7 by omega, Int.pow_add]; omega
  have posa : (0 : Int) < 2 ^ (8 * a) := Int.pow_pos (by decide)
  have posb : (0 : Int) < 2 ^ (8 * b) := Int.pow_pos (by decide)
  -- the values of the type are those of the promoted type
  have hc1 : dm.convert c 1 = 1 := by
    refine dm.convert_of_inRange _ _ (hs.width c) ?_
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hck, pb, pb']
    split <;> constructor <;> omega
  have hco : ∀ x, dm.inRange k x → dm.convert c x = x := fun x hx =>
    dm.convert_of_inRange _ _ (hs.width c) (DataModel.inRange_of_rangeLE dm hrl hx)
  have hab : a ≤ b := by
    rcases Nat.lt_or_ge b a with hlt | hge
    · exfalso
      have h1 : (2 : Int) ^ (8 * (b + 1)) ≤ 2 ^ (8 * a) := ipow_le (by omega)
      rw [show 8 * (b + 1) = 8 * b + 8 by omega, Int.pow_add] at h1
      simp only [DataModel.RangeLE, DataModel.minValue, DataModel.maxValue, pa, pb, pa', pb'] at hrl
      split at hrl <;> split at hrl <;> omega
    · exact hge
  have hdvd : (2 : Int) ^ dm.width k ∣ 2 ^ dm.width c :=
    ⟨2 ^ (dm.width c - dm.width k), by rw [← Int.pow_add]; congr 1; omega⟩
  have hnew : dm.inRange k (dm.convert k res) := dm.convert_inRange _ _ (hs.width k)
  have shift : ∀ x y d : Int, x % (2 : Int) ^ dm.width k = (y + d) % (2 : Int) ^ dm.width k →
      (x - d) % (2 : Int) ^ dm.width k = y % (2 : Int) ^ dm.width k := by
    intro x y d hx
    rw [Int.sub_emod, hx, ← Int.sub_emod, show y + d - d = y by omega]
  -- `d` is 1 or -1
  obtain ⟨d, hd, h1, h2⟩ : ∃ d : Int, (d = 1 ∨ d = -1) ∧ dm.wrapOrOverflow c (old + d) = .ok res ∧
      ∀ x, dm.arith (if add then .sub else .add) c (dm.convert c x) (dm.convert c 1) =
        dm.wrapOrOverflow c (dm.convert c x - d) := by
    rw [hco _ hr, hc1] at h
    cases add with
    | true => exact ⟨1, .inl rfl, h, fun x => by rw [hc1]; rfl⟩
    | false => exact ⟨-1, .inr rfl, h, fun x => by rw [hc1]; simp [DataModel.arith, Int.sub_neg]⟩
  rw [h2, hco _ hnew]
  have hold : dm.convert k old = old := dm.convert_of_inRange _ _ (hs.width k) hr
  unfold DataModel.wrapOrOverflow at h1 ⊢
  cases hsg : dm.isSigned c with
  | false =>
    simp only [hsg, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h1 ⊢
    subst h1
    refine ⟨_, rfl, ?_⟩
    refine (convert_congr hk ?_).trans hold
    rw [← Int.emod_emod_of_dvd _ hdvd, convert_emod hck, Int.emod_emod_of_dvd _ hdvd]
    refine shift _ _ _ ?_
    rw [convert_emod hk, ← Int.emod_emod_of_dvd _ hdvd, convert_emod hck, Int.emod_emod_of_dvd _ hdvd]
  | true =>
    simp only [hsg, ↓reduceIte] at h1 ⊢
    split at h1
    rotate_left
    · cases h1
    rename_i hin
    cases h1
    replace hin : dm.inRange c (old + d) := by simpa using hin
    have hin' : dm.inRange c (dm.convert k (old + d) - d) := by
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · -- types of the same width: the new value is the sum
        have hksg : dm.isSigned k = true := by
          simp only [DataModel.RangeLE, DataModel.minValue, DataModel.maxValue, hsg, ↓reduceIte, pa, pb,
            pa', pb'] at hrl
          cases hk' : dm.isSigned k
          · simp only [hk', Bool.false_eq_true, ↓reduceIte] at hrl; omega
          · rfl
        have : dm.inRange k (old + d) := by
          simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hsg, hksg, ↓reduceIte,
            pa', pb'] at hin ⊢
          exact hin
        rw [dm.convert_of_inRange _ _ (hs.width k) this, show old + d - d = old by omega]
        exact DataModel.inRange_of_rangeLE dm hrl hr
      · have h1 : (2 : Int) ^ (8 * (a + 1)) ≤ 2 ^ (8 * b) := ipow_le (by omega)
        rw [show 8 * (a + 1) = 8 * a + 8 by omega, Int.pow_add] at h1
        simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hsg, ↓reduceIte, pa, pb,
          pa', pb'] at hnew ⊢
        split at hnew <;> constructor <;> omega
    refine ⟨dm.convert k (old + d) - d, by simp [hin'], ?_⟩
    exact (convert_congr hk (shift _ _ _ (convert_emod hk _))).trans hold

/-! ### Volatile stores -/

/-- A value of the type `k` converted to `k` is itself. -/
theorem Fits.conv (hs : Sane dm) {k : IntKind} {v : SV} (h : Fits dm (.int k) v) : v.conv dm k = v := by
  cases v with
  | int x => exact congrArg SV.int (dm.convert_of_inRange _ _ (hs.width _) h)
  | byte x t => exact congrArg (SV.byte · t) (dm.convert_of_inRange _ _ (hs.width _) h.2)
  | _ => cases h

/-- The value of a `return` statement (`retConv`) is converted to the return
type: one of the type is itself. -/
theorem retConv_fits (hs : PSane dm) {k : IntKind} {w : SV} (h : Fits dm (.int k) w) : retConv dm (.int k) w = w := by
  rw [retConv_int]
  split
  · exact h.conv hs.sane
  · rename_i hk
    obtain ⟨x, rfl, hx⟩ := h.int (by simpa using hk)
    exact congrArg SV.int (inRange_convert hs hx)

/-- And one that `ptrConvRun` gives is converted as an assignment converts
it. -/
theorem retConv_numFor {k : IntKind} {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {w : SV} {fp : BFoot}
    (h : qnumFor k r m = .ok (w, m', fp)) : retConv dm (.int k) w = w.conv dm k := by
  unfold qnumFor at h
  rw [retConv_int]
  split at h
  · rename_i hk; simp only [hk, ↓reduceIte]
  · rename_i hk
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨v, -, hn⟩ := qnum_ok h
    cases v with
    | byte x t => cases t <;> cases hn; rfl
    | _ => cases hn; rfl

/-- A volatile write of the core language (§6.7.3p7), to an object of the
memory or a register of a device, of a value `v` of the type of the object, is the store `vasgn`, one
access. A register is no object, so there the memory only gets the access. -/
theorem volatileStore_ok (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {k : IntKind} {m m' : Mem}
    {p : Pointer} {v w : SV} (hf : Fits dm (.int k) v) (h : vasgn dm σ k m p v = .ok (w, m')) :
    w = v ∧ volatileStore ctx k p (toVal (.int k) v) m = .ok (toVal (.int k) v, m') ∧
      ∃ m1 e, (m1 = m ∨ writeSV dm m k p v = .ok m1) ∧ m' = emitEv m1 e := by
  unfold vasgn vput at h
  rw [hf.conv hs] at h
  obtain ⟨n, hn, h⟩ := mbind_ok.1 h
  obtain ⟨m2, h1, h⟩ := mbind_ok.1 h
  obtain ⟨m1, hw, h1⟩ := mbind_ok.1 h1
  cases h
  cases h1
  obtain ⟨x, rfl, hx, hr, hnum, hk⟩ := hf.num hn
  have has : asIntFor k (toVal (.int k) v) m = .ok (x, m) := by
    cases hc : k.isChar with
    | true => simp only [asIntFor, hc, ↓reduceIte]; exact Compiler.Kit.asInt_num hnum m
    | false => rw [hk hc, Compiler.Kit.asIntFor_int]; rfl
  have hcv : dm.convert k x = x := dm.convert_of_inRange _ _ (hs.width _) hr
  have htag : convTag k x (toVal (.int k) v) = toVal (.int k) v := by
    cases v with
    | int y => cases hx; rfl
    | byte y t => cases hx; rfl
    | _ => cases hf
  unfold writeVol at hw
  split at hw
  · -- a register
    rename_i hd
    unfold devAt at hd
    simp only [Bool.and_eq_true] at hd
    have hd' : isDeviceAccess ctx p (dm.sizeOf k) = true := by simp [isDeviceAccess, hd.1, (hdv _ _ hd.2).1]
    split at hw
    · cases hw
    rename_i hal
    have hal' : p.addr % dm.sizeOf k = 0 := by simpa using hal
    cases hw
    refine ⟨rfl, ?_, m, _, .inl rfl, rfl⟩
    unfold volatileStore
    ev_simp [Interp.sizeAlignOf, sizeAlign, hc, hd', hal', has, hcv, htag, hx, emit, emitEv, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  · refine ⟨rfl, ?_, m1, _, .inr hw, rfl⟩
    have hst := storeVal_sv (ctx := ctx) hc hf hw
    have hd : isDeviceAccess ctx p (dm.sizeOf k) = false := by
      have : ∃ bs, m.storeBytes p bs (dm.sizeOf k) = .ok m1 := by
        cases v with
        | int x => exact ⟨_, hw⟩
        | byte x t => exact ⟨_, hw⟩
        | _ => cases hf
      obtain ⟨bs, this⟩ := this
      obtain ⟨id, off, a, hck, -⟩ := storeBytes_ok this
      obtain ⟨-, -, hp, -⟩ := Mem.check_some hck
      simp [isDeviceAccess, hp]
    unfold volatileStore
    ev_simp [Interp.sizeAlignOf, sizeAlign, hc, hd, has, hcv, htag, hst, hx, emit, emitEv, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- A volatile store of the core language: a simple assignment to a volatile
object (§6.5.16.1p2, §6.7.3p7), of a value converted to its type. -/
theorem QR.vstore (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {k : IntKind} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.int k) r2) :
    QR dm ctx env (.vstore (.int k) ce1 ce2) (.int k) (qstore dm σ (.int k) false r1 r2 (vasgn dm σ k)) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun q v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨rfl, h3, m1, e, hw, rfl⟩ := volatileStore_ok (ctx := ctx) hs hc hdv hfv hr
  refine ⟨?_, hfv, by simp only [act, volatileWrite, h3]⟩
  refine Small.emit ?_ _
  rcases hw with rfl | hw
  · exact hm2
  cases w with
  | int x => exact hm2.store hw
  | byte x t => exact hm2.store hw
  | _ => cases hfv

/-- As `QR.vstore`, for a volatile object of pointer type. -/
theorem QR.vstoreP (hc : ctx.dm = dm) {q : Quals} {t : CType} {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.pointer q t) r2) :
    QR dm ctx env (.vstore (.pointer q t) ce1 ce2) (.pointer q t)
      (qstore dm σ (.pointer q t) false r1 r2 (vasgnP dm σ (.pointer q t))) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun a v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hfv.ptr
  simp only [pstore, SV.toPtr] at hm4
  refine ⟨Small.emit (hm2.store hm4) _, trivial, ?_⟩
  ev_simp [act, volatileWrite, volatilePtrStore, asPtr, toVal, SV.toPtr, vsize, vseen, storeVal, Interp.sizeAlignOf, sizeAlign, hc,
    hm4, set, StateT.set, MonadStateOf.set, emit, emitEv, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- The core stores a floating object as the integer of its encoding. -/
theorem storeVal_fltI (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} {rk : IntKind}
    (hk : Elab.Fp.repr k = some rk) {m m' : Mem} {p : Pointer} {b : Nat} (hb : b < 2 ^ (8 * fltSize k))
    (h : m.storeBytes p (Mem.encodeInt (fltSize k) b) (fltSize k) = .ok m') :
    storeVal ctx (.int rk) p (.int rk b) m = .ok ((), m') ∧ dm.convert rk b = b := by
  have h1 := storeVal_flt (ctx := ctx) hs hc (k := k) (by cases k <;> first | rfl | cases hk) hb h
  obtain ⟨c1, c2⟩ := convert_enc hs hb
  refine ⟨?_, by cases k <;> cases hk <;> first | exact c1 rfl | exact c2 rfl⟩
  rw [← h1]
  cases k <;> cases hk <;>
    simp [Interp.storeVal, Interp.sizeAlignOf, sizeAlign, hc, DataModel.sizeOf, hs.i32, hs.i64, fltVal]

/-- As `QR.vstore`, for a volatile object of floating type, which is accessed by the integer
of its encoding. -/
theorem QR.vstoreF (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} {rk : IntKind}
    (hk : Elab.Fp.repr k = some rk) {ce1 ce2 : Expr}
    {r1 r2 : Mem → Except Err (SV × Mem × BFoot)} (h1 : QL dm ctx env ce1 r1)
    (h2 : QR dm ctx env ce2 (.float k) r2) :
    QR dm ctx env (.vstore (.int rk) ce1 ce2) (.float k)
      (qstore dm σ (.float k) false r1 r2 (vasgnP dm σ (.float k))) := by
  refine QR.stepA (fun f m => by rw [evalRv]) h1 h2 fun a v w m2 m3 hm2 hfv hr => ?_
  obtain ⟨m4, hm4, hr⟩ := mbind_ok.1 hr
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨b, rfl, hb⟩ := hfv.flt
  simp only [pstore, SV.toBits] at hm4
  obtain ⟨h3, h4⟩ := storeVal_fltI (ctx := ctx) hs hc hk hb hm4
  have hsz : dm.sizeOf rk = fltSize k := by
    cases k <;> cases hk <;> simp [DataModel.sizeOf, hs.i32, hs.i64, fltSize]
  have hv : fltVal k b = .int rk b := by cases k <;> cases hk <;> rfl
  have hch : rk.isChar = false := by cases k <;> cases hk <;> rfl
  have hd : isDeviceAccess ctx a (fltSize k) = false := by
    obtain ⟨id, off, al, hck, -⟩ := storeBytes_ok hm4
    obtain ⟨-, -, hp, -⟩ := Mem.check_some hck
    simp [isDeviceAccess, hp]
  refine ⟨Small.emit (hm2.store hm4) _, ⟨rfl, hb⟩, ?_⟩
  ev_simp [act, volatileWrite, volatileStore, asIntFor, hch, asPromInt, toVal, SV.toBits, hv, h4, convTag, hd, hsz, h3, hc,
    Interp.sizeAlignOf, sizeAlign, vsize, vseen, emit, emitEv, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- A simple assignment to a volatile object converts the value first
(`vasgn`), as the elaborator does. -/
theorem vasgn_conv (hs : Sane dm) {k : IntKind} {r1 R : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem}
    {w : SV} {fp : BFoot} (h : qstore dm σ (.int k) false r1 R (vasgn dm σ k) m = .ok (w, m', fp)) :
    ∃ fp', qstore dm σ (.int k) false r1 (qmap R fun _ v => .ok (v.conv dm k)) (vasgn dm σ k) m = .ok (w, m', fp') := by
  obtain ⟨p, m1, f1, v, m2, f2, h1, h2, hg, hc, -⟩ := qstore_ok h
  refine qstore_of h1 (qmap_of h2 rfl) ?_ hc
  unfold vasgn at hg ⊢
  obtain ⟨n, hn, hg⟩ := mbind_ok.1 hg
  have hcc : (v.conv dm k).conv dm k = v.conv dm k := by
    cases v <;> simp only [SV.conv, SV.toInt, convert_convert hs]
  rw [hcc, (SV.num_conv hn).2]
  exact hg

/-! ### Compound assignments -/

/-- An evaluation without its accesses, on which nothing here depends. -/
def noF (r : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  fun m => (r m).map fun x => (x.1, x.2.1, {})

theorem noF_ok {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {v : SV} {fp : BFoot}
    (h : noF r m = .ok (v, m', fp)) : ∃ fp', r m = .ok (v, m', fp') := by
  obtain ⟨⟨v1, m1, f1⟩, h1, h2⟩ := map_okE h
  cases h2; exact ⟨f1, h1⟩

theorem noF_of {r : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {v : SV} {fp : BFoot}
    (h : r m = .ok (v, m', fp)) : noF r m = .ok (v, m', {}) := by simp [noF, h, Except.map]

/-- The store of `E1 op= E2` in the core language (`Elab.volatileOnce`): the
lvalue `l` for the store, and again for the read of the object, then `r`,
the right operand. -/
def volStore (dm : DataModel) (aop : DataModel.ArithOp) (lk kr : IntKind) (l : Expr) (r : EV) : EV :=
  { e := .vstore (.int lk) l (toKind lk (bfOpEV dm aop { e := .vload (.int lk) l, t := .int lk } r lk kr)), t := .int lk }

/-- What `volStore` does, as a function of the memory. -/
def volStoreF (dm : DataModel) (σ : PEnv) (aop : DataModel.ArithOp) (lk kr : IntKind)
    (R1 R2 : Mem → Except Err (SV × Mem × BFoot)) : Mem → Except Err (SV × Mem × BFoot) :=
  qstore dm σ (.int lk) false (noF R1)
    (qmap (qbfUpd dm aop lk kr (qnum (vloadRun dm σ lk (noF R1))) (qnum (noF R2))) fun _ w => .ok (.int (dm.convert lk w.toInt)))
    (vasgn dm σ lk)

theorem bfOpEV_kind {aop : DataModel.ArithOp} {cur r : EV} {ck kr : IntKind} :
    (bfOpEV dm aop cur r ck kr).t = .int (if aop.isShift then dm.promote ck else dm.commonKind ck kr) := by
  unfold bfOpEV; split <;> rfl

theorem QR.volStore (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {aop : DataModel.ArithOp} {lk kr : IntKind}
    {l : Expr} {r : EV} {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}
    (h1 : QL dm ctx env l R1) (tr : r.t = .int kr) (h2 : QR dm ctx env r.e (.int kr) R2) :
    QR dm ctx env (Sem.volStore dm aop lk kr l r).e (.int lk) (volStoreF dm σ aop lk kr R1 R2) := by
  have h1' : QL dm ctx env l (noF R1) := h1.mono fun _ _ _ _ _ h => noF_ok h
  have h2' : QR dm ctx env r.e (.int kr) (noF R2) := h2.mono fun _ _ _ _ _ h => noF_ok h
  exact QR.vstore hs hc hdv h1' (QR.toKindI hs hc bfOpEV_kind (QR.bfOpN hs hc rfl tr (QR.vload hs hc hdv h1') h2')
    fun _ _ _ _ h => qbfUpd_int h)

/-- `volStore` gives what `vupd` does: with `R1` and `R2` as the store finds
them, the object read once and written once. -/
theorem volStoreF_of (hs : Sane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {aop : DataModel.ArithOp} {lk kr : IntKind}
    {R1 R2 : Mem → Except Err (SV × Mem × BFoot)} {m m' : Mem} {p y yn : SV} {w : SV} {f1 f2 : BFoot}
    (hy : y.num = .ok yn) (e1 : R1 m = .ok (p, m, f1)) (e2 : ∀ ev, R2 (emitEv m ev) = .ok (y, emitEv m ev, f2))
    (h : vupd dm σ lk aop kr false m p.toPtr yn = .ok (w, m')) :
    ∃ old res fp, dm.inRange lk old ∧ (∃ v m1, vget dm σ lk m p.toPtr = .ok (v, m1) ∧ v.toInt = old) ∧
      arithE dm aop lk kr old yn.toInt = .ok res ∧ w = .int (dm.convert lk res) ∧
      volStoreF dm σ aop lk kr R1 R2 m = .ok (w, m', fp) := by
  unfold vupd at h
  obtain ⟨⟨v, m1⟩, h1, h⟩ := mbind_ok.1 h
  obtain ⟨res, h2, h⟩ := mbind_ok.1 h
  obtain ⟨m2, h3, h⟩ := mbind_ok.1 h
  simp only [pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have h1' := h1
  unfold vget at h1'
  obtain ⟨x, hx, h1'⟩ := mbind_ok.1 h1'
  obtain ⟨n, hn, h1'⟩ := mbind_ok.1 h1'
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  obtain ⟨z, rfl, hz, hin, -, -⟩ := (volatileLoad_ok (ctx := ctx) hs hc hdv h1).1.num hn
  have hv : vloadRun dm σ lk (noF R1) m = .ok (x, emitEv m (.vread p.toPtr.addr (dm.sizeOf lk) x.toInt), {}) := by
    simp [vloadRun, qmapM, noF_of e1, h1, lift, Except.mapError, Except.map, bind, Except.bind, pure, Except.pure]
  have hu : qbfUpd dm aop lk kr (qnum (vloadRun dm σ lk (noF R1))) (qnum (noF R2)) m =
      .ok (.int res, emitEv m (.vread p.toPtr.addr (dm.sizeOf lk) x.toInt), BFoot.union {} {}) := by
    unfold qbfUpd
    refine qbin_of (qmap_of (qnum_of hv hn) rfl) (qmap_of (qnum_of (noF_of (e2 _)) hy) rfl) ?_ rfl
    simp only [SV.toInt_int]
    unfold arithE at h2
    rw [hz] at h2
    cases hsh : aop.isShift <;> simp only [hsh, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;> rw [h2] <;> rfl
  obtain ⟨fp, hq⟩ := qstore_of (σ := σ) (t := .int lk) (cmp := false) (g := vasgn dm σ lk) (noF_of e1)
    (qmap_of (g := fun _ w => .ok (.int (dm.convert lk w.toInt))) hu rfl)
    (w := .int (dm.convert lk res)) (m3 := m2)
    (by simp [vasgn, SV.num, SV.conv, SV.toInt_int, convert_convert hs, h3, bind, Except.bind, pure, Except.pure])
    (by simp [qchk, BFoot.clash, BFoot.union, meets])
  exact ⟨_, res, fp, hin, ⟨x, _, h1, hz⟩, by rw [← hz]; exact h2, rfl, hq⟩

/-- The value of the right operand kept in the implementation's object and
read back (§6.3.1.3): no integer type is wider than `unsigned long long`. -/
theorem stashed_back (hs : PSane dm) {k : IntKind} {y : Int} (hy : dm.inRange k y) :
    dm.convert k (dm.convert .ullong y) = y := by
  have hcy : dm.convert k y = y := dm.convert_of_inRange _ _ (hs.sane.width k) hy
  by_cases hk : k = .bool
  · subst hk
    have : dm.convert .ullong y = y := by
      refine dm.convert_of_inRange _ _ (hs.sane.width _) ?_
      have := hs.i64
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
        DataModel.width, DataModel.charBit, DataModel.sizeOf, this] at hy ⊢
      simp at hy ⊢
      omega
    rw [this, hcy]
  · refine (convert_congr hk ?_).trans hcy
    have hw := hs.wide k
    have hw' : dm.width .ullong = 64 := by
      simp [DataModel.width, DataModel.charBit, DataModel.sizeOf, hs.i64]
    have hd : (2 : Int) ^ dm.width k ∣ 2 ^ dm.width .ullong :=
      ⟨2 ^ (dm.width .ullong - dm.width k), by rw [← Int.pow_add]; congr 1; omega⟩
    rw [← Int.emod_emod_of_dvd _ hd, convert_emod (by simp), Int.emod_emod_of_dvd _ hd]

/-- The elaborator on a compound assignment, an increment or a decrement of
a volatile object through an lvalue without effects (`Elab.volatileOnce`):
where the right operand is kept, `stashExpr` first, then the store
(`volStore`); with `post`, the old value from the new one. -/
theorem volatileOnce_eq {aop : DataModel.ArithOp} {post st : Bool} {lk kr : IntKind} {l r v : EV}
    {s s' : Elab.St} {ps : Pointer} (ha : PAgrees dm σ s ctx env) (tl : l.t = .int lk) (tr : r.t = .int kr)
    (hps : st = true → scratchPtr σ = some ps)
    (he : volatileOnce aop post lk l r st s = .ok (v, s')) :
    s' = s ∧ ∃ core, (st = true → (env.lookup core <|> ctx.globals.lookup core) = some ps) ∧
      v = { e := afterPre (if st then some (stashExpr core kr r.e) else none)
              (let w := volStore dm aop lk kr l.e (if st then stashedEV core kr else r)
               if post then toKind lk (bfOpEV dm (if aop == .add then .sub else .add) w
                (if st then stashedEV core kr else r) lk kr) else w.e), t := .int lk } := by
  unfold volatileOnce at he
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind,
    kindOf_int tr, ha.dm] at he
  cases st with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨rfl, "", by simp, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, afterPre, tl]
    unfold volStore bfOpEV
    cases post <;> cases hsh : aop.isShift <;> cases hsh' : (if aop == .add then DataModel.ArithOp.sub else .add).isShift <;>
      simp [hsh']
  | true =>
    obtain ⟨core, qt, stc, hf, -, -, -, hl⟩ := ha.obj _ _ _ _ (scratchPtr_ids (hps rfl))
    have hf' : s.ids.findSome? (·.lookup scratchName) = some (.var core qt stc) := hf
    simp only [↓reduceIte, scratchVar, lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      hf', StateT.pure, pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨rfl, core, fun _ => hl, ?_⟩
    simp only [↓reduceIte, afterPre, tl]
    unfold volStore bfOpEV stashExpr stashedEV
    cases post <;> cases hsh : aop.isShift <;> cases hsh' : (if aop == .add then DataModel.ArithOp.sub else .add).isShift <;>
      simp [hsh']

/-- What `qvupd` gives, step by step, where `E1` changes nothing. -/
theorem qvupd_ok {stash : Option Pointer} {lk kr : IntKind} {aop : DataModel.ArithOp} {post : Bool}
    {R1 R2 : Mem → Except Err (SV × Mem × BFoot)} (q1 : ∀ m v m' f, R1 m = .ok (v, m', f) → m' = m)
    {m m' : Mem} {w : SV} {fp : BFoot} (h : qvupd dm σ stash lk aop kr post R1 R2 m = .ok (w, m', fp)) :
    ∃ y m1 fr m2 p fl, R2 m = .ok (y, m1, fr) ∧
      (∀ ps, stash = some ps → writeInt dm m1 .ullong ps (dm.convert .ullong y.toInt) = .ok m2) ∧
      (stash = none → m2 = m1) ∧ R1 m2 = .ok (p, m2, fl) ∧
      vupd dm σ lk aop kr post m2 p.toPtr y = .ok (w, m') := by
  unfold qvupd at h
  obtain ⟨⟨y, m1, fr⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
  obtain ⟨⟨p, m3, fl⟩, h3, h4⟩ := qbind_ok.1 h
  obtain rfl := q1 _ _ _ _ h3
  obtain ⟨p', m4, f1, v, m5, f2, e1, e2, e3, -⟩ := qstore_ok h4
  cases e1
  cases e2
  refine ⟨y, m1, fr, m3, p, fl, h1, ?_, ?_, h3, e3⟩
  · rintro ps rfl
    exact lift_ok h2
  · rintro rfl
    cases h2; rfl

/-- What a postfix operator does to the object is what the prefix one does;
its value is the old one (§6.5.2.4p2). -/
theorem vupd_post {k kr : IntKind} {aop : DataModel.ArithOp} {m m' : Mem} {p : Pointer} {y w : SV}
    (h : vupd dm σ k aop kr true m p y = .ok (w, m')) :
    ∃ w', vupd dm σ k aop kr false m p y = .ok (w', m') ∧ ∃ m1 old, vget dm σ k m p = .ok (old, m1) ∧ w = .int old.toInt := by
  unfold vupd at h ⊢
  obtain ⟨⟨old, m1⟩, h1, h⟩ := mbind_ok.1 h
  obtain ⟨res, h2, h⟩ := mbind_ok.1 h
  obtain ⟨m2, h3, h⟩ := mbind_ok.1 h
  cases h
  exact ⟨.int (dm.convert k res), by simp [h1, h2, h3, bind, Except.bind, pure, Except.pure], m1, old, h1, rfl⟩

/-- **The elaborator on `E1 op= E2`, `++` and `--` for a volatile object of
integer type** (§6.5.16.2p3, §6.5.2.4p2, §6.5.3.1p2, §6.7.3p7), where the
evaluation of `E1` changes nothing: the core expression
(`Elab.volatileOnce`) does what `qvupd` says, with the accesses in the same
order. The value of `E2` is kept in the implementation's object (`st`), or
the evaluation of `E2` changes nothing either. -/
theorem volatileOnce_ok (hs : PSane dm) (hc : ctx.dm = dm) {aop : DataModel.ArithOp} {post st : Bool}
    {lk kr : IntKind} {l r v : EV} {s s' : Elab.St} {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}
    {ps : Pointer} (ha : PAgrees dm σ s ctx env) (tl : l.t = .int lk) (tr : r.t = .int kr)
    (h1 : QL dm ctx env l.e R1) (q1 : ∀ m v m' f, R1 m = .ok (v, m', f) → m' = m)
    (h2 : QR dm ctx env r.e (.int kr) R2)
    (hps : st = true → scratchPtr σ = some ps) (q2 : st = false → Quiet R2)
    (hpost : post = true → st = false ∧ lk ≠ .bool ∧ (∃ add : Bool, aop = if add then .add else .sub) ∧ kr = .int ∧
      R2 = fun m => .ok (.int 1, m, {}))
    (he : volatileOnce aop post lk l r st s = .ok (v, s')) :
    s' = s ∧ v = { e := v.e, t := .int lk } ∧
      QR dm ctx env v.e (.int lk) (qvupd dm σ (if st then some ps else none) lk aop kr post R1 (qnum R2)) := by
  obtain ⟨rfl, core, hcore, rfl⟩ := volatileOnce_eq ha tl tr hps he
  refine ⟨rfl, rfl, ?_⟩
  cases st with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, afterPre]
    have hw := QR.volStore (σ := σ) (aop := aop) (lk := lk) (r := r) hs.sane hc ha.dev h1 tr h2
    have hq := q2 rfl
    cases post with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine hw.mono fun m hm w m' fp h => ?_
      obtain ⟨y, m1, fr, m2, p, fl, e1, -, e2, e3, e4⟩ := qvupd_ok q1 h
      obtain rfl := e2 rfl
      obtain ⟨u, hu, hn⟩ := qnum_ok e1
      obtain ⟨rfl, e5⟩ := hq _ _ _ _ hu
      obtain ⟨-, -, fp', -, -, -, -, e6⟩ := volStoreF_of (σ := σ) hs.sane hc ha.dev hn e3 (fun ev => e5 _ (Reads.emit _ ev _)) e4
      exact ⟨fp', e6⟩
    | true =>
      obtain ⟨-, hkb, ⟨add, hadd⟩, rfl, rfl⟩ := hpost rfl
      have hinv : (if (aop == .add) = true then DataModel.ArithOp.sub else .add) = if add then .sub else .add := by
        rw [hadd]; cases add <;> rfl
      simp only [↓reduceIte, hinv]
      have hr1 : QR dm ctx env r.e (.int .int) (noF fun m => .ok (.int 1, m, {})) :=
        h2.mono fun _ _ _ _ _ h => noF_ok h
      have hwn : QR dm ctx env (volStore dm aop lk .int l.e r).e (.int lk)
          (noF (volStoreF dm σ aop lk .int R1 fun m => .ok (.int 1, m, {}))) :=
        hw.mono fun _ _ _ _ _ h => noF_ok h
      have hi1 : ∀ m v m' f, noF (volStoreF dm σ aop lk .int R1 fun m => .ok (.int 1, m, {})) m = .ok (v, m', f) →
          ∃ x, v = .int x := by
        intro m v m' f h
        obtain ⟨f', h⟩ := noF_ok h
        obtain ⟨_, _, _, u, _, _, _, h2, h3, -⟩ := qstore_ok h
        obtain ⟨_, _, h2⟩ := qmap_ok h2
        cases h2
        unfold vasgn at h3
        obtain ⟨_, _, h3⟩ := mbind_ok.1 h3
        obtain ⟨_, _, h3⟩ := mbind_ok.1 h3
        cases h3
        exact ⟨_, rfl⟩
      have hb := QR.toKindI (k := lk) hs.sane hc bfOpEV_kind
        (QR.bfOp (aop := if add then .sub else .add) hs.sane hc rfl tr hwn hr1 hi1 (fun m v m' f h => by
          obtain ⟨f', h⟩ := noF_ok h; cases h; exact ⟨_, rfl⟩)) fun _ _ _ _ h => qbfUpd_int h
      refine hb.mono fun m hm w m' fp h => ?_
      obtain ⟨y, m1, fr, m2, p, fl, e1, -, e2, e3, e4⟩ := qvupd_ok q1 h
      obtain rfl := e2 rfl
      have e1 : (.ok (.int 1, m, {}) : Except Err (SV × Mem × BFoot)) = .ok (y, m2, fr) := e1
      cases e1
      have e5 := (hq m (.int 1) m {} rfl).2
      obtain ⟨w', e4', m3, old, eo, rfl⟩ := vupd_post e4
      obtain ⟨old', res, fp', hin, ⟨_, _, eo', rfl⟩, har, rfl, e6⟩ := volStoreF_of (σ := σ)
        (R2 := fun m => .ok (.int 1, m, {})) hs.sane hc ha.dev rfl e3 (fun ev => e5 _ (Reads.emit _ ev _)) e4'
      rw [eo] at eo'
      cases eo'
      simp only [SV.toInt_int] at har
      rw [hadd] at har
      obtain ⟨r1, g1, g2⟩ := post_old hs.sane hkb hin har
      have hu : qbfUpd dm (if add then .sub else .add) lk .int
          (noF (volStoreF dm σ aop lk .int R1 fun m => .ok (.int 1, m, {})))
          (noF fun m => .ok (.int 1, m, {})) m = .ok (.int r1, m', BFoot.union {} {}) := by
        unfold qbfUpd
        refine qbin_of (qmap_of (noF_of e6) rfl) (qmap_of (noF_of (r := fun m => .ok (.int 1, m, {})) rfl) rfl) ?_ rfl
        have hns : (if add = true then DataModel.ArithOp.sub else .add).isShift = false := by cases add <;> rfl
        simp only [arithE, hns, Bool.false_eq_true, ↓reduceIte] at g1
        simp only [SV.toInt_int, hns, Bool.false_eq_true, ↓reduceIte, g1]
        rfl
      exact ⟨_, qmap_of (g := fun _ w => .ok (.int (dm.convert lk w.toInt))) hu (by simp only [SV.toInt_int, g2])⟩
  | true =>
    obtain rfl : post = false := by
      cases post
      · rfl
      · cases (hpost rfl).1
    simp only [↓reduceIte, afterPre, Bool.false_eq_true]
    intro m hm w m' fp h
    obtain ⟨y, m1, fr, m2, p, fl, e1, e2, -, e3, e4⟩ := qvupd_ok q1 h
    replace e2 := e2 ps rfl
    obtain ⟨u, hu, hn⟩ := qnum_ok e1
    obtain ⟨hfy, hm1, N0, hN0⟩ := h2 m hm _ _ _ hu
    obtain ⟨y, rfl, -, hy, hnum, hnk⟩ := hfy.num hn
    have hm2 := hm1.storeW e2
    have hz : readInt dm m2 .ullong ps = .ok (dm.convert .ullong y) := by
      have hr := dm.convert_inRange .ullong y (hs.sane.width _)
      obtain ⟨b, hb⟩ : ∃ b : Nat, dm.convert .ullong y = b := by
        refine ⟨(dm.convert .ullong y).toNat, ?_⟩
        simp only [DataModel.inRange, DataModel.minValue, DataModel.isSigned] at hr
        simp at hr
        omega
      simp only [SV.toInt_int] at e2
      rw [hb] at e2 hr ⊢
      refine readInt_kept hs hm1.2.2.1 ?_ e2
      simp only [DataModel.inRange, DataModel.maxValue, DataModel.isSigned, DataModel.width,
        DataModel.charBit, DataModel.sizeOf, hs.i64] at hr
      simp at hr
      omega
    have hq : QR dm ctx env (stashedEV core kr).e (.int kr) (qstashed dm ps kr (.int y) {}) :=
      QR.stashed hs.sane hc (hcore rfl) kr _ {}
    have hw := QR.volStore (σ := σ) (aop := aop) (lk := lk) hs.sane hc ha.dev h1 (show (stashedEV core kr).t = .int kr from rfl) hq
    obtain ⟨-, -, fp', -, -, -, -, e6⟩ := volStoreF_of (σ := σ) (R2 := qstashed dm ps kr (.int y) {}) (f2 := {}) (y := .int y) hs.sane hc ha.dev rfl e3
      (fun ev => by
        have : readInt dm (emitEv m2 ev) .ullong ps = readInt dm m2 .ullong ps := rfl
        simp only [qstashed, this, hz, SV.toInt_int, ↓reduceIte, lift, Except.mapError, bind, Except.bind, pure, Except.pure,
          stashed_back hs hy]) e4
    obtain ⟨g1, g2, N', hN'⟩ := hw m2 hm2 _ _ _ e6
    exact ⟨g1, g2, evalRv_stash hs.sane hc (hcore rfl) hm hm1.2.2.1 hnum hnk hN0
      e2 hz hN'⟩

/-- The elaborator on a compound assignment, `++` or `--` of a volatile
object of integer type through an lvalue without effects. -/
theorem assignOpEV_vol {bway : LvWay} {pn : String} {aop : DataModel.ArithOp} {post : Bool} {l r v : EV} {s s' : Elab.St} {lk kr : IntKind}
    (tl : l.t = .int lk) (tr : r.t = .int kr) (hb : l.bits = none) (hv : l.volatile = true)
    (hf : effectFree l.e = true) (hp : (post && lk == .bool) = false) (hg : s.guard = false)
    (he : assignOpEV aop post l r .twice bway pn s = .ok (v, s')) :
    volatileOnce aop post lk l r (!((match r.src with
      | some e => quietE e
      | none => true) && effectFree r.e)) s = .ok (v, s') := by
  unfold assignOpEV at he
  simp only [bind, StateT.bind, Except.bind] at he
  cases hR : requireModifiable l s with
  | error e => rw [hR] at he; cases he
  | ok us =>
    obtain ⟨u, s2⟩ := us
    have := requireModifiable_st hR
    subst this
    rw [hR] at he
    simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, tl, tr, isFloat, isInt, Bool.and_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, hb, Option.isSome_none, hv, hf, hp, Bool.not_false,
      Bool.and_true, beq_self_eq_true] at he
    simp only [StateT.bind, StateT.get, pure, Except.pure, bind, Except.bind, hg, Bool.false_and, Bool.or_false,
      Bool.true_or, Bool.and_self, ↓reduceIte] at he
    exact he

/-- The same through an lvalue that may have effects, whose address is kept in the
object `pn` (`Elab.volatilePlace`). -/
theorem assignOpEV_volL {way bway : LvWay} {pn : String} {aop : DataModel.ArithOp} {post : Bool} {l r v : EV}
    {s s' : Elab.St} {lk kr : IntKind} {pp : Pointer} (ha : PAgrees dm σ s ctx env) (hpp : placeAt σ pn = some pp)
    (tl : l.t = .int lk) (tr : r.t = .int kr) (hb : l.bits = none) (hv : l.volatile = true)
    (hf : (way == .twice && effectFree l.e) = false) (hp : (post && lk == .bool) = false)
    (he : assignOpEV aop post l r way bway pn s = .ok (v, s')) :
    ∃ place v1, (env.lookup place <|> ctx.globals.lookup place) = some pp ∧
      volatileOnce aop post lk { l with e := .deref (.load (.pointer {} l.t) (.var place)) } r (!((match r.src with
        | some e => quietE e
        | none => true) && effectFree r.e)) s = .ok (v1, s') ∧
      v = { v1 with e := .comma (.assign (.pointer {} l.t) (.var place) (.addrOf l.e)) v1.e } := by
  obtain ⟨place, qtp, stp, hfindp, -, -, -, hplace⟩ := ha.obj _ _ _ _ (placeAt_ids hpp)
  unfold assignOpEV at he
  simp only [bind, StateT.bind, Except.bind] at he
  cases hR : requireModifiable l s with
  | error e => rw [hR] at he; cases he
  | ok us =>
  obtain ⟨u, s2⟩ := us
  have := requireModifiable_st hR
  subst this
  rw [hR] at he
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, tl, tr, isFloat, isInt, Bool.and_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hb, Option.isSome_none, hv, hp, Bool.not_false] at he
  simp only [StateT.bind, StateT.get, pure, Except.pure, bind, Except.bind, ha.guard, Bool.false_and, Bool.or_false,
    hf, Bool.false_eq_true, ↓reduceIte] at he
  generalize (!((match r.src with
    | some e => quietE e
    | none => true) && effectFree r.e)) = q at he ⊢
  cases h5 : volatilePlace aop post lk pn l r q s2 with
  | error e => rw [h5] at he; cases he
  | ok os =>
  obtain ⟨o, s5⟩ := os
  rw [h5] at he
  unfold volatilePlace at h5
  obtain ⟨o1, s6, h6, h5⟩ := st_bind_ok.1 h5
  have h6' : o1 = some (.var place qtp stp) ∧ s6 = s2 := by
    simp only [lookupId, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      Except.pure, Except.bind] at h6
    rw [hfindp] at h6
    cases h6; exact ⟨rfl, rfl⟩
  rw [h6'.1, h6'.2] at h5
  dsimp only at h5
  obtain ⟨v1, s7, h7, h5⟩ := st_bind_ok.1 h5
  cases h5
  cases he
  exact ⟨place, v1, hplace, h7, rfl⟩

/-- **The elaborator on `E1 op= E2`, `++` and `--` for a volatile object whose address
is kept**: the core expression stores the address that `E1` gives, and does the
rest (`volatileOnce_ok`) through it, as `qvupdL` says. -/
theorem volatilePlace_ok (hs : PSane dm) (hc : ctx.dm = dm) {aop : DataModel.ArithOp} {post st : Bool}
    {lk kr : IntKind} {l r v1 : EV} {s s' : Elab.St} {R1 R2 : Mem → Except Err (SV × Mem × BFoot)}
    {ps pp : Pointer} {place : Ident} (ha : PAgrees dm σ s ctx env)
    (hplace : (env.lookup place <|> ctx.globals.lookup place) = some pp) (tl : l.t = .int lk) (tr : r.t = .int kr)
    (h1 : QL dm ctx env l.e R1) (h2 : QR dm ctx env r.e (.int kr) R2)
    (hps : st = true → scratchPtr σ = some ps) (q2 : st = false → Quiet R2)
    (hpost : post = true → st = false ∧ lk ≠ .bool ∧ (∃ add : Bool, aop = if add then .add else .sub) ∧ kr = .int ∧
      R2 = fun m => .ok (.int 1, m, {}))
    (he : volatileOnce aop post lk { l with e := .deref (.load (.pointer {} l.t) (.var place)) } r st s = .ok (v1, s')) :
    s' = s ∧ v1 = { e := v1.e, t := .int lk } ∧
      QR dm ctx env (.comma (.assign (.pointer {} l.t) (.var place) (.addrOf l.e)) v1.e) (.int lk)
        (qvupdL dm σ pp (if st then some ps else none) lk aop kr post R1 (qnum R2)) := by
  have held : ∀ (P : Pointer) (fl : BFoot),
      QL dm ctx env (.deref (.load (.pointer {} l.t) (.var place))) (heldAt dm pp (.ptr P) fl) := fun P fl =>
    (QL.kept (dm := dm) hc l.t hplace fl).mono fun m _ v m' fp hv => by
      unfold heldAt at hv
      obtain ⟨q, hq, hv⟩ := qbind_ok'.1 hv
      split at hv
      · cases hv
      rename_i hne
      cases hv
      simp only [ne_eq, Decidable.not_not, SV.toPtr_ptr] at hne
      subst hne
      exact ⟨_, by rw [hq]; rfl⟩
  have hm1 : ∀ (P : Pointer) (fl : BFoot), ∀ m v m' f, heldAt dm pp (.ptr P) fl m = .ok (v, m', f) → m' = m := by
    intro P fl m v m' f hv
    unfold heldAt at hv
    obtain ⟨q, hq, hv⟩ := qbind_ok'.1 hv
    split at hv
    · cases hv
    · cases hv; rfl
  have main := fun P fl => volatileOnce_ok hs hc ha (l := { l with e := .deref (.load (.pointer {} l.t) (.var place)) })
    tl tr (held P fl) (hm1 P fl) h2 hps q2 hpost he
  refine ⟨(main default {}).1, (main default {}).2.1, ?_⟩
  intro m hm w m' fp h
  unfold qvupdL at h
  obtain ⟨⟨p, m1, fl⟩, h1', h⟩ := qbind_ok'.1 h
  dsimp only at h
  obtain ⟨P, rfl, -, hs1, w0, N0, hN0⟩ := addrKept_run hc hplace h1 hm h1'
  obtain ⟨g1, g2, N1, hN1⟩ := (main P fl).2.2 m1 hs1 _ _ _ h
  refine ⟨g1, g2, max N0 N1 + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [tl]
  exact evalRv_comma (hN0 g (by omega)) (hN1 g (by omega))

/-- The elaborator on a store to a volatile object of integer type
(§6.5.16.1p2, §6.7.3p7). -/
theorem assignEV_vol {l : EV} {x : Expr} {k : IntKind} {v : EV} {s s' : Elab.St} (tl : l.t = .int k)
    (hb : l.bits = none) (hv : l.volatile = true) {bway : LvWay} {pn : String} (he : assignEV l x bway pn s = .ok (v, s')) :
    v = { e := .vstore (.int k) l.e x, t := .int k } ∧ s' = s := by
  unfold assignEV at he
  simp only [hb, hv, tl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true, bind, StateT.bind, pure,
    StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at he
  exact ⟨he.1.symm, he.2.symm⟩

/-- `assignEV_vol` for a volatile object of pointer type. -/
theorem assignEV_volP {l : EV} {x : Expr} {q : Quals} {t : CType} {v : EV} {s s' : Elab.St}
    (tl : l.t = .pointer q t) (hb : l.bits = none) (hv : l.volatile = true) {bway : LvWay} {pn : String}
    (he : assignEV l x bway pn s = .ok (v, s')) :
    v = { e := .vstore (.pointer q t) l.e x, t := .pointer q t } ∧ s' = s := by
  unfold assignEV at he
  simp only [hb, hv, tl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true, bind, StateT.bind, pure,
    StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at he
  exact ⟨he.1.symm, he.2.symm⟩

/-- `assignEV_vol` for a volatile object of floating type. -/
theorem assignEV_volF {l : EV} {x : Expr} {k : FloatKind} {rk : IntKind} (hk : Elab.Fp.repr k = some rk) {v : EV}
    {s s' : Elab.St} (tl : l.t = .float k) (hb : l.bits = none) (hv : l.volatile = true) {bway : LvWay} {pn : String}
    (he : assignEV l x bway pn s = .ok (v, s')) :
    v = { e := .vstore (.int rk) l.e x, t := .float k } ∧ s' = s := by
  unfold assignEV at he
  simp only [hb, hv, tl, hk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true, bind, StateT.bind, pure,
    StateT.pure, Except.pure, Except.bind, Except.ok.injEq, Prod.mk.injEq] at he
  exact ⟨he.1.symm, he.2.symm⟩

/-- The elaborator on a store to a structure or union as a whole, volatile or not: its
bytes are stored (§6.5.16.1p2, §6.7.3p7). -/
theorem assignEV_agg {l : EV} {x : Expr} {k : CompositeKind} {tag : String} {v : EV} {s s' : Elab.St}
    (tl : l.t = .composite k tag) (hb : l.bits = none) {bway : LvWay} {pn : String}
    (he : assignEV l x bway pn s = .ok (v, s')) :
    v = { e := .assign l.t l.e x, t := l.t } ∧ s' = s := by
  unfold assignEV at he
  rw [tl]
  cases hv : l.volatile <;>
    simp only [hb, hv, tl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he <;>
    exact ⟨he.1.symm, he.2.symm⟩

/-- What `vasgOk` asks. -/
theorem vasgOk_some {l r : Ast.Expr} {vl vr : Option Bool} {sc pl : Bool} (h : vasgOk l r vl vr sc pl = true) :
    volOk l vl pl = true ∧
      ((quietE r = true ∧ vr = some false) ∨ (quietE r = true ∧ vr = some true ∧ sc = true) ∨
        (quietE r = false ∧ sc = true)) := by
  simp only [vasgOk, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  · rename_i hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact .inl ⟨hq, h⟩
    · exact .inr (.inl ⟨hq, h⟩)
  · rename_i hq
    exact .inr (.inr ⟨by simpa using hq, h⟩)

/-- What `volOk` asks, and what it is for the elaborator: whether it evaluates the lvalue
twice. -/
theorem volOk_cases (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {l : Ast.Expr} {c : Cl} {l1 : EV} {s s1 : Elab.St} {pl : Bool} (ha : PAgrees dm σ s ctx env)
    (hpl : qty dm σ l = some c) (h1 : elabExpr n l s = .ok (l1, s1)) (h : volOk l (volIn dm σ l) pl = true) :
    (vtwice l (volIn dm σ l) = true ∧ pureE l = true ∧ volIn dm σ l = some false ∧ effectFree l1.e = true) ∨
      (vtwice l (volIn dm σ l) = false ∧ pl = true ∧ (pureE l && effectFree l1.e) = false) := by
  cases hp : pureE l with
  | false =>
    exact .inr ⟨by simp [vtwice, hp], by simpa [volOk, vtwice, hp] using h, rfl⟩
  | true =>
    cases hv : volIn dm σ l with
    | none => simp [volOk, vtwice, hp, hv] at h
    | some b =>
      have hf := (elab_vol hs hc ih l n (by omega) (pureE_quietE hp) ha hpl hv h1).1
      cases b with
      | false => exact .inl ⟨by simp [vtwice, hp], rfl, rfl, by simpa using hf⟩
      | true =>
        exact .inr ⟨by simp [vtwice], by simpa [volOk, vtwice, hp, hv] using h, by simpa using hf⟩

theorem formWay_eq {P : String → Option Bool} {l r : Ast.Expr} (h : pureE l = true) : formWay P l r = .twice := by
  unfold formWay; rw [h]; rfl

theorem formWay_twice {P : String → Option Bool} (l r : Ast.Expr) : (formWay P l r == .twice) = pureE l := by
  unfold formWay
  cases pureE l with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals rfl

/-- **`E1 op= E2` for a volatile object of integer type** (§6.5.16.2p3,
§6.7.3p7), if the elaborator is right for the operands. -/
theorem elab_volAsg (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {op : String} {l r : Ast.Expr} {aop : DataModel.ArithOp} {k kr : IntKind} {a : Bool} {cr : Cl} {v : EV}
    {s s' : Elab.St} (ha : PAgrees dm σ s ctx env) (hop : ¬ op = "=") (haop : compoundOf op = some aop)
    (hpl : qty dm σ l = some (.lv (.int k) ⟨a, true⟩)) (hpr : qty dm σ r = some cr) (hvt : cr.vt = .int kr)
    (hok : vasgOk l r (volIn dm σ l) (volConv (volIn dm σ r) (some cr)) (scratchPtr σ).isSome (volPlace σ r).isSome = true)
    (he : elabExpr (n + 1) (.assign op l r) s = .ok (v, s')) :
    QRes dm σ ctx env (.assign op l r) s v s' (.rv (.int k)) := by
  rw [elabExpr] at he
  split at he <;> try contradiction
  all_goals (rename_i hx; cases hx)
  all_goals try exact absurd rfl hop
  el_simp at he
  obtain ⟨⟨l1, s1⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨⟨r0, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨r1, s4⟩, h4, he⟩ := bind_ok.1 he
  simp only [assignArith_eq, haop] at he
  obtain ⟨hvo, hst⟩ := vasgOk_some hok
  obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := (ih l n (by omega) ha hpl h1).lv
  have ha1 := ha.keep k1
  obtain ⟨k2, -, -, t2, ev2⟩ := (ih r n (by omega) ha1 hpr h3).rval hs hc ha1 hpr h4
  rw [hvt] at t2 ev2
  -- the elaborator and the semantics agree on whether the right operand is kept
  have hstash : ∃ (st : Bool) (ps : Pointer), (!(quietE r && effectFree r1.e)) = st ∧
      vstash r (volConv (volIn dm σ r) (some cr)) (scratchPtr σ) = (if st then some ps else none) ∧
      (st = true → scratchPtr σ = some ps) ∧ (st = false → Quiet fun m => qval dm σ m r) := by
    have fr : quietE r = true → ∀ {b}, volConv (volIn dm σ r) (some cr) = some b → effectFree r1.e = !b := by
      intro hq b hb
      obtain ⟨b0, c0, hb0, e0, rfl, -⟩ := volConv_some hb
      cases e0
      exact (elab_vol hs hc ih r n (by omega) hq ha1 hpr hb0 h3).2 _ _ h4
    rcases hst with ⟨hq, hb⟩ | ⟨hq, hb, hsc⟩ | ⟨hq, hsc⟩
    · refine ⟨false, default, by simp [hq, fr hq hb], by simp [vstash, hq, hb], by simp, fun _ => ?_⟩
      exact qval_quiet hq (by rw [hpr]; exact hb)
    · obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hsc
      exact ⟨true, ps, by simp [hq, fr hq hb], by simp [vstash, hq, hb, hps], fun _ => hps, by simp⟩
    · obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hsc
      exact ⟨true, ps, by simp [hq], by simp [vstash, hq, hps], fun _ => hps, by simp⟩
  obtain ⟨st, ps, e1, e2, hps, hquiet⟩ := hstash
  have ha2 := ha1.keep k2
  have he : assignOpEV aop false l1 { r1 with src := some r } (formWay (nfVar s4) l r) (bfWay (nfVar s4) l r)
      (placeNm (placeWay (l1.volatile && l1.bits.isNone) (formWay (nfVar s4) l r)) r) s4 = .ok (v, s') := he
  rw [vol1, b1] at he
  simp only [placeWay, Option.isNone_none, Bool.and_self, ↓reduceIte] at he
  rcases volOk_cases hs hc ih ha hpl h1 hvo with ⟨htw, hpu, hvl, hfree⟩ | ⟨htw, hplc, hnf⟩
  · -- twice
    rw [formWay_eq hpu] at he
    have he := assignOpEV_vol (r := { r1 with src := some r }) t1 t2 b1 vol1 hfree (by simp) ha2.guard he
    dsimp only at he
    rw [e1] at he
    obtain ⟨rfl, e3, q3⟩ := volatileOnce_ok hs hc ha2 t1 (r := { r1 with src := some r }) t2 ev1
      (fun _ _ _ _ h => (qrun_quiet l (pureE_quietE hpu) hpl hvl _ _ _ _ h).1) ev2 hps hquiet (by simp) he
    obtain ⟨E, rfl⟩ : ∃ E, v = { e := E, t := .int k } := ⟨_, e3⟩
    refine ⟨k1.trans k2, rfl, rfl, rfl, rfl, q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
    rw [← e2]
    simpa [qrun, qval, qrun_qconvN, hop, haop, hpl, hpr, hvt, kindOfCl, qvupdBy, htw] using hx
  · -- the address is kept
    obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.1 hplc
    obtain ⟨place, v1, hplace, h7, rfl⟩ := assignOpEV_volL (r := { r1 with src := some r }) ha2 hpp t1 t2 b1 vol1
      (by rw [formWay_twice]; exact hnf) (by simp) he
    dsimp only at h7
    rw [e1] at h7
    obtain ⟨rfl, e3, q3⟩ := volatilePlace_ok hs hc ha2 hplace t1 (r := { r1 with src := some r }) t2 ev1 ev2 hps hquiet
      (by simp) h7
    obtain ⟨E, rfl⟩ : ∃ E, v1 = { e := E, t := .int k } := ⟨_, e3⟩
    refine ⟨k1.trans k2, rfl, rfl, rfl, rfl, q3.mono fun m _ x m' fp hx => ⟨fp, ?_⟩⟩
    rw [← e2]
    simpa [qrun, qval, qrun_qconvN, hop, haop, hpl, hpr, hvt, kindOfCl, qvupdBy, htw, hpp] using hx

/-- **`++E`, `--E`, `E++` and `E--` for a volatile object of integer type**
(§6.5.3.1p2, §6.5.2.4p2, §6.7.3p7), if the elaborator is right for `E`:
the constant 1 needs no object. -/
theorem elab_volInc (hs : PSane dm) (hc : ctx.dm = dm) {n : Nat} (ih : ElabBelow dm σ ctx env (n + 1))
    {dec post : Bool} {l : Ast.Expr} {k : IntKind} {a : Bool} {l1 v : EV} {s s1 s' : Elab.St}
    (ha : PAgrees dm σ s ctx env) (hpl : qty dm σ l = some (.lv (.int k) ⟨a, true⟩))
    (hok : volOk l (volIn dm σ l) (placePtr σ).isSome = true) (hkb : post = true → k ≠ .bool)
    (h1 : elabExpr n l s = .ok (l1, s1)) {P : String → Option Bool} {r : Ast.Expr} {bway : LvWay}
    (he : assignOpEV (if dec then .sub else .add) post l1 { e := .intConst .int 1, t := tInt } (formWay P l r) bway
      placeName s1 = .ok (v, s')) :
    PKeeps s s' ∧ v = { e := v.e, t := .int k } ∧
      QR dm ctx env v.e (.int k) (qvupdBy dm σ (vtwice l (volIn dm σ l)) (placePtr σ) none k
        (if dec then .sub else .add) .int post (fun m => qrun dm σ m l) fun m => .ok (.int 1, m, {})) := by
  obtain ⟨k1, f1, b1, -, t1, -, vol1, ev1⟩ := (ih l n (by omega) ha hpl h1).lv
  have h1i : dm.inRange .int 1 := by simpa [bit] using inRange_bit hs.sane true
  have hp : (post && k == .bool) = false := by
    cases post
    · rfl
    · simp [hkb rfl]
  have hpo : post = true → false = false ∧ k ≠ .bool ∧
      (∃ add : Bool, (if dec then DataModel.ArithOp.sub else .add) = if add then .add else .sub) ∧ IntKind.int = .int ∧
      (fun m : Mem => (.ok (.int 1, m, {}) : Except Err (SV × Mem × BFoot))) = fun m => .ok (.int 1, m, {}) :=
    fun hp => ⟨rfl, hkb hp, ⟨!dec, by cases dec <;> rfl⟩, rfl, rfl⟩
  rcases volOk_cases hs hc ih ha hpl h1 hok with ⟨htw, hpu, hvl, hfree⟩ | ⟨htw, hplc, hnf⟩
  · rw [formWay_eq hpu] at he
    have he := assignOpEV_vol (kr := .int) t1 rfl b1 vol1 hfree hp (ha.keep k1).guard he
    obtain ⟨rfl, e3, q3⟩ := volatileOnce_ok (st := false) (ps := default) hs hc (ha.keep k1) t1 rfl ev1
      (fun _ _ _ _ h => (qrun_quiet l (pureE_quietE hpu) hpl hvl _ _ _ _ h).1) (QR.const hc h1i) (by simp)
      (fun _ => Quiet.pure _) hpo he
    exact ⟨k1, e3, by rw [htw]; exact q3⟩
  · obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.1 hplc
    obtain ⟨place, v1, hplace, h7, rfl⟩ := assignOpEV_volL (kr := .int) (ha.keep k1) hpp t1 rfl b1 vol1
      (by rw [formWay_twice]; exact hnf) hp he
    obtain ⟨rfl, e3, q3⟩ := volatilePlace_ok (st := false) (ps := default) hs hc (ha.keep k1) hplace t1 rfl ev1
      (QR.const hc h1i) (by simp) (fun _ => Quiet.pure _) hpo h7
    refine ⟨k1, by rw [e3], ?_⟩
    rw [htw, hpp]
    exact q3

end safecc.Front.Sem
