-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabVol
import safecc.Front.Sem.VolBit

/-!
# The elaborator on volatile bit-fields

`Elab.unitLoad` and `Elab.unitAssign` read, store and update a volatile bit-field as the
surface semantics says (`unitGet`, `unitStore`, `unitUpd` of `safecc.Front.Sem.VolBit`):
the same accesses to its unit, recorded in the same order.
-/

namespace safecc.Front.Sem
open safecc.C safecc.C.Interp safecc.Front.Elab

/-- The core expressions `C e` that evaluate `e` first and once, and then only compute with its
value and constants. -/
inductive Hole : (Expr → Expr) → Prop
  | id : Hole fun e => e
  | cast (s t : CType) {C} : Hole C → Hole fun e => .cast s t (C e)
  | binop (op : DataModel.ArithOp) (k k' : IntKind) (z : Int) {C} : Hole C → Hole fun e => .binop op k (C e) (.intConst k' z)

variable {ctx : Ctx Stmt} {env : C.Env}

/-- Such an expression has the value that it has with the value of `e` as a constant, in the memory that
`e` leaves. -/
theorem Hole.eval {C : Expr → Expr} (hC : Hole C) {e : Expr} {k : IntKind} {u : Int} {m m' : Mem} {N : Nat}
    (hu : ctx.dm.inRange k u) (h : ∀ f, N ≤ f → evalRv ctx env f e m = .ok (.int k u, m')) :
    ∃ N', ∀ f, N' ≤ f → evalRv ctx env f (C e) m = evalRv ctx env f (C (.intConst k u)) m' := by
  induction hC with
  | id =>
    refine ⟨N + 1, fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [h _ (by omega), evalRv]; simp [act, Interp.constVal, hu, pure, StateT.pure, Except.pure]
  | cast s t _ ih =>
    obtain ⟨N', hN⟩ := ih
    refine ⟨N' + 1, fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [evalRv, evalRv]
    simp only [bind, StateT.bind, hN g (by omega)]
  | binop op k1 k2 z _ ih =>
    obtain ⟨N', hN⟩ := ih
    refine ⟨N' + 1, fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [evalRv, evalRv]
    simp only [bind, StateT.bind, hN g (by omega)]

/-- As `Hole.eval`, for evaluations in a run. -/
theorem QR.hole {C : Expr → Expr} (hC : Hole C) {dm : DataModel} {e : Expr} {k : IntKind} (hk : k.isChar = false)
    {t : CType} {r : Mem → Except Err (SV × Mem × BFoot)} {F : Int → SV} {P : Int → Prop}
    (hc : ctx.dm = dm) (h : QR dm ctx env e (.int k) r) (hP : ∀ m, Small dm ctx m → ∀ v m' f, r m = .ok (v, m', f) → P v.toInt)
    (hF : ∀ u, P u → REv dm ctx env (C (.intConst k u)) t fun _ => .ok (F u)) :
    QR dm ctx env (C e) t (qmap r fun _ v => .ok (F v.toInt)) := by
  intro m hm w m' fp hw
  obtain ⟨v, h1, h2⟩ := qmap_ok hw
  cases h2
  obtain ⟨hf, hm', N, hN⟩ := h m hm _ _ _ h1
  obtain ⟨x, rfl⟩ : ∃ x, v = .int x := by
    cases v with
    | int x => exact ⟨x, rfl⟩
    | byte x t => exact absurd hf.1 (by simp [hk])
    | _ => cases hf
  obtain ⟨N1, h3⟩ := hC.eval (u := x) (by rw [hc]; exact hf) hN
  obtain ⟨N2, h4⟩ := hF x (hP _ hm _ _ _ h1)
  obtain ⟨h5, -⟩ := h4 N2 (Nat.le_refl _) m' hm' _ rfl
  refine ⟨h5, hm', max N1 N2, fun f hf => ?_⟩
  rw [h3 f (by omega)]
  exact (h4 f (by omega) m' hm' _ rfl).2

variable {dm : DataModel} {σ : PEnv}

theorem Hole.ite {C D : Expr → Expr} {c : Prop} [Decidable c] (h1 : Hole C) (h2 : Hole D) :
    Hole fun e => if c then C e else D e := by
  split <;> assumption

/-- The bits of a unit are computed from its value. -/
theorem Hole.unitField (uk : IntKind) (sh w : Nat) : Hole fun e => Elab.unitField dm uk e sh w := by
  have h1 : Hole fun e => if (sh == 0) = true then e else .binop .shr (unitWork uk) e (.intConst .int sh) :=
    .ite .id (.binop _ _ _ _ .id)
  exact .ite h1 (.binop _ _ _ _ h1)

/-- So is the value of a bit-field from its bits. -/
theorem Hole.bitValue (wk k : IntKind) (w : Nat) {C : Expr → Expr} (h : Hole C) :
    Hole fun e => Elab.bitValue dm wk (C e) w k := by
  unfold Elab.bitValue
  exact .ite (.ite h (.cast _ _ h)) (.ite (.ite (.cast _ _ h) (.cast _ _ (.cast _ _ h)))
    (.ite (.binop _ _ _ _ (.cast _ _ (.binop _ _ _ _ h))) (.cast _ _ (.binop _ _ _ _ (.cast _ _ (.binop _ _ _ _ h))))))

theorem uwork_eq (uk : IntKind) : uwork uk = unitWork uk := by cases uk <;> rfl

theorem unitWork_work (hs : PSane dm) (uk : IntKind) : WorkK dm (unitWork uk) := by
  unfold unitWork
  split <;> exact ⟨rfl, by simp, rfl, ⟨_, rfl⟩, hs.wide _⟩

theorem workS_unitWork (uk : IntKind) :
    dm.isSigned (workS (unitWork uk)) = true ∧ workS (unitWork uk) ≠ .bool ∧
      (workS (unitWork uk)).isChar = false ∧ dm.width (workS (unitWork uk)) = dm.width (unitWork uk) := by
  unfold unitWork
  split <;> exact ⟨rfl, by simp [workS], rfl, rfl⟩

/-- The bits of the width `w` from the bit `sh` on of the unit value `u`. -/
theorem REv.unitField (hs : PSane dm) (hc : ctx.dm = dm) {uk : IntKind} {u : Int} {sh w : Nat}
    (h0 : 0 ≤ u) (h1 : u < 2 ^ dm.width (unitWork uk)) (hw0 : 0 < w) (hw : sh + w ≤ dm.width (unitWork uk)) :
    REv dm ctx env (Elab.unitField dm uk (.intConst (unitWork uk) u) sh w) (.int (unitWork uk))
      fun _ => .ok (.int (u / 2 ^ sh % 2 ^ w)) := by
  have uw := unitWork_work hs uk
  have hl := uw.le
  unfold Elab.unitField
  dsimp only
  generalize unitWork uk = wk at *
  have hu := REv.const (ctx := ctx) (env := env) hc (inRange_work uw h0 h1)
  have hy0 : 0 ≤ u / 2 ^ sh := Int.ediv_nonneg h0 (Int.pow_nonneg (by decide))
  have hy1 : u / 2 ^ sh < 2 ^ dm.width wk := by
    have := Int.ediv_le_self (2 ^ sh) h0; omega
  have hshift : REv dm ctx env (if sh == 0 then .intConst wk u else .binop .shr wk (.intConst wk u) (.intConst .int sh))
      (.int wk) fun _ => .ok (.int (u / 2 ^ sh)) := by
    by_cases h : sh = 0
    · subst h; simpa using hu
    · have h' : (sh == 0) = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      refine (REv.binop hs.sane hc hu (REv.const hc (inRange_int_64 hs (x := sh) (by omega)))
        (by simp [DataModel.ArithOp.isShift]) uw.char).mono fun m _ v hv => ?_
      cases hv
      simp only [Except.bind, SV.toInt, arith_shr_u (dm := dm) uw (a := u) (b := sh) (by omega), Except.map]
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    obtain rfl : sh = 0 := by omega
    refine hshift.mono fun m _ v hv => ?_
    cases hv
    rw [Int.pow_zero, Int.ediv_one] at hy1 ⊢
    rw [h, Int.emod_eq_of_lt h0 hy1]
  · have e1 : ((2 ^ w - 1 : Nat) : Int) = 2 ^ w - 1 := by
      have := Nat.one_le_two_pow (n := w); push_cast [Int.ofNat_sub this]; rfl
    have hw2 : 2 ^ w - 1 < 2 ^ dm.width wk := by
      have : 2 ^ w ≤ 2 ^ dm.width wk := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.two_pow_pos w
      omega
    have hm : dm.inRange wk (2 ^ w - 1) := by
      rw [← e1]
      refine inRange_work uw (Int.natCast_nonneg _) ?_
      have : ((2 ^ w - 1 : Nat) : Int) < ((2 ^ dm.width wk : Nat) : Int) := by exact_mod_cast hw2
      simpa using this
    refine (REv.binop hs.sane hc hshift (REv.const hc hm) (fun _ => rfl) uw.char uw.char).mono fun m _ v hv => ?_
    cases hv
    have ey : (((u / 2 ^ sh).toNat : Nat) : Int) = u / 2 ^ sh := Int.toNat_of_nonneg hy0
    have hband := arith_band_u (dm := dm) uw (a := (u / 2 ^ sh).toNat) (b := 2 ^ w - 1)
      (by have : (((u / 2 ^ sh).toNat : Nat) : Int) < ((2 ^ dm.width wk : Nat) : Int) := by
            rw [ey]; push_cast; exact hy1
          exact_mod_cast this) hw2
    rw [e1, ey, Nat.and_two_pow_sub_one_eq_mod] at hband
    have e2 : (((u / 2 ^ sh).toNat % 2 ^ w : Nat) : Int) = u / 2 ^ sh % 2 ^ w := by push_cast; rw [ey]
    rw [e2] at hband
    simp only [Except.bind, SV.toInt, hband, Except.map]

/-- A bit-field read by one access to its unit: `raw` gives the unit's value. -/
theorem QR.unitValue (hs : PSane dm) (hc : ctx.dm = dm) {uk k : IntKind} {raw : Expr} {sh w : Nat}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QR dm ctx env raw (.int (unitWork uk)) r)
    (hr : ∀ m, Small dm ctx m → ∀ v m' f, r m = .ok (v, m', f) →
      0 ≤ v.toInt ∧ v.toInt < 2 ^ dm.width (unitWork uk))
    (hw0 : 0 < w) (hwk : w ≤ dm.width k) (hw : sh + w ≤ dm.width (unitWork uk)) :
    QR dm ctx env (Elab.bitValue dm (unitWork uk) (Elab.unitField dm uk raw sh w) w k) (.int (bitKind dm k w))
      (qmap r fun _ v => .ok (.int (bfValue dm k w (v.toInt / 2 ^ sh % 2 ^ w)))) := by
  have uw := unitWork_work hs uk
  have hp : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  refine QR.hole (Hole.bitValue _ k w (Hole.unitField uk sh w)) uw.char hc h (P := fun u => 0 ≤ u ∧ u < 2 ^ dm.width (unitWork uk))
    (F := fun u => .int (bfValue dm k w (u / 2 ^ sh % 2 ^ w))) hr fun u hu => ?_
  obtain ⟨us, ub, uc, uW⟩ := workS_unitWork (dm := dm) uk
  refine (REv.bitValue uw us ub uc uW hs hc (R := fun _ => .ok (u / 2 ^ sh % 2 ^ w))
    (REv.unitField hs hc hu.1 hu.2 hw0 hw) (fun m v hv => ?_) hw0 hwk (by omega)).mono fun m _ v hv => hv
  cases hv
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
/-! ### The address of the unit -/

theorem QL.unit (hs : Sane dm) (hc : ctx.dm = dm) {uk : IntKind} {o : Nat} (ho : dm.inRange (pdKind dm) (o : Int)) {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QL dm ctx env (Elab.unitLv dm uk o ce) (qmap r (unitAddr dm σ uk o)) := by
  have hu : ∀ E, sizeAlign dm E (.int .uchar) = some (1, 1) := fun E => by simp [sizeAlign, DataModel.sizeOf]
  have hE : sizeAlign dm ctx.tenv (.int uk) = sizeAlign dm σ.tags (.int uk) := by simp [sizeAlign]
  have h1 := QR.decay (q := {}) (t := .int .uchar) h
  unfold Elab.unitLv
  by_cases h0 : o = 0
  · subst h0
    refine (QL.deref (QR.ptrCast (q := {}) (E := σ.tags) hc hE h1 (.pointer {} (.int .uchar)))).mono fun m hm v m' fp hv => ⟨fp, ?_⟩
    have e : (unitAddr dm σ uk 0) = fun m v => pconv dm σ.tags (.int uk) m v := by
      funext m v; simp [unitAddr, pure, Except.pure, bind, Except.bind]
    rwa [e] at hv
  · have h0' : (o == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have h2 := QR.ptrAdd (σ := σ) (a := 1) hc (by rw [hc, hu]; simp [szOf, hu]) h1 (QR.const hc ho)
    refine (QL.deref (QR.ptrCast (q := {}) (E := σ.tags) hc hE h2 (.pointer {} (.int .uchar)))).mono fun m hm v m' fp hv => ?_
    obtain ⟨u, h4, h5⟩ := qmap_ok hv
    unfold unitAddr at h5
    simp only [h0, ↓reduceIte] at h5
    obtain ⟨w, h6, h5⟩ := mbind_ok.1 h5
    exact ⟨_, qmap_of (qbin_of h4 (qnum_of (r := fun m => .ok (.int (o : Int), m, {})) rfl rfl) h6
      (by simp [BFoot.clash, meets])) h5⟩
/-- The kinds of units (`Elab.bitUnit`). -/
def UnitK (uk : IntKind) : Prop := uk = .ullong ∨ uk = .uint ∨ uk = .ushort ∨ uk = .uchar

theorem UnitK.spec (hs : PSane dm) {uk : IntKind} (h : UnitK uk) :
    dm.isSigned uk = false ∧ uk ≠ .bool ∧ dm.width uk ≤ dm.width (unitWork uk) := by
  have h32 : dm.width .uint = 32 := by rw [width_uint, hs.i32]
  rcases h with rfl | rfl | rfl | rfl <;> refine ⟨rfl, by simp, ?_⟩
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · rw [show unitWork .ushort = .uint from rfl, h32]; rw [show dm.width .ushort = 8 * dm.sizeofShort from rfl, hs.i16]; decide
  · rw [show unitWork .uchar = .uint from rfl, h32, show dm.width .uchar = 8 from rfl]; decide

/-- A number of an unsigned kind. -/
theorem inRange_uns {k : IntKind} (h : dm.isSigned k = false) (hb : k ≠ .bool) {x : Int} (hx : dm.inRange k x) :
    0 ≤ x ∧ x < 2 ^ dm.width k := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, h, hb, Bool.false_eq_true, ↓reduceIte] at hx
  omega

theorem QR.unitLoad (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {uk : IntKind} (hu : UnitK uk) {o : Nat}
    (ho : dm.inRange (pdKind dm) (o : Int)) {ce : Expr}
    {r : Mem → Except Err (SV × Mem × BFoot)} (h : QL dm ctx env ce r) :
    QR dm ctx env (Elab.unitLoad dm uk o ce) (.int (unitWork uk)) (unitGet dm σ uk o r) ∧
      ∀ m, Small dm ctx m → ∀ v m' f, unitGet dm σ uk o r m = .ok (v, m', f) →
        0 ≤ v.toInt ∧ v.toInt < 2 ^ dm.width uk := by
  obtain ⟨u1, u2, u3⟩ := hu.spec hs
  have uw := unitWork_work hs uk
  have h1 := QR.vload hs.sane hc hdv (k := uk) (QL.unit (σ := σ) (uk := uk) hs.sane hc ho h)
  have h2 := QR.toKind (k := unitWork uk) hs.sane hc (v := { e := .vload (.int uk) (Elab.unitLv dm uk o ce), t := .int uk })
    rfl h1 uw.char
  have key : ∀ m, Small dm ctx m → ∀ v m' f, unitGet dm σ uk o r m = .ok (v, m', f) →
      ∃ x n f, v = .int x.toInt ∧ x.num = .ok n ∧ vloadRun dm σ uk (qmap r (unitAddr dm σ uk o)) m = .ok (x, m', f) ∧
        0 ≤ x.toInt ∧ x.toInt < 2 ^ dm.width uk := by
    intro m hm v m' f hv
    unfold unitGet at hv
    obtain ⟨⟨p, m1, f1⟩, h3, hv⟩ := qbind_ok.1 hv
    obtain ⟨q, h4, hv⟩ := qbind_ok.1 hv
    obtain ⟨⟨x, m2⟩, h5, hv⟩ := qbind_ok.1 hv
    cases hv
    replace h5 := lift_ok h5
    have h6 : vloadRun dm σ uk (qmap r (unitAddr dm σ uk o)) m = .ok (x, m', f1) := by
      unfold vloadRun qmapM
      simp only [qmap_of h3 (lift_ok h4), bind, Except.bind, h5, lift, Except.mapError, pure, Except.pure]
    obtain ⟨hf, -⟩ := h1 m hm _ _ _ h6
    obtain ⟨n, hn⟩ : ∃ n, x.num = .ok n := by
      unfold vget at h5
      obtain ⟨y, hy, h5⟩ := mbind_ok.1 h5
      obtain ⟨n, hn, h5⟩ := mbind_ok.1 h5
      cases h5
      exact ⟨n, hn⟩
    obtain ⟨z, -, hz, hr, -⟩ := hf.num hn
    rw [← hz] at hr
    exact ⟨x, n, f1, rfl, hn, h6, inRange_uns u1 u2 hr⟩
  have e : Elab.unitLoad dm uk o ce =
      Elab.toKind (unitWork uk) { e := .vload (.int uk) (Elab.unitLv dm uk o ce), t := .int uk } := by
    unfold Elab.unitLoad Elab.toKind
    by_cases hk : uk = unitWork uk
    · rw [← hk]; simp
    · have h3 : (uk == unitWork uk) = false := by simpa using hk
      have h4 : ((CType.int uk) == (CType.int (unitWork uk))) = false := by simpa using hk
      simp [h3, h4]
  refine ⟨?_, fun m hm v m' f hv => ?_⟩
  · rw [e]
    refine h2.mono fun m hm v m' fp hv => ?_
    obtain ⟨x, n, f1, rfl, hn, h3, h4, h5⟩ := key m hm v m' fp hv
    refine ⟨f1, qmap_of (qnum_of h3 hn) ?_⟩
    have h6 : n.toInt = x.toInt := by
      cases x with
      | byte y t => cases t <;> cases hn; rfl
      | _ => cases hn; rfl
    rw [h6]
    have h7 := ipow_le (a := dm.width uk) (b := dm.width (unitWork uk)) u3
    rw [dm.convert_of_inRange _ _ (hs.sane.width _) (inRange_work uw h4 (by omega))]
  · obtain ⟨x, n, f1, rfl, hn, h3, h4, h5⟩ := key m hm v m' f hv
    exact ⟨h4, h5⟩
/-! ### The store of a unit -/

theorem unitNew_lt {W N sh w old U : Nat} (h1 : old < 2 ^ N) (h2 : U < 2 ^ N) : unitNew W sh w old U < 2 ^ N :=
  Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left h1) h2

/-- The bits to store, at their place (`Elab.unitAssign`). -/
def unitBits (dm : DataModel) (core : Ident) (uk : IntKind) (sh : Nat) (b : BitF) : Expr :=
  let v := bfScratch core b.kind
  let u : Expr := if b.kind == unitWork uk then v else .cast (.int b.kind) (.int (unitWork uk)) v
  let u := if b.width ≥ dm.width (unitWork uk) then u else .binop .band (unitWork uk) u (.intConst (unitWork uk) (2 ^ b.width - 1))
  if sh == 0 then u else .binop .shl (unitWork uk) u (.intConst .int sh)

/-- The core store of a unit (`Elab.unitAssign`). -/
def unitPutE (dm : DataModel) (lv raw : Expr) (core : Ident) (uk : IntKind) (o sh : Nat) (b : BitF) : Expr :=
  let here := unitBits dm core uk sh b
  let keep : Int := 2 ^ dm.width (unitWork uk) - 1 - (2 ^ b.width - 1) * 2 ^ sh
  .vstore (.int uk) (Elab.unitLv dm uk o lv)
    (let val := if b.width == 8 * dm.sizeOf uk then here
      else .binop .bor (unitWork uk) (.binop .band (unitWork uk) raw (.intConst (unitWork uk) keep)) here
     if unitWork uk == uk then val else .cast (.int (unitWork uk)) (.int uk) val)

theorem QR.unitPut (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {uk : IntKind} (hu : UnitK uk) {o sh : Nat}
    (ho : dm.inRange (pdKind dm) (o : Int)) {b : BitF} (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : sh + b.width ≤ 8 * dm.sizeOf uk) {lv raw : Expr} {r RW : Mem → Except Err (SV × Mem × BFoot)}
    (hl : QL dm ctx env lv r) (hraw : QR dm ctx env raw (.int (unitWork uk)) RW)
    (hR : ∀ m, Small dm ctx m → ∀ v m' f, RW m = .ok (v, m', f) → 0 ≤ v.toInt ∧ v.toInt < 2 ^ dm.width uk)
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) :
    QR dm ctx env (unitPutE dm lv raw core uk o sh b) (.int uk) (Sem.unitPut dm σ uk o sh b ps r RW) := by
  obtain ⟨u1, u2, u3⟩ := hu.spec hs
  have uw := unitWork_work hs uk
  have hW : dm.width uk = 8 * dm.sizeOf uk := by simp [DataModel.width, u2]; rfl
  have h0 := QL.unit (σ := σ) (uk := uk) hs.sane hc ho hl
  -- the bits to store
  let R0 : Mem → Except UB Int := fun m => (readInt dm m .ullong ps).map (dm.convert b.kind)
  have hv0 : REv dm ctx env (bfScratch core b.kind) (.int b.kind) (fun m => (R0 m).map .int) := by
    refine (REv.cast hs.sane hc (REv.load_int (k := .ullong) hs.sane hc (LEv.var hsc))
      (.int .ullong) (k := b.kind)).mono fun m _ v hv => ?_
    simp only [R0] at hv
    cases h : readInt dm m .ullong ps with
    | error _ => simp [h, Except.map] at hv
    | ok z =>
      simp only [h, Except.map, Except.ok.injEq] at hv
      subst hv
      simp only [Except.bind, SV.toPtr_ptr, readSV_plain (show IntKind.isChar .ullong = false from rfl), h,
        Except.map, SV.convTo_int]
  have hr0 : ∀ m x, R0 m = .ok x → dm.inRange b.kind x := by
    intro m x h
    simp only [R0] at h
    cases h' : readInt dm m .ullong ps with
    | error _ => simp [h', Except.map] at h
    | ok z =>
      simp only [h', Except.map, Except.ok.injEq] at h
      subst h
      exact dm.convert_inRange _ _ (hs.sane.width _)
  have hsh : REv dm ctx env (unitBits dm core uk sh b) (.int (unitWork uk))
      fun m => (R0 m).map fun x => .int (bfBits b.width x * 2 ^ sh) :=
    REv.bitsShifted uw hs hc hv0 hr0 hw0 (by omega)
  -- they are a number below the size of the unit
  have hU : ∀ x : Int, 0 ≤ bfBits b.width x * 2 ^ sh ∧ (bfBits b.width x * 2 ^ sh).toNat < 2 ^ dm.width uk := by
    intro x
    have hpw : (0 : Int) < 2 ^ b.width := Int.pow_pos (by decide)
    have hps : (0 : Int) < 2 ^ sh := Int.pow_pos (by decide)
    have hb0 : 0 ≤ bfBits b.width x := Int.emod_nonneg _ (Int.ne_of_gt hpw)
    have hb1 : bfBits b.width x < 2 ^ b.width := Int.emod_lt_of_pos _ hpw
    have h1 : bfBits b.width x * 2 ^ sh < 2 ^ (b.width + sh) := by
      rw [Int.pow_add]; exact Int.mul_lt_mul_of_pos_right hb1 hps
    have h2 := ipow_le (a := b.width + sh) (b := dm.width uk) (by omega)
    have h3 := Int.mul_nonneg hb0 (Int.le_of_lt hps)
    refine ⟨h3, ?_⟩
    have : ((bfBits b.width x * 2 ^ sh).toNat : Int) < ((2 ^ dm.width uk : Nat) : Int) := by
      rw [Int.toNat_of_nonneg h3]; push_cast; omega
    exact_mod_cast this
  let W := dm.width (unitWork uk)
  have hWW : 2 ^ dm.width uk ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) u3
  let keep : Nat := 2 ^ W - 1 - (2 ^ b.width - 1) * 2 ^ sh
  -- the value that is stored, in the kind it is computed in
  let RV : Mem → Except Err (SV × Mem × BFoot) := fun m => do
    let (old, m2, _) ← unitOld dm uk b RW m
    let y ← lift (readInt dm m2 .ullong ps)
    pure (.int (unitNew W sh b.width old.toInt.toNat (bfBits b.width (dm.convert b.kind y) * 2 ^ sh).toNat : Nat), m2, {})
  have hval : QR dm ctx env (if b.width == 8 * dm.sizeOf uk then unitBits dm core uk sh b
      else .binop .bor (unitWork uk) (.binop .band (unitWork uk) raw (.intConst (unitWork uk)
        (2 ^ dm.width (unitWork uk) - 1 - (2 ^ b.width - 1) * 2 ^ sh))) (unitBits dm core uk sh b))
      (.int (unitWork uk)) RV := by
    by_cases hf : b.width = 8 * dm.sizeOf uk
    · simp only [beq_iff_eq, hf, ↓reduceIte]
      refine QR.ofREv hsh fun m _ v m' fp hv => ?_
      simp only [RV, unitOld, hf, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hv
      cases hy : readInt dm m .ullong ps with
      | error _ => simp [hy, lift, Except.mapError] at hv
      | ok y =>
        simp only [hy, lift, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, -⟩ := hv
        refine ⟨rfl, ?_⟩
        simp only [R0, hy, Except.map, unitNew, SV.toInt, Int.toNat_zero, Nat.zero_and, Nat.zero_or, hf]
        rw [Int.toNat_of_nonneg (hf ▸ (hU (dm.convert b.kind y)).1)]
    · have hf' : (b.width == 8 * dm.sizeOf uk) = false := by simpa using hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      have hle : (2 ^ b.width - 1) * 2 ^ sh ≤ 2 ^ W - 1 := by
        have h1 : (2 ^ b.width - 1) * 2 ^ sh = 2 ^ (b.width + sh) - 2 ^ sh := by
          rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
        have h2 : 2 ^ (b.width + sh) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 := Nat.two_pow_pos sh
        omega
      have ek : (2 : Int) ^ dm.width (unitWork uk) - 1 - (2 ^ b.width - 1) * 2 ^ sh = (keep : Nat) := by
        have h1 := Nat.one_le_two_pow (n := W)
        have h2 := Nat.one_le_two_pow (n := b.width)
        simp only [keep, W] at *
        push_cast [Int.ofNat_sub hle, Int.ofNat_sub h1, Int.ofNat_sub h2]
        rfl
      have hkl : keep < 2 ^ W := by have := Nat.two_pow_pos W; simp only [keep]; omega
      rw [ek]
      have hkr : dm.inRange (unitWork uk) (keep : Int) := inRange_work uw (Int.natCast_nonneg _) (by exact_mod_cast hkl)
      have h1 := QR.binop hs.sane hc (op := .band) (hraw.mono (r' := noF RW) fun m _ v m' fp hv => noF_ok hv)
        (QR.const hc hkr) (fun _ => rfl) uw.char uw.char
      have h2 := QR.binop hs.sane hc (op := .bor) h1 (QR.ofREv (R := fun m => do
        let x ← lift (R0 m)
        pure (.int (bfBits b.width x * 2 ^ sh), m, {})) hsh fun m _ v m' fp hv => by
          obtain ⟨x, hx, hv⟩ := qbind_ok.1 hv
          cases hv
          exact ⟨rfl, by rw [lift_ok hx]; rfl⟩) (fun _ => rfl) uw.char uw.char
      refine h2.mono fun m hm v m' fp hv => ?_
      simp only [RV, unitOld, hf, ↓reduceIte] at hv
      obtain ⟨⟨old, m2, f2⟩, h3, hv⟩ := qbind_ok.1 hv
      obtain ⟨y, h4, hv⟩ := qbind_ok.1 hv
      cases hv
      obtain ⟨h5, h6⟩ := hR m hm _ _ _ h3
      have eo : ((old.toInt.toNat : Nat) : Int) = old.toInt := Int.toNat_of_nonneg h5
      have ho2 : old.toInt.toNat < 2 ^ W := by
        have : ((old.toInt.toNat : Nat) : Int) < ((2 ^ W : Nat) : Int) := by
          rw [eo]; push_cast; have := ipow_le (a := dm.width uk) (b := W) u3; omega
        exact_mod_cast this
      obtain ⟨h7, h8⟩ := hU (dm.convert b.kind y)
      have ha := arith_band_u (dm := dm) uw ho2 hkl
      have hb := arith_bor_u (dm := dm) uw (a := old.toInt.toNat &&& keep) (Nat.lt_of_le_of_lt Nat.and_le_left ho2)
        (Nat.lt_of_lt_of_le h8 hWW)
      rw [eo] at ha
      rw [Int.toNat_of_nonneg h7] at hb
      exact ⟨_, qbin_of (v1 := .int ((old.toInt.toNat &&& keep : Nat) : Int)) (qbin_of (noF_of h3)
          (show _ = Except.ok (SV.int (keep : Int), m2, {}) from rfl) (by simp only [SV.toInt_int, ha, Except.map]) rfl)
        (qbind_ok.2 ⟨dm.convert b.kind y, by simp only [R0, lift_ok h4, Except.map]; rfl, rfl⟩)
        (by simp only [SV.toInt_int, hb, Except.map]; rfl) rfl⟩
  -- the store, in the kind of the unit
  have hRV : ∀ m, Small dm ctx m → ∀ v m' f, RV m = .ok (v, m', f) →
      ∃ n : Nat, v = .int n ∧ n < 2 ^ dm.width uk := by
    intro m hm v m' f hv
    by_cases hf : b.width = 8 * dm.sizeOf uk <;> simp only [RV, unitOld, hf, ↓reduceIte] at hv <;>
      obtain ⟨⟨old, m2, f2⟩, h3, hv⟩ := qbind_ok.1 hv <;> obtain ⟨y, h4, hv⟩ := qbind_ok.1 hv <;> cases hv
    · cases h3
      exact ⟨_, rfl, unitNew_lt (Nat.two_pow_pos _) (hf ▸ (hU _).2)⟩
    · refine ⟨_, rfl, unitNew_lt ?_ (hU _).2⟩
      obtain ⟨h5, h6⟩ := hR m hm _ _ _ h3
      have : ((old.toInt.toNat : Nat) : Int) < ((2 ^ dm.width uk : Nat) : Int) := by
        rw [Int.toNat_of_nonneg h5]; push_cast; exact h6
      exact_mod_cast this
  have hcv : ∀ n : Nat, n < 2 ^ dm.width uk → dm.convert uk (n : Int) = n := fun n hn => by
    have h1 : ((n : Int)) % ((2 ^ dm.width uk : Nat) : Int) = n := by rw [← Int.natCast_emod, Nat.mod_eq_of_lt hn]
    push_cast at h1
    simp only [DataModel.convert, u1, u2, Bool.false_eq_true, ↓reduceIte]
    simpa using h1
  have hval' : QR dm ctx env
      (let val := if b.width == 8 * dm.sizeOf uk then unitBits dm core uk sh b
        else .binop .bor (unitWork uk) (.binop .band (unitWork uk) raw (.intConst (unitWork uk)
          (2 ^ dm.width (unitWork uk) - 1 - (2 ^ b.width - 1) * 2 ^ sh))) (unitBits dm core uk sh b)
       if unitWork uk == uk then val else .cast (.int (unitWork uk)) (.int uk) val) (.int uk) RV := by
    by_cases hk : unitWork uk = uk
    · simp only [hk, beq_self_eq_true, ↓reduceIte] at hval ⊢
      exact hval
    · have hk' : (unitWork uk == uk) = false := by simpa using hk
      simp only [hk', Bool.false_eq_true, ↓reduceIte]
      refine (hval.cast hs.sane hc (.int (unitWork uk))).mono fun m hm v m' fp hv => ⟨fp, ?_⟩
      obtain ⟨n, rfl, hn⟩ := hRV m hm _ _ _ hv
      refine qmap_of (qnumFor_int ⟨_, rfl⟩ hv) ?_
      simp only [SV.conv, SV.toInt_int, hcv n hn]
  refine (QR.vstore (σ := σ) hs.sane hc hdv (h0.mono (r' := noF (qmap r (unitAddr dm σ uk o)))
    fun m _ v m' fp hv => noF_ok hv) hval').mono fun m hm v m' fp hv => ?_
  unfold Sem.unitPut at hv
  simp only [uwork_eq] at hv
  obtain ⟨⟨p, m1, f1⟩, h1, hv⟩ := qbind_ok.1 hv
  obtain ⟨q, h2, hv⟩ := qbind_ok.1 hv
  dsimp only at hv
  split at hv
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
  obtain ⟨⟨old, m2, f2⟩, h3, hv⟩ := qbind_ok.1 hv
  obtain ⟨y, h4, hv⟩ := qbind_ok.1 hv
  obtain ⟨m3, h5, hv⟩ := qbind_ok.1 hv
  cases hv
  obtain ⟨_, -, hsm, -⟩ := hl m hm _ _ _ h1
  have h6 : RV m1 = .ok (.int (unitNew W sh b.width old.toInt.toNat (bfBits b.width (dm.convert b.kind y) * 2 ^ sh).toNat : Nat), m2, {}) := by
    simp only [RV, h3, bind, Except.bind, h4, pure, Except.pure]
  obtain ⟨n, hn, hlt⟩ := hRV m1 hsm _ _ _ h6
  cases hn
  refine qstore_of (p := q) (f1 := {}) (f2 := {}) (noF_of (qmap_of h1 (lift_ok h2))) h6 ?_ (by simp [qchk, BFoot.clash, meets])
  simp only [vasgn, SV.num, SV.conv, SV.toInt_int, hcv _ hlt, bind, Except.bind, pure, Except.pure]
  rw [show vput dm σ uk m2 q.toPtr (.int (unitNew W sh b.width old.toInt.toNat
    (bfBits b.width (dm.convert b.kind y) * 2 ^ sh).toNat : Nat)) = _ from lift_ok h5]

/-! ### Assignments -/

theorem REv.unitBits (hs : PSane dm) (hc : ctx.dm = dm) {uk : IntKind} {sh : Nat} {b : BitF} (hw0 : 0 < b.width)
    (hsw : sh + b.width ≤ dm.width (unitWork uk)) {core : Ident} {ps : Pointer}
    (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) :
    REv dm ctx env (Sem.unitBits dm core uk sh b) (.int (unitWork uk))
      fun m => ((readInt dm m .ullong ps).map (dm.convert b.kind)).map fun x => .int (bfBits b.width x * 2 ^ sh) := by
  have uw := unitWork_work hs uk
  let R0 : Mem → Except UB Int := fun m => (readInt dm m .ullong ps).map (dm.convert b.kind)
  have hv0 : REv dm ctx env (bfScratch core b.kind) (.int b.kind) (fun m => (R0 m).map .int) := by
    refine (REv.cast hs.sane hc (REv.load_int (k := .ullong) hs.sane hc (LEv.var hsc))
      (.int .ullong) (k := b.kind)).mono fun m _ v hv => ?_
    simp only [R0] at hv
    cases h : readInt dm m .ullong ps with
    | error _ => simp [h, Except.map] at hv
    | ok z =>
      simp only [h, Except.map, Except.ok.injEq] at hv
      subst hv
      simp only [Except.bind, SV.toPtr_ptr, readSV_plain (show IntKind.isChar .ullong = false from rfl), h,
        Except.map, SV.convTo_int]
  have hr0 : ∀ m x, R0 m = .ok x → dm.inRange b.kind x := by
    intro m x h
    simp only [R0] at h
    cases h' : readInt dm m .ullong ps with
    | error _ => simp [h', Except.map] at h
    | ok z =>
      simp only [h', Except.map, Except.ok.injEq] at h
      subst h
      exact dm.convert_inRange _ _ (hs.sane.width _)
  exact REv.bitsShifted uw hs hc hv0 hr0 hw0 hsw

/-- The store of a value in a volatile bit-field, then the value `last` of the expression. -/
def unitThen (dm : DataModel) (lv raw : Expr) (core : Ident) (uk : IntKind) (o sh : Nat) (b : BitF) (ve last : Expr) : Expr :=
  .comma (stashExpr core b.kind ve) (.comma (unitPutE dm lv raw core uk o sh b) last)

theorem QR.unitThen (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {uk : IntKind} (hu : UnitK uk) {o sh : Nat}
    (ho : dm.inRange (pdKind dm) (o : Int)) {b : BitF} (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : sh + b.width ≤ 8 * dm.sizeOf uk) {lv raw last : Expr} {t : CType} {r RW L : Mem → Except Err (SV × Mem × BFoot)}
    (hl : QL dm ctx env lv r) (hraw : QR dm ctx env raw (.int (unitWork uk)) RW)
    (hR : ∀ m, Small dm ctx m → ∀ v m' f, RW m = .ok (v, m', f) → 0 ≤ v.toInt ∧ v.toInt < 2 ^ dm.width uk)
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    {ve : Expr} {R : Mem → Except Err (SV × Mem × BFoot)}
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt))))
    (hlast : QR dm ctx env last t L) :
    QR dm ctx env (Sem.unitThen dm lv raw core uk o sh b ve last) t (fun m => do
      let (v, m1, _) ← R m
      let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
      let (_, m3, f) ← Sem.unitPut dm σ uk o sh b ps r RW m2
      let (w, m4, _) ← L m3
      pure (w, m4, f)) := by
  have hput := QR.unitPut (σ := σ) hs hc hdv hu ho hw0 hwk hsw hl hraw hR hsc
  have key := QR.stash hs hc hsc hv (F := fun _ _ m => do
    let (_, m1, f1) ← Sem.unitPut dm σ uk o sh b ps r RW m
    qseq f1 L m1) (fun _ _ => QR.comma hput.qd hlast)
  refine key.mono fun m _ v m' fp h => ?_
  obtain ⟨⟨v1, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v2, m3, f3⟩, h3, h⟩ := qbind_ok.1 h
  obtain ⟨⟨w, m4, f4⟩, h4, h⟩ := qbind_ok.1 h
  cases h
  exact ⟨_, qbind_ok.2 ⟨_, qmap_of h1 rfl, qbind_ok.2 ⟨m2, h2, qbind_ok.2 ⟨_, h3, qbind_ok.2 ⟨_, h4, rfl⟩⟩⟩⟩⟩

/-- The value of the bit-field after the store (`unitVal`). -/
theorem QR.unitVal (hs : PSane dm) (hc : ctx.dm = dm) {uk : IntKind} {b : BitF} (hw0 : 0 < b.width)
    (hwk : b.width ≤ dm.width b.kind) (hsw : b.width ≤ dm.width (unitWork uk))
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps) :
    QR dm ctx env (Elab.bitValue dm (unitWork uk) (unitBits dm core uk 0 b) b.width b.kind)
      (.int (bitKind dm b.kind b.width)) (Sem.unitVal dm b ps) := by
  have uw := unitWork_work hs uk
  obtain ⟨us, ub, uc, uW⟩ := workS_unitWork (dm := dm) uk
  have hp : (0 : Int) < 2 ^ b.width := Int.pow_pos (by decide)
  refine QR.ofREv (REv.bitValue uw us ub uc uW hs hc
    (R := fun m => ((readInt dm m .ullong ps).map (dm.convert b.kind)).map (bfBits b.width))
    ((REv.unitBits (sh := 0) hs hc hw0 (by omega) hsc).mono fun m _ v hv => ?_) (fun m u hu => ?_) hw0 hwk (by omega))
    fun m _ v m' fp hv => ?_
  · cases hy : readInt dm m .ullong ps with
    | error _ => simp [hy, Except.map] at hv
    | ok y => simpa [hy, Except.map] using hv
  · cases hy : readInt dm m .ullong ps with
    | error _ => simp [hy, Except.map] at hu
    | ok y =>
      simp only [hy, Except.map, Except.ok.injEq] at hu
      subst hu
      exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  · obtain ⟨y, hy, hv⟩ := qbind_ok.1 hv
    cases hv
    exact ⟨rfl, by simp only [lift_ok hy, Except.map]⟩

theorem QR.unitStore (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {uk : IntKind} (hu : UnitK uk) {o sh : Nat}
    (ho : dm.inRange (pdKind dm) (o : Int)) {b : BitF} (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : sh + b.width ≤ 8 * dm.sizeOf uk) {lv raw : Expr} {r RW : Mem → Except Err (SV × Mem × BFoot)}
    (hl : QL dm ctx env lv r) (hraw : QR dm ctx env raw (.int (unitWork uk)) RW)
    (hR : ∀ m, Small dm ctx m → ∀ v m' f, RW m = .ok (v, m', f) → 0 ≤ v.toInt ∧ v.toInt < 2 ^ dm.width uk)
    {core : Ident} {ps : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    {ve : Expr} {R : Mem → Except Err (SV × Mem × BFoot)}
    (hv : QN dm ctx env ve b.kind (qmap R fun _ w => .ok (.int (dm.convert b.kind w.toInt)))) :
    QR dm ctx env (Sem.unitThen dm lv raw core uk o sh b ve
        (Elab.bitValue dm (unitWork uk) (unitBits dm core uk 0 b) b.width b.kind)) (.int (bitKind dm b.kind b.width))
      (Sem.unitStore dm σ uk o sh b ps r RW R) := by
  obtain ⟨u1, u2, u3⟩ := hu.spec hs
  have hW : dm.width uk = 8 * dm.sizeOf uk := by simp [DataModel.width, u2]; rfl
  exact QR.unitThen hs hc hdv hu ho hw0 hwk hsw hl hraw hR hsc hv (QR.unitVal (uk := uk) hs hc hw0 hwk (by omega) hsc)

/-- The bit-field in the unit that is kept in the object `cu`. -/
def unitCur (dm : DataModel) (cu : Ident) (uk : IntKind) (sh : Nat) (b : BitF) : Expr :=
  Elab.bitValue dm (unitWork uk) (Elab.unitField dm uk (stashedEV cu (unitWork uk)).e sh b.width) b.width b.kind

def unitUpdE (dm : DataModel) (lv : Expr) (core cu : Ident) (uk : IntKind) (o sh : Nat) (b : BitF) (post : Bool)
    (ve : Expr) : Expr :=
  .comma (stashExpr cu (unitWork uk) (Elab.unitLoad dm uk o lv))
    (unitThen dm lv (stashedEV cu (unitWork uk)).e core uk o sh b ve
      (if post then unitCur dm cu uk sh b else Elab.bitValue dm (unitWork uk) (unitBits dm core uk 0 b) b.width b.kind))

theorem QR.unitUpd (hs : PSane dm) (hc : ctx.dm = dm) (hdv : DevOk σ.pf ctx.platform) {uk : IntKind} (hu : UnitK uk) {o sh : Nat}
    (ho : dm.inRange (pdKind dm) (o : Int)) {b : BitF} (hw0 : 0 < b.width) (hwk : b.width ≤ dm.width b.kind)
    (hsw : sh + b.width ≤ 8 * dm.sizeOf uk) {lv : Expr} {r : Mem → Except Err (SV × Mem × BFoot)}
    (hl : QL dm ctx env lv r)
    {core cu : Ident} {ps pu : Pointer} (hsc : (env.lookup core <|> ctx.globals.lookup core) = some ps)
    (hcu : (env.lookup cu <|> ctx.globals.lookup cu) = some pu) {post : Bool}
    {ve : Expr} {new : (Mem → Except Err (SV × Mem × BFoot)) → Mem → Except Err (SV × Mem × BFoot)}
    (hv : ∀ cur, QR dm ctx env (unitCur dm cu uk sh b) (.int (bitKind dm b.kind b.width)) cur →
      (∀ m v m' f, cur m = .ok (v, m', f) → m' = m ∧ ∃ x, v = .int x) →
      QN dm ctx env ve b.kind (qmap (new cur) fun _ w => .ok (.int (dm.convert b.kind w.toInt)))) :
    QR dm ctx env (unitUpdE dm lv core cu uk o sh b post ve) (.int (bitKind dm b.kind b.width))
      (Sem.unitUpd dm σ uk o sh b ps pu post new r) := by
  obtain ⟨u1, u2, u3⟩ := hu.spec hs
  have uw := unitWork_work hs uk
  have hW : dm.width uk = 8 * dm.sizeOf uk := by simp [DataModel.width, u2]; rfl
  obtain ⟨hg, hgr⟩ := QR.unitLoad (σ := σ) hs hc hdv hu ho hl
  have h64 : dm.width (unitWork uk) ≤ dm.width .ullong := by
    rw [show dm.width .ullong = 8 * dm.sizeofLongLong from rfl, hs.i64]; exact uw.le
  -- the unit is kept as it was read
  have hkeep : ∀ u : Int, 0 ≤ u → u < 2 ^ dm.width uk →
      dm.convert (unitWork uk) (dm.convert .ullong u) = u := fun u h0 h1 => by
    have h2 := ipow_le (a := dm.width uk) (b := dm.width (unitWork uk)) u3
    have h3 := ipow_le (a := dm.width (unitWork uk)) (b := dm.width .ullong) h64
    have w64 : WorkK dm .ullong := unitWork_work hs .ullong
    rw [dm.convert_of_inRange .ullong u (hs.sane.width _) (inRange_work w64 h0 (by omega)),
      dm.convert_of_inRange _ u (hs.sane.width _) (inRange_work uw h0 (by omega))]
  let raw : SV → Mem → Except Err (SV × Mem × BFoot) := fun u => qstashed dm pu (unitWork uk) u {}
  let cur : SV → Mem → Except Err (SV × Mem × BFoot) := fun u =>
    qmap (raw u) fun _ w => .ok (.int (bfValue dm b.kind b.width (w.toInt / 2 ^ sh % 2 ^ b.width)))
  let F : SV → BFoot → Mem → Except Err (SV × Mem × BFoot) := fun u _ m => do
    if 0 ≤ u.toInt ∧ u.toInt < 2 ^ dm.width uk then
      let (v, m1, _) ← new (cur u) m
      let m2 ← lift (writeInt dm m1 .ullong ps (dm.convert .ullong (dm.convert b.kind v.toInt)))
      let (_, m3, f) ← Sem.unitPut dm σ uk o sh b ps r (raw u) m2
      let (w, m4, _) ← (if post then cur u else Sem.unitVal dm b ps) m3
      pure (w, m4, f)
    else throw .clobbered
  have hF : ∀ u fr, QR dm ctx env (Sem.unitThen dm lv (stashedEV cu (unitWork uk)).e core uk o sh b ve
      (if post then unitCur dm cu uk sh b else Elab.bitValue dm (unitWork uk) (unitBits dm core uk 0 b) b.width b.kind))
      (.int (bitKind dm b.kind b.width)) (F u fr) := by
    intro u fr
    by_cases hr : 0 ≤ u.toInt ∧ u.toInt < 2 ^ dm.width uk
    rotate_left
    · intro m hm v m' f h
      simp [F, hr, throw, throwThe, MonadExceptOf.throw] at h
    have hraw : QR dm ctx env (stashedEV cu (unitWork uk)).e (.int (unitWork uk)) (raw u) := QR.stashed hs.sane hc hcu _ u {}
    have hrv : ∀ m v m' f, raw u m = .ok (v, m', f) → m' = m ∧ v = .int u.toInt := by
      intro m v m' f h
      refine ⟨qstashed_mem h, ?_⟩
      simp only [raw, qstashed] at h
      obtain ⟨z, -, h⟩ := qbind_ok.1 h
      split at h
      · cases h; rw [hkeep _ hr.1 hr.2]
      · cases h
    have h2 := ipow_le (a := dm.width uk) (b := dm.width (unitWork uk)) u3
    have hcur : QR dm ctx env (unitCur dm cu uk sh b) (.int (bitKind dm b.kind b.width)) (cur u) :=
      QR.unitValue hs hc hraw (fun m _ v m' f h => by obtain ⟨-, rfl⟩ := hrv m v m' f h; exact ⟨hr.1, by simp only [SV.toInt_int]; omega⟩)
        hw0 hwk (by omega)
    have hlast : QR dm ctx env (if post then unitCur dm cu uk sh b
        else Elab.bitValue dm (unitWork uk) (unitBits dm core uk 0 b) b.width b.kind) (.int (bitKind dm b.kind b.width))
        (if post then cur u else Sem.unitVal dm b ps) := by
      cases post with
      | true => exact hcur
      | false => exact QR.unitVal (uk := uk) hs hc hw0 hwk (by omega) hsc
    refine (QR.unitThen (σ := σ) (r := r) hs hc hdv hu ho hw0 hwk hsw hl hraw
      (fun m _ v m' f h => by obtain ⟨-, rfl⟩ := hrv m v m' f h; exact hr) hsc
      (hv (cur u) hcur fun m v m' f h => by
        obtain ⟨w, h1, h2⟩ := qmap_ok h
        cases h2
        exact ⟨(hrv _ _ _ _ h1).1, _, rfl⟩) hlast).mono fun m _ v m' fp h => ⟨fp, ?_⟩
    simpa only [F, hr, and_self, ↓reduceIte] using h
  refine (QR.stash hs hc hcu hg.toQN hF).mono fun m hm v m' fp h => ?_
  unfold Sem.unitUpd at h
  simp only [uwork_eq] at h
  obtain ⟨⟨u, m1, f1⟩, h1, h⟩ := qbind_ok.1 h
  obtain ⟨m2, h2, h⟩ := qbind_ok.1 h
  obtain ⟨⟨v3, m3, f3⟩, h3, h⟩ := qbind_ok.1 h
  have hr := hgr m hm _ _ _ h1
  obtain ⟨n, hn, hnt⟩ : ∃ n, u.num = .ok n ∧ n = u := by
    unfold unitGet at h1
    obtain ⟨⟨p, m5, f5⟩, h5, h1⟩ := qbind_ok.1 h1
    obtain ⟨q, h6, h1⟩ := qbind_ok.1 h1
    obtain ⟨⟨x, m6⟩, h7, h1⟩ := qbind_ok.1 h1
    cases h1; exact ⟨_, rfl, rfl⟩
  subst hnt
  have hF2 : ∀ f, ∃ fp, F n f m2 = .ok (v, m', fp) := fun f => by
    unfold Sem.unitStore at h3
    obtain ⟨⟨v5, m5, f5⟩, h5, h3⟩ := qbind_ok.1 h3
    obtain ⟨m6, h6, h3⟩ := qbind_ok.1 h3
    obtain ⟨⟨v7, m7, f7⟩, h7, h3⟩ := qbind_ok.1 h3
    obtain ⟨⟨v8, m8, f8⟩, h8, h3⟩ := qbind_ok.1 h3
    cases h3
    obtain rfl : m3 = m7 := by
      unfold Sem.unitVal at h8
      obtain ⟨y, -, h8⟩ := qbind_ok.1 h8
      cases h8; rfl
    simp only [F, hr, and_self, ↓reduceIte]
    cases post with
    | false =>
      obtain ⟨⟨w, m4, f4⟩, h4, h⟩ := qbind_ok.1 h
      cases h; cases h4
      exact ⟨_, qbind_ok.2 ⟨_, h5, qbind_ok.2 ⟨_, h6, qbind_ok.2 ⟨_, h7, qbind_ok.2 ⟨_, h8, rfl⟩⟩⟩⟩⟩
    | true =>
      obtain ⟨⟨w, m4, f4⟩, h4, h⟩ := qbind_ok.1 h
      cases h
      exact ⟨_, qbind_ok.2 ⟨_, h5, qbind_ok.2 ⟨_, h6, qbind_ok.2 ⟨_, h7, qbind_ok.2 ⟨_, h4, rfl⟩⟩⟩⟩⟩
  obtain ⟨fp, hfp⟩ := hF2 f1
  exact ⟨fp, qbind_ok.2 ⟨_, qnum_of h1 hn, qbind_ok.2 ⟨m2, h2, hfp⟩⟩⟩

end safecc.Front.Sem
