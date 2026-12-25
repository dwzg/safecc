-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPtr
import safecc.Front.Sem.BitField

/-!
# The elaborator on bit-fields

The core program has no bit-fields: the elaborator keeps the bit-fields
that follow each other in an array of `unsigned char` of the structure
(`Elab.BitField`), reads one by loading its bytes and taking its bits
out of them (`Elab.bitLoad`, `Elab.bitValue`), and stores one by storing
its bytes with the new bits in them (`Elab.bitStores`). Here: these core
expressions compute what the surface semantics of bit-fields says
(`safecc.Front.Sem.BitField`).
-/
namespace safecc.Front.Sem
open safecc.C safecc.C.Interp safecc.Front.Elab
variable {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-! ## The kinds bit-fields are put together in -/

/-- What is used of the kind in which the elaborator puts the bytes of a
bit-field together (`Elab.bitWork`): an unsigned one that the integer
promotions keep, of whole bytes and at most 64 bits. -/
structure WorkK (dm : DataModel) (wk : IntKind) : Prop where
  uns : dm.isSigned wk = false
  nb : wk ≠ .bool
  char : wk.isChar = false
  eight : ∃ n, dm.width wk = 8 * n
  le : dm.width wk ≤ 64

/-- The signed kind of the width of `wk`, through which the elaborator
extends the sign of a bit-field (`Elab.bitValue`). -/
def workS (wk : IntKind) : IntKind := if wk == .uint then .int else .llong

theorem width_uint : dm.width .uint = 8 * dm.sizeofInt := rfl

theorem width_int_uint : dm.width .int = dm.width .uint := rfl

/-- The kind of the bytes of a bit-field that 64 bits have room for
(`Elab.bitWork`): it has room for them. -/
theorem bitWork_work (hs : PSane dm) {bit w : Nat} (h : bit % 8 + w ≤ dm.width .ullong) :
    WorkK dm (bitWork dm bit w) ∧ bit % 8 + w ≤ dm.width (bitWork dm bit w) := by
  unfold bitWork
  split
  · rename_i hu
    exact ⟨⟨rfl, by simp, rfl, ⟨_, rfl⟩, hs.wide _⟩, hu⟩
  · exact ⟨⟨rfl, by simp, rfl, ⟨_, rfl⟩, hs.wide _⟩, h⟩

theorem workS_bitWork (bit w : Nat) :
    dm.isSigned (workS (bitWork dm bit w)) = true ∧ workS (bitWork dm bit w) ≠ .bool ∧
      (workS (bitWork dm bit w)).isChar = false ∧
      dm.width (workS (bitWork dm bit w)) = dm.width (bitWork dm bit w) := by
  unfold bitWork
  split <;> exact ⟨rfl, by simp [workS], rfl, rfl⟩

/-- A number below 64 is one of `int`: those by which the bits of a
bit-field are shifted. -/
theorem inRange_int_64 (hs : PSane dm) {x : Nat} (h : x < 64) : dm.inRange .int (x : Int) := by
  have hw : dm.width .int = 32 := by rw [width_int_uint, width_uint, hs.i32]
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    ↓reduceIte, hw]
  have : (2 : Int) ^ (32 - 1) = 2147483648 := rfl
  omega

/-! ## Unsigned arithmetic -/

theorem arith_bor_u {wk : IntKind} (uw : WorkK dm wk) {a b : Nat} (ha : a < 2 ^ dm.width wk) (hb : b < 2 ^ dm.width wk) :
    dm.arith .bor wk a b = .ok ((a ||| b : Nat) : Int) := by
  simp [DataModel.arith, DataModel.ofBits, DataModel.toBits, uw.uns,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem arith_band_u {wk : IntKind} (uw : WorkK dm wk) {a b : Nat} (ha : a < 2 ^ dm.width wk) (hb : b < 2 ^ dm.width wk) :
    dm.arith .band wk a b = .ok ((a &&& b : Nat) : Int) := by
  simp [DataModel.arith, DataModel.ofBits, DataModel.toBits, uw.uns,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem arith_bxor_u {wk : IntKind} (uw : WorkK dm wk) {a b : Nat} (ha : a < 2 ^ dm.width wk) (hb : b < 2 ^ dm.width wk) :
    dm.arith .bxor wk a b = .ok ((a ^^^ b : Nat) : Int) := by
  simp [DataModel.arith, DataModel.ofBits, DataModel.toBits, uw.uns,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem arith_shr_u {wk : IntKind} (uw : WorkK dm wk) {a : Int} {b : Nat} (hb : b < dm.width wk) :
    dm.arith .shr wk a b = .ok (a / 2 ^ b) := by
  simp [DataModel.arith, uw.uns]; omega

theorem arith_shl_u {wk : IntKind} (uw : WorkK dm wk) {a : Nat} {b : Nat} (hb : b < dm.width wk) (h : a * 2 ^ b < 2 ^ dm.width wk) :
    dm.arith .shl wk a b = .ok (a * 2 ^ b : Nat) := by
  have h1 : ¬ ((b : Int) < 0 ∨ (dm.width wk : Int) ≤ b) := by omega
  simp only [DataModel.arith, h1, ite_false, uw.uns, uw.nb, Bool.false_eq_true, DataModel.convert]
  have e : ((a * 2 ^ b : Nat) : Int) % ((2 ^ dm.width wk : Nat) : Int) = (a * 2 ^ b : Nat) := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt h]
  push_cast at e
  simpa using e

theorem bmod_eq {u v : Nat} (hu : u < 2 ^ (v + 1)) :
    Int.bmod u (2 ^ (v + 1)) = if u < 2 ^ v then (u : Int) else u - 2 ^ (v + 1) := by
  have hp : (2:Nat) ^ (v + 1) = 2 * 2 ^ v := by rw [Nat.pow_succ]; omega
  unfold Int.bmod
  have hm : (u : Int) % ((2 ^ (v + 1) : Nat) : Int) = u := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hu]
  have hh : (((2 ^ (v + 1) : Nat) : Int) + 1) / 2 = ((2 ^ v : Nat) : Int) := by rw [hp]; omega
  simp only [hm, hh]
  have e2 : ((2:Int) ^ (v + 1)) = ((2 ^ (v + 1) : Nat) : Int) := by simp
  rw [e2]
  by_cases h : u < 2 ^ v
  · have : (u : Int) < ((2 ^ v : Nat) : Int) := by exact_mod_cast h
    simp only [this, h, ↓reduceIte]
  · have : ¬ (u : Int) < ((2 ^ v : Nat) : Int) := by exact_mod_cast h
    simp only [this, h, ↓reduceIte]

theorem xor_top {u v : Nat} (hu : u < 2 ^ (v + 1)) :
    ((u ^^^ 2 ^ v : Nat) : Int) - 2 ^ v = Int.bmod u (2 ^ (v + 1)) := by
  have hp : (2:Nat) ^ (v + 1) = 2 * 2 ^ v := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ v := Nat.two_pow_pos v
  have hmod : (u ^^^ 2 ^ v) % 2 ^ v = u % 2 ^ v := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have hdiv : (u ^^^ 2 ^ v) / 2 ^ v = (u / 2 ^ v) ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self hpos]
  have hx := Nat.div_add_mod (u ^^^ 2 ^ v) (2 ^ v)
  have hu' := Nat.div_add_mod u (2 ^ v)
  rw [hmod, hdiv] at hx
  rw [bmod_eq hu]
  have hlt : u / 2 ^ v < 2 := by
    apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; omega
  have hml := Nat.mod_lt u hpos
  have e1 : ((2:Int) ^ v) = ((2 ^ v : Nat) : Int) := by simp
  have e2 : ((2:Int) ^ (v + 1)) = ((2 ^ (v + 1) : Nat) : Int) := by simp
  rw [e1, e2]
  by_cases h : u < 2 ^ v
  · have h0 : u / 2 ^ v = 0 := Nat.div_eq_of_lt h
    rw [h0] at hx hu'
    simp only [Nat.zero_xor, Nat.mul_one] at hx
    simp only [h, ite_true]
    generalize 2 ^ v = P at *
    omega
  · have h1 : u / 2 ^ v = 1 := by
      have := (Nat.le_div_iff_mul_le hpos).2 (by omega : 1 * 2 ^ v ≤ u)
      omega
    rw [h1] at hx hu'
    simp only [Nat.xor_self, Nat.mul_zero, Nat.zero_add] at hx
    simp only [h, ite_false]
    rw [hp] at hu ⊢
    generalize 2 ^ v = P at *
    omega

/-! ## Reading the bytes -/

theorem bitBytes_snoc (byte : Nat → Expr) (bit w : Nat) (vol : Bool) {l : List Nat} (hl : l ≠ [])
    (j : Nat) :
    bitBytes dm byte bit w vol (l ++ [j]) =
      .binop .bor (bitWork dm bit w) (bitBytes dm byte bit w vol l)
        (let lv := byte (bit / 8 + j)
         let b : Expr := .cast (.int .uchar) (.int (bitWork dm bit w))
           (if vol then .vload .uchar lv else .load (.int .uchar) lv)
         if j == 0 then b else .binop .shl (bitWork dm bit w) b (.intConst .int (8 * j))) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons i rest => simp [bitBytes, List.foldl_append]

/-- An `unsigned char` is from 0 to 255. -/
theorem uchar_range {x : Int} (h : dm.inRange .uchar x) : 0 ≤ x ∧ x < 256 := by
  simp [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    DataModel.width, DataModel.sizeOf, DataModel.charBit] at h
  omega

theorem bfRaw_range (hs : Sane dm) {m : Mem} {q : Pointer} {bit : Nat} :
    ∀ {n : Nat} {x : Int}, bfRaw dm m q bit n = .ok x → 0 ≤ x ∧ x < 2 ^ (8 * n)
  | 0, x, h => by simp [bfRaw, pure, Except.pure] at h; subst h; simp
  | n + 1, x, h => by
    simp only [bfRaw] at h
    obtain ⟨a, ha, h⟩ := mbind_ok.1 h
    obtain ⟨p, -, h⟩ := mbind_ok.1 h
    obtain ⟨b, hb, h⟩ := mbind_ok.1 h
    cases h
    obtain ⟨h1, h2⟩ := bfRaw_range hs ha
    obtain ⟨h3, h4⟩ := uchar_range (readInt_inRange hs hb)
    have e : (2 : Int) ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
      rw [show 8 * (n + 1) = 8 * n + 8 by omega, Int.pow_add]; rfl
    rw [e]
    have hp : (0 : Int) < 2 ^ (8 * n) := Int.pow_pos (by decide)
    constructor
    · exact Int.add_nonneg h1 (Int.mul_nonneg h3 (Int.le_of_lt hp))
    · have : b * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hp)
      omega

/-- The byte `j` of the bytes the lvalue `lv` designates, read as an `unsigned char`. -/
theorem REv.byte (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {j : Nat} (hj : (j : Int) ≤ dm.maxValue (pdKind dm)) (k : IntKind)
    (hk : k.isChar = false := by nchar) :
    REv dm ctx env (.cast (.int .uchar) (.int k) (.load (.int .uchar) (elemLv dm (.int .uchar) lv j)))
      (.int k) (fun m => (r m).bind fun v => (m.ptrAdd v.toPtr j 1).bind fun p =>
        (readInt dm m .uchar p).map fun b => .int (dm.convert k b)) := by
  let σ0 : PEnv := { ids := fun _ => none }
  have hsz : sizeAlign ctx.dm ctx.tenv (.int .uchar) = some (szOf dm σ0.tags (.int .uchar), 1) := by
    rw [hc]; rfl
  have hmin : dm.minValue (ptrdiffKind dm) ≤ 0 := by
    unfold DataModel.minValue
    split
    · exact Int.neg_nonpos_of_nonneg (Int.pow_nonneg (by decide))
    · exact Int.le_refl 0
  have h1 := REv.cast hs.sane hc (REv.load_int (k := .uchar) hs.sane hc (LEv.deref (REv.ptrAdd (q := {}) (k := ptrdiffKind dm) hsz (REv.decay h)
    (REv.const hc ⟨Int.le_trans hmin (Int.natCast_nonneg j), hj⟩)))) (.int .uchar) (k := k)
  refine h1.mono fun m _ v hv => ?_
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨p, hp, hv⟩ := bind_ok.1 hv
  cases hb : readInt dm m .uchar p with
  | error _ => simp [hb, Except.map] at hv
  | ok b =>
    simp only [hb, Except.map, Except.ok.injEq] at hv
    subst hv
    have hsz1 : szOf dm σ0.tags (.int .uchar) = 1 := rfl
    obtain ⟨u, hu, hn, -⟩ := readSV_num hb
    have hj' : numR (fun _ => .ok (.int (j : Int))) m = .ok (.int j) := rfl
    simp only [hw, Except.bind, hj', padd, hsz1, hp, SV.toInt_int, SV.toPtr_ptr, Functor.map, Except.map, hu,
      SV.convTo_ofNum hk hn]

theorem ipow_le {a b : Nat} (h : a ≤ b) : (2:Int)^a ≤ 2^b := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact_mod_cast this

theorem ipow_lt {a b : Nat} (h : a < b) : (2:Int)^a < 2^b := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  exact_mod_cast this

/-- Byte `j` of the bit-field's bytes at its place in the unsigned
number they make up (`bitBytes`). -/
theorem REv.part {wk : IntKind} (uw : WorkK dm wk) (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit j : Nat} (hj : ((bit / 8 + j : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    (hw : 8 * j + 8 ≤ dm.width wk) :
    REv dm ctx env
      (let lv := elemLv dm (.int .uchar) lv (bit / 8 + j)
       let b : Expr := .cast (.int .uchar) (.int wk)
         (if false then .vload .uchar lv else .load (.int .uchar) lv)
       if j == 0 then b else .binop .shl wk b (.intConst .int (8 * j)))
      (.int wk) (fun m => (r m).bind fun v => (m.ptrAdd v.toPtr ((bit / 8 + j : Nat) : Int) 1).bind fun p =>
        (readInt dm m .uchar p).map fun b => .int (b * 2 ^ (8 * j))) := by
  have hb := REv.byte hs hc h hj wk uw.char
  have hW : (256 : Int) * 2 ^ (8 * j) ≤ 2 ^ dm.width wk := by
    have := ipow_le hw
    rw [Int.pow_add] at this
    have e : (2 : Int) ^ 8 = 256 := rfl
    rw [Int.mul_comm]; rwa [e] at this
  have hp : (0 : Int) < 2 ^ (8 * j) := Int.pow_pos (by decide)
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : j = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Int.pow_zero, Int.mul_one] at *
    refine hb.mono fun m _ v hv => ?_
    obtain ⟨w, hw', hv⟩ := bind_ok.1 hv
    obtain ⟨p, hp', hv⟩ := bind_ok.1 hv
    cases hx : readInt dm m .uchar p with
    | error _ => simp [hx, Except.map] at hv
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hv
      subst hv
      obtain ⟨h1, h2⟩ := uchar_range (readInt_inRange hs.sane hx)
      have : dm.convert wk x = x := dm.convert_of_inRange _ _ (hs.sane.width _)
        ⟨by simp [DataModel.minValue, uw.uns]; omega,
         by simp [DataModel.maxValue, uw.uns]; omega⟩
      simp only [hw', Except.bind, hp', hx, Except.map, this]
  · have h0' : (j == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have hsh : dm.inRange .int ((8 * j : Nat) : Int) := inRange_int_64 hs (by have := uw.le; omega)
    refine (REv.binop hs.sane hc hb (REv.const (k := .int) hc hsh) (by simp [DataModel.ArithOp.isShift]) uw.char).mono
      fun m _ v hv => ?_
    obtain ⟨w, hw', hv⟩ := bind_ok.1 hv
    obtain ⟨p, hp', hv⟩ := bind_ok.1 hv
    cases hx : readInt dm m .uchar p with
    | error _ => simp [hx, Except.map] at hv
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hv
      subst hv
      obtain ⟨h1, h2⟩ := uchar_range (readInt_inRange hs.sane hx)
      have : dm.convert wk x = x := dm.convert_of_inRange _ _ (hs.sane.width _)
        ⟨by simp [DataModel.minValue, uw.uns]; omega,
         by simp [DataModel.maxValue, uw.uns]; omega⟩
      have hxn : (x.toNat : Int) = x := Int.toNat_of_nonneg h1
      have hlt : x.toNat * 2 ^ (8 * j) < 2 ^ dm.width wk := by
        have e : ((x.toNat * 2 ^ (8 * j) : Nat) : Int) < ((2 ^ dm.width wk : Nat) : Int) := by
          have := Int.mul_le_mul_of_nonneg_right (show x + 1 ≤ 256 by omega) (Int.le_of_lt hp)
          push_cast
          rw [hxn]
          rw [Int.add_mul, Int.one_mul] at this
          omega
        exact_mod_cast e
      have hsl := arith_shl_u (dm := dm) uw (a := x.toNat) (b := 8 * j) (by omega) hlt
      rw [hxn] at hsl
      simp only [hw', Except.bind, hp', hx, Except.map, this, SV.toInt, hsl]
      push_cast
      rw [hxn]

/-- The bytes of a bit-field put together (`bitBytes`), as `bfRaw`. -/
theorem REv.bytes {wk : IntKind} (uw : WorkK dm wk) (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit w : Nat} (hwk : bitWork dm bit w = wk) :
    ∀ n, 8 * (n + 1) ≤ dm.width wk → ((bit / 8 + n : Nat) : Int) ≤ dm.maxValue (pdKind dm) →
      REv dm ctx env (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false
        (List.range (n + 1))) (.int wk)
        (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (n + 1)).map .int)
  | 0, hw, hj => by
    have hp := REv.part (j := 0) uw hs hc h hj (by omega)
    simp only [bitBytes, hwk]
    refine hp.mono fun m _ v hv => ?_
    obtain ⟨w, hw', hv⟩ := bind_ok.1 hv
    simp only [hw', Except.bind]
    cases hq : m.ptrAdd w.toPtr ((bit / 8 + 0 : Nat) : Int) 1 with
    | error _ => simp only [bfRaw, hq, bind, Except.bind, pure, Except.pure, Except.map] at hv; cases hv
    | ok q =>
      cases hx : readInt dm m .uchar q with
      | error _ => simp only [bfRaw, hq, hx, bind, Except.bind, pure, Except.pure, Except.map] at hv; cases hv
      | ok x =>
        simp only [bfRaw, hq, hx, bind, Except.bind, pure, Except.pure, Except.map, Except.ok.injEq] at hv
        subst hv
        simp only [hx, Except.map]
        simp
  | n + 1, hw, hj => by
    have ih := REv.bytes uw hs hc h hwk n (by omega) (by omega)
    have hp := REv.part (j := n + 1) uw hs hc h hj (by omega)
    rw [List.range_succ, bitBytes_snoc _ _ _ _ (by simp [List.range_succ]), hwk]
    refine (REv.binop hs.sane hc ih hp (fun _ => rfl) uw.char uw.char).mono fun m _ v hv => ?_
    obtain ⟨w, hw', hv⟩ := bind_ok.1 hv
    simp only [hw', Except.bind]
    rw [bfRaw] at hv
    cases ha : bfRaw dm m w.toPtr bit (n + 1) with
    | error _ => simp only [ha, bind, Except.bind, Except.map] at hv; cases hv
    | ok a =>
    cases hq : m.ptrAdd w.toPtr ((bit / 8 + (n + 1) : Nat) : Int) 1 with
    | error _ => simp only [ha, hq, bind, Except.bind, Except.map] at hv; cases hv
    | ok q =>
      cases hx : readInt dm m .uchar q with
      | error _ => simp only [ha, hq, hx, bind, Except.bind, Except.map] at hv; cases hv
      | ok x =>
        simp only [ha, hq, hx, bind, Except.bind, pure, Except.pure, Except.map, Except.ok.injEq] at hv
        subst hv
        obtain ⟨ha1, ha2⟩ := bfRaw_range hs.sane ha
        obtain ⟨hx1, hx2⟩ := uchar_range (readInt_inRange hs.sane hx)
        have e1 : (a.toNat : Int) = a := Int.toNat_of_nonneg ha1
        have e2 : (x.toNat : Int) = x := Int.toNat_of_nonneg hx1
        have hK : (2 : Nat) ^ (8 * (n + 1)) * 256 ≤ 2 ^ dm.width wk := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
          rwa [show 8 * (n + 1 + 1) = 8 * (n + 1) + 8 by omega, Nat.pow_add] at this
        have hpk : 0 < (2 : Nat) ^ (8 * (n + 1)) := Nat.two_pow_pos _
        have ha3 : a.toNat < 2 ^ (8 * (n + 1)) := by
          have : ((a.toNat : Nat) : Int) < ((2 ^ (8 * (n + 1)) : Nat) : Int) := by
            rw [e1]; push_cast; exact ha2
          exact_mod_cast this
        have hx3 : x.toNat < 256 := by omega
        have hb1 : x.toNat * 2 ^ (8 * (n + 1)) < 2 ^ dm.width wk := by
          have := Nat.mul_le_mul_right (2 ^ (8 * (n + 1))) (show x.toNat + 1 ≤ 256 by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 256] at this
          omega
        have hbor := arith_bor_u (dm := dm) uw (a := a.toNat) (b := x.toNat * 2 ^ (8 * (n + 1)))
          (by omega) hb1
        have hor : a.toNat ||| x.toNat * 2 ^ (8 * (n + 1)) = a.toNat + x.toNat * 2 ^ (8 * (n + 1)) := by
          rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha3, Nat.add_comm]
        rw [hor] at hbor
        push_cast at hbor
        rw [e1, e2] at hbor
        simp only [hx, Except.map, SV.toInt, hbor]

theorem inRange_work {wk : IntKind} (uw : WorkK dm wk) {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ dm.width wk) : dm.inRange wk x := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, uw.uns,
    Bool.false_eq_true, ↓reduceIte]
  omega

/-- The bits of a bit-field from its bytes (`bitField`): shifted to the
right by its first bit, and masked to its width. -/
theorem REv.bitField {wk : IntKind} (uw : WorkK dm wk) (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit w : Nat} (hw0 : 0 < w)
    (hwk' : bitWork dm bit w = wk) (hwk : bit % 8 + w ≤ dm.width wk)
    (hj : ((bit / 8 + bitCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    REv dm ctx env (Elab.bitField dm (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false
        (List.range (bitCount bit w))) bit w) (.int wk)
      (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (bitCount bit w)).map fun x =>
        .int (x / 2 ^ (bit % 8) % 2 ^ w)) := by
  obtain ⟨nB, hW⟩ := uw.eight
  obtain ⟨n, hn⟩ : ∃ n, bitCount bit w = n + 1 := ⟨bitCount bit w - 1, by simp [bitCount]; omega⟩
  have h8 : 8 * (n + 1) ≤ dm.width wk := by simp only [bitCount] at hn; omega
  have hb := REv.bytes uw hs hc h hwk' n h8 (by rw [hn] at hj; push_cast at hj ⊢; omega)
  rw [hn]
  have hsh := inRange_int_64 hs (x := bit % 8) (by omega)
  -- the bytes shifted to the right by the first bit
  have hshift : REv dm ctx env
      (if bit % 8 == 0 then bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false (List.range (n + 1))
       else .binop .shr wk (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false (List.range (n + 1)))
         (.intConst .int (bit % 8 : Nat))) (.int wk)
      (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (n + 1)).map fun x =>
        .int (x / 2 ^ (bit % 8))) := by
    by_cases h0 : bit % 8 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Int.pow_zero, Int.ediv_one]
      exact hb.mono fun m _ v hv => by simpa [Except.map] using hv
    · have h0' : (bit % 8 == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      refine (REv.binop hs.sane hc hb (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift]) uw.char).mono
        fun m _ v hv => ?_
      obtain ⟨w', hw', hv⟩ := bind_ok.1 hv
      cases hx : bfRaw dm m w'.toPtr bit (n + 1) with
      | error _ => simp [hx, Except.map] at hv
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hv
        subst hv
        have := arith_shr_u (dm := dm) uw (a := x) (b := bit % 8) (by omega)
        simp only [hw', Except.bind, hx, Except.map, SV.toInt, this]
  unfold Elab.bitField
  simp only [hwk', hn]
  split
  · rename_i hc0
    simp only [Bool.and_eq_true, beq_iff_eq] at hc0
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc0
    refine hshift.mono fun m _ v hv => ?_
    obtain ⟨w', hw', hv⟩ := bind_ok.1 hv
    cases hx : bfRaw dm m w'.toPtr bit (n + 1) with
    | error _ => simp [hx, Except.map] at hv
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hv
      subst hv
      obtain ⟨hx1, hx2⟩ := bfRaw_range hs.sane hx
      have e : x / 2 ^ (bit % 8) % 2 ^ w = x / 2 ^ (bit % 8) := by
        rw [h3, Int.pow_zero, Int.ediv_one]
        apply Int.emod_eq_of_lt hx1
        have : w = 8 * (n + 1) := by omega
        rw [this]; exact hx2
      simp only [hw', Except.bind, hx, Except.map, e]
  · have e1 : ((2 ^ w - 1 : Nat) : Int) = 2 ^ w - 1 := by
      have := Nat.one_le_two_pow (n := w); push_cast [Int.ofNat_sub this]; rfl
    have hm : dm.inRange wk (2 ^ w - 1) := by
      rw [← e1]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hwk
      have h1 : 2 ^ w ≤ 2 ^ dm.width wk := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 := Nat.two_pow_pos w
      apply inRange_work uw (Int.natCast_nonneg _)
      have : ((2 ^ w - 1 : Nat) : Int) < ((2 ^ dm.width wk : Nat) : Int) := by
        exact_mod_cast (show 2 ^ w - 1 < 2 ^ dm.width wk by omega)
      simpa using this
    refine (REv.binop hs.sane hc hshift (REv.const hc hm) (fun _ => rfl) uw.char uw.char).mono fun m _ v hv => ?_
    obtain ⟨w', hw', hv⟩ := bind_ok.1 hv
    cases hx : bfRaw dm m w'.toPtr bit (n + 1) with
    | error _ => simp [hx, Except.map] at hv
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hv
      subst hv
      obtain ⟨hx1, hx2⟩ := bfRaw_range hs.sane hx
      have hy0 : 0 ≤ x / 2 ^ (bit % 8) := Int.ediv_nonneg hx1 (Int.pow_nonneg (by decide))
      have hy1 : x / 2 ^ (bit % 8) < 2 ^ dm.width wk := by
        have := ipow_le (a := 8 * (n + 1)) (b := dm.width wk) h8
        have := Int.ediv_le_self (2 ^ (bit % 8)) hx1
        omega
      have ey : (((x / 2 ^ (bit % 8)).toNat : Nat) : Int) = x / 2 ^ (bit % 8) := Int.toNat_of_nonneg hy0
      have hw2 : 2 ^ w - 1 < 2 ^ dm.width wk := by
        have : 2 ^ w ≤ 2 ^ dm.width wk := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.two_pow_pos w
        omega
      have hband := arith_band_u (dm := dm) uw (a := (x / 2 ^ (bit % 8)).toNat) (b := 2 ^ w - 1)
        (by have : (((x / 2 ^ (bit % 8)).toNat : Nat) : Int) < ((2 ^ dm.width wk : Nat) : Int) := by
              rw [ey]; push_cast; exact hy1
            exact_mod_cast this) hw2
      rw [e1, ey] at hband
      rw [Nat.and_two_pow_sub_one_eq_mod] at hband
      have e2 : (((x / 2 ^ (bit % 8)).toNat % 2 ^ w : Nat) : Int) = x / 2 ^ (bit % 8) % 2 ^ w := by
        push_cast; rw [ey]
      rw [e2] at hband
      simp only [hw', Except.bind, hx, Except.map, SV.toInt, hband]
/-! ## The value of a bit-field -/

/-- The type of the value of a bit-field (`bitKind`, §6.3.1.1p2,
§6.7.2.1p5) has the values of its width: a signed one no narrower than the
bit-field if that is signed; else a signed one wider than it, or an unsigned
one no narrower. -/
theorem bitKind_spec (hs : Sane dm) {k : IntKind} {w : Nat} (hwk : w ≤ dm.width k) :
    (bitKind dm k w).isChar = false ∧ bitKind dm k w ≠ .bool ∧
      ((dm.isSigned k = true ∧ dm.isSigned (bitKind dm k w) = true ∧ w ≤ dm.width (bitKind dm k w)) ∨
        (dm.isSigned k = false ∧
          ((dm.isSigned (bitKind dm k w) = true ∧ w < dm.width (bitKind dm k w)) ∨
            (dm.isSigned (bitKind dm k w) = false ∧ w ≤ dm.width (bitKind dm k w))))) := by
  have hr := hs.promote k
  have hWk := hs.width k
  have hW := hs.width .int
  have hI : dm.isSigned .int = true := rfl
  have hU : dm.isSigned .uint = false := rfl
  have hWu := width_int_uint (dm := dm)
  -- the types of a lower rank than `int`, and `int` and `unsigned int`
  have small : dm.promote k = .int ∨ dm.promote k = .uint → _ := fun hpr => by
    show (bitKind dm k w).isChar = false ∧ bitKind dm k w ≠ .bool ∧
      ((dm.isSigned k = true ∧ dm.isSigned (bitKind dm k w) = true ∧ w ≤ dm.width (bitKind dm k w)) ∨
        (dm.isSigned k = false ∧
          ((dm.isSigned (bitKind dm k w) = true ∧ w < dm.width (bitKind dm k w)) ∨
            (dm.isSigned (bitKind dm k w) = false ∧ w ≤ dm.width (bitKind dm k w)))))
    cases hsg : dm.isSigned k with
    | true =>
      rcases hpr with hp | hp <;> rw [hp] at hr
      · have e : bitKind dm k w = .int := by simp [bitKind, hp]
        rw [e]
        refine ⟨rfl, by simp, .inl ⟨rfl, rfl, Nat.le_trans hwk ?_⟩⟩
        rcases Nat.lt_or_ge (dm.width .int) (dm.width k) with hlt | hge
        · exfalso
          have h1 := hr.1
          have h2 := ipow_lt (a := dm.width .int - 1) (b := dm.width k - 1) (by omega)
          simp only [DataModel.minValue, hsg, hI, ↓reduceIte] at h1
          omega
        · exact hge
      · exfalso
        have h1 := hr.1
        have h2 : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
        simp only [DataModel.minValue, hsg, hU, ↓reduceIte, Bool.false_eq_true] at h1
        omega
    | false =>
      rcases hpr with hp | hp <;> rw [hp] at hr
      · have e : bitKind dm k w = .int := by simp [bitKind, hp]
        rw [e]
        refine ⟨rfl, by simp, .inr ⟨rfl, .inl ⟨rfl, Nat.lt_of_le_of_lt hwk ?_⟩⟩⟩
        rcases Nat.lt_or_ge (dm.width k) (dm.width .int) with hlt | hge
        · exact hlt
        · exfalso
          have h1 := hr.2
          have h2 := ipow_lt (a := dm.width .int - 1) (b := dm.width k) (by omega)
          simp only [DataModel.maxValue, hsg, hI, ↓reduceIte, Bool.false_eq_true] at h1
          omega
      · by_cases hlt : w < dm.width .int
        · have e : bitKind dm k w = .int := by simp [bitKind, hp, hlt]
          rw [e]
          exact ⟨rfl, by simp, .inr ⟨rfl, .inl ⟨rfl, hlt⟩⟩⟩
        · have e : bitKind dm k w = .uint := by simp [bitKind, hp, hlt]
          rw [e]
          refine ⟨rfl, by simp, .inr ⟨rfl, .inr ⟨rfl, Nat.le_trans hwk ?_⟩⟩⟩
          rcases Nat.lt_or_ge (dm.width .uint) (dm.width k) with hlt | hge
          · exfalso
            have h1 := hr.2
            have h2 := ipow_lt hlt
            simp only [DataModel.maxValue, hsg, hU, ↓reduceIte, Bool.false_eq_true] at h1
            omega
          · exact hge
  -- the wider types, which the integer promotions leave as they are
  have wide : bitKind dm k w = k → k.isChar = false → k ≠ .bool → _ := fun e hc hb => by
    show (bitKind dm k w).isChar = false ∧ bitKind dm k w ≠ .bool ∧
      ((dm.isSigned k = true ∧ dm.isSigned (bitKind dm k w) = true ∧ w ≤ dm.width (bitKind dm k w)) ∨
        (dm.isSigned k = false ∧
          ((dm.isSigned (bitKind dm k w) = true ∧ w < dm.width (bitKind dm k w)) ∨
            (dm.isSigned (bitKind dm k w) = false ∧ w ≤ dm.width (bitKind dm k w)))))
    rw [e]
    cases hsg : dm.isSigned k
    · exact ⟨hc, hb, .inr ⟨rfl, .inr ⟨rfl, hwk⟩⟩⟩
    · exact ⟨hc, hb, .inl ⟨rfl, rfl, hwk⟩⟩
  cases k with
  | long | ulong | llong | ullong =>
    exact wide (by simp [bitKind, DataModel.promote, IntKind.rank]) rfl (by simp)
  | _ =>
    refine small ?_
    simp only [DataModel.promote, IntKind.rank, Nat.lt_irrefl, Nat.reduceLT, ↓reduceIte] <;>
      (try split) <;> simp

/-- The value of a bit-field (`bfValue`) is one of its type (`bitKind`). -/
theorem bfValue_inRange (hs : Sane dm) {k : IntKind} {w : Nat} {u : Int} (hw0 : 0 < w)
    (hwk : w ≤ dm.width k) (h0 : 0 ≤ u) (h1 : u < 2 ^ w) :
    dm.inRange (bitKind dm k w) (bfValue dm k w u) := by
  obtain ⟨-, -, h⟩ := bitKind_spec hs hwk
  unfold bfValue
  rcases h with ⟨hk, hr, hle⟩ | ⟨hk, ⟨hr, hlt⟩ | ⟨hr, hle⟩⟩
  · obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    have eu : ((u.toNat : Nat) : Int) = u := Int.toNat_of_nonneg h0
    have hun : u.toNat < 2 ^ (v + 1) := by
      have : ((u.toNat : Nat) : Int) < ((2 ^ (v + 1) : Nat) : Int) := by rw [eu]; push_cast; exact h1
      exact_mod_cast this
    have hb := bmod_eq hun
    rw [eu] at hb
    simp only [hk, ↓reduceIte, hb, DataModel.inRange, DataModel.minValue, DataModel.maxValue, hr]
    have h2 := ipow_le (a := v) (b := dm.width (bitKind dm k (v + 1)) - 1) (by omega)
    have h3 : (2 : Int) ^ (v + 1) = 2 ^ v * 2 := Int.pow_succ ..
    have h4 : ((2 ^ v : Nat) : Int) = 2 ^ v := by push_cast; rfl
    split <;> omega
  · have := ipow_le (a := w) (b := dm.width (bitKind dm k w) - 1) (by omega)
    simp only [hk, Bool.false_eq_true, ↓reduceIte, DataModel.inRange, DataModel.minValue,
      DataModel.maxValue, hr]
    omega
  · have := ipow_le hle
    simp only [hk, Bool.false_eq_true, ↓reduceIte, DataModel.inRange, DataModel.minValue,
      DataModel.maxValue, hr]
    omega

/-- An expression of the kind `src` whose values are ones of `rk` too, in
the kind `rk` (`Elab.bitValue`). -/
theorem REv.toRk (hs : PSane dm) (hc : ctx.dm = dm) {e : Expr} {R : Mem → Except UB Int}
    {src rk : IntKind} (h : REv dm ctx env e (.int src) (fun m => (R m).map .int))
    (hr : ∀ m u, R m = .ok u → dm.inRange rk u) :
    REv dm ctx env (if src == rk then e else .cast (.int src) (.int rk) e) (.int rk)
      (fun m => (R m).map .int) := by
  by_cases hk : src = rk
  · subst hk
    simpa using h
  · have hk' : (src == rk) = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ↓reduceIte]
    refine (REv.cast hs.sane hc h _).mono fun m _ v hv => ?_
    cases hu : R m with
    | error _ => simp [hu, Except.map] at hv
    | ok u =>
      simp only [hu, Except.map, Except.ok.injEq] at hv
      subst hv
      simp only [Except.map, Except.bind, SV.convTo_int,
        dm.convert_of_inRange _ _ (hs.sane.width _) (hr m u hu)]

/-- The value of a bit-field from its bits (`bitValue`), as `bfValue`. -/
theorem REv.bitValue {wk : IntKind} (uw : WorkK dm wk) (us : dm.isSigned (workS wk) = true)
    (ub : workS wk ≠ .bool) (uc : (workS wk).isChar = false) (uW : dm.width (workS wk) = dm.width wk)
    (hs : PSane dm) (hc : ctx.dm = dm) {e : Expr} {R : Mem → Except UB Int}
    {w : Nat} {k : IntKind}
    (h : REv dm ctx env e (.int wk) (fun m => (R m).map .int))
    (hr : ∀ m u, R m = .ok u → 0 ≤ u ∧ u < 2 ^ w) (hw0 : 0 < w)
    (hwk : w ≤ dm.width k) (hww : w ≤ dm.width wk) :
    REv dm ctx env (Elab.bitValue dm wk e w k) (.int (bitKind dm k w))
      (fun m => (R m).map fun u => .int (bfValue dm k w u)) := by
  -- the last step, from an expression that has the value in the kind `src`
  have fin : ∀ {src : IntKind} {e' : Expr},
      REv dm ctx env e' (.int src) (fun m => (R m).map fun u => .int (bfValue dm k w u)) →
      REv dm ctx env (if src == bitKind dm k w then e' else .cast (.int src) (.int (bitKind dm k w)) e')
        (.int (bitKind dm k w)) (fun m => (R m).map fun u => .int (bfValue dm k w u)) := by
    intro src e' he
    have he' : REv dm ctx env e' (.int src) (fun m => ((R m).map (bfValue dm k w)).map .int) := by
      refine he.mono fun m _ v hv => ?_
      cases hu : R m with
      | error _ => simp [hu, Except.map] at hv
      | ok u => simpa [hu, Except.map] using hv
    refine (REv.toRk hs hc he' (fun m u hu => ?_)).mono fun m _ v hv => ?_
    · cases hx : R m with
      | error _ => simp [hx, Except.map] at hu
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hu
        subst hu
        exact bfValue_inRange hs.sane hw0 hwk (hr m x hx).1 (hr m x hx).2
    · cases hu : R m with
      | error _ => simp [hu, Except.map] at hv
      | ok u => simpa [hu, Except.map] using hv
  unfold Elab.bitValue
  cases hsg : dm.isSigned k with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine fin (h.mono fun m _ v hv => ?_)
    cases hu : R m with
    | error _ => simp [hu, Except.map] at hv
    | ok u => simpa [hu, Except.map, bfValue, hsg] using hv
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (if wk == .uint then IntKind.int else .llong) = workS wk from rfl]
    generalize workS wk = sk at us ub uc uW
    by_cases hge : w ≥ dm.width wk
    · -- all the bits of the kind: its two's complement value
      simp only [hge, ↓reduceIte]
      have hweq : w = dm.width sk := by omega
      refine fin ((REv.cast hs.sane hc h _).mono fun m _ v hv => ?_)
      cases hu : R m with
      | error _ => simp [hu, Except.map] at hv
      | ok u =>
        simp only [hu, Except.map, Except.ok.injEq] at hv
        subst hv
        simp only [Except.map, Except.bind, SV.convTo_int, bfValue, hsg, ↓reduceIte,
          DataModel.convert, us, ub, hweq]
    · -- fewer: the bits with the top one flipped, less the top bit
      simp only [hge, ↓reduceIte]
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hpv : (2 : Int) ^ v < 2 ^ (dm.width sk - 1) := ipow_lt (by omega)
      have hp0 : (0 : Int) < 2 ^ v := Int.pow_pos (by decide)
      have hmu : dm.inRange wk (2 ^ v) := inRange_work uw (Int.le_of_lt hp0) (ipow_lt (by omega))
      have hmi : dm.inRange sk (2 ^ v) := by
        simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, us, ↓reduceIte]
        omega
      have hx := REv.binop hs.sane hc h (REv.const hc hmu) (fun _ => rfl) uw.char uw.char (op := .bxor)
      have hs1 := REv.binop hs.sane hc (REv.cast hs.sane hc hx (.int wk) (k := sk))
        (REv.const hc hmi) (fun _ => rfl) uc uc (op := .sub)
      refine fin (hs1.mono fun m _ v' hv => ?_)
      cases hu : R m with
      | error _ => simp [hu, Except.map] at hv
      | ok u =>
        simp only [hu, Except.map, Except.ok.injEq] at hv
        subst hv
        obtain ⟨h0, h1⟩ := hr m u hu
        have eu : ((u.toNat : Nat) : Int) = u := Int.toNat_of_nonneg h0
        have hun : u.toNat < 2 ^ (v + 1) := by
          have : ((u.toNat : Nat) : Int) < ((2 ^ (v + 1) : Nat) : Int) := by rw [eu]; push_cast; exact h1
          exact_mod_cast this
        have hlt2 : 2 ^ (v + 1) ≤ 2 ^ dm.width wk := Nat.pow_le_pow_right (by decide) (by omega)
        have hxor := arith_bxor_u (dm := dm) uw (a := u.toNat) (b := 2 ^ v) (by omega)
          (by have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show v < v + 1 by omega); omega)
        have hy : u.toNat ^^^ 2 ^ v < 2 ^ (v + 1) := Nat.xor_lt_two_pow hun (Nat.pow_lt_pow_right (by decide) (by omega))
        have ey : ((u.toNat ^^^ 2 ^ v : Nat) : Int) - 2 ^ v = Int.bmod u (2 ^ (v + 1)) := by
          rw [xor_top hun, eu]
        have hyi : dm.inRange sk ((u.toNat ^^^ 2 ^ v : Nat) : Int) := by
          have : ((u.toNat ^^^ 2 ^ v : Nat) : Int) < ((2 ^ (v + 1) : Nat) : Int) := by exact_mod_cast hy
          have h2 := ipow_le (a := v + 1) (b := dm.width sk - 1) (by omega)
          simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, us, ↓reduceIte]
          push_cast at this
          have h3 : (0 : Int) ≤ 2 ^ (dm.width sk - 1) := Int.pow_nonneg (by decide)
          omega
        have hconv : dm.convert sk ((u.toNat ^^^ 2 ^ v : Nat) : Int) = ((u.toNat ^^^ 2 ^ v : Nat) : Int) :=
          dm.convert_of_inRange _ _ (hs.sane.width _) hyi
        have hsub : dm.arith .sub sk ((u.toNat ^^^ 2 ^ v : Nat) : Int) (2 ^ v) =
            .ok (((u.toNat ^^^ 2 ^ v : Nat) : Int) - 2 ^ v) := by
          simp only [DataModel.arith, DataModel.wrapOrOverflow, us, ↓reduceIte]
          have : dm.inRange sk (((u.toNat ^^^ 2 ^ v : Nat) : Int) - 2 ^ v) := by
            simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, us, ↓reduceIte] at hyi ⊢
            omega
          simp [this]
        have hpv' : ((2 ^ v : Nat) : Int) = 2 ^ v := by push_cast; rfl
        rw [eu, hpv'] at hxor
        simp only [Except.map, Except.bind, SV.convTo_int, SV.toInt, hxor, hconv, hsub, ey, bfValue,
          hsg, ↓reduceIte]

theorem bfCount_eq (bit w : Nat) : bfCount bit w = bitCount bit w := rfl

/-- Reading a bit-field (`Elab.rval` of a bit-field that is not
`volatile`): the core expression gives the value `bfRead` gives, of the
promoted type (§6.3.1.1p2). -/
theorem REv.bitRead (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit w : Nat} {k : IntKind} (hw0 : 0 < w)
    (hwk : w ≤ dm.width k) (hsw : bit % 8 + w ≤ dm.width .ullong)
    (hj : ((bit / 8 + bitCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    REv dm ctx env (Elab.bitValue dm (bitWork dm bit w)
        (bitLoad dm (fun i => elemLv dm (.int .uchar) lv i) bit w false) w k) (.int (bitKind dm k w))
      (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (bfCount bit w)).map fun x =>
        .int (bfValue dm k w (x / 2 ^ (bit % 8) % 2 ^ w))) := by
  obtain ⟨uw, hsw⟩ := bitWork_work hs hsw
  obtain ⟨us, ub, uc, uW⟩ := workS_bitWork (dm := dm) bit w
  unfold bitLoad
  let R : Mem → Except UB Int := fun m => (r m).bind fun v =>
    (bfRaw dm m v.toPtr bit (bitCount bit w)).map fun x => x / 2 ^ (bit % 8) % 2 ^ w
  have h1 : REv dm ctx env (Elab.bitField dm (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false
      (List.range (bitCount bit w))) bit w) (.int (bitWork dm bit w)) (fun m => (R m).map .int) := by
    refine (REv.bitField uw hs hc h hw0 rfl hsw hj).mono fun m _ v hv => ?_
    simp only [R] at hv
    cases hrm : r m with
    | error _ => simp [hrm, Except.bind, Except.map] at hv
    | ok a =>
      cases hx : bfRaw dm m a.toPtr bit (bitCount bit w) with
      | error _ => simp [hrm, hx, Except.bind, Except.map] at hv
      | ok x => simp only [hrm, hx, Except.bind, Except.map] at hv ⊢; exact hv
  have hr : ∀ m u, R m = .ok u → 0 ≤ u ∧ u < 2 ^ w := by
    intro m u hu
    simp only [R] at hu
    obtain ⟨a, -, hu⟩ := bind_ok.1 hu
    cases hx : bfRaw dm m a.toPtr bit (bitCount bit w) with
    | error _ => simp [hx, Except.map] at hu
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hu
      subst hu
      have hp : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
      exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩
  refine (REv.bitValue uw us ub uc uW hs hc h1 hr hw0 hwk (by omega)).mono fun m _ v hv => ?_
  simp only [R]
  cases hrm : r m with
  | error _ => simp [hrm, Except.bind] at hv
  | ok a =>
    cases hx : bfRaw dm m a.toPtr bit (bitCount bit w) with
    | error _ => simp [hrm, hx, Except.bind, Except.map, bfCount_eq] at hv
    | ok x =>
      simp only [hrm, hx, Except.bind, Except.map, bfCount_eq] at hv ⊢
      exact hv

/-! ## Storing a bit-field -/

/-- The bits to store in a bit-field (`Elab.bitAssign`): the value `v`
of its declared type, converted to `unsigned int`, masked to the width
and shifted to the first bit of the bit-field in its bytes. -/
theorem REv.bitsShifted {wk : IntKind} (uw : WorkK dm wk) (hs : PSane dm) (hc : ctx.dm = dm) {v : Expr} {R : Mem → Except UB Int}
    {bit w : Nat} {k : IntKind} (h : REv dm ctx env v (.int k) (fun m => (R m).map .int))
    (hr : ∀ m x, R m = .ok x → dm.inRange k x)
    (hsw : bit % 8 + w ≤ dm.width wk) :
    REv dm ctx env
      (let u : Expr := if k == wk then v else .cast (.int k) (.int wk) v
       let u := if w ≥ dm.width wk then u else .binop .band wk u (.intConst wk (2 ^ w - 1))
       if bit % 8 == 0 then u else .binop .shl wk u (.intConst .int (bit % 8 : Nat)))
      (.int wk) (fun m => (R m).map fun x => .int (bfBits w x * 2 ^ (bit % 8))) := by
  obtain ⟨nB, hW⟩ := uw.eight
  have hpw : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have hpW : (0 : Int) < 2 ^ dm.width wk := Int.pow_pos (by decide)
  have hwW : (2 : Int) ^ w ≤ 2 ^ dm.width wk := ipow_le (by omega)
  -- the value as an `unsigned int`
  have hu : REv dm ctx env (if k == wk then v else .cast (.int k) (.int wk) v) (.int wk)
      (fun m => (R m).map fun x => .int (x % 2 ^ dm.width wk)) := by
    by_cases hku : k = wk
    · subst hku
      simp only [beq_self_eq_true, ↓reduceIte]
      refine h.mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy ⊢
        subst hy
        have := hr m x hx
        simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, uw.uns,
          Bool.false_eq_true, ↓reduceIte] at this
        rw [Int.emod_eq_of_lt this.1 (by omega)]
    · have hku' : (k == wk) = false := by simpa using hku
      simp only [hku', Bool.false_eq_true, ↓reduceIte]
      refine (REv.cast hs.sane hc h _).mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy
        subst hy
        simp [Except.map, Except.bind, SV.convTo_int, SV.toInt, DataModel.convert, uw.uns, uw.nb]
  have hdvd : (2 : Int) ^ w ∣ 2 ^ dm.width wk := by
    rw [show dm.width wk = w + (dm.width wk - w) by omega, Int.pow_add]
    exact Int.dvd_mul_right _ _
  -- masked to the width
  have hm : REv dm ctx env
      (if w ≥ dm.width wk then (if k == wk then v else .cast (.int k) (.int wk) v)
       else .binop .band wk (if k == wk then v else .cast (.int k) (.int wk) v)
         (.intConst wk (2 ^ w - 1)))
      (.int wk) (fun m => (R m).map fun x => .int (bfBits w x)) := by
    by_cases hge : w ≥ dm.width wk
    · simp only [hge, ↓reduceIte]
      have hweq : w = dm.width wk := by omega
      refine hu.mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy ⊢
        subst hy
        simp [bfBits, hweq]
    · simp only [hge, ↓reduceIte]
      have e1 : ((2 ^ w - 1 : Nat) : Int) = 2 ^ w - 1 := by
        have := Nat.one_le_two_pow (n := w); push_cast [Int.ofNat_sub this]; rfl
      have hmk : dm.inRange wk (2 ^ w - 1) := inRange_work uw (by omega) (by omega)
      refine (REv.binop hs.sane hc hu (REv.const hc hmk) (fun _ => rfl) uw.char uw.char).mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy
        subst hy
        have h0 : 0 ≤ x % 2 ^ dm.width wk := Int.emod_nonneg _ (Int.ne_of_gt hpW)
        have h1 : x % 2 ^ dm.width wk < 2 ^ dm.width wk := Int.emod_lt_of_pos _ hpW
        have ey : (((x % 2 ^ dm.width wk).toNat : Nat) : Int) = x % 2 ^ dm.width wk :=
          Int.toNat_of_nonneg h0
        have hw2 : 2 ^ w - 1 < 2 ^ dm.width wk := by
          have : 2 ^ w ≤ 2 ^ dm.width wk := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.two_pow_pos w
          omega
        have hband := arith_band_u (dm := dm) uw (a := (x % 2 ^ dm.width wk).toNat) (b := 2 ^ w - 1)
          (by have : (((x % 2 ^ dm.width wk).toNat : Nat) : Int) < ((2 ^ dm.width wk : Nat) : Int) := by
                rw [ey]; push_cast; exact h1
              exact_mod_cast this) hw2
        rw [e1, ey, Nat.and_two_pow_sub_one_eq_mod] at hband
        have e2 : (((x % 2 ^ dm.width wk).toNat % 2 ^ w : Nat) : Int) = x % 2 ^ w := by
          push_cast; rw [ey, Int.emod_emod_of_dvd _ hdvd]
        rw [e2] at hband
        simp only [Except.map, Except.bind, SV.toInt, hband, bfBits]
  -- shifted to the first bit
  by_cases h0 : bit % 8 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Int.pow_zero, Int.mul_one]
    exact hm
  · have h0' : (bit % 8 == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have hsh := inRange_int_64 hs (x := bit % 8) (by omega)
    refine (REv.binop hs.sane hc hm (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift]) uw.char).mono
      fun m _ y hy => ?_
    cases hx : R m with
    | error _ => simp [hx, Except.map] at hy
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hy
      subst hy
      have hb0 : 0 ≤ bfBits w x := Int.emod_nonneg _ (Int.ne_of_gt hpw)
      have hb1 : bfBits w x < 2 ^ w := Int.emod_lt_of_pos _ hpw
      have eb : (((bfBits w x).toNat : Nat) : Int) = bfBits w x := Int.toNat_of_nonneg hb0
      have hlt : (bfBits w x).toNat * 2 ^ (bit % 8) < 2 ^ dm.width wk := by
        have h1 : (bfBits w x).toNat < 2 ^ w := by
          have : (((bfBits w x).toNat : Nat) : Int) < ((2 ^ w : Nat) : Int) := by
            rw [eb]; push_cast; exact hb1
          exact_mod_cast this
        have h2 : (bfBits w x).toNat * 2 ^ (bit % 8) < 2 ^ w * 2 ^ (bit % 8) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        have h3 : 2 ^ w * 2 ^ (bit % 8) ≤ 2 ^ dm.width wk := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hsl := arith_shl_u (dm := dm) uw (a := (bfBits w x).toNat) (b := bit % 8) (by omega) hlt
      rw [eb] at hsl
      simp only [Except.map, Except.bind, SV.toInt, hsl]
      push_cast
      rw [eb]

/-- The value of an assignment to a bit-field (`Elab.bitAssign`): the
value the bit-field has after it (§6.5.16p3), from the bits stored. -/
theorem REv.bitStored {wk : IntKind} (uw : WorkK dm wk) (us : dm.isSigned (workS wk) = true)
    (ub : workS wk ≠ .bool) (uc : (workS wk).isChar = false) (uW : dm.width (workS wk) = dm.width wk)
    (hs : PSane dm) (hc : ctx.dm = dm) {e : Expr} {R : Mem → Except UB Int}
    {bit w : Nat} {k : IntKind}
    (h : REv dm ctx env e (.int wk) (fun m => (R m).map fun x => .int (bfBits w x * 2 ^ (bit % 8))))
    (hw0 : 0 < w) (hwk : w ≤ dm.width k) (hsw : bit % 8 + w ≤ dm.width wk) :
    REv dm ctx env (Elab.bitValue dm wk
        (if bit % 8 == 0 then e else .binop .shr wk e (.intConst .int (bit % 8 : Nat))) w k)
      (.int (bitKind dm k w)) (fun m => (R m).map fun x => .int (bfValue dm k w (bfBits w x))) := by
  have hpw : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have hsr : REv dm ctx env
      (if bit % 8 == 0 then e else .binop .shr wk e (.intConst .int (bit % 8 : Nat))) (.int wk)
      (fun m => ((R m).map (bfBits w)).map .int) := by
    by_cases h0 : bit % 8 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      refine h.mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy ⊢
        subst hy
        simp [h0]
    · have h0' : (bit % 8 == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      have hsh := inRange_int_64 hs (x := bit % 8) (by omega)
      refine (REv.binop hs.sane hc h (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift]) uw.char).mono
        fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy
        subst hy
        have := arith_shr_u (dm := dm) uw (a := bfBits w x * 2 ^ (bit % 8)) (b := bit % 8) (by omega)
        have hp : (0 : Int) < 2 ^ (bit % 8) := Int.pow_pos (by decide)
        rw [Int.mul_ediv_cancel _ (Int.ne_of_gt hp)] at this
        simp only [Except.map, Except.bind, SV.toInt, this]
  refine (REv.bitValue uw us ub uc uW hs hc hsr (fun m u hu => ?_) hw0 hwk (by omega)).mono fun m _ y hy => ?_
  · cases hx : R m with
    | error _ => simp [hx, Except.map] at hu
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hu
      subst hu
      exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hpw), Int.emod_lt_of_pos _ hpw⟩
  · cases hx : R m with
    | error _ => simp [hx, Except.map] at hy
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hy ⊢
      exact hy

theorem bfMask_le (bit w i : Nat) : bfMask bit w i ≤ 255 := by
  unfold bfMask
  have h1 : min (bit % 8 + w) (8 * i + 8) - 8 * i ≤ 8 := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h1
  have : (2 : Nat) ^ 8 = 256 := rfl
  have := Nat.two_pow_pos (max (bit % 8) (8 * i) - 8 * i)
  omega

theorem bfByte_whole {bit w i : Nat} (h : bfMask bit w i = 255) (U old : Nat) :
    bfByte bit w i U old = U / 2 ^ (8 * i) % 256 := by
  unfold bfByte
  rw [h]
  simp only [Nat.sub_self, Nat.and_zero, Nat.zero_or]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem bfByte_lt (bit w i U old : Nat) : bfByte bit w i U old < 256 := by
  unfold bfByte
  have hm := bfMask_le bit w i
  apply Nat.or_lt_two_pow (n := 8)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

theorem convert_uchar (y : Int) : dm.convert .uchar y = y % 256 := by
  simp only [DataModel.convert, DataModel.isSigned, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
  rfl

/-- The part of the bits `U` that goes to byte `i` of the bytes of a
bit-field (`bitStores`): `U` shifted to the right by `8 * i`. -/
theorem REv.piece {wk : IntKind} (uw : WorkK dm wk) (hs : PSane dm) (hc : ctx.dm = dm) {us : Expr} {R : Mem → Except UB Int}
    (hus : REv dm ctx env us (.int wk) (fun m => (R m).map .int))
    {i : Nat} (hi : 8 * i < dm.width wk) :
    REv dm ctx env (if i == 0 then us else .binop .shr wk us (.intConst .int (8 * i))) (.int wk)
      (fun m => (R m).map fun U => .int (U / 2 ^ (8 * i))) := by
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Int.pow_zero, Int.ediv_one]
    exact hus
  · have h0' : (i == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have hsh := inRange_int_64 hs (x := 8 * i) (by have := uw.le; omega)
    push_cast at hsh
    refine (REv.binop hs.sane hc hus (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift]) uw.char).mono
      fun m _ y hy => ?_
    cases hx : R m with
    | error _ => simp [hx, Except.map] at hy
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hy
      subst hy
      have := arith_shr_u (dm := dm) uw (a := x) (b := 8 * i) hi
      push_cast at this
      simp only [Except.map, Except.bind, SV.toInt, this]

/-- The new value of byte `i` of the bytes of a bit-field that the
elaborator stores (`bitStores`), as `bfByte`: from the bits `U` alone
for a byte that is all the bit-field's, else from them and the byte as
it was. -/
theorem REv.bitByte {wk : IntKind} (uw : WorkK dm wk) (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {us : Expr} {R : Mem → Except UB Int}
    (hus : REv dm ctx env us (.int wk) (fun m => (R m).map .int))
    (hR : ∀ m U, R m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width wk) {bit w i : Nat}
    (hi : 8 * i < bit % 8 + w) (hsw : bit % 8 + w ≤ dm.width wk)
    (hj : ((bit / 8 + i : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    REv dm ctx env
      (let lo := max (bit % 8) (8 * i) - 8 * i
       let hi := min (bit % 8 + w) (8 * i + 8) - 8 * i
       let lv' := elemLv dm (.int .uchar) lv (bit / 8 + i)
       let piece : Expr := if i == 0 then us else .binop .shr wk us (.intConst .int (8 * i))
       let uc (e : Expr) : Expr := .cast (.int wk) (.int .uchar) e
       if lo == 0 && hi == 8 then uc piece
       else
         let mask : Int := 2 ^ hi - 2 ^ lo
         let keep : Expr := .binop .band wk
           (.cast (.int .uchar) (.int wk) (.load (.int .uchar) lv')) (.intConst wk (255 - mask))
         uc (.binop .bor wk keep (.binop .band wk piece (.intConst wk mask))))
      (.int .uchar)
      (fun m => (R m).bind fun U =>
        if bfMask bit w i = 255 then .ok (.int (bfByte bit w i U.toNat 0))
        else (r m).bind fun v => (m.ptrAdd v.toPtr ((bit / 8 + i : Nat) : Int) 1).bind fun p =>
          (readInt dm m .uchar p).map fun b => .int (bfByte bit w i U.toNat b.toNat)) := by
  obtain ⟨nB, hW⟩ := uw.eight
  have hp := REv.piece uw hs hc hus (i := i) (by omega)
  have hmask : bfMask bit w i = 255 ↔
      (max (bit % 8) (8 * i) - 8 * i == 0 && min (bit % 8 + w) (8 * i + 8) - 8 * i == 8) = true := by
    simp only [bfMask, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro e
      generalize max (bit % 8) (8 * i) - 8 * i = lo at e
      have hh : min (bit % 8 + w) (8 * i + 8) - 8 * i ≤ 8 := by omega
      generalize min (bit % 8 + w) (8 * i + 8) - 8 * i = hi at e hh
      have h256 : 2 ^ hi ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hh
      have hl1 := Nat.two_pow_pos lo
      constructor
      · rcases Nat.eq_zero_or_pos lo with hlo | hlo
        · exact hlo
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ lo by omega)
          have : (2 : Nat) ^ 8 = 256 := rfl
          have : (2 : Nat) ^ 1 = 2 := rfl
          omega
      · rcases Nat.lt_or_ge hi 8 with hhi | hhi
        · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show hi ≤ 7 by omega)
          have : (2 : Nat) ^ 7 = 128 := rfl
          omega
        · omega
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
  have hlohi : max (bit % 8) (8 * i) - 8 * i ≤ min (bit % 8 + w) (8 * i + 8) - 8 * i := by omega
  have emask : ((bfMask bit w i : Nat) : Int) =
      2 ^ (min (bit % 8 + w) (8 * i + 8) - 8 * i) - 2 ^ (max (bit % 8) (8 * i) - 8 * i) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hlohi
    simp only [bfMask]; push_cast [Int.ofNat_sub this]; rfl
  have hm255 := bfMask_le bit w i
  -- the part of the bits for the byte, as a natural number
  have epart : ∀ U : Int, 0 ≤ U → (((U.toNat / 2 ^ (8 * i) : Nat) : Int)) = U / 2 ^ (8 * i) := by
    intro U hU
    push_cast
    rw [Int.toNat_of_nonneg hU]
  have huc : ∀ x : Nat, x < 256 → dm.convert .uchar (x : Int) = x := by
    intro x hx
    apply dm.convert_of_inRange _ _ (hs.sane.width _)
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
      DataModel.width, DataModel.sizeOf, DataModel.charBit, Bool.false_eq_true, ↓reduceIte]
    have : (2 : Int) ^ (8 * 1) = 256 := rfl
    omega
  by_cases hw255 : bfMask bit w i = 255
  · have hcond := hmask.1 hw255
    simp only [hcond, ↓reduceIte, hw255]
    refine (REv.cast hs.sane hc hp _).mono fun m _ y hy => ?_
    obtain ⟨U, hU, hy⟩ := bind_ok.1 hy
    simp only [bfByte_whole hw255, Except.ok.injEq] at hy
    subst hy
    have hU0 := (hR m U hU).1
    simp only [hU, Except.map, Except.bind, SV.toInt, convert_uchar]
    rw [Int.natCast_emod, epart U hU0]
    rfl
  · have hcond : (max (bit % 8) (8 * i) - 8 * i == 0 &&
        min (bit % 8 + w) (8 * i + 8) - 8 * i == 8) = false := by
      cases hb : (max (bit % 8) (8 * i) - 8 * i == 0 && min (bit % 8 + w) (8 * i + 8) - 8 * i == 8)
      · rfl
      · exact absurd (hmask.2 hb) hw255
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hw255]
    rw [← emask]
    have hk1 : dm.inRange wk (255 - ((bfMask bit w i : Nat) : Int)) := inRange_work uw (by omega)
      (by have := ipow_le (a := 8) (b := dm.width wk) (by omega)
          have : (2 : Int) ^ 8 = 256 := rfl
          omega)
    have hk2 : dm.inRange wk ((bfMask bit w i : Nat) : Int) := inRange_work uw (by omega)
      (by have := ipow_le (a := 8) (b := dm.width wk) (by omega)
          have : (2 : Int) ^ 8 = 256 := rfl
          omega)
    have hkeep := REv.binop hs.sane hc (REv.byte hs hc h hj wk uw.char) (REv.const hc hk1) (fun _ => rfl)
      uw.char uw.char (op := .band)
    have hpc := REv.binop hs.sane hc hp (REv.const hc hk2) (fun _ => rfl) uw.char uw.char (op := .band)
    refine (REv.cast hs.sane hc (REv.binop hs.sane hc hkeep hpc (fun _ => rfl) uw.char uw.char (op := .bor))
      _).mono fun m _ y hy => ?_
    obtain ⟨U, hU, hy⟩ := bind_ok.1 hy
    obtain ⟨v, hv, hy⟩ := bind_ok.1 hy
    obtain ⟨p, hpp, hy⟩ := bind_ok.1 hy
    cases hb : readInt dm m .uchar p with
    | error _ => simp [hb, Except.map] at hy
    | ok b =>
      simp only [hb, Except.map, Except.ok.injEq] at hy
      subst hy
      obtain ⟨hb0, hb1⟩ := uchar_range (readInt_inRange hs.sane hb)
      obtain ⟨hU0, hU1⟩ := hR m U hU
      have eb : ((b.toNat : Nat) : Int) = b := Int.toNat_of_nonneg hb0
      have hbn : b.toNat < 256 := by omega
      have hcu : dm.convert wk b = b := by
        rw [← eb]; apply dm.convert_of_inRange _ _ (hs.sane.width _)
        apply inRange_work uw (by omega)
        have := ipow_le (a := 8) (b := dm.width wk) (by omega)
        have : (2 : Int) ^ 8 = 256 := rfl
        omega
      have hW8' : 2 ^ 8 ≤ 2 ^ dm.width wk := Nat.pow_le_pow_right (by decide) (show 8 ≤ dm.width wk by omega)
      have hW8 : (256 : Nat) ≤ 2 ^ dm.width wk := hW8'
      have hand1 := arith_band_u (dm := dm) uw (a := b.toNat) (b := 255 - bfMask bit w i) (by omega) (by omega)
      have hpn : U.toNat / 2 ^ (8 * i) < 2 ^ dm.width wk := by
        have : (U.toNat : Int) < 2 ^ dm.width wk := by rw [Int.toNat_of_nonneg hU0]; exact hU1
        have : U.toNat < 2 ^ dm.width wk := by exact_mod_cast this
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
      have hand2 := arith_band_u (dm := dm) uw (a := U.toNat / 2 ^ (8 * i)) (b := bfMask bit w i) hpn (by omega)
      have hor := arith_bor_u (dm := dm) uw (a := b.toNat &&& (255 - bfMask bit w i))
        (b := U.toNat / 2 ^ (8 * i) &&& bfMask bit w i)
        (Nat.lt_of_le_of_lt Nat.and_le_left (by omega)) (Nat.lt_of_le_of_lt Nat.and_le_right (by omega))
      have e255 : ((255 - bfMask bit w i : Nat) : Int) = 255 - ((bfMask bit w i : Nat) : Int) := by
        exact Int.ofNat_sub hm255
      rw [eb, e255] at hand1
      rw [epart U hU0] at hand2
      have hfin := huc _ (bfByte_lt bit w i U.toNat b.toNat)
      simp only [bfByte] at hfin
      simp only [hU, hv, hpp, hb, Except.map, Except.bind, SV.convTo_int, SV.toInt, hcu, hand1, hand2, hor, bfByte,
        hfin]

end safecc.Front.Sem
