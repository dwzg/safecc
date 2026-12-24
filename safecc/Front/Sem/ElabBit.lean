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

/-! ## Unsigned arithmetic -/

theorem arith_bor_u {a b : Nat} (ha : a < 2 ^ dm.width .uint) (hb : b < 2 ^ dm.width .uint) :
    dm.arith .bor .uint a b = .ok ((a ||| b : Nat) : Int) := by
  simp [DataModel.arith, DataModel.ofBits, DataModel.toBits, DataModel.isSigned,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem arith_band_u {a b : Nat} (ha : a < 2 ^ dm.width .uint) (hb : b < 2 ^ dm.width .uint) :
    dm.arith .band .uint a b = .ok ((a &&& b : Nat) : Int) := by
  simp [DataModel.arith, DataModel.ofBits, DataModel.toBits, DataModel.isSigned,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem arith_bxor_u {a b : Nat} (ha : a < 2 ^ dm.width .uint) (hb : b < 2 ^ dm.width .uint) :
    dm.arith .bxor .uint a b = .ok ((a ^^^ b : Nat) : Int) := by
  simp [DataModel.arith, DataModel.ofBits, DataModel.toBits, DataModel.isSigned,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem arith_shr_u {a : Int} {b : Nat} (hb : b < dm.width .uint) :
    dm.arith .shr .uint a b = .ok (a / 2 ^ b) := by
  simp [DataModel.arith]; omega

theorem arith_shl_u {a : Nat} {b : Nat} (hb : b < dm.width .uint) (h : a * 2 ^ b < 2 ^ dm.width .uint) :
    dm.arith .shl .uint a b = .ok (a * 2 ^ b : Nat) := by
  have h1 : ¬ ((b : Int) < 0 ∨ (dm.width .uint : Int) ≤ b) := by omega
  simp only [DataModel.arith, h1, ite_false, DataModel.isSigned, Bool.false_eq_true, DataModel.convert]
  have e : ((a * 2 ^ b : Nat) : Int) % ((2 ^ dm.width .uint : Nat) : Int) = (a * 2 ^ b : Nat) := by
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
theorem REv.part (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit j : Nat} (hj : ((bit / 8 + j : Nat) : Int) ≤ dm.maxValue (pdKind dm))
    (hw : 8 * j + 8 ≤ dm.width .uint) :
    REv dm ctx env
      (let lv := elemLv dm (.int .uchar) lv (bit / 8 + j)
       let b : Expr := .cast (.int .uchar) (.int .uint)
         (if false then .vload .uchar lv else .load (.int .uchar) lv)
       if j == 0 then b else .binop .shl .uint b (.intConst .int (8 * j)))
      (.int .uint) (fun m => (r m).bind fun v => (m.ptrAdd v.toPtr ((bit / 8 + j : Nat) : Int) 1).bind fun p =>
        (readInt dm m .uchar p).map fun b => .int (b * 2 ^ (8 * j))) := by
  have hb := REv.byte hs hc h hj .uint
  have hW : (256 : Int) * 2 ^ (8 * j) ≤ 2 ^ dm.width .uint := by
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
      have : dm.convert .uint x = x := dm.convert_of_inRange _ _ (hs.sane.width _)
        ⟨by simp [DataModel.minValue, DataModel.isSigned]; omega,
         by simp [DataModel.maxValue, DataModel.isSigned]; omega⟩
      simp only [hw', Except.bind, hp', hx, Except.map, this]
  · have h0' : (j == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have hsh : dm.inRange .int ((8 * j : Nat) : Int) := by
      have e : dm.width .int = dm.width .uint := rfl
      have h1 := ipow_le (a := 8 * j + 7) (b := dm.width .int - 1) (by omega)
      have h2 : ((8 * j + 7 : Nat) : Int) < 2 ^ (8 * j + 7) := by
        exact_mod_cast Nat.lt_two_pow_self
      simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
        ↓reduceIte]
      have h3 : (0 : Int) ≤ 2 ^ (dm.width .int - 1) := Int.pow_nonneg (by decide)
      push_cast at h2 ⊢
      omega
    refine (REv.binop hs.sane hc hb (REv.const (k := .int) hc hsh) (by simp [DataModel.ArithOp.isShift])).mono
      fun m _ v hv => ?_
    obtain ⟨w, hw', hv⟩ := bind_ok.1 hv
    obtain ⟨p, hp', hv⟩ := bind_ok.1 hv
    cases hx : readInt dm m .uchar p with
    | error _ => simp [hx, Except.map] at hv
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hv
      subst hv
      obtain ⟨h1, h2⟩ := uchar_range (readInt_inRange hs.sane hx)
      have : dm.convert .uint x = x := dm.convert_of_inRange _ _ (hs.sane.width _)
        ⟨by simp [DataModel.minValue, DataModel.isSigned]; omega,
         by simp [DataModel.maxValue, DataModel.isSigned]; omega⟩
      have hxn : (x.toNat : Int) = x := Int.toNat_of_nonneg h1
      have hlt : x.toNat * 2 ^ (8 * j) < 2 ^ dm.width .uint := by
        have e : ((x.toNat * 2 ^ (8 * j) : Nat) : Int) < ((2 ^ dm.width .uint : Nat) : Int) := by
          have := Int.mul_le_mul_of_nonneg_right (show x + 1 ≤ 256 by omega) (Int.le_of_lt hp)
          push_cast
          rw [hxn]
          rw [Int.add_mul, Int.one_mul] at this
          omega
        exact_mod_cast e
      have hsl := arith_shl_u (dm := dm) (a := x.toNat) (b := 8 * j) (by omega) hlt
      rw [hxn] at hsl
      simp only [hw', Except.bind, hp', hx, Except.map, this, SV.toInt, hsl]
      push_cast
      rw [hxn]

/-- The bytes of a bit-field put together (`bitBytes`), as `bfRaw`. -/
theorem REv.bytes (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit w : Nat} (hwk : bitWork dm bit w = .uint) :
    ∀ n, 8 * (n + 1) ≤ dm.width .uint → ((bit / 8 + n : Nat) : Int) ≤ dm.maxValue (pdKind dm) →
      REv dm ctx env (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false
        (List.range (n + 1))) (.int .uint)
        (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (n + 1)).map .int)
  | 0, hw, hj => by
    have hp := REv.part (j := 0) hs hc h hj (by omega)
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
    have ih := REv.bytes hs hc h hwk n (by omega) (by omega)
    have hp := REv.part (j := n + 1) hs hc h hj (by omega)
    rw [List.range_succ, bitBytes_snoc _ _ _ _ (by simp [List.range_succ]), hwk]
    refine (REv.binop hs.sane hc ih hp (fun _ => rfl)).mono fun m _ v hv => ?_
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
        have hK : (2 : Nat) ^ (8 * (n + 1)) * 256 ≤ 2 ^ dm.width .uint := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
          rwa [show 8 * (n + 1 + 1) = 8 * (n + 1) + 8 by omega, Nat.pow_add] at this
        have hpk : 0 < (2 : Nat) ^ (8 * (n + 1)) := Nat.two_pow_pos _
        have ha3 : a.toNat < 2 ^ (8 * (n + 1)) := by
          have : ((a.toNat : Nat) : Int) < ((2 ^ (8 * (n + 1)) : Nat) : Int) := by
            rw [e1]; push_cast; exact ha2
          exact_mod_cast this
        have hx3 : x.toNat < 256 := by omega
        have hb1 : x.toNat * 2 ^ (8 * (n + 1)) < 2 ^ dm.width .uint := by
          have := Nat.mul_le_mul_right (2 ^ (8 * (n + 1))) (show x.toNat + 1 ≤ 256 by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 256] at this
          omega
        have hbor := arith_bor_u (dm := dm) (a := a.toNat) (b := x.toNat * 2 ^ (8 * (n + 1)))
          (by omega) hb1
        have hor : a.toNat ||| x.toNat * 2 ^ (8 * (n + 1)) = a.toNat + x.toNat * 2 ^ (8 * (n + 1)) := by
          rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha3, Nat.add_comm]
        rw [hor] at hbor
        push_cast at hbor
        rw [e1, e2] at hbor
        simp only [hx, Except.map, SV.toInt, hbor]

theorem width_uint : dm.width .uint = 8 * dm.sizeofInt := rfl

theorem inRange_int_small (hs : Sane dm) {x : Nat} (h : x < 8) : dm.inRange .int (x : Int) := by
  have hw : 8 ≤ dm.width .int := by
    have := hs.pos .int
    have e : dm.width .int = 8 * dm.sizeOf .int := rfl
    omega
  have h1 := ipow_le (a := 7) (b := dm.width .int - 1) (by omega)
  have h3 : (0 : Int) ≤ 2 ^ (dm.width .int - 1) := Int.pow_nonneg (by decide)
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    ↓reduceIte]
  have : (2 : Int) ^ 7 = 128 := rfl
  omega

theorem inRange_uint {x : Int} (h0 : 0 ≤ x) (h : x < 2 ^ dm.width .uint) : dm.inRange .uint x := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    Bool.false_eq_true, ↓reduceIte]
  omega

/-- The bits of a bit-field from its bytes (`bitField`): shifted to the
right by its first bit, and masked to its width. -/
theorem REv.bitField (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit w : Nat} (hw0 : 0 < w) (hwk : bit % 8 + w ≤ dm.width .uint)
    (hj : ((bit / 8 + bitCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    REv dm ctx env (Elab.bitField dm (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false
        (List.range (bitCount bit w))) bit w) (.int .uint)
      (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (bitCount bit w)).map fun x =>
        .int (x / 2 ^ (bit % 8) % 2 ^ w)) := by
  have hwk' : bitWork dm bit w = .uint := by simp [bitWork, hwk]
  have hW := width_uint (dm := dm)
  obtain ⟨n, hn⟩ : ∃ n, bitCount bit w = n + 1 := ⟨bitCount bit w - 1, by simp [bitCount]; omega⟩
  have h8 : 8 * (n + 1) ≤ dm.width .uint := by simp only [bitCount] at hn; omega
  have hb := REv.bytes hs hc h hwk' n h8 (by rw [hn] at hj; push_cast at hj ⊢; omega)
  rw [hn]
  have hsh := inRange_int_small hs.sane (Nat.mod_lt bit (by decide : 8 > 0))
  -- the bytes shifted to the right by the first bit
  have hshift : REv dm ctx env
      (if bit % 8 == 0 then bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false (List.range (n + 1))
       else .binop .shr .uint (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false (List.range (n + 1)))
         (.intConst .int (bit % 8 : Nat))) (.int .uint)
      (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (n + 1)).map fun x =>
        .int (x / 2 ^ (bit % 8))) := by
    by_cases h0 : bit % 8 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Int.pow_zero, Int.ediv_one]
      exact hb.mono fun m _ v hv => by simpa [Except.map] using hv
    · have h0' : (bit % 8 == 0) = false := by simpa using h0
      simp only [h0', Bool.false_eq_true, ↓reduceIte]
      refine (REv.binop hs.sane hc hb (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift])).mono
        fun m _ v hv => ?_
      obtain ⟨w', hw', hv⟩ := bind_ok.1 hv
      cases hx : bfRaw dm m w'.toPtr bit (n + 1) with
      | error _ => simp [hx, Except.map] at hv
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hv
        subst hv
        have := arith_shr_u (dm := dm) (a := x) (b := bit % 8) (by omega)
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
    have hm : dm.inRange .uint (2 ^ w - 1) := by
      rw [← e1]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hwk
      have h1 : 2 ^ w ≤ 2 ^ dm.width .uint := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 := Nat.two_pow_pos w
      apply inRange_uint (Int.natCast_nonneg _)
      have : ((2 ^ w - 1 : Nat) : Int) < ((2 ^ dm.width .uint : Nat) : Int) := by
        exact_mod_cast (show 2 ^ w - 1 < 2 ^ dm.width .uint by omega)
      simpa using this
    refine (REv.binop hs.sane hc hshift (REv.const hc hm) (fun _ => rfl)).mono fun m _ v hv => ?_
    obtain ⟨w', hw', hv⟩ := bind_ok.1 hv
    cases hx : bfRaw dm m w'.toPtr bit (n + 1) with
    | error _ => simp [hx, Except.map] at hv
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hv
      subst hv
      obtain ⟨hx1, hx2⟩ := bfRaw_range hs.sane hx
      have hy0 : 0 ≤ x / 2 ^ (bit % 8) := Int.ediv_nonneg hx1 (Int.pow_nonneg (by decide))
      have hy1 : x / 2 ^ (bit % 8) < 2 ^ dm.width .uint := by
        have := ipow_le (a := 8 * (n + 1)) (b := dm.width .uint) h8
        have := Int.ediv_le_self (2 ^ (bit % 8)) hx1
        omega
      have ey : (((x / 2 ^ (bit % 8)).toNat : Nat) : Int) = x / 2 ^ (bit % 8) := Int.toNat_of_nonneg hy0
      have hw2 : 2 ^ w - 1 < 2 ^ dm.width .uint := by
        have : 2 ^ w ≤ 2 ^ dm.width .uint := Nat.pow_le_pow_right (by decide) (by omega)
        have := Nat.two_pow_pos w
        omega
      have hband := arith_band_u (dm := dm) (a := (x / 2 ^ (bit % 8)).toNat) (b := 2 ^ w - 1)
        (by have : (((x / 2 ^ (bit % 8)).toNat : Nat) : Int) < ((2 ^ dm.width .uint : Nat) : Int) := by
              rw [ey]; push_cast; exact hy1
            exact_mod_cast this) hw2
      rw [e1, ey] at hband
      rw [Nat.and_two_pow_sub_one_eq_mod] at hband
      have e2 : (((x / 2 ^ (bit % 8)).toNat % 2 ^ w : Nat) : Int) = x / 2 ^ (bit % 8) % 2 ^ w := by
        push_cast; rw [ey]
      rw [e2] at hband
      simp only [hw', Except.bind, hx, Except.map, SV.toInt, hband]
/-! ## The value of a bit-field -/

/-- The type of the value of a bit-field of a type of `bfType` (`bitKind`,
§6.3.1.1p2): `int` for a signed type, which is no wider than `int`, as the
integer promotions keep its values (`Sane`); for an unsigned type `int` if
the width is less than that of `int`, else `unsigned int`. -/
theorem bfType_kind (hs : Sane dm) {k : IntKind} (hk : bfType k = true) {w : Nat}
    (hwk : w ≤ dm.width k) :
    (dm.isSigned k = true ∧ w ≤ dm.width .int ∧ bitKind dm k w = .int) ∨
      (dm.isSigned k = false ∧ bitKind dm k w = if w < dm.width .int then .int else .uint) := by
  have hpr : dm.promote k = .int ∨ dm.promote k = .uint := by
    cases k <;> simp only [bfType, Bool.false_eq_true] at hk <;>
      simp only [DataModel.promote, IntKind.rank, Nat.lt_irrefl, Nat.reduceLT, ↓reduceIte] <;>
      (try split) <;> simp
  have hr := hs.promote k
  have hWk := hs.width k
  have hW := hs.width .int
  have hI : dm.isSigned .int = true := rfl
  have hU : dm.isSigned .uint = false := rfl
  cases hsg : dm.isSigned k with
  | true =>
    refine .inl ⟨rfl, ?_⟩
    rcases hpr with hp | hp <;> rw [hp] at hr
    · refine ⟨Nat.le_trans hwk ?_, by simp [bitKind, hp]⟩
      rcases Nat.lt_or_ge (dm.width .int) (dm.width k) with hlt | hge
      · exfalso
        have h1 := hr.1
        have h2 := ipow_lt (a := dm.width .int - 1) (b := dm.width k - 1) (by omega)
        simp only [DataModel.minValue, hsg, hI, hU, ↓reduceIte] at h1
        omega
      · exact hge
    · exfalso
      have h1 := hr.1
      have h2 : (0 : Int) < 2 ^ (dm.width k - 1) := Int.pow_pos (by decide)
      simp only [DataModel.minValue, hsg, hI, hU, ↓reduceIte, Bool.false_eq_true] at h1
      omega
  | false =>
    refine .inr ⟨rfl, ?_⟩
    rcases hpr with hp | hp <;> rw [hp] at hr
    · have hlt : dm.width k < dm.width .int := by
        rcases Nat.lt_or_ge (dm.width k) (dm.width .int) with hlt | hge
        · exact hlt
        · exfalso
          have h1 := hr.2
          have h2 := ipow_lt (a := dm.width .int - 1) (b := dm.width k) (by omega)
          simp only [DataModel.maxValue, hsg, hI, hU, ↓reduceIte, Bool.false_eq_true] at h1
          omega
      simp [bitKind, hp, show w < dm.width .int by omega]
    · simp [bitKind, hp]


theorem width_int_uint : dm.width .int = dm.width .uint := rfl

/-- The value of a bit-field from its bits (`bitValue`), as `bfValue`. -/
theorem REv.bitValue (hs : PSane dm) (hc : ctx.dm = dm) {e : Expr} {R : Mem → Except UB Int}
    {w : Nat} {k : IntKind}
    (h : REv dm ctx env e (.int .uint) (fun m => (R m).map .int))
    (hr : ∀ m u, R m = .ok u → 0 ≤ u ∧ u < 2 ^ w) (hk : bfType k = true) (hw0 : 0 < w)
    (hwk : w ≤ dm.width k) :
    REv dm ctx env (Elab.bitValue dm .uint e w k) (.int (bitKind dm k w))
      (fun m => (R m).map fun u => .int (bfValue dm k w u)) := by
  have hW8 : 8 ≤ dm.width .int := by
    have := hs.sane.pos .int
    have e : dm.width .int = 8 * dm.sizeOf .int := rfl
    omega
  have hWu := width_int_uint (dm := dm)
  -- the value read, when it is a value of `int`
  have small : ∀ u : Int, 0 ≤ u → u < 2 ^ w → w < dm.width .int → dm.convert .int u = u := by
    intro u h0 h1 hlt
    apply dm.convert_of_inRange _ _ (hs.sane.width _)
    have := ipow_le (a := w) (b := dm.width .int - 1) (by omega)
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
      ↓reduceIte]
    have h3 : (0 : Int) ≤ 2 ^ (dm.width .int - 1) := Int.pow_nonneg (by decide)
    omega
  rcases bfType_kind hs.sane hk hwk with ⟨hsg, hwk', hbk⟩ | ⟨hsg, hbk⟩
  · -- a signed type: sign-extended from its width
    rw [hbk]
    unfold Elab.bitValue
    simp only [hbk, hsg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    rw [hWu] at hwk'
    by_cases hge : w ≥ dm.width .uint
    · -- all the bits of an `int`: its two's complement value
      simp only [hge, ↓reduceIte]
      have hweq : w = dm.width .int := by omega
      refine (REv.cast hs.sane hc h _).mono fun m _ v hv => ?_
      cases hu : R m with
      | error _ => simp [hu, Except.map] at hv
      | ok u =>
        simp only [hu, Except.map, Except.ok.injEq] at hv
        subst hv
        simp only [Except.map, Except.bind, SV.convTo_int, SV.toInt, bfValue, hsg, ↓reduceIte,
          DataModel.convert, show dm.isSigned .int = true from rfl, reduceCtorEq, hweq]
    · -- fewer: the bits with the top one flipped, less the top bit
      simp only [hge, ↓reduceIte]
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hv1 : v + 1 < dm.width .int := by omega
      have hpv : (2 : Int) ^ v < 2 ^ (dm.width .int - 1) := ipow_lt (by omega)
      have hp0 : (0 : Int) < 2 ^ v := Int.pow_pos (by decide)
      have hmu : dm.inRange .uint (2 ^ v) := inRange_uint (Int.le_of_lt hp0) (by
        rw [← hWu]; have := ipow_lt (a := v) (b := dm.width .int) (by omega); exact this)
      have hmi : dm.inRange .int (2 ^ v) := by
        simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
          ↓reduceIte]
        omega
      have hx := REv.binop hs.sane hc h (REv.const hc hmu) (fun _ => rfl) (op := .bxor)
      have hs1 := REv.binop hs.sane hc (REv.cast hs.sane hc hx (.int .uint) (k := .int))
        (REv.const hc hmi) (fun _ => rfl) (op := .sub)
      refine hs1.mono fun m _ v' hv => ?_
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
        have hlt2 : 2 ^ (v + 1) ≤ 2 ^ dm.width .uint := Nat.pow_le_pow_right (by decide) (by omega)
        have hxor := arith_bxor_u (dm := dm) (a := u.toNat) (b := 2 ^ v) (by omega)
          (by have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show v < v + 1 by omega); omega)
        have hy : u.toNat ^^^ 2 ^ v < 2 ^ (v + 1) := Nat.xor_lt_two_pow hun (Nat.pow_lt_pow_right (by decide) (by omega))
        have ey : ((u.toNat ^^^ 2 ^ v : Nat) : Int) - 2 ^ v = Int.bmod u (2 ^ (v + 1)) := by
          rw [xor_top hun, eu]
        have hyi : dm.inRange .int ((u.toNat ^^^ 2 ^ v : Nat) : Int) := by
          have : ((u.toNat ^^^ 2 ^ v : Nat) : Int) < ((2 ^ (v + 1) : Nat) : Int) := by exact_mod_cast hy
          have h2 := ipow_le (a := v + 1) (b := dm.width .int - 1) (by omega)
          simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
            ↓reduceIte]
          push_cast at this
          have h3 : (0 : Int) ≤ 2 ^ (dm.width .int - 1) := Int.pow_nonneg (by decide)
          omega
        have hconv : dm.convert .int ((u.toNat ^^^ 2 ^ v : Nat) : Int) = ((u.toNat ^^^ 2 ^ v : Nat) : Int) :=
          dm.convert_of_inRange _ _ (hs.sane.width _) hyi
        have hsub : dm.arith .sub .int ((u.toNat ^^^ 2 ^ v : Nat) : Int) (2 ^ v) =
            .ok (((u.toNat ^^^ 2 ^ v : Nat) : Int) - 2 ^ v) := by
          simp only [DataModel.arith, DataModel.wrapOrOverflow, DataModel.isSigned, ↓reduceIte]
          have : dm.inRange .int (((u.toNat ^^^ 2 ^ v : Nat) : Int) - 2 ^ v) := by
            simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
              ↓reduceIte] at hyi ⊢
            omega
          simp [this]
        have hpv' : ((2 ^ v : Nat) : Int) = 2 ^ v := by push_cast; rfl
        rw [eu, hpv'] at hxor
        simp only [Except.map, Except.bind, SV.convTo_int, SV.toInt, hxor, hconv, hsub, ey, bfValue,
          hsg, ↓reduceIte]
  · -- an unsigned type: `int` if its width is less than that of `int`
    rw [hbk]
    unfold Elab.bitValue
    simp only [hbk, hsg, Bool.not_false, ↓reduceIte]
    by_cases hlt : w < dm.width .int
    · simp only [hlt, ↓reduceIte]
      refine (REv.cast hs.sane hc h _).mono fun m _ v hv => ?_
      cases hu : R m with
      | error _ => simp [hu, Except.map] at hv
      | ok u =>
        simp only [hu, Except.map, Except.ok.injEq] at hv
        subst hv
        obtain ⟨h0, h1⟩ := hr m u hu
        simp only [Except.map, Except.bind, SV.convTo_int, SV.toInt, bfValue, hsg,
          Bool.false_eq_true, ↓reduceIte, small u h0 h1 hlt]
    · simp only [hlt, ↓reduceIte]
      refine h.mono fun m _ v hv => ?_
      cases hu : R m with
      | error _ => simp [hu, Except.map] at hv
      | ok u =>
        simp only [hu, Except.map, Except.ok.injEq] at hv
        subst hv
        simp [Except.map, bfValue, hsg]

theorem bfCount_eq (bit w : Nat) : bfCount bit w = bitCount bit w := rfl

/-- Reading a bit-field (`Elab.rval` of a bit-field that is not
`volatile`): the core expression gives the value `bfRead` gives, of the
promoted type (§6.3.1.1p2). -/
theorem REv.bitRead (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {bit w : Nat} {k : IntKind} (hk : bfType k = true) (hw0 : 0 < w)
    (hwk : w ≤ dm.width k) (hsw : bit % 8 + w ≤ dm.width .uint)
    (hj : ((bit / 8 + bitCount bit w : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    REv dm ctx env (Elab.bitValue dm (bitWork dm bit w)
        (bitLoad dm (fun i => elemLv dm (.int .uchar) lv i) bit w false) w k) (.int (bitKind dm k w))
      (fun m => (r m).bind fun v => (bfRaw dm m v.toPtr bit (bfCount bit w)).map fun x =>
        .int (bfValue dm k w (x / 2 ^ (bit % 8) % 2 ^ w))) := by
  have hwk' : bitWork dm bit w = .uint := by simp [bitWork, hsw]
  rw [hwk']
  unfold bitLoad
  let R : Mem → Except UB Int := fun m => (r m).bind fun v =>
    (bfRaw dm m v.toPtr bit (bitCount bit w)).map fun x => x / 2 ^ (bit % 8) % 2 ^ w
  have h1 : REv dm ctx env (Elab.bitField dm (bitBytes dm (fun i => elemLv dm (.int .uchar) lv i) bit w false
      (List.range (bitCount bit w))) bit w) (.int .uint) (fun m => (R m).map .int) := by
    refine (REv.bitField hs hc h hw0 hsw hj).mono fun m _ v hv => ?_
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
  refine (REv.bitValue hs hc h1 hr hk hw0 hwk).mono fun m _ v hv => ?_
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
theorem REv.bitsShifted (hs : PSane dm) (hc : ctx.dm = dm) {v : Expr} {R : Mem → Except UB Int}
    {bit w : Nat} {k : IntKind} (h : REv dm ctx env v (.int k) (fun m => (R m).map .int))
    (hr : ∀ m x, R m = .ok x → dm.inRange k x)
    (hk : bfType k = true) (hw0 : 0 < w) (hsw : bit % 8 + w ≤ dm.width .uint) :
    REv dm ctx env
      (let u : Expr := if k == .uint then v else .cast (.int k) (.int .uint) v
       let u := if w ≥ dm.width .uint then u else .binop .band .uint u (.intConst .uint (2 ^ w - 1))
       if bit % 8 == 0 then u else .binop .shl .uint u (.intConst .int (bit % 8 : Nat)))
      (.int .uint) (fun m => (R m).map fun x => .int (bfBits w x * 2 ^ (bit % 8))) := by
  have hW := width_uint (dm := dm)
  have hpw : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have hpW : (0 : Int) < 2 ^ dm.width .uint := Int.pow_pos (by decide)
  have hwW : (2 : Int) ^ w ≤ 2 ^ dm.width .uint := ipow_le (by omega)
  -- the value as an `unsigned int`
  have hu : REv dm ctx env (if k == .uint then v else .cast (.int k) (.int .uint) v) (.int .uint)
      (fun m => (R m).map fun x => .int (x % 2 ^ dm.width .uint)) := by
    by_cases hku : k = .uint
    · subst hku
      simp only [beq_self_eq_true, ↓reduceIte]
      refine h.mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy ⊢
        subst hy
        have := hr m x hx
        simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
          Bool.false_eq_true, ↓reduceIte] at this
        rw [Int.emod_eq_of_lt this.1 (by omega)]
    · have hku' : (k == .uint) = false := by simpa using hku
      simp only [hku', Bool.false_eq_true, ↓reduceIte]
      refine (REv.cast hs.sane hc h _).mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy
        subst hy
        simp [Except.map, Except.bind, SV.convTo_int, SV.toInt, DataModel.convert, DataModel.isSigned]
  have hdvd : (2 : Int) ^ w ∣ 2 ^ dm.width .uint := by
    rw [show dm.width .uint = w + (dm.width .uint - w) by omega, Int.pow_add]
    exact Int.dvd_mul_right _ _
  -- masked to the width
  have hm : REv dm ctx env
      (if w ≥ dm.width .uint then (if k == .uint then v else .cast (.int k) (.int .uint) v)
       else .binop .band .uint (if k == .uint then v else .cast (.int k) (.int .uint) v)
         (.intConst .uint (2 ^ w - 1)))
      (.int .uint) (fun m => (R m).map fun x => .int (bfBits w x)) := by
    by_cases hge : w ≥ dm.width .uint
    · simp only [hge, ↓reduceIte]
      have hweq : w = dm.width .uint := by omega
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
      have hmk : dm.inRange .uint (2 ^ w - 1) := inRange_uint (by omega) (by omega)
      refine (REv.binop hs.sane hc hu (REv.const hc hmk) (fun _ => rfl)).mono fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy
        subst hy
        have h0 : 0 ≤ x % 2 ^ dm.width .uint := Int.emod_nonneg _ (Int.ne_of_gt hpW)
        have h1 : x % 2 ^ dm.width .uint < 2 ^ dm.width .uint := Int.emod_lt_of_pos _ hpW
        have ey : (((x % 2 ^ dm.width .uint).toNat : Nat) : Int) = x % 2 ^ dm.width .uint :=
          Int.toNat_of_nonneg h0
        have hw2 : 2 ^ w - 1 < 2 ^ dm.width .uint := by
          have : 2 ^ w ≤ 2 ^ dm.width .uint := Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.two_pow_pos w
          omega
        have hband := arith_band_u (dm := dm) (a := (x % 2 ^ dm.width .uint).toNat) (b := 2 ^ w - 1)
          (by have : (((x % 2 ^ dm.width .uint).toNat : Nat) : Int) < ((2 ^ dm.width .uint : Nat) : Int) := by
                rw [ey]; push_cast; exact h1
              exact_mod_cast this) hw2
        rw [e1, ey, Nat.and_two_pow_sub_one_eq_mod] at hband
        have e2 : (((x % 2 ^ dm.width .uint).toNat % 2 ^ w : Nat) : Int) = x % 2 ^ w := by
          push_cast; rw [ey, Int.emod_emod_of_dvd _ hdvd]
        rw [e2] at hband
        simp only [Except.map, Except.bind, SV.toInt, hband, bfBits]
  -- shifted to the first bit
  by_cases h0 : bit % 8 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Int.pow_zero, Int.mul_one]
    exact hm
  · have h0' : (bit % 8 == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have hsh := inRange_int_small hs.sane (Nat.mod_lt bit (by decide : 8 > 0))
    refine (REv.binop hs.sane hc hm (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift])).mono
      fun m _ y hy => ?_
    cases hx : R m with
    | error _ => simp [hx, Except.map] at hy
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hy
      subst hy
      have hb0 : 0 ≤ bfBits w x := Int.emod_nonneg _ (Int.ne_of_gt hpw)
      have hb1 : bfBits w x < 2 ^ w := Int.emod_lt_of_pos _ hpw
      have eb : (((bfBits w x).toNat : Nat) : Int) = bfBits w x := Int.toNat_of_nonneg hb0
      have hlt : (bfBits w x).toNat * 2 ^ (bit % 8) < 2 ^ dm.width .uint := by
        have h1 : (bfBits w x).toNat < 2 ^ w := by
          have : (((bfBits w x).toNat : Nat) : Int) < ((2 ^ w : Nat) : Int) := by
            rw [eb]; push_cast; exact hb1
          exact_mod_cast this
        have h2 : (bfBits w x).toNat * 2 ^ (bit % 8) < 2 ^ w * 2 ^ (bit % 8) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        have h3 : 2 ^ w * 2 ^ (bit % 8) ≤ 2 ^ dm.width .uint := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hsl := arith_shl_u (dm := dm) (a := (bfBits w x).toNat) (b := bit % 8) (by omega) hlt
      rw [eb] at hsl
      simp only [Except.map, Except.bind, SV.toInt, hsl]
      push_cast
      rw [eb]

/-- The value of an assignment to a bit-field (`Elab.bitAssign`): the
value the bit-field has after it (§6.5.16p3), from the bits stored. -/
theorem REv.bitStored (hs : PSane dm) (hc : ctx.dm = dm) {e : Expr} {R : Mem → Except UB Int}
    {bit w : Nat} {k : IntKind}
    (h : REv dm ctx env e (.int .uint) (fun m => (R m).map fun x => .int (bfBits w x * 2 ^ (bit % 8))))
    (hk : bfType k = true) (hw0 : 0 < w) (hwk : w ≤ dm.width k) (hsw : bit % 8 + w ≤ dm.width .uint) :
    REv dm ctx env (Elab.bitValue dm .uint
        (if bit % 8 == 0 then e else .binop .shr .uint e (.intConst .int (bit % 8 : Nat))) w k)
      (.int (bitKind dm k w)) (fun m => (R m).map fun x => .int (bfValue dm k w (bfBits w x))) := by
  have hpw : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have hsr : REv dm ctx env
      (if bit % 8 == 0 then e else .binop .shr .uint e (.intConst .int (bit % 8 : Nat))) (.int .uint)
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
      have hsh := inRange_int_small hs.sane (Nat.mod_lt bit (by decide : 8 > 0))
      refine (REv.binop hs.sane hc h (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift])).mono
        fun m _ y hy => ?_
      cases hx : R m with
      | error _ => simp [hx, Except.map] at hy
      | ok x =>
        simp only [hx, Except.map, Except.ok.injEq] at hy
        subst hy
        have := arith_shr_u (dm := dm) (a := bfBits w x * 2 ^ (bit % 8)) (b := bit % 8) (by omega)
        have hp : (0 : Int) < 2 ^ (bit % 8) := Int.pow_pos (by decide)
        rw [Int.mul_ediv_cancel _ (Int.ne_of_gt hp)] at this
        simp only [Except.map, Except.bind, SV.toInt, this]
  refine (REv.bitValue hs hc hsr (fun m u hu => ?_) hk hw0 hwk).mono fun m _ y hy => ?_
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

theorem inRange_int_lt {x : Nat} (h : x < dm.width .int) : dm.inRange .int (x : Int) := by
  have h1 := ipow_le (a := x) (b := dm.width .int - 1) (by omega)
  have h2 : ((x : Nat) : Int) < 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : (0 : Int) ≤ 2 ^ (dm.width .int - 1) := Int.pow_nonneg (by decide)
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    ↓reduceIte]
  omega

/-- The part of the bits `U` that goes to byte `i` of the bytes of a
bit-field (`bitStores`): `U` shifted to the right by `8 * i`. -/
theorem REv.piece (hs : PSane dm) (hc : ctx.dm = dm) {us : Expr} {R : Mem → Except UB Int}
    (hus : REv dm ctx env us (.int .uint) (fun m => (R m).map .int))
    {i : Nat} (hi : 8 * i < dm.width .uint) :
    REv dm ctx env (if i == 0 then us else .binop .shr .uint us (.intConst .int (8 * i))) (.int .uint)
      (fun m => (R m).map fun U => .int (U / 2 ^ (8 * i))) := by
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Int.pow_zero, Int.ediv_one]
    exact hus
  · have h0' : (i == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ↓reduceIte]
    have hsh := inRange_int_lt (dm := dm) (x := 8 * i) (by rw [width_int_uint]; exact hi)
    push_cast at hsh
    refine (REv.binop hs.sane hc hus (REv.const hc hsh) (by simp [DataModel.ArithOp.isShift])).mono
      fun m _ y hy => ?_
    cases hx : R m with
    | error _ => simp [hx, Except.map] at hy
    | ok x =>
      simp only [hx, Except.map, Except.ok.injEq] at hy
      subst hy
      have := arith_shr_u (dm := dm) (a := x) (b := 8 * i) hi
      push_cast at this
      simp only [Except.map, Except.bind, SV.toInt, this]

/-- The new value of byte `i` of the bytes of a bit-field that the
elaborator stores (`bitStores`), as `bfByte`: from the bits `U` alone
for a byte that is all the bit-field's, else from them and the byte as
it was. -/
theorem REv.bitByte (hs : PSane dm) (hc : ctx.dm = dm) {lv : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env lv r) {us : Expr} {R : Mem → Except UB Int}
    (hus : REv dm ctx env us (.int .uint) (fun m => (R m).map .int))
    (hR : ∀ m U, R m = .ok U → 0 ≤ U ∧ U < 2 ^ dm.width .uint) {bit w i : Nat}
    (hi : 8 * i < bit % 8 + w) (hsw : bit % 8 + w ≤ dm.width .uint)
    (hj : ((bit / 8 + i : Nat) : Int) ≤ dm.maxValue (pdKind dm)) :
    REv dm ctx env
      (let lo := max (bit % 8) (8 * i) - 8 * i
       let hi := min (bit % 8 + w) (8 * i + 8) - 8 * i
       let lv' := elemLv dm (.int .uchar) lv (bit / 8 + i)
       let piece : Expr := if i == 0 then us else .binop .shr .uint us (.intConst .int (8 * i))
       let uc (e : Expr) : Expr := .cast (.int .uint) (.int .uchar) e
       if lo == 0 && hi == 8 then uc piece
       else
         let mask : Int := 2 ^ hi - 2 ^ lo
         let keep : Expr := .binop .band .uint
           (.cast (.int .uchar) (.int .uint) (.load (.int .uchar) lv')) (.intConst .uint (255 - mask))
         uc (.binop .bor .uint keep (.binop .band .uint piece (.intConst .uint mask))))
      (.int .uchar)
      (fun m => (R m).bind fun U =>
        if bfMask bit w i = 255 then .ok (.int (bfByte bit w i U.toNat 0))
        else (r m).bind fun v => (m.ptrAdd v.toPtr ((bit / 8 + i : Nat) : Int) 1).bind fun p =>
          (readInt dm m .uchar p).map fun b => .int (bfByte bit w i U.toNat b.toNat)) := by
  have hW := width_uint (dm := dm)
  have hp := REv.piece hs hc hus (i := i) (by omega)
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
    have hk1 : dm.inRange .uint (255 - ((bfMask bit w i : Nat) : Int)) := inRange_uint (by omega)
      (by have := ipow_le (a := 8) (b := dm.width .uint) (by omega)
          have : (2 : Int) ^ 8 = 256 := rfl
          omega)
    have hk2 : dm.inRange .uint ((bfMask bit w i : Nat) : Int) := inRange_uint (by omega)
      (by have := ipow_le (a := 8) (b := dm.width .uint) (by omega)
          have : (2 : Int) ^ 8 = 256 := rfl
          omega)
    have hkeep := REv.binop hs.sane hc (REv.byte hs hc h hj .uint) (REv.const hc hk1) (fun _ => rfl)
      (op := .band)
    have hpc := REv.binop hs.sane hc hp (REv.const hc hk2) (fun _ => rfl) (op := .band)
    refine (REv.cast hs.sane hc (REv.binop hs.sane hc hkeep hpc (fun _ => rfl) (op := .bor))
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
      have hcu : dm.convert .uint b = b := by
        rw [← eb]; apply dm.convert_of_inRange _ _ (hs.sane.width _)
        apply inRange_uint (by omega)
        have := ipow_le (a := 8) (b := dm.width .uint) (by omega)
        have : (2 : Int) ^ 8 = 256 := rfl
        omega
      have hW8' : 2 ^ 8 ≤ 2 ^ dm.width .uint := Nat.pow_le_pow_right (by decide) (show 8 ≤ dm.width .uint by omega)
      have hW8 : (256 : Nat) ≤ 2 ^ dm.width .uint := hW8'
      have hand1 := arith_band_u (dm := dm) (a := b.toNat) (b := 255 - bfMask bit w i) (by omega) (by omega)
      have hpn : U.toNat / 2 ^ (8 * i) < 2 ^ dm.width .uint := by
        have : (U.toNat : Int) < 2 ^ dm.width .uint := by rw [Int.toNat_of_nonneg hU0]; exact hU1
        have : U.toNat < 2 ^ dm.width .uint := by exact_mod_cast this
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
      have hand2 := arith_band_u (dm := dm) (a := U.toNat / 2 ^ (8 * i)) (b := bfMask bit w i) hpn (by omega)
      have hor := arith_bor_u (dm := dm) (a := b.toNat &&& (255 - bfMask bit w i))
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
