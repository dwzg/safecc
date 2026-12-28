-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Rep

/-!
# Evaluations that end, and the operators

`Run` says that an evaluation of the interpreter, given enough fuel, ends
with a result that meets a condition, or finds no room for an object or a
frame (`Stop.outOfMemory`, a limit of the platform, §5.2.4.1): it has no
undefined behaviour, is not stuck, and does not go on for ever. Then the
operators and conversions of `safecc.Front.Fp.Vc` against those of the
interpreter.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

variable {ctx : Ctx Stmt}

/-- With enough fuel, `c` ends from the memory `m` as `P` says, or runs out
of memory. -/
def Run {α : Type} (c : Nat → M α) (m : Mem) (P : α → Mem → Prop) : Prop :=
  ∃ N, (∀ f, N ≤ f → c f m = .error .outOfMemory) ∨
    ∃ a m', (∀ f, N ≤ f → c f m = .ok (a, m')) ∧ P a m'

theorem Run.mono {α : Type} {c : Nat → M α} {m : Mem} {P Q : α → Mem → Prop} (h : Run c m P)
    (hpq : ∀ a m', P a m' → Q a m') : Run c m Q := by
  obtain ⟨N, h | ⟨a, m', h, hp⟩⟩ := h
  · exact ⟨N, .inl h⟩
  · exact ⟨N, .inr ⟨a, m', h, hpq a m' hp⟩⟩

theorem Run.bind {α β : Type} {c : Nat → M α} {d : Nat → α → M β} {m : Mem} {P : α → Mem → Prop}
    {Q : β → Mem → Prop} (h : Run c m P) (hd : ∀ a m', P a m' → Run (fun f => d f a) m' Q) :
    Run (fun f => c f >>= d f) m Q := by
  obtain ⟨N, h | ⟨a, m', h, hp⟩⟩ := h
  · refine ⟨N, .inl fun f hf => ?_⟩
    simp only [Bind.bind, StateT.bind, Except.bind, h f hf]
  · obtain ⟨K, h' | ⟨b, m'', h', hq⟩⟩ := hd a m' hp
    · refine ⟨max N K, .inl fun f hf => ?_⟩
      simp only [Bind.bind, StateT.bind, Except.bind, h f (by omega)]
      exact h' f (by omega)
    · refine ⟨max N K, .inr ⟨b, m'', fun f hf => ?_, hq⟩⟩
      simp only [Bind.bind, StateT.bind, Except.bind, h f (by omega)]
      exact h' f (by omega)

theorem Run.pure {α : Type} {a : α} {m : Mem} {P : α → Mem → Prop} (h : P a m) :
    Run (fun _ => (pure a : M α)) m P := ⟨0, .inr ⟨a, m, fun _ _ => rfl, h⟩⟩

/-- One unit of fuel for the evaluation itself. -/
theorem Run.succ {α : Type} {c d : Nat → M α} {m : Mem} {P : α → Mem → Prop}
    (h : ∀ f, c (f + 1) = d f) (hd : Run d m P) : Run c m P := by
  obtain ⟨N, hd | ⟨a, m', hd, hp⟩⟩ := hd
  · refine ⟨N + 1, .inl fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [h]; exact hd g (by omega)
  · refine ⟨N + 1, .inr ⟨a, m', fun f hf => ?_, hp⟩⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [h]; exact hd g (by omega)

theorem Run.act {α : Type} {x : Act α} {a : α} {m m' : Mem} {P : α → Mem → Prop}
    (h : x m = .ok (a, m')) (hp : P a m') : Run (fun _ => safecc.C.act x) m P :=
  ⟨0, .inr ⟨a, m', fun _ _ => by simp only [safecc.C.act, h], hp⟩⟩

theorem Run.actOom {α : Type} {x : Act α} {m : Mem} {P : α → Mem → Prop}
    (h : x m = .error .outOfMemory) : Run (fun _ => safecc.C.act x) m P :=
  ⟨0, .inl fun _ _ => by simp only [safecc.C.act, h, Fault.toStop]⟩

/-- An action after an evaluation. -/
theorem Run.andThen {α β : Type} {c : Nat → M α} {x : α → Act β} {m : Mem} {P : α → Mem → Prop}
    {Q : β → Mem → Prop} (h : Run c m P)
    (hx : ∀ a m', P a m' → ∃ b m'', x a m' = .ok (b, m'') ∧ Q b m'') :
    Run (fun f => c f >>= fun a => safecc.C.act (x a)) m Q :=
  h.bind fun a m' hp => by
    obtain ⟨b, m'', h1, h2⟩ := hx a m' hp
    exact Run.act h1 h2

/-! ## The operators -/

/-- The number a value is, in the interpreter. -/
def V.val : V → Int
  | .i32 z | .i64 z => z
  | .u32 n | .u64 n => n
  | _ => 0

/-- The left operand of an operator has the kind of the operation
(§6.3.1.8). -/
theorem bin_left {ρ : List Pointer} {op : DataModel.ArithOp} {k : IntKind} {a b : V}
    (h : (V.bin op k a b).1) (m : Mem) : asIntOf k (conc ρ a) m = .ok (a.val, m) := by
  unfold V.bin at h
  split at h <;> first
    | exact h.elim
    | (obtain ⟨rfl, h⟩ := h; rfl)

theorem cmp_left {ρ : List Pointer} {op : DataModel.CmpOp} {k : IntKind} {a b : V}
    (h : (V.cmp op k a b).1) (m : Mem) : asIntOf k (conc ρ a) m = .ok (a.val, m) := by
  unfold V.cmp at h
  split at h <;> first
    | exact h.elim
    | (subst h; rfl)

section ops

variable {dm : DataModel} (hd : DmOk dm)
include hd

omit hd in
theorem bits_unsigned {k : IntKind} {w : Nat} (hk : dm.isSigned k = false) (hw : dm.width k = w)
    {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    dm.ofBits k (dm.toBits k a &&& dm.toBits k b) = ((a &&& b : Nat) : Int) ∧
    dm.ofBits k (dm.toBits k a ||| dm.toBits k b) = ((a ||| b : Nat) : Int) ∧
    dm.ofBits k (dm.toBits k a ^^^ dm.toBits k b) = ((a ^^^ b : Nat) : Int) := by
  subst hw
  simp [DataModel.ofBits, DataModel.toBits, hk, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem bits_int {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : inI32 a) (hb' : inI32 b) :
    dm.ofBits .int (dm.toBits .int a &&& dm.toBits .int b) = ((a.toNat &&& b.toNat : Nat) : Int) ∧
    dm.ofBits .int (dm.toBits .int a ||| dm.toBits .int b) = ((a.toNat ||| b.toNat : Nat) : Int) ∧
    inI32 ((a.toNat ||| b.toNat : Nat) : Int) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have w := (widths hd).1
  unfold inI32 at ha' hb'
  have h1 : n < 2 ^ 31 := by omega
  have h2 : k < 2 ^ 31 := by omega
  have h3 : n &&& k < 2 ^ 31 := Nat.and_lt_two_pow _ h2
  have h4 : n ||| k < 2 ^ 31 := Nat.or_lt_two_pow h1 h2
  unfold DataModel.ofBits DataModel.toBits
  simp only [DataModel.isSigned, ↓reduceIte, BitVec.toInt_eq_toNat_cond, BitVec.toNat_and,
    BitVec.toNat_or, BitVec.ofInt_natCast, BitVec.toNat_ofNat, w, Int.toNat_natCast]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  exact ⟨rfl, rfl, by unfold inI32; omega⟩

omit hd in
/-- An unsigned operator gives the value of `opU` (§6.2.5p9, §6.5.5p5). -/
theorem opU_sound {k : IntKind} {w : Nat} (hk : dm.isSigned k = false) (hb : k ≠ .bool)
    (hw : dm.width k = w) {op : DataModel.ArithOp} {a b : Nat} (ha : a < 2 ^ w) (hb' : b < 2 ^ w)
    (h : (opU (2 ^ w) op a b).1) :
    dm.arith op k a b = .ok ((opU (2 ^ w) op a b).2 : Int) ∧ (opU (2 ^ w) op a b).2 < 2 ^ w ∧
      op.isShift = false := by
  have hpos := Nat.two_pow_pos w
  have hc : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have hconv : ∀ x : Int, dm.convert k x = x % ((2 ^ w : Nat) : Int) := fun x => by
    unfold DataModel.convert; simp only [hb, ite_false, hk, Bool.false_eq_true, hw, hc]
  have hwr : ∀ x : Int, dm.wrapOrOverflow k x = .ok (x % ((2 ^ w : Nat) : Int)) := fun x => by
    unfold DataModel.wrapOrOverflow; simp only [hk, Bool.false_eq_true, ite_false, hconv]
  obtain ⟨b1, b2, b3⟩ := bits_unsigned hk hw ha hb'
  unfold opU wsub at h ⊢
  cases op <;> first
    | exact h.elim
    | simp only [DataModel.arith, hwr, b1, b2, b3, DataModel.ArithOp.isShift]
  · exact ⟨by congr 1, Nat.mod_lt _ hpos, trivial⟩
  · refine ⟨?_, Nat.mod_lt _ hpos, trivial⟩
    congr 1
    have : ((a + 2 ^ w - b : Nat) : Int) = (a : Int) - b + ((2 ^ w : Nat) : Int) := by omega
    rw [Int.natCast_emod, this, Int.add_emod_right]
  · exact ⟨by congr 1, Nat.mod_lt _ hpos, trivial⟩
  · have hlt : a / b < 2 ^ w := Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha
    have hr : dm.inRange k ((a : Int).tdiv b) := by
      rw [← Int.ofNat_tdiv]
      unfold DataModel.inRange DataModel.minValue DataModel.maxValue
      simp only [hk, ite_false, Bool.false_eq_true, hw, ← hc]
      generalize a / b = q at *
      omega
    refine ⟨?_, hlt, trivial⟩
    rw [ite_eq_right (by simp only at h; omega), ite_eq_left (by simpa using hr), Int.ofNat_tdiv]
  · exact ⟨trivial, Nat.and_lt_two_pow _ hb', trivial⟩
  · exact ⟨trivial, Nat.or_lt_two_pow ha hb', trivial⟩
  · exact ⟨trivial, Nat.xor_lt_two_pow ha hb', trivial⟩

omit hd in
theorem shU_sound {k : IntKind} {w : Nat} (hk : dm.isSigned k = false) (hb : k ≠ .bool)
    (hw : dm.width k = w) {op : DataModel.ArithOp} {a : Nat} {s : Int} (ha : a < 2 ^ w)
    (h : (shU w op a s).1) :
    dm.arith op k a s = .ok ((shU w op a s).2 : Int) ∧ (shU w op a s).2 < 2 ^ w ∧
      op.isShift = true := by
  have hpos := Nat.two_pow_pos w
  have hc : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  have hconv : ∀ x : Int, dm.convert k x = x % ((2 ^ w : Nat) : Int) := fun x => by
    unfold DataModel.convert; simp only [hb, ite_false, hk, Bool.false_eq_true, hw, hc]
  unfold shU at h ⊢
  cases op <;> first
    | exact h.elim
    | (simp only at h
       simp only [DataModel.arith, hw, hk, Bool.false_eq_true, ite_false, hconv,
         DataModel.ArithOp.isShift]
       rw [ite_eq_right (by omega)])
  · refine ⟨?_, Nat.mod_lt _ hpos, trivial⟩
    congr 1
  · refine ⟨?_, Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha, trivial⟩
    congr 1

theorem opI_sound {op : DataModel.ArithOp} {a b : Int} (ha : inI32 a) (hb : inI32 b)
    (h : (opI op a b).1) : dm.arith op .int a b = .ok (opI op a b).2 ∧ inI32 (opI op a b).2 := by
  have w := (widths hd).1
  have hwr : ∀ x : Int, inI32 x → dm.wrapOrOverflow .int x = .ok x := fun x hx => by
    unfold DataModel.wrapOrOverflow
    simp only [DataModel.isSigned, ite_true, (inRange_int hd x).2 hx, decide_true]
  unfold opI at h ⊢
  cases op <;> first
    | exact h.elim
    | simp only at h
      simp only [DataModel.arith]
  · exact ⟨hwr _ h, h⟩
  · exact ⟨hwr _ h, h⟩
  · rw [ite_eq_right h.1]
    simp only [(inRange_int hd _).2 h.2, decide_true, ite_true]
    exact ⟨trivial, h.2⟩
  · rw [ite_eq_right (by omega)]
    simp only [DataModel.isSigned, ite_true, (inRange_int hd _).2 h.2.2.2, h.2.2.1, decide_true,
      and_self]
    exact ⟨trivial, h.2.2.2⟩
  · rw [ite_eq_right (by omega)]
    refine ⟨rfl, ?_⟩
    unfold inI32 at ha ⊢
    have hp : (0 : Int) < 2 ^ b.toNat := Int.pow_pos (by decide)
    constructor
    · apply Int.le_ediv_of_mul_le hp
      have : (-2147483648 : Int) * 2 ^ b.toNat ≤ -2147483648 * 1 :=
        Int.mul_le_mul_of_nonpos_left (by decide) (by omega)
      omega
    · apply Int.ediv_lt_of_lt_mul hp
      have : (2147483648 : Int) * 1 ≤ 2147483648 * 2 ^ b.toNat :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
      omega
  · refine ⟨by rw [(bits_int hd h.1 h.2 ha hb).1], ?_⟩
    have : a.toNat &&& b.toNat ≤ a.toNat := Nat.and_le_left
    unfold inI32 at ha ⊢
    omega
  · obtain ⟨-, h1, h2⟩ := bits_int hd h.1 h.2 ha hb
    exact ⟨by rw [h1], h2⟩

/-- An operator gives the value of `V.bin` (§6.5.5 to §6.5.12). -/
theorem bin_sound (hc : ctx.dm = dm) {ρ : List Pointer} {n : Nat} {op : DataModel.ArithOp} {k : IntKind}
    {a b : V} (ha : a.good n) (hb : b.good n) (h : (V.bin op k a b).1) (m1 : Mem) :
    binopVal ctx op k a.val (conc ρ b) m1 = .ok (conc ρ (V.bin op k a b).2, m1) ∧
      (V.bin op k a b).2.good n ∧ (V.bin op k a b).2.num := by
  have w := widths hd
  subst hc
  unfold V.bin at h ⊢
  split at h
  · obtain ⟨rfl, h⟩ := h
    simp only [V.good] at ha hb
    obtain ⟨h1, h2, h3⟩ := opU_sound (k := .ullong) (w := 64) rfl (by decide) w.2.2.2 ha hb h
    refine ⟨?_, h2, trivial⟩
    simp [V.val, binopVal, h3, conc, asIntOf, h1, liftUB, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure]
  · obtain ⟨rfl, h⟩ := h
    simp only [V.good] at ha hb
    obtain ⟨h1, h2, h3⟩ := shU_sound (k := .ullong) (w := 64) rfl (by decide) w.2.2.2 ha h
    refine ⟨?_, h2, trivial⟩
    simp [V.val, binopVal, h3, conc, asPromInt, h1, liftUB, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure]
  · obtain ⟨rfl, h⟩ := h
    simp only [V.good] at ha hb
    obtain ⟨h1, h2, h3⟩ := opU_sound (k := .uint) (w := 32) rfl (by decide) w.2.1 ha hb h
    refine ⟨?_, h2, trivial⟩
    simp [V.val, binopVal, h3, conc, asIntOf, h1, liftUB, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure]
  · obtain ⟨rfl, h⟩ := h
    simp only [V.good] at ha hb
    obtain ⟨h1, h2⟩ := opI_sound hd ha hb h
    refine ⟨?_, h2, trivial⟩
    cases hs : op.isShift <;>
      simp [V.val, binopVal, conc, asPromInt, asIntOf, hs, h1, liftUB, bind, StateT.bind, Except.bind, pure,
        StateT.pure, Except.pure]
  · exact h.elim

theorem neg_sound (hc : ctx.dm = dm) {ρ : List Pointer} {n : Nat} {op : UnOp} {k : IntKind} {a : V}
    (ha : a.good n) (h : (V.neg op k a).1) (m : Mem) :
    unopVal ctx op k (conc ρ a) m = .ok (conc ρ (V.neg op k a).2, m) ∧ (V.neg op k a).2.good n ∧
      (V.neg op k a).2.num := by
  subst hc
  unfold V.neg at h ⊢
  split at h
  · obtain ⟨rfl, rfl, h⟩ := h
    refine ⟨?_, h, trivial⟩
    simp [unopVal, conc, asIntOf, DataModel.neg, DataModel.wrapOrOverflow, DataModel.isSigned,
      (inRange_int hd _).2 h, liftUB, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  · exact h.elim

/-- A conversion gives the value of `V.cast` (§6.3.1.3). -/
theorem cast_sound (hc : ctx.dm = dm) {ρ : List Pointer} {n : Nat} {t : CType} {v : V}
    (hv : v.good n) (h : (V.cast t v).1) (m : Mem) :
    castVal ctx t (conc ρ v) m = .ok (conc ρ (V.cast t v).2, m) ∧ (V.cast t v).2.good n ∧
      (V.cast t v).2.num ∧ (V.cast t v).2.hasTy t := by
  subst hc
  have w := widths hd
  have u64 : ∀ z : Int, ctx.dm.convert .ullong z = ((z % 18446744073709551616).toNat : Int) := fun z => by
    have : 0 ≤ z % 18446744073709551616 := Int.emod_nonneg _ (by decide)
    unfold DataModel.convert
    simp only [DataModel.isSigned, w.2.2.2]
    rw [Int.toNat_of_nonneg this]; rfl
  have u32 : ∀ z : Int, ctx.dm.convert .uint z = ((z % 4294967296).toNat : Int) := fun z => by
    have : 0 ≤ z % 4294967296 := Int.emod_nonneg _ (by decide)
    unfold DataModel.convert
    simp only [DataModel.isSigned, w.2.1]
    rw [Int.toNat_of_nonneg this]; rfl
  have g64 : ∀ z : Int, (z % 18446744073709551616).toNat < 18446744073709551616 := fun z => by omega
  have g32 : ∀ z : Int, (z % 4294967296).toNat < 4294967296 := fun z => by omega
  unfold V.cast at h ⊢
  split at h
  · split at h
    · exact ⟨by simp only [conc, castVal, u64]; rfl, g64 _, trivial, trivial⟩
    · exact ⟨by simp only [conc, castVal, u64]; rfl, g64 _, trivial, trivial⟩
    · rename_i n
      simp only [V.good] at hv
      have h' : n < 18446744073709551616 := by omega
      exact ⟨by simp only [conc, castVal, conv_ullong hd h']; rfl, h', trivial, trivial⟩
    · exact ⟨by simp only [conc, castVal, conv_ullong hd hv]; rfl, hv, trivial, trivial⟩
    · exact h.elim
  · split at h
    · exact ⟨by simp only [conc, castVal, u32]; rfl, g32 _, trivial, trivial⟩
    · refine ⟨?_, Nat.mod_lt _ (by decide), trivial, trivial⟩
      simp only [conc, castVal, u32]
      rfl
    · exact ⟨by simp only [conc, castVal, conv_uint hd hv]; rfl, hv, trivial, trivial⟩
    · exact h.elim
  · split at h
    · exact ⟨by simp only [conc, castVal, conv_int hd hv]; rfl, hv, trivial, trivial⟩
    · have : inI32 (_ : Nat) := ⟨by omega, by exact Int.ofNat_lt.2 h⟩
      exact ⟨by simp only [conc, castVal, conv_int hd this]; rfl, this, trivial, trivial⟩
    · have : inI32 (_ : Nat) := ⟨by omega, by exact Int.ofNat_lt.2 h⟩
      exact ⟨by simp only [conc, castVal, conv_int hd this]; rfl, this, trivial, trivial⟩
    · exact h.elim
  · split at h
    · have : inI64 _ := ⟨Int.le_trans (by decide) hv.1, Int.lt_trans hv.2 (by decide)⟩
      exact ⟨by simp only [conc, castVal, conv_llong hd this]; rfl, this, trivial, trivial⟩
    · exact ⟨by simp only [conc, castVal, conv_llong hd hv]; rfl, hv, trivial, trivial⟩
    · simp only [V.good] at hv
      have : inI64 (_ : Nat) := ⟨by omega, Int.lt_trans (Int.ofNat_lt.2 hv) (by decide)⟩
      exact ⟨by simp only [conc, castVal, conv_llong hd this]; rfl, this, trivial, trivial⟩
    · refine ⟨?_, ?_, trivial, trivial⟩
      · have e : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
        have hb : ∀ z : Int, ctx.dm.convert .llong z = Int.bmod z 18446744073709551616 := fun z => by
          unfold DataModel.convert
          simp only [DataModel.isSigned, w.2.2.1, e, reduceCtorEq, ite_false, ite_true]
        simp only [conc, castVal, hb]
        rfl
      · exact ⟨Int.le_bmod (show 0 < 18446744073709551616 by decide),
          Int.bmod_lt (show 0 < 18446744073709551616 by decide)⟩
    · exact h.elim
  · exact h.elim

theorem const_sound (hc : ctx.dm = dm) {ρ : List Pointer} {n : Nat} {k : IntKind} {v : Int}
    (h : (constV k v).1) (m : Mem) :
    constVal ctx k v m = .ok (conc ρ (constV k v).2, m) ∧ (constV k v).2.good n := by
  subst hc
  unfold constV at h ⊢
  split at h
  · exact ⟨by simp only [constVal, (inRange_int hd v).2 h, conc]; rfl, h⟩
  · refine ⟨?_, show v.toNat < _ by omega⟩
    simp only [constVal, (inRange_uint hd v).2 h, conc, Int.toNat_of_nonneg h.1]; rfl
  · refine ⟨?_, show v.toNat < _ by omega⟩
    simp only [constVal, (inRange_ullong hd v).2 h, conc, Int.toNat_of_nonneg h.1]; rfl
  · exact ⟨by simp only [constVal, (inRange_llong hd v).2 h, conc]; rfl, h⟩
  · exact h.elim

end ops

theorem ofProp_good (p : Prop) [Decidable p] (n : Nat) : (ofProp p).good n := by
  unfold ofProp
  split
  · show inI32 1; unfold inI32; decide
  · show inI32 0; unfold inI32; decide

theorem intVal_ofProp (ρ : List Pointer) (p : Prop) [Decidable p] :
    intVal (decide p) = conc ρ (ofProp p) := by
  unfold intVal ofProp conc; by_cases h : p <;> simp [h]

theorem cmp_sound {ρ : List Pointer} {n : Nat} {op : DataModel.CmpOp} {k : IntKind} {a b : V}
    (h : (V.cmp op k a b).1) (m1 : Mem) :
    cmpVal op k a.val (conc ρ b) m1 = .ok (conc ρ (V.cmp op k a b).2, m1) ∧
      (V.cmp op k a b).2.good n ∧ (V.cmp op k a b).2.num := by
  have hn : ∀ (op : DataModel.CmpOp) (x y : Nat), (Value.int .int (DataModel.cmp op x y) = conc ρ (cmpN op x y)) ∧
      (cmpN op x y).good n ∧ (cmpN op x y).num := fun op x y => by
    cases op <;> refine ⟨?_, ofProp_good _ _, trivial⟩ <;>
      simp only [cmpN, ofProp, conc, DataModel.cmp, DataModel.cmpBool, decide_eq_true_eq] <;>
      congr 1 <;> split <;> split <;> omega
  have hi : ∀ (op : DataModel.CmpOp) (x y : Int), (Value.int .int (DataModel.cmp op x y) = conc ρ (cmpI op x y)) ∧
      (cmpI op x y).good n ∧ (cmpI op x y).num := fun op x y => by
    cases op <;> refine ⟨?_, ofProp_good _ _, trivial⟩ <;>
      simp only [cmpI, ofProp, conc, DataModel.cmp, DataModel.cmpBool, decide_eq_true_eq]
  unfold V.cmp at h ⊢
  split at h
  · subst h; refine ⟨?_, (hn op _ _).2⟩; rw [← (hn op _ _).1]; rfl
  · subst h; refine ⟨?_, (hn op _ _).2⟩; rw [← (hn op _ _).1]; rfl
  · subst h; refine ⟨?_, (hi op _ _).2⟩; rw [← (hi op _ _).1]; rfl
  · subst h; refine ⟨?_, (hi op _ _).2⟩; rw [← (hi op _ _).1]; rfl
  · exact h.elim

/-- A number as a condition (§6.8.4.1p2). -/
theorem truth_sound {ρ : List Pointer} {v : V} (h : v.num) (m : Mem) :
    truth (conc ρ v) m = .ok (decide v.truth, m) := by
  cases v <;> first
    | exact h.elim
    | simp [truth, conc, V.truth, pure, StateT.pure, Except.pure, bne, BEq.beq]

theorem sel_eq (p : Prop) [Decidable p] (a b : V) : V.sel p a b = if p then a else b := by
  unfold V.sel
  split <;> split <;> rfl

end safecc.Front.Fp
