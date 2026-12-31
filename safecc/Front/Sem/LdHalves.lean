-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabPtr

/-!
# The two halves of a volatile `long double`

The implementation accesses a volatile object of type `long double` as two objects of
type `unsigned long long`, the low half first (`Sem.vevents`, `Elab.ldLoad`, `Elab.ldPut`;
§6.7.3p7: what an access is, is implementation-defined). Here: where the object has a value
(`readFlt`), each half has one, the two halves of the encoding, and the second one is found by a step of
one element from the first (§6.5.6p8).
-/
namespace safecc.Front.Sem
open safecc.C safecc.C.Interp safecc.Front.Elab
variable {dm : DataModel}

private theorem leBytes_split8 (v : Nat) :
    Mem.leBytes 16 v = Mem.leBytes 8 v ++ Mem.leBytes 8 (v / 2 ^ 64) := by
  have h : ∀ (a b v : Nat), Mem.leBytes (a + b) v = Mem.leBytes a v ++ Mem.leBytes b (v / 256 ^ a) := by
    intro a b
    induction a with
    | zero => intro v; simp [Mem.leBytes]
    | succ a ih =>
      intro v
      rw [show a + 1 + b = a + b + 1 by omega]
      simp only [Mem.leBytes, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
  exact h 8 8 v

/-- The bytes of an encoding of 128 bits are those of its halves. -/
theorem encodeInt_halves {b : Nat} (hb : b < 2 ^ 128) :
    Mem.encodeInt 16 (b : Int) = Mem.encodeInt 8 ((b % 2 ^ 64 : Nat) : Int) ++ Mem.encodeInt 8 ((b / 2 ^ 64 : Nat) : Int) := by
  have e1 : ((b : Int) % (2 : Int) ^ (8 * 16)).toNat = b := by omega
  have e2 : (((b % 2 ^ 64 : Nat) : Int) % (2 : Int) ^ (8 * 8)).toNat = b % 2 ^ 64 := by omega
  have e3 : (((b / 2 ^ 64 : Nat) : Int) % (2 : Int) ^ (8 * 8)).toNat = b / 2 ^ 64 := by omega
  have e4 : Mem.leBytes 8 (b % 2 ^ 64) = Mem.leBytes 8 b := by
    have h : ∀ (n v : Nat), Mem.leBytes n (v % 256 ^ n) = Mem.leBytes n v := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ih =>
        intro v
        have h1 : v % 256 ^ (n + 1) % 256 = v % 256 := Nat.mod_mod_of_dvd _ ⟨256 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        have h2 : v % 256 ^ (n + 1) / 256 = v / 256 % 256 ^ n := by
          rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
        simp only [Mem.leBytes, h1, h2, ih]
    exact h 8 b
  unfold Mem.encodeInt
  rw [e1, e2, e3, e4, leBytes_split8, List.map_append]

/-- A half of the encoding is a value of type `unsigned long long`, which its bytes give. -/
theorem decodeInt_half (hs : PSane dm) {x : Nat} (hx : x < 2 ^ 64) :
    Mem.decodeInt dm .ullong (Mem.encodeInt 8 (x : Int)) = .ok (x : Int) := by
  have hw : dm.width .ullong = 64 := by simp [DataModel.width, DataModel.sizeOf, hs.i64, DataModel.charBit]
  have e : ((x : Int) % (2 : Int) ^ (8 * 8)).toNat = x := by omega
  have h1 : Mem.byteValues (Mem.encodeInt 8 (x : Int)) = .ok (Mem.leBytes 8 x) := by
    unfold Mem.encodeInt; rw [e]; exact Mem.byteValues_map _ _
  unfold Mem.decodeInt
  rw [h1]
  simp only [bind, Except.bind, Mem.leValue_leBytes, reduceCtorEq, ↓reduceIte, pure, Except.pure]
  rw [show (256 : Nat) ^ 8 = 2 ^ 64 by decide, Nat.mod_eq_of_lt hx]
  exact congrArg Except.ok (dm.convert_of_inRange _ _ (hs.sane.width _) (by
    simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, hw, show dm.isSigned .ullong = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    omega))

/-- **The halves of a `long double` in memory** (§6.2.6.1p4): each reads as its half of the
encoding, and the second is one element of type `unsigned long long` after the first. -/
theorem readFlt_halves (hs : PSane dm) {m : Mem} {p : Pointer} {b : Nat} (h : readFlt m .longDouble p = .ok b) :
    b < 2 ^ 128 ∧ p.addr % 8 = 0 ∧ (∃ id, p.prov = .alloc id) ∧
      readInt dm m .ullong p = .ok ((b % 2 ^ 64 : Nat) : Int) ∧
      readInt dm m .ullong { p with addr := p.addr + 8 } = .ok ((b / 2 ^ 64 : Nat) : Int) ∧
      m.ptrAdd p 1 8 = .ok { p with addr := p.addr + 8 } := by
  unfold readFlt at h
  obtain ⟨bs, hld, h⟩ := mbind_ok.1 h
  obtain ⟨vs, h2, h3, h4⟩ := decodeFlt_ok h
  replace h4 := h4 rfl
  have hb : b < 2 ^ 128 := by
    have h5 := leValue_bound vs
    have h6 := byteValues_len h2
    rw [h4, show (Mem.encodeInt 16 (b : Int)).length = 16 by simp [Mem.encodeInt, Mem.leBytes_length]] at h6
    rw [h6, h3] at h5
    exact h5
  have hsz : dm.sizeOf .ullong = 8 := by simp [DataModel.sizeOf, hs.i64]
  change m.loadBytes p 16 16 = .ok bs at hld
  unfold Mem.loadBytes at hld
  obtain ⟨⟨id, off⟩, hck, hld⟩ := mbind_ok.1 hld
  obtain ⟨a, ha, hp, hlive, hkind, hlo, hhi, hal, rfl⟩ := Mem.check_some hck
  replace hal : p.addr % 16 = 0 := by simpa using hal
  simp only [ha, Except.ok.injEq] at hld
  have hck2 : ∀ d, d ≤ 8 → d % 8 = 0 → m.loadBytes { p with addr := p.addr + d } 8 8 = .ok ((bs.drop d).take 8) := by
    intro d hd hd8
    have hc : m.check { p with addr := p.addr + d } 8 8 = .ok (id, p.addr + d - a.base) := by
      unfold Mem.check
      simp only [hp, ha, hlive, hkind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      rw [if_neg (by omega), if_neg (by omega)]
    unfold Mem.loadBytes
    rw [hc]
    simp only [bind, Except.bind, ha, ← hld]
    rw [List.drop_take, List.take_take, List.drop_drop, show min 8 (16 - d) = 8 by omega,
      show p.addr + d - a.base = p.addr - a.base + d by omega]
  have hl : ∀ x : Nat, (Mem.encodeInt 8 (x : Int)).length = 8 := fun x => by simp [Mem.encodeInt, Mem.leBytes_length]
  rw [encodeInt_halves hb] at h4
  refine ⟨hb, by omega, ⟨id, hp⟩, ?_, ?_, ?_⟩
  · have := hck2 0 (by omega) rfl
    unfold readInt
    rw [hsz, show m.loadBytes p 8 8 = _ from this, h4, List.drop_zero, List.take_left' (hl _)]
    exact decodeInt_half hs (by omega)
  · have := hck2 8 (by omega) rfl
    unfold readInt
    rw [hsz, this, h4, List.drop_left' (hl _), List.take_of_length_le (by rw [hl]; omega)]
    exact decodeInt_half hs (by omega)
  · unfold Mem.ptrAdd Mem.objectOf
    simp only [hp, ha, hlive, hkind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, bind, Except.bind]
    rw [if_neg (by omega), if_neg (by omega)]
    rfl

end safecc.Front.Sem
