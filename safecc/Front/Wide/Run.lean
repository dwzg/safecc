-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Types

/-!
# Evaluations of the lowered program

`Run` says that an evaluation of the interpreter, given enough fuel, ends
with a result that meets a condition, or stops at a limit (`Lim`). It is
what the proof of the lowering says of the lowered program
(`docs/planning/11-wide.md`). Then the bytes of words and of pairs of
words.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

/-- The stop that the lowered program may have where the core program has
a result: it runs out of memory, since the calls of the functions for
64-bit integers need room (§5.2.4.1). -/
def Lim : Stop → Prop
  | .outOfMemory => True
  | _ => False

/-- With enough fuel, `c` ends from the memory `m` as `P` says, or, if `L`
allows it, runs out of memory. -/
def Run (L : Prop) {α : Type} (c : Nat → M α) (m : Mem) (P : α → Mem → Prop) : Prop :=
  ∃ N, (L ∧ ∃ e, Lim e ∧ ∀ f, N ≤ f → c f m = .error e) ∨
    ∃ a m', (∀ f, N ≤ f → c f m = .ok (a, m')) ∧ P a m'

theorem Run.mono {L : Prop} {α : Type} {c : Nat → M α} {m : Mem} {P Q : α → Mem → Prop} (h : Run L c m P)
    (hpq : ∀ a m', P a m' → Q a m') : Run L c m Q := by
  obtain ⟨N, h | ⟨a, m', h, hp⟩⟩ := h
  · exact ⟨N, .inl h⟩
  · exact ⟨N, .inr ⟨a, m', h, hpq a m' hp⟩⟩

theorem Run.bind {L : Prop} {α β : Type} {c : Nat → M α} {d : Nat → α → M β} {m : Mem} {P : α → Mem → Prop}
    {Q : β → Mem → Prop} (h : Run L c m P) (hd : ∀ a m', P a m' → Run L (fun f => d f a) m' Q) :
    Run L (fun f => c f >>= d f) m Q := by
  obtain ⟨N, ⟨hL, e, he, h⟩ | ⟨a, m', h, hp⟩⟩ := h
  · refine ⟨N, .inl ⟨hL, e, he, fun f hf => ?_⟩⟩
    simp only [Bind.bind, StateT.bind, Except.bind, h f hf]
  · obtain ⟨K, ⟨hL, e, he, h'⟩ | ⟨b, m'', h', hq⟩⟩ := hd a m' hp
    · refine ⟨max N K, .inl ⟨hL, e, he, fun f hf => ?_⟩⟩
      simp only [Bind.bind, StateT.bind, Except.bind, h f (by omega)]
      exact h' f (by omega)
    · refine ⟨max N K, .inr ⟨b, m'', fun f hf => ?_, hq⟩⟩
      simp only [Bind.bind, StateT.bind, Except.bind, h f (by omega)]
      exact h' f (by omega)

theorem Run.pure {L : Prop} {α : Type} {a : α} {m : Mem} {P : α → Mem → Prop} (h : P a m) :
    Run L (fun _ => (Pure.pure a : M α)) m P := ⟨0, .inr ⟨a, m, fun _ _ => rfl, h⟩⟩

/-- One unit of fuel for the evaluation itself. -/
theorem Run.succ {L : Prop} {α : Type} {c d : Nat → M α} {m : Mem} {P : α → Mem → Prop}
    (h : ∀ f, c (f + 1) = d f) (hd : Run L d m P) : Run L c m P := by
  obtain ⟨N, ⟨hL, e, he, hd⟩ | ⟨a, m', hd, hp⟩⟩ := hd
  · refine ⟨N + 1, .inl ⟨hL, e, he, fun f hf => ?_⟩⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [h]; exact hd g (by omega)
  · refine ⟨N + 1, .inr ⟨a, m', fun f hf => ?_, hp⟩⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [h]; exact hd g (by omega)

/-- What an action gives: a result that meets the condition, or, if `L`
allows it, a limit. -/
def Does (L : Prop) {α : Type} (x : Act α) (m : Mem) (P : α → Mem → Prop) : Prop :=
  (L ∧ ∃ e, x m = .error e ∧ Lim e.toStop) ∨ ∃ a m', x m = .ok (a, m') ∧ P a m'

theorem Does.ok {L : Prop} {α : Type} {x : Act α} {m m' : Mem} {a : α} {P : α → Mem → Prop}
    (h : x m = .ok (a, m')) (hp : P a m') : Does L x m P := .inr ⟨a, m', h, hp⟩

theorem Does.lim {L : Prop} {α : Type} {x : Act α} {m : Mem} {e : Fault} {P : α → Mem → Prop}
    (h : x m = .error e) (he : Lim e.toStop) (hL : L) : Does L x m P := .inl ⟨hL, e, h, he⟩

theorem Does.mono {L : Prop} {α : Type} {x : Act α} {m : Mem} {P Q : α → Mem → Prop} (h : Does L x m P)
    (hpq : ∀ a m', P a m' → Q a m') : Does L x m Q := by
  rcases h with h | ⟨a, m', h, hp⟩
  · exact .inl h
  · exact .inr ⟨a, m', h, hpq a m' hp⟩

theorem Does.congr {L : Prop} {α : Type} {x y : Act α} {m : Mem} {P : α → Mem → Prop} (e : x m = y m)
    (h : Does L y m P) : Does L x m P := by
  unfold Does at h ⊢
  rw [e]; exact h

theorem Does.pure {L : Prop} {α : Type} {a : α} {m : Mem} {P : α → Mem → Prop} (h : P a m) :
    Does L (Pure.pure a) m P := .inr ⟨a, m, rfl, h⟩

theorem Does.bind {L : Prop} {α β : Type} {x : Act α} {y : α → Act β} {m : Mem} {P : α → Mem → Prop}
    {Q : β → Mem → Prop} (h : Does L x m P) (hy : ∀ a m', P a m' → Does L (y a) m' Q) :
    Does L (x >>= y) m Q := by
  rcases h with ⟨hL, e, h, he⟩ | ⟨a, m', h, hp⟩
  · exact .inl ⟨hL, e, by simp only [Bind.bind, StateT.bind, Except.bind, h], he⟩
  · rcases hy a m' hp with ⟨hL, e, h', he⟩ | ⟨b, m'', h', hq⟩
    · exact .inl ⟨hL, e, by simp only [Bind.bind, StateT.bind, Except.bind, h]; exact h', he⟩
    · exact .inr ⟨b, m'', by simp only [Bind.bind, StateT.bind, Except.bind, h]; exact h', hq⟩

theorem Run.act {L : Prop} {α : Type} {x : Act α} {m : Mem} {P : α → Mem → Prop} (h : Does L x m P) :
    Run L (fun _ => safecc.C.act x) m P := by
  rcases h with ⟨hL, e, h, he⟩ | ⟨a, m', h, hp⟩
  · exact ⟨0, .inl ⟨hL, _, he, fun _ _ => by simp only [safecc.C.act, h]⟩⟩
  · exact ⟨0, .inr ⟨a, m', fun _ _ => by simp only [safecc.C.act, h], hp⟩⟩

/-- An action after an evaluation. -/
theorem Run.andThen {L : Prop} {α β : Type} {c : Nat → M α} {x : α → Act β} {m : Mem} {P : α → Mem → Prop}
    {Q : β → Mem → Prop} (h : Run L c m P) (hx : ∀ a m', P a m' → Does L (x a) m' Q) :
    Run L (fun f => c f >>= fun a => safecc.C.act (x a)) m Q :=
  h.bind fun a m' hp => Run.act (hx a m' hp)

/-- A computation that does not run out of memory. -/
theorem Run.strong {L : Prop} {α : Type} {c : Nat → M α} {m : Mem} {P : α → Mem → Prop} (h : Run True c m P)
    (hL : L ∨ ∀ f, c f m ≠ .error .outOfMemory) : Run L c m P := by
  obtain ⟨N, ⟨-, e, he, h⟩ | h⟩ := h
  · rcases hL with hL | hL
    · exact ⟨N, .inl ⟨hL, e, he, h⟩⟩
    · refine absurd ?_ (hL N)
      rw [h N (Nat.le_refl N)]
      cases e <;> first | rfl | exact he.elim
  · exact ⟨N, .inr h⟩

/-! ## Words -/

/-- The bytes `bs` hold the word `n`: four bytes with its value, whatever
their provenance (§6.2.6.2). -/
def W (n : Nat) (bs : List MemByte) : Prop :=
  bs.length = 4 ∧ ∃ vs, Mem.byteValues bs = .ok vs ∧ Mem.leValue vs = n

theorem byteValues_len : ∀ {bs : List MemByte} {vs : List UInt8},
    Mem.byteValues bs = .ok vs → vs.length = bs.length
  | [], _, h => by simp only [Mem.byteValues] at h; cases h; rfl
  | .uninit :: _, _, h => by simp only [Mem.byteValues] at h; cases h
  | .byte v _ :: bs, _, h => by
    simp only [Mem.byteValues, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i vs hv
      cases h
      simp [byteValues_len hv]

theorem leValue_lt : ∀ vs : List UInt8, Mem.leValue vs < 256 ^ vs.length
  | [] => by simp [Mem.leValue]
  | v :: vs => by
    have := leValue_lt vs
    have := v.toNat_lt
    simp only [Mem.leValue, List.length_cons, Nat.pow_succ]
    omega

theorem W.lt {n : Nat} {bs : List MemByte} (h : W n bs) : n < 4294967296 := by
  obtain ⟨h1, vs, h2, rfl⟩ := h
  have := leValue_lt vs
  rw [byteValues_len h2, h1] at this
  exact this

theorem byteValues_append : ∀ (as bs : List MemByte), Mem.byteValues (as ++ bs) =
    (Mem.byteValues as).bind fun vs => (Mem.byteValues bs).map fun ws => vs ++ ws
  | [], bs => by
    simp only [List.nil_append, Mem.byteValues, Except.bind]
    cases Mem.byteValues bs <;> rfl
  | .uninit :: as, bs | .indet :: as, bs => by
    simp only [List.cons_append, Mem.byteValues, Except.bind]
  | .byte v _ :: as, bs => by
    simp only [List.cons_append, Mem.byteValues, byteValues_append as bs, bind]
    cases Mem.byteValues as with
    | error e => rfl
    | ok vs => cases Mem.byteValues bs <;> rfl

theorem leValue_append : ∀ (vs ws : List UInt8), Mem.leValue (vs ++ ws) =
    Mem.leValue vs + 256 ^ vs.length * Mem.leValue ws
  | [], ws => by simp [Mem.leValue]
  | v :: vs, ws => by
    simp only [List.cons_append, Mem.leValue, leValue_append vs ws, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ _)]
    omega

/-- The bytes `bs` hold the two words `lo` and `hi`. -/
def LL (lo hi : Nat) (bs : List MemByte) : Prop := ∃ a b, bs = a ++ b ∧ W lo a ∧ W hi b

theorem LL.length {lo hi : Nat} {bs : List MemByte} (h : LL lo hi bs) : bs.length = 8 := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  simp [ha.1, hb.1]

/-- Eight bytes with the value of two words. -/
theorem LL_iff {lo hi : Nat} {bs : List MemByte} : LL lo hi bs ↔ lo < 4294967296 ∧ hi < 4294967296 ∧
    bs.length = 8 ∧ ∃ vs, Mem.byteValues bs = .ok vs ∧ Mem.leValue vs = lo + 4294967296 * hi := by
  constructor
  · rintro ⟨a, b, rfl, ha, hb⟩
    refine ⟨ha.lt, hb.lt, by simp [ha.1, hb.1], ?_⟩
    obtain ⟨h1, vs, h2, rfl⟩ := ha
    obtain ⟨h3, ws, h4, rfl⟩ := hb
    refine ⟨vs ++ ws, by rw [byteValues_append, h2, h4]; rfl, ?_⟩
    rw [leValue_append, byteValues_len h2, h1]
  · rintro ⟨hl, hh, h8, vs, h1, h2⟩
    refine ⟨bs.take 4, bs.drop 4, (List.take_append_drop ..).symm, ?_⟩
    have h := h1
    rw [← List.take_append_drop 4 bs, byteValues_append] at h
    cases ha : Mem.byteValues (bs.take 4) with
    | error e => rw [ha] at h; cases h
    | ok as =>
      cases hb : Mem.byteValues (bs.drop 4) with
      | error e => rw [ha, hb] at h; cases h
      | ok cs =>
        rw [ha, hb] at h
        have h : as ++ cs = vs := Except.ok.inj h
        have la : as.length = 4 := by rw [byteValues_len ha]; simp; omega
        have l1 := leValue_lt as
        rw [← h, leValue_append, la] at h2
        rw [la] at l1
        exact ⟨⟨by simp; omega, as, ha, by omega⟩, ⟨by simp; omega, cs, hb, by omega⟩⟩

theorem byteValues_encodeInt (n : Nat) (v : Int) :
    Mem.byteValues (Mem.encodeInt n v) = .ok (Mem.leBytes n (v % (2 : Int) ^ (8 * n)).toNat) :=
  Mem.byteValues_map _ _

/-- The encoding of an integer in four bytes is a word. -/
theorem W_encodeInt (v : Int) : W (v % 4294967296).toNat (Mem.encodeInt 4 v) := by
  refine ⟨by simp [Mem.encodeInt, Mem.leBytes_length], _, byteValues_encodeInt 4 v, ?_⟩
  rw [Mem.leValue_leBytes]
  exact Nat.mod_eq_of_lt (by omega)

/-- The encoding of an integer in eight bytes is that of its two words. -/
theorem LL_encodeInt (v : Int) : LL ((v % 18446744073709551616).toNat % 4294967296)
    ((v % 18446744073709551616).toNat / 4294967296) (Mem.encodeInt 8 v) := by
  refine LL_iff.2 ⟨by omega, by omega, by simp [Mem.encodeInt, Mem.leBytes_length], _,
    byteValues_encodeInt 8 v, ?_⟩
  rw [Mem.leValue_leBytes]
  have : (v % (2 : Int) ^ (8 * 8)).toNat < 256 ^ 8 := by omega
  rw [Nat.mod_eq_of_lt this]
  show (v % 18446744073709551616).toNat = _
  omega

end safecc.Front.Wide
