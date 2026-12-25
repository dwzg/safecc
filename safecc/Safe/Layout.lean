-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# The safe profile: the layout of aggregates

An object of the profile is an integer object or an aggregate of them: an
array (C17 §6.2.5p20), a structure or a union (§6.7.2.1) whose elements
and members are such objects. This file says which integer objects an
aggregate consists of (`Leaf`), which subobjects a subscript or a member
access designates (`Sub`), and what the check asks of a type (`okType`)
so that these integer objects lie inside the aggregate, are aligned as
their types require (§6.2.8), and do not overlap (§6.7.2.1p15: the
members of a structure are allocated in order; §6.2.5p20: the elements of
an array one after the other), or overlap at one offset with one size,
as the members of a union may (§6.7.2.1p16, `KSame`).

The layout itself is the semantics' (`sizeAlign`, `memberOffset?`); the
check reads it and does not trust how it was computed.
-/

namespace safecc.Safe

open safecc.C

section

variable (dm : DataModel) (tenv : TypeEnv)

/-- An integer object of kind `k` at offset `o` of an object of the given
type: the object itself, or one of an element of an array (§6.2.5p20), or
one of a member of a structure (§6.7.2.1p15) or of a union (§6.7.2.1p16).
The members of a union overlap, so its integer objects may too. -/
inductive Leaf : CType → Nat → IntKind → Prop
  | int (k : IntKind) : Leaf (.int k) 0 k
  | elem {t : CType} {n s a i o : Nat} {k : IntKind} : sizeAlign dm tenv t = some (s, a) → i < n →
      Leaf t o k → Leaf (.array t n) (i * s + o) k
  | mem {ck : CompositeKind} {tag f : String} {mo o : Nat} {tm : CType} {k : IntKind} :
      memberOffset? tenv ck tag f = some (mo, tm) → Leaf tm o k →
      Leaf (.composite ck tag) (mo + o) k

/-- A subobject at offset `o` of an object of type `T`: the object, an
element of a subobject that is an array (§6.5.2.1p2), or a member of a
subobject that is a structure or a union (§6.5.2.3p3). -/
inductive Sub (T : CType) : Nat → CType → Prop
  | root : Sub T 0 T
  | elem {t : CType} {n s a i o : Nat} : Sub T o (.array t n) → sizeAlign dm tenv t = some (s, a) →
      i < n → Sub T (o + i * s) t
  | mem {ck : CompositeKind} {tag f : String} {mo o : Nat} {tm : CType} :
      Sub T o (.composite ck tag) → memberOffset? tenv ck tag f = some (mo, tm) → Sub T (o + mo) tm

/-- What the profile asks of the type of an object: an integer type, an
array of at least one element of such a type, a structure whose members
have such types, lie inside it one after the other, and are aligned
(§6.2.8p1, §6.7.2.1p15), or a union whose members have such types and
overlap as `union` says (§6.7.2.1p16). -/
inductive Wf : CType → Prop
  | int (k : IntKind) : Wf (.int k)
  | arr {t : CType} {n s a : Nat} : Wf t → sizeAlign dm tenv t = some (s, a) → 0 < n →
      s % a = 0 → Wf (.array t n)
  | struct {tag : String} {ci : CompositeInfo} : tenv.find? .struct tag = some ci → 0 < ci.size →
      0 < ci.align → ci.size % ci.align = 0 →
      (∀ f mo tm, memberOffset? tenv .struct tag f = some (mo, tm) → Wf tm) →
      (∀ f mo tm, memberOffset? tenv .struct tag f = some (mo, tm) →
        ∃ s a, sizeAlign dm tenv tm = some (s, a) ∧ mo % a = 0 ∧ ci.align % a = 0 ∧
          mo + s ≤ ci.size) →
      (∀ f1 f2 mo1 t1 mo2 t2 s1 a1 s2 a2, memberOffset? tenv .struct tag f1 = some (mo1, t1) →
        memberOffset? tenv .struct tag f2 = some (mo2, t2) →
        sizeAlign dm tenv t1 = some (s1, a1) → sizeAlign dm tenv t2 = some (s2, a2) →
        f1 = f2 ∨ mo1 + s1 ≤ mo2 ∨ mo2 + s2 ≤ mo1) →
      Wf (.composite .struct tag)
  /-- A union (§6.7.2.1p16): its members lie at its start, inside it and
  aligned; none has an integer object of type `_Bool`; and an integer
  object of a member that starts inside another member is one of that
  one too, of the same size. So two integer objects of the union that
  overlap are at one offset and of one size, and a store to one of them
  writes every byte of the other (§6.2.6.1p7). -/
  | union {tag : String} {ci : CompositeInfo} : tenv.find? .union tag = some ci → 0 < ci.size →
      0 < ci.align → ci.size % ci.align = 0 →
      (∀ f mo tm, memberOffset? tenv .union tag f = some (mo, tm) → Wf tm) →
      (∀ f mo tm, memberOffset? tenv .union tag f = some (mo, tm) →
        mo = 0 ∧ ∃ s a, sizeAlign dm tenv tm = some (s, a) ∧ ci.align % a = 0 ∧ s ≤ ci.size) →
      (∀ f mo tm o k, memberOffset? tenv .union tag f = some (mo, tm) → Leaf dm tenv tm o k →
        k ≠ .bool) →
      (∀ f1 f2 mo1 t1 mo2 t2 s1 a1 o2 k2, memberOffset? tenv .union tag f1 = some (mo1, t1) →
        memberOffset? tenv .union tag f2 = some (mo2, t2) → sizeAlign dm tenv t1 = some (s1, a1) →
        Leaf dm tenv t2 o2 k2 → o2 < s1 → ∃ k1, Leaf dm tenv t1 o2 k1 ∧ dm.sizeOf k1 = dm.sizeOf k2) →
      Wf (.composite .union tag)

/-- Two integer types one integer object of the profile may be read as:
the same one, or two of one size of which neither is `_Bool`. Every byte
pattern is a value of such a type (§6.2.6.2), so what is written as one
is read as the other (§6.5.2.3p3, footnote 95); not so for `_Bool`
(§6.2.6.1p5). -/
def KSame (k1 k2 : IntKind) : Prop :=
  dm.sizeOf k1 = dm.sizeOf k2 ∧ (k1 = k2 ∨ (k1 ≠ .bool ∧ k2 ≠ .bool))

variable {dm tenv}

theorem KSame.refl (k : IntKind) : KSame dm k k := ⟨rfl, .inl rfl⟩

theorem KSame.symm {k1 k2 : IntKind} (h : KSame dm k1 k2) : KSame dm k2 k1 :=
  ⟨h.1.symm, h.2.imp Eq.symm And.symm⟩

theorem KSame.trans {k1 k2 k3 : IntKind} (h : KSame dm k1 k2) (h' : KSame dm k2 k3) :
    KSame dm k1 k3 := by
  refine ⟨h.1.trans h'.1, ?_⟩
  rcases h.2 with rfl | ⟨a, b⟩
  · exact h'.2
  · rcases h'.2 with rfl | ⟨_, c⟩
    · exact .inr ⟨a, b⟩
    · by_cases e : k1 = k3
      · exact .inl e
      · exact .inr ⟨a, c⟩

/-- A subobject of a subobject is a subobject, at the sum of the offsets. -/
theorem Sub.trans {T U V : CType} {o o' : Nat} (h : Sub dm tenv T o U) (h' : Sub dm tenv U o' V) :
    Sub dm tenv T (o + o') V := by
  induction h' with
  | root => exact h
  | elem _ hs hi ih => rw [← Nat.add_assoc]; exact .elem ih hs hi
  | mem _ hm ih => rw [← Nat.add_assoc]; exact .mem ih hm

/-- A pointer has no subobject but itself (§6.2.5p20: a pointer type is
not an aggregate type). -/
theorem Sub.root_ne_pointer {T U : CType} {o : Nat} (h : Sub dm tenv T o U)
    (hU : ∀ q V, U ≠ .pointer q V) : ∀ q V, T ≠ .pointer q V := by
  induction h with
  | root => exact hU
  | elem _ _ _ ih => exact ih nofun
  | mem _ _ ih => exact ih nofun

/-- An integer object of a subobject is one of the object. -/
theorem Sub.leaf {T t : CType} {o : Nat} (h : Sub dm tenv T o t) :
    ∀ {o' : Nat} {k : IntKind}, Leaf dm tenv t o' k → Leaf dm tenv T (o + o') k := by
  induction h with
  | root => intro o' k hl; rw [Nat.zero_add]; exact hl
  | elem _ hs hi ih =>
    intro o' k hl
    rw [Nat.add_assoc]
    exact ih (Leaf.elem hs hi hl)
  | mem _ hm ih =>
    intro o' k hl
    rw [Nat.add_assoc]
    exact ih (Leaf.mem hm hl)

/-- A subobject of integer type is an integer object of the object. -/
theorem Sub.leaf_int {T : CType} {o : Nat} {k : IntKind} (h : Sub dm tenv T o (.int k)) :
    Leaf dm tenv T o k := by
  have := h.leaf (Leaf.int k)
  rwa [Nat.add_zero] at this

theorem sizeAlign_comp {ck : CompositeKind} {tag : String} {ci : CompositeInfo}
    (h : tenv.find? ck tag = some ci) :
    sizeAlign dm tenv (.composite ck tag) = some (ci.size, ci.align) := by
  simp [sizeAlign, h]

theorem sizeAlign_struct {tag : String} {ci : CompositeInfo}
    (h : tenv.find? .struct tag = some ci) :
    sizeAlign dm tenv (.composite .struct tag) = some (ci.size, ci.align) := sizeAlign_comp h

theorem memberOffset_find {ck : CompositeKind} {tag f : String} {r : Nat × CType}
    (h : memberOffset? tenv ck tag f = some r) : ∃ ci, tenv.find? ck tag = some ci := by
  unfold memberOffset? at h
  cases hf : tenv.find? ck tag with
  | none => rw [hf] at h; cases h
  | some ci => exact ⟨ci, rfl⟩

theorem sizeAlign_array {t : CType} {n s a : Nat} (h : sizeAlign dm tenv t = some (s, a))
    (hn : 0 < n) : sizeAlign dm tenv (.array t n) = some (n * s, a) := by
  simp [sizeAlign, Nat.pos_iff_ne_zero.mp hn, h]

/-- The size and the alignment of a type of the profile are positive. -/
theorem Wf.pos (hpos : ∀ k, 0 < dm.sizeOf k) {T : CType} (h : Wf dm tenv T) :
    ∀ {S A : Nat}, sizeAlign dm tenv T = some (S, A) → 0 < S ∧ 0 < A := by
  induction h with
  | int k =>
    intro S A hs
    cases hs
    exact ⟨hpos k, hpos k⟩
  | arr _ hs hn _ ih =>
    intro S A hS
    rw [sizeAlign_array hs hn] at hS
    cases hS
    obtain ⟨h1, h2⟩ := ih hs
    exact ⟨Nat.mul_pos hn h1, h2⟩
  | struct hf h1 h2 _ _ _ _ _ =>
    intro S A hS
    rw [sizeAlign_struct hf] at hS
    cases hS
    exact ⟨h1, h2⟩
  | union hf h1 h2 _ _ _ _ _ _ =>
    intro S A hS
    rw [sizeAlign_comp hf] at hS
    cases hS
    exact ⟨h1, h2⟩

/-- A type of the profile has a size. -/
theorem Wf.size {T : CType} (h : Wf dm tenv T) : ∃ S A, sizeAlign dm tenv T = some (S, A) := by
  cases h with
  | int k => exact ⟨_, _, rfl⟩
  | arr _ hs hn _ => exact ⟨_, _, sizeAlign_array hs hn⟩
  | struct hf _ _ _ _ _ _ => exact ⟨_, _, sizeAlign_struct hf⟩
  | union hf _ _ _ _ _ _ _ => exact ⟨_, _, sizeAlign_comp hf⟩

theorem mod_trans {a b c : Nat} (h1 : a % b = 0) (h2 : b % c = 0) : a % c = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h1))

theorem mod_add {a b c : Nat} (h1 : a % c = 0) (h2 : b % c = 0) : (a + b) % c = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2))

theorem mod_mul {a c : Nat} (i : Nat) (h : a % c = 0) : (i * a) % c = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_mul_left a i))

/-- Element `i` of `n` elements of `s` bytes ends within them. -/
theorem elem_le {i n : Nat} (s : Nat) (h : i < n) : i * s + s ≤ n * s := by
  have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

/-- An integer object of an object lies inside it, at an offset that is a
multiple of its size, and the alignment of the object is one too: where
the object is aligned, the integer object is (§6.2.8). -/
theorem Leaf.bounds {T : CType} {o : Nat} {k : IntKind}
    (hl : Leaf dm tenv T o k) : Wf dm tenv T → ∀ {S A : Nat}, sizeAlign dm tenv T = some (S, A) →
      o + dm.sizeOf k ≤ S ∧ o % dm.sizeOf k = 0 ∧ A % dm.sizeOf k = 0 := by
  induction hl with
  | int k =>
    intro _ S A hS
    cases hS
    exact ⟨by omega, Nat.zero_mod _, Nat.mod_self _⟩
  | @elem t n s a i o k hs hi _ ih =>
    intro hw S A hS
    cases hw with
    | arr hwt hs' hn hsa =>
      rw [hs] at hs'
      cases hs'
      rw [sizeAlign_array hs hn] at hS
      cases hS
      obtain ⟨h1, h2, h3⟩ := ih hwt hs
      have := elem_le s hi
      exact ⟨by omega, mod_add (mod_mul i (mod_trans hsa h3)) h2, h3⟩
  | @mem ck tag f mo o tm k hm _ ih =>
    intro hw S A hS
    cases hw with
    | struct hf _ _ _ hwm hnum _ =>
      rw [sizeAlign_struct hf] at hS
      cases hS
      obtain ⟨s, a, hsm, hmo, hal, hle⟩ := hnum f mo tm hm
      obtain ⟨h1, h2, h3⟩ := ih (hwm f mo tm hm) hsm
      exact ⟨by omega, mod_add (mod_trans hmo h3) h2, mod_trans hal h3⟩
    | union hf _ _ _ hwm hnum _ _ =>
      rw [sizeAlign_comp hf] at hS
      cases hS
      obtain ⟨rfl, s, a, hsm, hal, hle⟩ := hnum f mo tm hm
      obtain ⟨h1, h2, h3⟩ := ih (hwm f 0 tm hm) hsm
      exact ⟨by omega, by rw [Nat.zero_add]; exact h2, mod_trans hal h3⟩

/-- Two integer objects of an object are at one offset, of one size and
of types one may be read as the other (`KSame`: the same one, unless they
are of members of a union), or they do not overlap. -/
theorem Leaf.apart {T : CType} {o1 : Nat} {k1 : IntKind}
    (h1 : Leaf dm tenv T o1 k1) : Wf dm tenv T → ∀ {o2 : Nat} {k2 : IntKind}, Leaf dm tenv T o2 k2 →
      (o1 = o2 ∧ KSame dm k1 k2) ∨ o1 + dm.sizeOf k1 ≤ o2 ∨ o2 + dm.sizeOf k2 ≤ o1 := by
  induction h1 with
  | int k =>
    intro _ o2 k2 h2
    cases h2
    exact .inl ⟨rfl, KSame.refl _⟩
  | @elem t n s a i o k hs hi hl ih =>
    intro hw o2 k2 h2
    cases hw with
    | arr hwt hs' hn hsa =>
      cases h2 with
      | @elem _ _ s2 a2 i2 o2' _ hs2 hi2 hl2 =>
        rw [hs] at hs2
        cases hs2
        have b1 := (hl.bounds hwt hs).1
        have b2 := (hl2.bounds hwt hs).1
        rcases Nat.lt_trichotomy i i2 with hlt | heq | hgt
        · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at this
          exact .inr (.inl (by omega))
        · subst heq
          rcases ih hwt hl2 with ⟨e1, e2⟩ | h | h
          · exact .inl ⟨by rw [e1], e2⟩
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
        · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hgt)
          rw [Nat.succ_mul] at this
          exact .inr (.inr (by omega))
  | @mem ck tag f mo o tm k hm hl ih =>
    intro hw o2 k2 h2
    cases hw with
    | union hf _ _ _ hwm hnum hnb hcomp =>
      cases h2 with
      | @mem _ _ f2 mo2 o2' tm2 _ hm2 hl2 =>
        obtain ⟨e1, s1, a1, hs1, -, -⟩ := hnum f mo tm hm
        obtain ⟨e2, -⟩ := hnum f2 mo2 tm2 hm2
        subst e1 e2
        have b1 := (hl.bounds (hwm f 0 tm hm) hs1).1
        by_cases hlt : o2' < s1
        · obtain ⟨k', hl', hsz⟩ := hcomp f f2 0 tm 0 tm2 s1 a1 o2' k2 hm hm2 hs1 hl2 hlt
          rcases ih (hwm f 0 tm hm) hl' with ⟨e, hks⟩ | h | h
          · exact .inl ⟨by rw [e], hks.1.trans hsz,
              .inr ⟨hnb f 0 tm o k hm hl, hnb f2 0 tm2 o2' k2 hm2 hl2⟩⟩
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
        · exact .inr (.inl (by omega))
    | struct hf _ _ _ hwm hnum hdis =>
      cases h2 with
      | @mem _ _ f2 mo2 o2' tm2 _ hm2 hl2 =>
        obtain ⟨s1, a1, hs1, -, -, -⟩ := hnum f mo tm hm
        obtain ⟨s2, a2, hs2, -, -, -⟩ := hnum f2 mo2 tm2 hm2
        have b1 := (hl.bounds (hwm f mo tm hm) hs1).1
        have b2 := (hl2.bounds (hwm f2 mo2 tm2 hm2) hs2).1
        rcases hdis f f2 mo tm mo2 tm2 s1 a1 s2 a2 hm hm2 hs1 hs2 with rfl | h | h
        · rw [hm] at hm2
          cases hm2
          rcases ih (hwm f mo tm hm) hl2 with ⟨e1, e2⟩ | h | h
          · exact .inl ⟨by rw [e1], e2⟩
          · exact .inr (.inl (by omega))
          · exact .inr (.inr (by omega))
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (by omega))

/-- A subobject lies inside the object and is aligned where the object
is. -/
theorem Sub.bounds {T t : CType} {o : Nat} (h : Sub dm tenv T o t) : Wf dm tenv T →
    ∀ {S A : Nat}, sizeAlign dm tenv T = some (S, A) →
      Wf dm tenv t ∧ ∃ s a, sizeAlign dm tenv t = some (s, a) ∧ o + s ≤ S ∧ o % a = 0 ∧ A % a = 0 := by
  induction h with
  | root =>
    intro hw S A hS
    exact ⟨hw, S, A, hS, by omega, Nat.zero_mod _, Nat.mod_self _⟩
  | @elem t n s a i o _ hs hi ih =>
    intro hw S A hS
    obtain ⟨hwa, s', a', hs', hle, hmod, hal⟩ := ih hw hS
    cases hwa with
    | arr hwt hst hn hsa =>
      rw [hs] at hst
      cases hst
      rw [sizeAlign_array hs hn] at hs'
      cases hs'
      have := elem_le s hi
      exact ⟨hwt, s, a, hs, by omega, mod_add hmod (mod_mul i hsa), hal⟩
  | @mem ck tag f mo o tm _ hm ih =>
    intro hw S A hS
    obtain ⟨hwa, s', a', hs', hle, hmod, hal⟩ := ih hw hS
    cases hwa with
    | struct hf _ _ _ hwm hnum _ =>
      rw [sizeAlign_struct hf] at hs'
      cases hs'
      obtain ⟨s, a, hsm, hmo, hala, hles⟩ := hnum f mo tm hm
      exact ⟨hwm f mo tm hm, s, a, hsm, by omega, mod_add (mod_trans hmod hala) hmo,
        mod_trans hal hala⟩
    | union hf _ _ _ hwm hnum _ _ =>
      rw [sizeAlign_comp hf] at hs'
      cases hs'
      obtain ⟨rfl, s, a, hsm, hala, hles⟩ := hnum f mo tm hm
      exact ⟨hwm f 0 tm hm, s, a, hsm, by omega, by rw [Nat.add_zero]; exact mod_trans hmod hala,
        mod_trans hal hala⟩

/-- An integer object of an object is one of a given subobject of it, of
a type it may be read as (`KSame`), or it does not overlap the subobject
(§6.5.2.1p2, §6.7.2.1p15: the elements of an array and the members of a
structure lie one after the other; §6.7.2.1p16: the members of a union
overlap, as `Wf.union` allows). -/
theorem Sub.leaf_cases {T U : CType} {o : Nat} (h : Sub dm tenv T o U) (hw : Wf dm tenv T)
    {S0 A0 : Nat} (hS0 : sizeAlign dm tenv T = some (S0, A0)) :
    ∀ {S A : Nat}, sizeAlign dm tenv U = some (S, A) → ∀ {j : Nat} {k : IntKind},
      Leaf dm tenv T j k →
      (∃ j' k', j = o + j' ∧ Leaf dm tenv U j' k' ∧ KSame dm k' k) ∨ j + dm.sizeOf k ≤ o ∨
        o + S ≤ j := by
  induction h with
  | root =>
    intro S A _ j k hl
    exact .inl ⟨j, k, (Nat.zero_add j).symm, hl, KSame.refl _⟩
  | @elem t n s a i o hsub hs hi ih =>
    intro S A hS j k hl
    rw [hs] at hS
    cases hS
    obtain ⟨hwa, -⟩ := hsub.bounds hw hS0
    cases hwa with
    | arr hwt hst hn hsa =>
      rcases ih (sizeAlign_array hs hn) hl with ⟨j', k', rfl, hl', hks⟩ | h | h
      · have := hks.1
        cases hl' with
        | @elem _ _ s2 a2 i2 o2 _ hs2 hi2 hl2 =>
          rw [hs] at hs2
          cases hs2
          have b := (hl2.bounds hwt hs).1
          rcases Nat.lt_trichotomy i2 i with hlt | heq | hgt
          · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_mul] at this
            exact .inr (.inl (by omega))
          · subst heq
            exact .inl ⟨o2, k', by omega, hl2, hks⟩
          · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_mul] at this
            exact .inr (.inr (by omega))
      · exact .inr (.inl (by omega))
      · have := elem_le s hi
        exact .inr (.inr (by omega))
  | @mem ck tag f mo o tm hsub hm ih =>
    intro S A hS j k hl
    obtain ⟨hwa, -⟩ := hsub.bounds hw hS0
    cases hwa with
    | struct hf _ _ _ hwm hnum hdis =>
      obtain ⟨s, a, hsm, -, -, hle⟩ := hnum f mo tm hm
      have hsS : s = S := congrArg Prod.fst (Option.some.inj (hsm.symm.trans hS))
      rcases ih (sizeAlign_struct hf) hl with ⟨j', k', rfl, hl', hks⟩ | h | h
      · have := hks.1
        cases hl' with
        | @mem _ _ f2 mo2 o2 tm2 _ hm2 hl2 =>
          obtain ⟨s2, a2, hs2, -, -, -⟩ := hnum f2 mo2 tm2 hm2
          have b := (hl2.bounds (hwm f2 mo2 tm2 hm2) hs2).1
          rcases hdis f f2 mo tm mo2 tm2 s a s2 a2 hm hm2 hsm hs2 with rfl | h | h
          · rw [hm] at hm2
            cases hm2
            exact .inl ⟨o2, k', by omega, hl2, hks⟩
          · exact .inr (.inr (by omega))
          · exact .inr (.inl (by omega))
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    | union hf _ _ _ hwm hnum hnb hcomp =>
      obtain ⟨e0, s, a, hsm, -, hle⟩ := hnum f mo tm hm
      subst e0
      have hsS : s = S := congrArg Prod.fst (Option.some.inj (hsm.symm.trans hS))
      rcases ih (sizeAlign_comp hf) hl with ⟨j', k', rfl, hl', hks⟩ | h | h
      · have := hks.1
        cases hl' with
        | @mem _ _ f2 mo2 o2 tm2 _ hm2 hl2 =>
          obtain ⟨e2, -⟩ := hnum f2 mo2 tm2 hm2
          subst e2
          by_cases hlt : o2 < s
          · obtain ⟨k1, hl1, hsz⟩ := hcomp f f2 0 tm 0 tm2 s a o2 k' hm hm2 hsm hl2 hlt
            refine .inl ⟨o2, k1, by omega, hl1, hsz.trans hks.1,
              .inr ⟨hnb f 0 tm o2 k1 hm hl1, ?_⟩⟩
            rcases hks.2 with e | ⟨-, h⟩
            · rw [← e]; exact hnb f2 0 tm2 o2 k' hm2 hl2
            · exact h
          · exact .inr (.inr (by omega))
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))

end

/-! ## The check of a type -/

/-- How deep the arrays and structures of a type of the profile nest at
most: a type that nests deeper is not in the profile. -/
def depth : Nat := 64

section

variable (dm : DataModel) (tenv : TypeEnv)

/-- Whether the members of a structure, with their offsets, have types
the check `ok` accepts, lie from `lo` on, one after the other, inside the
`S` bytes of the structure, and are aligned where an object of alignment
`A` is (§6.7.2.1p15). -/
def okMembers (ok : CType → Bool) : List Member → List Nat → Nat → Nat → Nat → Bool
  | [], [], _, _, _ => true
  | m :: ms, o :: os, lo, S, A =>
    ok m.ty &&
      (match sizeAlign dm tenv m.ty with
      | some (s, a) =>
        decide (lo ≤ o ∧ o % a = 0 ∧ A % a = 0 ∧ o + s ≤ S) && okMembers ok ms os (o + s) S A
      | none => false)
  | _, _, _, _, _ => false

/-- The integer object at offset `o` of an object of the type, if one
starts there. -/
def leafKind : Nat → CType → Nat → Option IntKind
  | _, .int k, o => if o = 0 then some k else none
  | f + 1, .array t n, o =>
    match sizeAlign dm tenv t with
    | some (s, _) => if o / s < n then leafKind f t (o % s) else none
    | none => none
  | f + 1, .composite .struct tag, o =>
    match tenv.find? .struct tag with
    | some ci =>
      ci.decl.members.findSome? fun m =>
        match memberOffset? tenv .struct tag m.name with
        | some (off, tm) =>
          match sizeAlign dm tenv tm with
          | some (s, _) => if off ≤ o ∧ o < off + s then leafKind f tm (o - off) else none
          | none => none
        | none => none
    | none => none
  | f + 1, .composite .union tag, o =>
    match tenv.find? .union tag with
    | some ci =>
      ci.decl.members.findSome? fun m =>
        match memberOffset? tenv .union tag m.name with
        | some (off, tm) =>
          match sizeAlign dm tenv tm with
          | some (s, _) => if off ≤ o ∧ o < off + s then leafKind f tm (o - off) else none
          | none => none
        | none => none
    | none => none
  | _, _, _ => none

/-- The integer objects of an object of the type: their offsets and
kinds. -/
def leaves : Nat → CType → List (Nat × IntKind)
  | _, .int k => [(0, k)]
  | f + 1, .array t n =>
    match sizeAlign dm tenv t with
    | some (s, _) => (List.range n).flatMap fun i => (leaves f t).map fun p => (i * s + p.1, p.2)
    | none => []
  | f + 1, .composite .struct tag =>
    match tenv.find? .struct tag with
    | some ci =>
      ci.decl.members.flatMap fun m =>
        match memberOffset? tenv .struct tag m.name with
        | some (off, tm) => (leaves f tm).map fun p => (off + p.1, p.2)
        | none => []
    | none => []
  | f + 1, .composite .union tag =>
    match tenv.find? .union tag with
    | some ci =>
      ci.decl.members.flatMap fun m =>
        match memberOffset? tenv .union tag m.name with
        | some (off, tm) => (leaves f tm).map fun p => (off + p.1, p.2)
        | none => []
    | none => []
  | _, _ => []

/-- The number of integer objects of an object of the type. -/
def leafCount : Nat → CType → Nat
  | _, .int _ => 1
  | f + 1, .array t n => n * leafCount f t
  | f + 1, .composite .struct tag =>
    match tenv.find? .struct tag with
    | some ci => (ci.decl.members.map fun m => leafCount f m.ty).sum
    | none => 0
  -- the integer objects of the greatest member: where `okUnion` holds,
  -- those of the others are among them
  | f + 1, .composite .union tag =>
    match tenv.find? .union tag with
    | some ci => (ci.decl.members.map fun m => leafCount f m.ty).foldl max 0
    | none => 0
  | _, _ => 0

/-- Whether the members of a union, with their offsets, have types the
check `ok` accepts, lie at the start of the union, inside its `S` bytes,
aligned where an object of alignment `A` is (§6.7.2.1p16); whether none
has an integer object of type `_Bool`; and whether an integer object of a
member that starts inside another member is one of that one too, of the
same size. `lv` lists the integer objects of a type (`leaves`). -/
def okUnion (ok : CType → Bool) (lv : CType → List (Nat × IntKind)) (ms : List Member)
    (os : List Nat) (S A : Nat) : Bool :=
  decide (os.length = ms.length) && os.all (· == 0) &&
    ms.all (fun m => ok m.ty &&
      (match sizeAlign dm tenv m.ty with
      | some (s, a) => decide (A % a = 0 ∧ s ≤ S)
      | none => false) &&
      (lv m.ty).all (fun l => decide (l.2 ≠ .bool))) &&
    ms.all (fun m1 => ms.all fun m2 =>
      match sizeAlign dm tenv m1.ty with
      | some (s1, _) => (lv m2.ty).all fun l2 => decide (s1 ≤ l2.1) ||
          (lv m1.ty).any fun l1 => l1.1 == l2.1 && dm.sizeOf l1.2 == dm.sizeOf l2.2
      | none => false)

/-- Whether `n` bytes are at most as many as a value of `ptrdiff_t` can say: the distance of
two pointers into an object of that size is one (§6.5.6p9). As GCC and Clang, the
profile has no larger objects. -/
def small (n : Nat) : Bool := decide ((n : Int) ≤ dm.maxValue .long)

/-- Whether an object of the type is small (`small`), but for an integer object, of which
nothing is asked. -/
def smallTy : CType → Bool
  | .int _ => true
  | t => match sizeAlign dm tenv t with
    | some (s, _) => small dm s
    | none => false

/-- Whether an object of the profile may have the type: `Wf`, decided.
The number bounds how deep arrays and structures nest. -/
def okType : Nat → CType → Bool
  | _, .int _ => true
  | f + 1, .array t n =>
    okType f t &&
      (match sizeAlign dm tenv t with
      | some (s, a) => decide (0 < n ∧ s % a = 0)
      | none => false)
  | f + 1, .composite .struct tag =>
    match tenv.find? .struct tag with
    | some ci =>
      decide (0 < ci.size ∧ 0 < ci.align ∧ ci.size % ci.align = 0) &&
        okMembers dm tenv (okType f) ci.decl.members ci.offsets 0 ci.size ci.align
    | none => false
  | f + 1, .composite .union tag =>
    match tenv.find? .union tag with
    | some ci =>
      decide (0 < ci.size ∧ 0 < ci.align ∧ ci.size % ci.align = 0) &&
        okUnion dm tenv (okType f) (leaves dm tenv f) ci.decl.members ci.offsets ci.size ci.align
    | none => false
  | _, _ => false

/-- Whether there is a subobject of type `U` (`Sub`) at offset `o` of an
object of type `T`, as the check finds it: the object itself, or such a
subobject of the element of an array (§6.5.2.1p2) that the offset falls
in, or of a member of a structure (§6.5.2.3p3) at or before the offset.
The number bounds how deep arrays and structures nest. -/
def subAt : Nat → CType → Nat → CType → Bool
  | f, T, o, U =>
    (o == 0 && decide (T = U)) ||
      match f, T with
      | f + 1, .array t n =>
        match sizeAlign dm tenv t with
        | some (s, _) => decide (0 < s ∧ o / s < n) && subAt f t (o % s) U
        | none => false
      | f + 1, .composite .struct tag =>
        match tenv.find? .struct tag with
        | some ci => ci.decl.members.any fun m =>
            match memberOffset? tenv .struct tag m.name with
            | some (mo, tm) => decide (mo ≤ o) && subAt f tm (o - mo) U
            | none => false
        | none => false
      | _, _ => false

variable {dm tenv}

theorem subAt_sub : ∀ (f : Nat) (T : CType) (o : Nat) (U : CType),
    subAt dm tenv f T o U = true → Sub dm tenv T o U
  | f, T, o, U, h => by
    unfold subAt at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .root
    · split at h
      · rename_i f t n
        split at h
        · rename_i s a hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hs0, hn⟩, h⟩ := h
          have h1 : Sub dm tenv (.array t n) (0 + o / s * s) t := .elem .root hs hn
          have h2 := h1.trans (subAt_sub f t (o % s) U h)
          have e : 0 + o / s * s + o % s = o := by
            rw [Nat.zero_add, Nat.mul_comm]; exact Nat.div_add_mod o s
          rw [e] at h2
          exact h2
        · cases h
      · rename_i f tag
        split at h
        · rename_i ci hci
          obtain ⟨m, -, hm⟩ := List.any_eq_true.1 h
          split at hm
          · rename_i mo tm hmo
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨hle, hm⟩ := hm
            have h1 : Sub dm tenv (.composite .struct tag) (0 + mo) tm := .mem .root hmo
            have h2 := h1.trans (subAt_sub f tm (o - mo) U hm)
            have e : 0 + mo + (o - mo) = o := by omega
            rw [e] at h2
            exact h2
          · cases hm
        · cases h
      · cases h

theorem go_cons (f : String) (m : Member) (ms : List Member) (o : Nat) (os : List Nat) :
    memberOffset?.go f (m :: ms) (o :: os) =
      if m.name == f then some (o, m.ty) else memberOffset?.go f ms os := by
  simp only [memberOffset?.go]

/-- What `okMembers` says of the member a name designates. -/
theorem okMembers_spec {ok : CType → Bool} : ∀ (ms : List Member) (os : List Nat) (lo S A : Nat),
    okMembers dm tenv ok ms os lo S A = true → ∀ f mo tm, memberOffset?.go f ms os = some (mo, tm) →
      ok tm = true ∧ ∃ s a, sizeAlign dm tenv tm = some (s, a) ∧ lo ≤ mo ∧ mo % a = 0 ∧ A % a = 0 ∧
        mo + s ≤ S
  | [], [], _, _, _, _, f, mo, tm, hg => by simp [memberOffset?.go] at hg
  | [], _ :: _, _, _, _, h, _, _, _, _ => by simp [okMembers] at h
  | _ :: _, [], _, _, _, h, _, _, _, _ => by simp [okMembers] at h
  | m :: ms, o :: os, lo, S, A, h, f, mo, tm, hg => by
    simp only [okMembers, Bool.and_eq_true] at h
    obtain ⟨hok, h⟩ := h
    split at h
    · rename_i s a hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, hrest⟩ := h
      rw [go_cons] at hg
      split at hg
      · cases hg
        exact ⟨hok, s, a, hs, h1, h2, h3, h4⟩
      · obtain ⟨hok', s', a', hs', hlo, hr⟩ := okMembers_spec ms os (o + s) S A hrest f mo tm hg
        exact ⟨hok', s', a', hs', by omega, hr⟩
    · cases h

/-- Two members `okMembers` accepts are one, or they do not overlap. -/
theorem okMembers_apart {ok : CType → Bool} : ∀ (ms : List Member) (os : List Nat) (lo S A : Nat),
    okMembers dm tenv ok ms os lo S A = true → ∀ f1 f2 mo1 t1 mo2 t2 s1 a1 s2 a2,
      memberOffset?.go f1 ms os = some (mo1, t1) → memberOffset?.go f2 ms os = some (mo2, t2) →
      sizeAlign dm tenv t1 = some (s1, a1) → sizeAlign dm tenv t2 = some (s2, a2) →
      f1 = f2 ∨ mo1 + s1 ≤ mo2 ∨ mo2 + s2 ≤ mo1
  | [], [], _, _, _, _, f1, _, _, _, _, _, _, _, _, _, hg, _, _, _ => by
    simp [memberOffset?.go] at hg
  | [], _ :: _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [okMembers] at h
  | _ :: _, [], _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [okMembers] at h
  | m :: ms, o :: os, lo, S, A, h, f1, f2, mo1, t1, mo2, t2, s1, a1, s2, a2, hg1, hg2, hs1, hs2 => by
    have h0 := h
    simp only [okMembers, Bool.and_eq_true] at h
    obtain ⟨hok, h⟩ := h
    split at h
    · rename_i s a hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, hrest⟩ := h
      rw [go_cons] at hg1 hg2
      split at hg1
      · rename_i e1
        cases hg1
        split at hg2
        · rename_i e2
          exact .inl ((beq_iff_eq.1 e1).symm.trans (beq_iff_eq.1 e2))
        · obtain ⟨-, s', a', hs', hlo, -⟩ := okMembers_spec ms os (o + s) S A hrest f2 mo2 t2 hg2
          rw [hs] at hs1
          cases hs1
          exact .inr (.inl hlo)
      · split at hg2
        · cases hg2
          obtain ⟨-, s', a', hs', hlo, -⟩ := okMembers_spec ms os (o + s) S A hrest f1 mo1 t1 hg1
          rw [hs] at hs2
          cases hs2
          exact .inr (.inr hlo)
        · exact okMembers_apart ms os (o + s) S A hrest f1 f2 mo1 t1 mo2 t2 s1 a1 s2 a2 hg1 hg2
            hs1 hs2
    · cases h

theorem memberOffset_go {ck : CompositeKind} {tag f : String} {ci : CompositeInfo}
    (hf : tenv.find? ck tag = some ci) :
    memberOffset? tenv ck tag f = memberOffset?.go f ci.decl.members ci.offsets := by
  simp [memberOffset?, hf]

/-- The member a name designates is one of the list, of the type found,
at one of the offsets. -/
theorem go_spec {f : String} : ∀ {ms : List Member} {os : List Nat} {mo : Nat} {tm : CType},
    memberOffset?.go f ms os = some (mo, tm) → (∃ m ∈ ms, m.name = f ∧ m.ty = tm) ∧ mo ∈ os
  | [], _, _, _, h => by simp [memberOffset?.go] at h
  | _ :: _, [], _, _, h => by simp [memberOffset?.go] at h
  | m :: ms, o :: os, mo, tm, h => by
    rw [go_cons] at h
    split at h
    · rename_i e
      cases h
      exact ⟨⟨m, List.mem_cons_self, beq_iff_eq.1 e, rfl⟩, List.mem_cons_self⟩
    · obtain ⟨⟨m', hm', e1, e2⟩, ho⟩ := go_spec h
      exact ⟨⟨m', List.mem_cons_of_mem _ hm', e1, e2⟩, List.mem_cons_of_mem _ ho⟩

/-- What `okUnion` says of the members a name designates. -/
theorem okUnion_spec {ok : CType → Bool} {lv : CType → List (Nat × IntKind)} {ms : List Member}
    {os : List Nat} {S A : Nat} (h : okUnion dm tenv ok lv ms os S A = true) :
    (∀ g mo tm, memberOffset?.go g ms os = some (mo, tm) →
      mo = 0 ∧ ok tm = true ∧ (∃ s a, sizeAlign dm tenv tm = some (s, a) ∧ A % a = 0 ∧ s ≤ S) ∧
        ∀ l ∈ lv tm, l.2 ≠ .bool) ∧
    (∀ g1 g2 mo1 t1 mo2 t2 s1 a1, memberOffset?.go g1 ms os = some (mo1, t1) →
      memberOffset?.go g2 ms os = some (mo2, t2) → sizeAlign dm tenv t1 = some (s1, a1) →
      ∀ l2 ∈ lv t2, s1 ≤ l2.1 ∨ ∃ l1 ∈ lv t1, l1.1 = l2.1 ∧ dm.sizeOf l1.2 = dm.sizeOf l2.2) := by
  unfold okUnion at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hos⟩, hms⟩, hc⟩ := h
  refine ⟨fun g mo tm hg => ?_, fun g1 g2 mo1 t1 mo2 t2 s1 a1 hg1 hg2 hs1 l2 hl2 => ?_⟩
  · obtain ⟨⟨m, hm, -, rfl⟩, hmo⟩ := go_spec hg
    obtain ⟨⟨hok, hsz⟩, hnb⟩ := hms m hm
    refine ⟨by simpa using hos mo hmo, hok, ?_, fun l hl => by simpa using hnb l hl⟩
    split at hsz
    · rename_i s a hs
      simp only [decide_eq_true_eq] at hsz
      exact ⟨s, a, hs, hsz⟩
    · cases hsz
  · obtain ⟨⟨m1, hm1, -, rfl⟩, -⟩ := go_spec hg1
    obtain ⟨⟨m2, hm2, -, rfl⟩, -⟩ := go_spec hg2
    have := hc m1 hm1 m2 hm2
    rw [hs1] at this
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at this
    exact this l2 hl2

/-- An offset at which `leafKind` finds an integer object has one. -/
theorem leafKind_leaf : ∀ (f : Nat) (t : CType) (o : Nat) (k : IntKind),
    leafKind dm tenv f t o = some k → Leaf dm tenv t o k
  | _, .int k', o, k, h => by
    simp only [leafKind] at h
    split at h
    · rename_i ho; cases h; subst ho; exact Leaf.int _
    · cases h
  | 0, .array _ _, _, _, h => by simp [leafKind] at h
  | 0, .composite _ _, _, _, h => by
    rename_i ck _
    cases ck <;> simp [leafKind] at h
  | f + 1, .array t n, o, k, h => by
    simp only [leafKind] at h
    split at h
    · rename_i s a hs
      split at h
      · rename_i hi
        have := Leaf.elem hs hi (leafKind_leaf f t (o % s) k h)
        rwa [Nat.div_add_mod'] at this
      · cases h
    · cases h
  | f + 1, .composite .struct tag, o, k, h => by
    simp only [leafKind] at h
    split at h
    · rename_i ci hf
      obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some h
      split at hm
      · rename_i off tm hmo
        split at hm
        · rename_i s a hs
          split at hm
          · rename_i hr
            have := Leaf.mem hmo (leafKind_leaf f tm (o - off) k hm)
            rwa [show off + (o - off) = o by omega] at this
          · cases hm
        · cases hm
      · cases hm
    · cases h
  | f + 1, .composite .union tag, o, k, h => by
    simp only [leafKind] at h
    split at h
    · rename_i ci hf
      obtain ⟨m, -, hm⟩ := List.exists_of_findSome?_eq_some h
      split at hm
      · rename_i off tm hmo
        split at hm
        · rename_i s a hs
          split at hm
          · rename_i hr
            have := Leaf.mem hmo (leafKind_leaf f tm (o - off) k hm)
            rwa [show off + (o - off) = o by omega] at this
          · cases hm
        · cases hm
      · cases hm
    · cases h
  | _, .void, _, _, h => by simp [leafKind] at h
  | _, .float _, _, _, h => by simp [leafKind] at h
  | _, .pointer _ _, _, _, h => by simp [leafKind] at h
  | _, .function _ _ _, _, _, h => by simp [leafKind] at h

/-- What `leaves` lists is an integer object of the type. -/
theorem leaves_leaf : ∀ (f : Nat) (t : CType) (o : Nat) (k : IntKind),
    (o, k) ∈ leaves dm tenv f t → Leaf dm tenv t o k
  | _, .int k', o, k, h => by
    simp only [leaves, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Leaf.int _
  | 0, .array _ _, _, _, h => by simp [leaves] at h
  | 0, .composite _ _, _, _, h => by
    rename_i ck _
    cases ck <;> simp [leaves] at h
  | f + 1, .array t n, o, k, h => by
    simp only [leaves] at h
    split at h
    · rename_i s a hs
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨i, hi, p, hp, rfl, rfl⟩ := h
      exact Leaf.elem hs hi (leaves_leaf f t p.1 p.2 hp)
    · cases h
  | f + 1, .composite .struct tag, o, k, h => by
    simp only [leaves] at h
    split at h
    · rename_i ci hf
      simp only [List.mem_flatMap] at h
      obtain ⟨m, -, hm⟩ := h
      split at hm
      · rename_i off tm hmo
        simp only [List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨p, hp, rfl, rfl⟩ := hm
        exact Leaf.mem hmo (leaves_leaf f tm p.1 p.2 hp)
      · cases hm
    · cases h
  | f + 1, .composite .union tag, o, k, h => by
    simp only [leaves] at h
    split at h
    · rename_i ci hf
      simp only [List.mem_flatMap] at h
      obtain ⟨m, -, hm⟩ := h
      split at hm
      · rename_i off tm hmo
        simp only [List.mem_map, Prod.mk.injEq] at hm
        obtain ⟨p, hp, rfl, rfl⟩ := hm
        exact Leaf.mem hmo (leaves_leaf f tm p.1 p.2 hp)
      · cases hm
    · cases h
  | _, .void, _, _, h => by simp [leaves] at h
  | _, .float _, _, _, h => by simp [leaves] at h
  | _, .pointer _ _, _, _, h => by simp [leaves] at h
  | _, .function _ _ _, _, _, h => by simp [leaves] at h

/-- The member a name designates is in the list of members. -/
theorem go_mem {f : String} : ∀ {ms : List Member} {os : List Nat} {r : Nat × CType},
    memberOffset?.go f ms os = some r → ∃ m ∈ ms, m.name = f
  | [], _, _, h => by simp [memberOffset?.go] at h
  | _ :: _, [], _, h => by simp [memberOffset?.go] at h
  | m :: ms, o :: os, r, h => by
    rw [go_cons] at h
    split at h
    · rename_i e; exact ⟨m, List.mem_cons_self, beq_iff_eq.1 e⟩
    · obtain ⟨m', hm', e⟩ := go_mem h
      exact ⟨m', List.mem_cons_of_mem _ hm', e⟩

/-- Every integer object of an object of a type the check accepts is in
the list `leaves` gives. -/
theorem Leaf.mem_leaves {t : CType} {o : Nat} {k : IntKind} (hl : Leaf dm tenv t o k) :
    ∀ f, okType dm tenv f t = true → (o, k) ∈ leaves dm tenv f t := by
  induction hl with
  | int k => intro f _; cases f <;> simp [leaves]
  | @elem t n s a i o k hs hi _ ih =>
    intro f hok
    cases f with
    | zero => simp [okType] at hok
    | succ f =>
      simp only [okType, Bool.and_eq_true] at hok
      simp only [leaves, hs, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨i, hi, (o, k), ih f hok.1, rfl⟩
  | @mem ck tag g mo o tm k hm _ ih =>
    intro f hok
    cases f with
    | zero => cases ck <;> simp [okType] at hok
    | succ f =>
      obtain ⟨ci, hf⟩ := memberOffset_find hm
      have hg := hm
      rw [memberOffset_go hf] at hg
      obtain ⟨m, hmem, hname⟩ := go_mem hg
      cases ck with
      | struct =>
        simp only [okType, hf, Bool.and_eq_true] at hok
        simp only [leaves, hf, List.mem_flatMap]
        refine ⟨m, hmem, ?_⟩
        rw [hname, hm]
        simp only [List.mem_map]
        exact ⟨(o, k), ih f (okMembers_spec _ _ _ _ _ hok.2 g mo tm hg).1, rfl⟩
      | union =>
        simp only [okType, hf, Bool.and_eq_true] at hok
        simp only [leaves, hf, List.mem_flatMap]
        refine ⟨m, hmem, ?_⟩
        rw [hname, hm]
        simp only [List.mem_map]
        exact ⟨(o, k), ih f ((okUnion_spec hok.2).1 g mo tm hg).2.1, rfl⟩

/-- A type the check accepts is a type of the profile. -/
theorem okType_wf : ∀ (f : Nat) (t : CType), okType dm tenv f t = true → Wf dm tenv t
  | _, .int k, _ => Wf.int k
  | 0, .array _ _, h => by simp [okType] at h
  | 0, .composite _ _, h => by
    rename_i ck _
    cases ck <;> simp [okType] at h
  | f + 1, .array t n, h => by
    simp only [okType, Bool.and_eq_true] at h
    obtain ⟨ht, h⟩ := h
    split at h
    · rename_i s a hs
      simp only [decide_eq_true_eq] at h
      exact Wf.arr (okType_wf f t ht) hs h.1 h.2
    · cases h
  | f + 1, .composite .struct tag, h => by
    simp only [okType] at h
    split at h
    · rename_i ci hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2, h3⟩, hm⟩ := h
      refine Wf.struct hf h1 h2 h3 (fun g mo tm hg => ?_) (fun g mo tm hg => ?_)
        (fun f1 f2 mo1 t1 mo2 t2 s1 a1 s2 a2 hg1 hg2 hs1 hs2 => ?_)
      · rw [memberOffset_go hf] at hg
        exact okType_wf f tm (okMembers_spec _ _ _ _ _ hm g mo tm hg).1
      · rw [memberOffset_go hf] at hg
        obtain ⟨-, s, a, hs, -, hr⟩ := okMembers_spec _ _ _ _ _ hm g mo tm hg
        exact ⟨s, a, hs, hr⟩
      · rw [memberOffset_go hf] at hg1 hg2
        exact okMembers_apart _ _ _ _ _ hm f1 f2 mo1 t1 mo2 t2 s1 a1 s2 a2 hg1 hg2 hs1 hs2
    · cases h
  | f + 1, .composite .union tag, h => by
    simp only [okType] at h
    split at h
    · rename_i ci hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2, h3⟩, hm⟩ := h
      have hs := okUnion_spec hm
      refine Wf.union hf h1 h2 h3 (fun g mo tm hg => ?_) (fun g mo tm hg => ?_)
        (fun g mo tm o k hg hl => ?_)
        (fun g1 g2 mo1 t1 mo2 t2 s1 a1 o2 k2 hg1 hg2 hs1 hl2 hlt => ?_)
      · rw [memberOffset_go hf] at hg
        exact okType_wf f tm (hs.1 g mo tm hg).2.1
      · rw [memberOffset_go hf] at hg
        obtain ⟨e, -, hb, -⟩ := hs.1 g mo tm hg
        exact ⟨e, hb⟩
      · rw [memberOffset_go hf] at hg
        obtain ⟨-, hok, -, hnb⟩ := hs.1 g mo tm hg
        exact hnb (o, k) (hl.mem_leaves f hok)
      · rw [memberOffset_go hf] at hg1 hg2
        obtain ⟨-, hok2, -, -⟩ := hs.1 g2 mo2 t2 hg2
        rcases hs.2 g1 g2 mo1 t1 mo2 t2 s1 a1 hg1 hg2 hs1 (o2, k2) (hl2.mem_leaves f hok2) with
          h | ⟨l1, hl1, e1, e2⟩
        · exact absurd h (by simp only; omega)
        · refine ⟨l1.2, ?_, e2⟩
          have := leaves_leaf f t1 l1.1 l1.2 hl1
          rwa [e1] at this
    · cases h
  | _, .void, h => by simp [okType] at h
  | _, .float _, h => by simp [okType] at h
  | _, .pointer _ _, h => by simp [okType] at h
  | _, .function _ _ _, h => by simp [okType] at h

end

end safecc.Safe
