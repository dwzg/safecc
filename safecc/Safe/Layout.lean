-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# The safe profile: the layout of aggregates

An object of the profile is an integer object or an aggregate of them: an
array (C17 §6.2.5p20) or a structure (§6.7.2.1) whose elements and
members are such objects. This file says which integer objects an
aggregate consists of (`Leaf`), which subobjects a subscript or a member
access designates (`Sub`), and what the check asks of a type (`okType`)
so that these integer objects lie inside the aggregate, are aligned as
their types require (§6.2.8), and do not overlap (§6.7.2.1p15: the
members of a structure are allocated in order; §6.2.5p20: the elements of
an array one after the other).

The layout itself is the semantics' (`sizeAlign`, `memberOffset?`); the
check reads it and does not trust how it was computed.
-/

namespace safecc.Safe

open safecc.C

section

variable (dm : DataModel) (tenv : TypeEnv)

/-- An integer object of kind `k` at offset `o` of an object of the given
type: the object itself, or one of an element of an array (§6.2.5p20), or
one of a member of a structure (§6.7.2.1p15). -/
inductive Leaf : CType → Nat → IntKind → Prop
  | int (k : IntKind) : Leaf (.int k) 0 k
  | elem {t : CType} {n s a i o : Nat} {k : IntKind} : sizeAlign dm tenv t = some (s, a) → i < n →
      Leaf t o k → Leaf (.array t n) (i * s + o) k
  | mem {tag f : String} {mo o : Nat} {tm : CType} {k : IntKind} :
      memberOffset? tenv .struct tag f = some (mo, tm) → Leaf tm o k →
      Leaf (.composite .struct tag) (mo + o) k

/-- A subobject at offset `o` of an object of type `T`: the object, an
element of a subobject that is an array (§6.5.2.1p2), or a member of a
subobject that is a structure (§6.5.2.3p3). -/
inductive Sub (T : CType) : Nat → CType → Prop
  | root : Sub T 0 T
  | elem {t : CType} {n s a i o : Nat} : Sub T o (.array t n) → sizeAlign dm tenv t = some (s, a) →
      i < n → Sub T (o + i * s) t
  | mem {tag f : String} {mo o : Nat} {tm : CType} : Sub T o (.composite .struct tag) →
      memberOffset? tenv .struct tag f = some (mo, tm) → Sub T (o + mo) tm

/-- What the profile asks of the type of an object: an integer type, an
array of at least one element of such a type, or a structure whose
members have such types, lie inside it one after the other, and are
aligned (§6.2.8p1, §6.7.2.1p15). -/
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

variable {dm tenv}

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

theorem sizeAlign_struct {tag : String} {ci : CompositeInfo}
    (h : tenv.find? .struct tag = some ci) :
    sizeAlign dm tenv (.composite .struct tag) = some (ci.size, ci.align) := by
  simp [sizeAlign, h]

theorem memberOffset_find {tag f : String} {r : Nat × CType}
    (h : memberOffset? tenv .struct tag f = some r) : ∃ ci, tenv.find? .struct tag = some ci := by
  unfold memberOffset? at h
  cases hf : tenv.find? .struct tag with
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

/-- A type of the profile has a size. -/
theorem Wf.size {T : CType} (h : Wf dm tenv T) : ∃ S A, sizeAlign dm tenv T = some (S, A) := by
  cases h with
  | int k => exact ⟨_, _, rfl⟩
  | arr _ hs hn _ => exact ⟨_, _, sizeAlign_array hs hn⟩
  | struct hf _ _ _ _ _ _ => exact ⟨_, _, sizeAlign_struct hf⟩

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
  | @mem tag f mo o tm k hm _ ih =>
    intro hw S A hS
    cases hw with
    | struct hf _ _ _ hwm hnum _ =>
      rw [sizeAlign_struct hf] at hS
      cases hS
      obtain ⟨s, a, hsm, hmo, hal, hle⟩ := hnum f mo tm hm
      obtain ⟨h1, h2, h3⟩ := ih (hwm f mo tm hm) hsm
      exact ⟨by omega, mod_add (mod_trans hmo h3) h2, mod_trans hal h3⟩

/-- Two integer objects of an object are the same one, or they do not
overlap. -/
theorem Leaf.apart {T : CType} {o1 : Nat} {k1 : IntKind}
    (h1 : Leaf dm tenv T o1 k1) : Wf dm tenv T → ∀ {o2 : Nat} {k2 : IntKind}, Leaf dm tenv T o2 k2 →
      (o1 = o2 ∧ k1 = k2) ∨ o1 + dm.sizeOf k1 ≤ o2 ∨ o2 + dm.sizeOf k2 ≤ o1 := by
  induction h1 with
  | int k =>
    intro _ o2 k2 h2
    cases h2
    exact .inl ⟨rfl, rfl⟩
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
  | @mem tag f mo o tm k hm hl ih =>
    intro hw o2 k2 h2
    cases hw with
    | struct hf _ _ _ hwm hnum hdis =>
      cases h2 with
      | @mem _ f2 mo2 o2' tm2 _ hm2 hl2 =>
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
  | @mem tag f mo o tm _ hm ih =>
    intro hw S A hS
    obtain ⟨hwa, s', a', hs', hle, hmod, hal⟩ := ih hw hS
    cases hwa with
    | struct hf _ _ _ hwm hnum _ =>
      rw [sizeAlign_struct hf] at hs'
      cases hs'
      obtain ⟨s, a, hsm, hmo, hala, hles⟩ := hnum f mo tm hm
      exact ⟨hwm f mo tm hm, s, a, hsm, by omega, mod_add (mod_trans hmod hala) hmo,
        mod_trans hal hala⟩

/-- An integer object of an object is one of a given subobject of it, or
it does not overlap the subobject (§6.5.2.1p2, §6.7.2.1p15: the elements
of an array and the members of a structure lie one after the other). -/
theorem Sub.leaf_cases {T U : CType} {o : Nat} (h : Sub dm tenv T o U) (hw : Wf dm tenv T)
    {S0 A0 : Nat} (hS0 : sizeAlign dm tenv T = some (S0, A0)) :
    ∀ {S A : Nat}, sizeAlign dm tenv U = some (S, A) → ∀ {j : Nat} {k : IntKind},
      Leaf dm tenv T j k →
      (∃ j', j = o + j' ∧ Leaf dm tenv U j' k) ∨ j + dm.sizeOf k ≤ o ∨ o + S ≤ j := by
  induction h with
  | root =>
    intro S A _ j k hl
    exact .inl ⟨j, (Nat.zero_add j).symm, hl⟩
  | @elem t n s a i o hsub hs hi ih =>
    intro S A hS j k hl
    rw [hs] at hS
    cases hS
    obtain ⟨hwa, -⟩ := hsub.bounds hw hS0
    cases hwa with
    | arr hwt hst hn hsa =>
      rcases ih (sizeAlign_array hs hn) hl with ⟨j', rfl, hl'⟩ | h | h
      · cases hl' with
        | @elem _ _ s2 a2 i2 o2 _ hs2 hi2 hl2 =>
          rw [hs] at hs2
          cases hs2
          have b := (hl2.bounds hwt hs).1
          rcases Nat.lt_trichotomy i2 i with hlt | heq | hgt
          · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hlt)
            rw [Nat.succ_mul] at this
            exact .inr (.inl (by omega))
          · subst heq
            exact .inl ⟨o2, by omega, hl2⟩
          · have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hgt)
            rw [Nat.succ_mul] at this
            exact .inr (.inr (by omega))
      · exact .inr (.inl (by omega))
      · have := elem_le s hi
        exact .inr (.inr (by omega))
  | @mem tag f mo o tm hsub hm ih =>
    intro S A hS j k hl
    obtain ⟨hwa, -⟩ := hsub.bounds hw hS0
    cases hwa with
    | struct hf _ _ _ hwm hnum hdis =>
      obtain ⟨s, a, hsm, -, -, hle⟩ := hnum f mo tm hm
      have hsS : s = S := congrArg Prod.fst (Option.some.inj (hsm.symm.trans hS))
      rcases ih (sizeAlign_struct hf) hl with ⟨j', rfl, hl'⟩ | h | h
      · cases hl' with
        | @mem _ f2 mo2 o2 tm2 _ hm2 hl2 =>
          obtain ⟨s2, a2, hs2, -, -, -⟩ := hnum f2 mo2 tm2 hm2
          have b := (hl2.bounds (hwm f2 mo2 tm2 hm2) hs2).1
          rcases hdis f f2 mo tm mo2 tm2 s a s2 a2 hm hm2 hsm hs2 with rfl | h | h
          · rw [hm] at hm2
            cases hm2
            exact .inl ⟨o2, by omega, hl2⟩
          · exact .inr (.inr (by omega))
          · exact .inr (.inl (by omega))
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
  | _, _ => false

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
  | _, _ => []

/-- The number of integer objects of an object of the type. -/
def leafCount : Nat → CType → Nat
  | _, .int _ => 1
  | f + 1, .array t n => n * leafCount f t
  | f + 1, .composite .struct tag =>
    match tenv.find? .struct tag with
    | some ci => (ci.decl.members.map fun m => leafCount f m.ty).sum
    | none => 0
  | _, _ => 0

variable {dm tenv}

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

theorem memberOffset_go {tag f : String} {ci : CompositeInfo}
    (hf : tenv.find? .struct tag = some ci) :
    memberOffset? tenv .struct tag f = memberOffset?.go f ci.decl.members ci.offsets := by
  simp [memberOffset?, hf]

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
  | _ + 1, .composite .union _, h => by simp [okType] at h
  | _, .void, h => by simp [okType] at h
  | _, .float _, h => by simp [okType] at h
  | _, .pointer _ _, h => by simp [okType] at h
  | _, .function _ _ _, h => by simp [okType] at h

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
  | _ + 1, .composite .union _, _, _, h => by simp [leafKind] at h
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
  | _ + 1, .composite .union _, _, _, h => by simp [leaves] at h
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
  | @mem tag g mo o tm k hm _ ih =>
    intro f hok
    cases f with
    | zero => simp [okType] at hok
    | succ f =>
      obtain ⟨ci, hf⟩ := memberOffset_find hm
      simp only [okType, hf, Bool.and_eq_true] at hok
      have hg := hm
      rw [memberOffset_go hf] at hg
      obtain ⟨m, hmem, hname⟩ := go_mem hg
      simp only [leaves, hf, List.mem_flatMap]
      refine ⟨m, hmem, ?_⟩
      rw [hname, hm]
      simp only [List.mem_map]
      exact ⟨(o, k), ih f (okMembers_spec _ _ _ _ _ hok.2 g mo tm hg).1, rfl⟩

end

end safecc.Safe
