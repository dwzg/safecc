-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Values
import safecc.Compiler.Kit

/-!
# The memory of the core program and that of the lowered one

The relation of `docs/planning/11-wide.md`: every object of the core
program has a counterpart at the same address in the lowered one, with the
same bytes, except that a byte without provenance may have one and that
an indeterminate byte may have a value; the other objects of the lowered
program are dead. Then the actions of the interpreter on bytes.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {st : Bool}

/-! ## Bytes -/

/-- The byte at a place carries no provenance. -/
def EO (b : Option MemByte) : Prop := ∀ v i, b ≠ some (.byte v (.alloc i))

/-- A byte and its counterpart: the same value, and the provenance of the
counterpart. A byte without provenance may have one in the lowered
program, and an indeterminate byte may have a value. -/
def YO (f : AllocId → AllocId) (n : Nat) (b c : Option MemByte) : Prop :=
  match b with
  | some (.byte v (.alloc i)) => i < n ∧ c = some (.byte v (.alloc (f i)))
  | some (.byte v .empty) => ∃ p, c = some (.byte v p)
  | _ => True

/-- The same, where a byte without provenance has none in the lowered
program either. -/
def XO (f : AllocId → AllocId) (n : Nat) (b c : Option MemByte) : Prop :=
  match b with
  | some (.byte v (.alloc i)) => i < n ∧ c = some (.byte v (.alloc (f i)))
  | some (.byte v .empty) => c = some (.byte v .empty)
  | _ => True

/-- Bytes and their counterparts. `f` gives the counterpart of an
allocation, of which there are `n`. In each word, counted from the first
byte, either no byte has a provenance in the core program, or all have the
counterpart of theirs: the first are the words of 64-bit integers read
from pointers, which keep the provenance in the lowered program only. A
pointer is read from one word, so it is known which of the two it is.
Without the mode `st` the words do not matter: then no object is exposed
(`MR.unexp`), and a pointer read from bytes of both kinds has no
provenance. -/
structure BsR (st : Bool) (f : AllocId → AllocId) (n : Nat) (bs cs : List MemByte) : Prop where
  len : cs.length = bs.length
  byte : ∀ j : Nat, YO f n bs[j]? cs[j]?
  word : st = true → ∀ w : Nat, (∀ j : Nat, j / 4 = w → EO bs[j]?) ∨ ∀ j : Nat, j / 4 = w → XO f n bs[j]? cs[j]?

theorem XO.y {f : AllocId → AllocId} {n : Nat} {b c : Option MemByte} (h : XO f n b c) : YO f n b c := by
  unfold XO at h; unfold YO
  split at h
  · exact h
  · exact ⟨_, h⟩
  · rename_i h1 h2
    cases b with
    | none => trivial
    | some b =>
      cases b with
      | uninit => trivial
      | byte v p =>
        cases p with
        | empty => exact (h2 v rfl).elim
        | alloc i => exact (h1 v i rfl).elim

theorem XO.none (f : AllocId → AllocId) (n : Nat) (c : Option MemByte) : XO f n none c := trivial

/-- The bytes `bs` of the core program are plain ones: indeterminate, or the
same without provenance in both programs. -/
def Plain (bs cs : List MemByte) : Prop :=
  cs.length = bs.length ∧ ∀ (j : Nat) b, bs[j]? = some b → b = .uninit ∨ ∃ v, b = .byte v .empty ∧ cs[j]? = some b

theorem Plain.xo {f : AllocId → AllocId} {n : Nat} {bs cs : List MemByte} (h : Plain bs cs) (j : Nat) :
    XO f n bs[j]? cs[j]? ∧ EO bs[j]? := by
  cases hb : bs[j]? with
  | none => exact ⟨trivial, nofun⟩
  | some b =>
    rcases h.2 j b hb with rfl | ⟨v, rfl, h2⟩
    · exact ⟨trivial, nofun⟩
    · exact ⟨h2, nofun⟩

theorem Plain.bsR {f : AllocId → AllocId} {n : Nat} {bs cs : List MemByte} (h : Plain bs cs) : BsR st f n bs cs :=
  ⟨h.1, fun j => (h.xo j).1.y, fun _ _ => .inl fun j _ => (h.xo (f := id) (n := 0) j).2⟩

/-- More allocations, the counterparts of those there are being the same. -/
theorem YO.ext {f f1 : AllocId → AllocId} {n n1 : Nat} (hn : n ≤ n1) (hf : ∀ i, i < n → f1 i = f i)
    {b c : Option MemByte} (h : YO f n b c) : YO f1 n1 b c := by
  unfold YO at h ⊢
  split at h
  · rename_i i; exact ⟨Nat.lt_of_lt_of_le h.1 hn, by rw [hf i h.1]; exact h.2⟩
  · exact h
  · exact h

theorem XO.ext {f f1 : AllocId → AllocId} {n n1 : Nat} (hn : n ≤ n1) (hf : ∀ i, i < n → f1 i = f i)
    {b c : Option MemByte} (h : XO f n b c) : XO f1 n1 b c := by
  unfold XO at h ⊢
  split at h
  · rename_i i; exact ⟨Nat.lt_of_lt_of_le h.1 hn, by rw [hf i h.1]; exact h.2⟩
  · exact h
  · exact h

theorem BsR.ext {f f1 : AllocId → AllocId} {n n1 : Nat} (hn : n ≤ n1) (hf : ∀ i, i < n → f1 i = f i)
    {bs cs : List MemByte} (h : BsR st f n bs cs) : BsR st f1 n1 bs cs :=
  ⟨h.len, fun j => (h.byte j).ext hn hf, fun hs w => (h.word hs w).imp_right fun h j hj => (h j hj).ext hn hf⟩

/-- A part that begins and ends at words. -/
theorem BsR.slice {f : AllocId → AllocId} {n : Nat} {bs cs : List MemByte} (h : BsR st f n bs cs) {o : Nat}
    (ho : st = true → o % 4 = 0) (s : Nat) : BsR st f n ((bs.drop o).take s) ((cs.drop o).take s) := by
  have hg : ∀ (l : List MemByte) (j : Nat), ((l.drop o).take s)[j]? = if j < s then l[o + j]? else none :=
    fun l j => by rw [List.getElem?_take, List.getElem?_drop]
  refine ⟨by simp [h.len], fun j => ?_, fun hs w => ?_⟩
  · rw [hg, hg]; split
    · exact h.byte _
    · trivial
  · have ho := ho hs
    rcases h.word hs (o / 4 + w) with hw | hw
    · refine .inl fun j hj => ?_
      rw [hg]; split
      · exact hw _ (by omega)
      · exact nofun
    · refine .inr fun j hj => ?_
      rw [hg, hg]; split
      · exact hw _ (by omega)
      · trivial

theorem byteValues_iff : ∀ (bs : List MemByte) (vs : List UInt8), Mem.byteValues bs = .ok vs ↔
    vs.length = bs.length ∧ ∀ (j : Nat) b, bs[j]? = some b → ∃ v p, b = .byte v p ∧ vs[j]? = some v
  | [], vs => by
    simp only [Mem.byteValues]
    constructor
    · intro h; cases h; exact ⟨rfl, by simp⟩
    · intro h; cases vs with
      | nil => rfl
      | cons _ _ => simp at h
  | .uninit :: bs, vs => by
    simp only [Mem.byteValues]
    constructor
    · intro h; cases h
    · rintro ⟨-, h⟩; obtain ⟨v, p, h, -⟩ := h 0 .uninit rfl; cases h
  | .byte v p :: bs, vs => by
    simp only [Mem.byteValues, bind, Except.bind]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i ws hw
        cases h
        obtain ⟨h1, h2⟩ := (byteValues_iff bs ws).1 hw
        refine ⟨by simp [h1], fun j b hb => ?_⟩
        cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; exact ⟨v, p, hb.symm, rfl⟩
        | succ j => exact h2 j b (by simpa using hb)
    · rintro ⟨h1, h2⟩
      cases vs with
      | nil => simp at h1
      | cons w ws =>
        obtain ⟨v', p', e, h3⟩ := h2 0 _ rfl
        cases e
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h3
        subst h3
        rw [(byteValues_iff bs ws).2 ⟨by simpa using h1, fun j b hb => h2 (j + 1) b (by simpa using hb)⟩]
        rfl

theorem values_of {f : AllocId → AllocId} {n : Nat} {bs cs : List MemByte} (hlen : cs.length = bs.length)
    (hbyte : ∀ j : Nat, YO f n bs[j]? cs[j]?) {vs : List UInt8}
    (hv : Mem.byteValues bs = .ok vs) : Mem.byteValues cs = .ok vs := by
  obtain ⟨h1, h2⟩ := (byteValues_iff bs vs).1 hv
  refine (byteValues_iff cs vs).2 ⟨h1.trans hlen.symm, fun j c hc => ?_⟩
  have hj : j < bs.length := by have := (List.getElem?_eq_some_iff.1 hc).1; rw [hlen] at this; exact this
  obtain ⟨v, p, e, h3⟩ := h2 j _ (List.getElem?_eq_getElem hj)
  have hy := hbyte j
  rw [List.getElem?_eq_getElem hj, e, hc] at hy
  cases p with
  | empty => obtain ⟨q, hq⟩ := hy; cases hq; exact ⟨v, q, rfl, h3⟩
  | alloc i => obtain ⟨-, hq⟩ := hy; cases hq; exact ⟨v, _, rfl, h3⟩

theorem BsR.values {f : AllocId → AllocId} {n : Nat} {bs cs : List MemByte} (h : BsR st f n bs cs) {vs : List UInt8}
    (hv : Mem.byteValues bs = .ok vs) : Mem.byteValues cs = .ok vs := values_of h.len h.byte hv

theorem writeAt_get {l bs : List MemByte} {o : Nat} (h : o + bs.length ≤ l.length) (j : Nat) :
    (Mem.writeAt l o bs)[j]? = if o ≤ j ∧ j < o + bs.length then bs[j - o]? else l[j]? := by
  have h1 : (l.take o).length = o := by simp; omega
  unfold Mem.writeAt
  by_cases hj : j < o
  · rw [ite_eq_right (by omega), List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take,
      ite_eq_left hj]
  · by_cases hj2 : j < o + bs.length
    · rw [ite_eq_left (by omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by omega), h1]
    · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp only [List.length_append, h1]; omega

/-- Bytes written over others: whole words, or plain bytes anywhere. -/
theorem writeAt_BsR {f : AllocId → AllocId} {n : Nat} {l l' bs cs : List MemByte} (h : BsR st f n l l')
    (hb : BsR st f n bs cs) {o : Nat} (hl : o + bs.length ≤ l.length)
    (ha : st = true → (o % 4 = 0 ∧ bs.length % 4 = 0) ∨ Plain bs cs) :
    BsR st f n (Mem.writeAt l o bs) (Mem.writeAt l' o cs) := by
  have hl' : o + cs.length ≤ l'.length := by rw [hb.len, h.len]; exact hl
  refine ⟨by rw [Mem.writeAt_length _ _ _ hl, Mem.writeAt_length _ _ _ hl', h.len], fun j => ?_, fun hs w => ?_⟩
  · rw [writeAt_get hl, writeAt_get hl', hb.len]
    split
    · exact hb.byte _
    · exact h.byte _
  · rcases ha hs with ⟨h1, h2⟩ | hp
    · by_cases hw : o ≤ 4 * w ∧ 4 * w < o + bs.length
      · rcases hb.word hs (w - o / 4) with h3 | h3
        · refine .inl fun j hj => ?_
          rw [writeAt_get hl, ite_eq_left (by omega)]
          exact h3 _ (by omega)
        · refine .inr fun j hj => ?_
          rw [writeAt_get hl, writeAt_get hl', hb.len, ite_eq_left (by omega), ite_eq_left (by omega)]
          exact h3 _ (by omega)
      · rcases h.word hs w with h3 | h3
        · refine .inl fun j hj => ?_
          rw [writeAt_get hl, ite_eq_right (by omega)]
          exact h3 _ hj
        · refine .inr fun j hj => ?_
          rw [writeAt_get hl, writeAt_get hl', hb.len, ite_eq_right (by omega), ite_eq_right (by omega)]
          exact h3 _ hj
    · rcases h.word hs w with h3 | h3
      · refine .inl fun j hj => ?_
        rw [writeAt_get hl]
        split
        · exact (hp.xo (f := f) (n := n) _).2
        · exact h3 _ hj
      · refine .inr fun j hj => ?_
        rw [writeAt_get hl, writeAt_get hl', hb.len]
        split
        · exact (hp.xo _).1
        · exact h3 _ hj

/-- A pointer and its counterpart: the same address, and the counterpart of
its provenance, if it has one. -/
structure PtrR (f : AllocId → AllocId) (n : Nat) (p q : Pointer) : Prop where
  lt : p.addr < 4294967296
  addr : q.addr = p.addr
  prov : ∀ i, p.prov = .alloc i → i < n ∧ q.prov = .alloc (f i)

theorem PtrR.ext {f f1 : AllocId → AllocId} {n n1 : Nat} (hn : n ≤ n1) (hf : ∀ i, i < n → f1 i = f i)
    {p q : Pointer} (h : PtrR f n p q) : PtrR f1 n1 p q :=
  ⟨h.lt, h.addr, fun i hi => ⟨Nat.lt_of_lt_of_le (h.prov i hi).1 hn, by rw [hf i (h.prov i hi).1]; exact (h.prov i hi).2⟩⟩

/-! ## Memories -/

/-- An allocation and its counterpart. -/
structure AR (st : Bool) (f : AllocId → AllocId) (n : Nat) (a b : Allocation) : Prop where
  kind : b.kind = a.kind
  base : b.base = a.base
  size : b.size = a.size
  live : b.live = a.live
  ro : b.readOnly = a.readOnly
  bytes : BsR st f n a.bytes b.bytes
  exp : a.exposed = true → b.exposed = true

theorem AR.ext {f f1 : AllocId → AllocId} {n n1 : Nat} (hn : n ≤ n1) (hf : ∀ i, i < n → f1 i = f i)
    {a b : Allocation} (h : AR st f n a b) : AR st f1 n1 a b := { h with bytes := h.bytes.ext hn hf }

/-- What a function of the lowering that is running has: its objects, by
their identifiers, and the bytes of the frames of the calls in progress
that the core program does not have. -/
structure Loc where
  objs : List (AllocId × Allocation) := []
  fr : Nat := 0

/-- The memory of the core program and that of the lowered one; `f` gives
the counterpart of an allocation, and `X` what the lowered program has
besides while a function of the lowering runs. -/
structure MR (st : Bool) (X : Loc) (f : AllocId → AllocId) (m m' : Mem) : Prop where
  get : ∀ (i : Nat) a, m.allocs[i]? = some a → ∃ b, m'.allocs[f i]? = some b ∧ AR st f m.allocs.length a b
  inj : ∀ i j : Nat, i < m.allocs.length → j < m.allocs.length → f i = f j → i = j
  dead : ∀ (j : Nat) b, m'.allocs[j]? = some b → b.live = true →
    (∃ i, i < m.allocs.length ∧ f i = j) ∨ ∃ a, (j, a) ∈ X.objs
  loc : ∀ x ∈ X.objs, (∃ e, m'.allocs[x.1]? = some { x.2 with exposed := e }) ∧
    ∀ i, i < m.allocs.length → f i ≠ x.1
  limit : m'.limit = m.limit
  events : m'.events = m.events
  place : m'.place = m.place
  frames : m'.frames = m.frames + X.fr
  floor : m'.floor ≤ m.floor
  wf : m.WF
  sep : m'.Sep
  stack : ∃ top code, m.place = .stack top code
  lim32 : m.limit ≤ 4294967296
  words : ∀ a ∈ m.allocs, a.base % 4 = 0
  unexp : st = false → ∀ a ∈ m.allocs, a.exposed = false
  small : ∀ a ∈ m.allocs, a.size < 2147483648
  fit0 : ∀ {i : Nat} {a}, m.allocs[i]? = some a → a.live = true → max 4096 m.floor ≤ a.base ∧ a.base + a.size < m.limit
  fit : ∀ (i : Nat) a, m'.allocs[i]? = some a → a.live = true → max 4096 m'.floor ≤ a.base ∧ a.base + a.size < m.limit

theorem MR.deadExt {X : Loc} {f : AllocId → AllocId} {m m' m'' : Mem} (h : MR st X f m m') (hd : Dead m' m'') : MR st X f m m'' := by
  obtain ⟨dead, rfl, hd⟩ := hd
  have hget : ∀ {i : Nat} {a : Allocation}, m'.allocs[i]? = some a → (m'.allocs ++ dead)[i]? = some a :=
    fun h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  have hold : ∀ {j : Nat} {b : Allocation}, (m'.allocs ++ dead)[j]? = some b → b.live = true →
      m'.allocs[j]? = some b := fun {j b} hj hl => by
    by_cases hlt : j < m'.allocs.length
    · rw [List.getElem?_append_left hlt] at hj; exact hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have := (hd b (List.mem_of_getElem? hj)).1
      rw [hl] at this; cases this
  exact { h with
    get := fun i a ha => by
      obtain ⟨b, h1, h2⟩ := h.get i a ha
      exact ⟨b, hget h1, h2⟩
    dead := fun j b hj hl => h.dead j b (hold hj hl) hl
    loc := fun x hx => by
      obtain ⟨⟨e, h1⟩, h2⟩ := h.loc x hx
      exact ⟨⟨e, hget h1⟩, h2⟩
    sep := fun i j a b hij ha hb hla hlb => h.sep i j a b hij (hold ha hla) (hold hb hlb) hla hlb
    fit := fun i a ha hl => h.fit i a (hold ha hl) hl }

/-- Two addresses in the same live object: one candidate only. -/
theorem MR.same {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {i j : Nat} {a b : Allocation}
    (ha : m.allocs[i]? = some a) (hl : a.live = true) (hb : m'.allocs[j]? = some b) (hl' : b.live = true)
    {x : Nat} (h1 : a.base ≤ x) (h2 : x ≤ a.base + a.size) (h3 : b.base ≤ x) (h4 : x ≤ b.base + b.size) :
    j = f i ∧ AR st f m.allocs.length a b := by
  obtain ⟨c, hc, hr⟩ := h.get i a ha
  by_cases hij : f i = j
  · rw [hij, hb] at hc; cases hc
    exact ⟨hij.symm, hr⟩
  · exfalso
    have := h.sep (f i) j c b hij hc hb (hr.live.trans hl) hl'
    have e1 := hr.base; have e2 := hr.size
    omega

/-- An access through the counterpart of a pointer is one to the
counterpart of the object. -/
theorem MR.check {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {n al : Nat} {i : AllocId} {o : Nat} (hc : m.check p n al = .ok (i, o)) :
    m'.check q n al = .ok (f i, o) := by
  obtain ⟨a, ha, hp, hl, hk, hb1, hb2, hal, rfl⟩ := Mem.check_some hc
  obtain ⟨b, hb, hab⟩ := h.get i a ha
  unfold Mem.check
  rw [(hq.prov i hp).2]
  simp only [hb]
  rw [ite_eq_right (by simp [hab.live, hl]), ite_eq_right (by simp [hab.kind, hk]), hab.base, hab.size, hq.addr,
    ite_eq_right (by omega), ite_eq_right hal]

theorem mod_of_aligned {a al : Nat} (h : ¬ (al ≠ 0 ∧ a % al ≠ 0)) (h0 : al ≠ 0) (h4 : al % 4 = 0) : a % 4 = 0 := by
  have : a % al = 0 := Decidable.byContradiction fun e => h ⟨h0, e⟩
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h4) (Nat.dvd_of_mod_eq_zero this))

theorem MR.loadBytes {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {n al : Nat} {bs : List MemByte} (hc : m.loadBytes p n al = .ok bs) :
    bs.length = n ∧ ∃ cs, m'.loadBytes q n al = .ok cs ∧
      (∀ vs, Mem.byteValues bs = .ok vs → Mem.byteValues cs = .ok vs) ∧
      ((st = true → al ≠ 0 ∧ al % 4 = 0) → BsR st f m.allocs.length bs cs) := by
  unfold Mem.loadBytes at hc ⊢
  simp only [bind, Except.bind] at hc ⊢
  split at hc
  · cases hc
  rename_i r hr
  obtain ⟨i, o⟩ := r
  obtain ⟨a, ha, hp, hl, hk, hb1, hb2, hal, ho⟩ := Mem.check_some hr
  simp only [ha] at hc
  cases hc
  have hlen := h.wf a (List.mem_of_getElem? ha)
  refine ⟨by simp; omega, ?_⟩
  obtain ⟨b, hb, hab⟩ := h.get i a ha
  rw [h.check hq hr]
  simp only [hb]
  refine ⟨_, rfl, fun vs => values_of (f := f) (n := m.allocs.length) (by simp [hab.bytes.len]) fun j => ?_, fun h04 => ?_⟩
  · rw [List.getElem?_take, List.getElem?_drop, List.getElem?_take, List.getElem?_drop]
    split
    · exact hab.bytes.byte _
    · trivial
  · refine hab.bytes.slice (fun hst => ?_) n
    have := mod_of_aligned hal (h04 hst).1 (h04 hst).2
    have := h.words a (List.mem_of_getElem? ha)
    omega

/-- How the memory of the core program may change: allocations stay where
they are (§6.2.4p2). -/
structure Grow (m m1 : Mem) : Prop where
  get : ∀ (i : Nat) a, m.allocs[i]? = some a → ∃ b, m1.allocs[i]? = some b ∧ b.base = a.base ∧ b.kind = a.kind
  old : ∀ (i : Nat) a b, m.allocs[i]? = some a → m1.allocs[i]? = some b → b.size = a.size ∧ (b.live = true → a.live = true)
  limit : m1.limit = m.limit
  floor : m1.floor = m.floor
  place : m1.place = m.place

theorem Grow.refl (m : Mem) : Grow m m := ⟨fun _ a h => ⟨a, h, rfl, rfl⟩, fun _ a b h h' => by rw [h] at h'; cases h'; exact ⟨rfl, id⟩, rfl, rfl, rfl⟩

theorem Grow.trans {m m1 m2 : Mem} (h : Grow m m1) (h' : Grow m1 m2) : Grow m m2 :=
  ⟨fun i a ha => by
    obtain ⟨b, h1, h2, h3⟩ := h.get i a ha
    obtain ⟨c, h4, h5, h6⟩ := h'.get i b h1
    exact ⟨c, h4, h5.trans h2, h6.trans h3⟩, fun i a c ha hc => by
    obtain ⟨b, hb, -⟩ := h.get i a ha
    exact ⟨(h'.old i b c hb hc).1.trans (h.old i a b ha hb).1, fun hl => (h.old i a b ha hb).2 ((h'.old i b c hb hc).2 hl)⟩,
    h'.limit.trans h.limit, h'.floor.trans h.floor, h'.place.trans h.place⟩

theorem Grow.len {m m1 : Mem} (h : Grow m m1) : m.allocs.length ≤ m1.allocs.length := by
  by_cases h0 : m.allocs.length = 0
  · omega
  · have hl : m.allocs.length - 1 < m.allocs.length := by omega
    obtain ⟨b, h1, -⟩ := h.get _ _ (List.getElem?_eq_getElem hl)
    have := (List.getElem?_eq_some_iff.1 h1).1
    omega

theorem Dead.grow {m m' : Mem} (h : Dead m m') : Grow m m' := by
  obtain ⟨d, rfl, -⟩ := h
  exact ⟨fun i a ha => ⟨a, by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha, rfl, rfl⟩, fun i a b ha hb => by
    have hb : (m.allocs ++ d)[i]? = some b := hb
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha] at hb; cases hb; exact ⟨rfl, id⟩, rfl, rfl, rfl⟩

theorem Grow.base {ctx : Ctx Stmt} {m m1 : Mem} (h : Grow m m1) (hb : Fp.Base ctx m) : Fp.Base ctx m1 where
  limit := h.limit ▸ hb.limit
  funs c p hp := by
    obtain ⟨id, a, h1, h2, h3⟩ := hb.funs c p hp
    obtain ⟨b, h4, h5, -⟩ := h.get id a h2
    exact ⟨id, b, h1, h4, h5.trans h3⟩

theorem grow_set {m : Mem} {i : Nat} {a b : Allocation} (ha : m.allocs[i]? = some a) (h1 : b.base = a.base)
    (h2 : b.kind = a.kind) (h3 : b.size = a.size) (h4 : b.live = true → a.live = true) :
    Grow m { m with allocs := m.allocs.set i b } := by
  refine ⟨fun j c hc => ?_, fun j c d hc hd => ?_, rfl, rfl, rfl⟩
  rotate_left
  · by_cases hj : j = i
    · subst hj
      rw [ha] at hc; cases hc
      have hd : (m.allocs.set j b)[j]? = some d := hd
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hd; cases hd
      exact ⟨h3, h4⟩
    · have hd : (m.allocs.set i b)[j]? = some d := hd
      rw [List.getElem?_set_ne (Ne.symm hj), hc] at hd; cases hd; exact ⟨rfl, id⟩
  by_cases hj : j = i
  · subst hj
    rw [ha] at hc; cases hc
    exact ⟨b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, h1, h2⟩
  · exact ⟨c, by rw [← hc]; exact List.getElem?_set_ne (Ne.symm hj), rfl, rfl⟩

/-- An allocation and its counterpart are changed in the same way. -/
theorem MR.set {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {i : Nat} {a b a1 b1 : Allocation}
    (ha : m.allocs[i]? = some a) (hb : m'.allocs[f i]? = some b) (hr : AR st f m.allocs.length a1 b1) (h1 : a1.base = a.base)
    (h2 : a1.size = a.size) (h5 : a1.exposed = a.exposed) (h3 : a1.live = true → a.live = true) (h4 : a1.bytes.length = a.bytes.length) :
    MR st X f { m with allocs := m.allocs.set i a1 } { m' with allocs := m'.allocs.set (f i) b1 } := by
  have hi := (List.getElem?_eq_some_iff.1 ha).1
  have hfi := (List.getElem?_eq_some_iff.1 hb).1
  have hget : ∀ {j : Nat} {c : Allocation}, (m.allocs.set i a1)[j]? = some c →
      (j = i ∧ c = a1) ∨ (j ≠ i ∧ m.allocs[j]? = some c) := fun {j c} hc => by
    by_cases hj : j = i
    · subst hj
      rw [List.getElem?_set_self hi] at hc; cases hc
      exact .inl ⟨rfl, rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hc; exact .inr ⟨hj, hc⟩
  obtain ⟨b0, hb0, hab⟩ := h.get i a ha
  rw [hb] at hb0; cases hb0
  have hget' : ∀ {j : Nat} {c : Allocation}, (m'.allocs.set (f i) b1)[j]? = some c →
      (j = f i ∧ c = b1) ∨ (j ≠ f i ∧ m'.allocs[j]? = some c) := fun {j c} hc => by
    by_cases hj : j = f i
    · subst hj
      rw [List.getElem?_set_self hfi] at hc; cases hc
      exact .inl ⟨rfl, rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hc; exact .inr ⟨hj, hc⟩
  have e1 : b1.base = b.base := hr.base.trans (h1.trans hab.base.symm)
  have e2 : b1.size = b.size := hr.size.trans (h2.trans hab.size.symm)
  have e3 : b1.live = true → b.live = true := fun hl => hab.live.trans (h3 (hr.live.symm.trans hl))
  refine { h with
    get := fun j c hc => ?_
    inj := by simpa using h.inj
    dead := fun j c hc hl => ?_
    loc := fun x hx => ?_
    wf := fun c hc => ?_
    sep := fun j k c d hjk hc hd hlc hld => ?_
    words := fun c hc => ?_
    unexp := fun hst c hc => ?_
    small := fun c hc => ?_
    fit0 := fun {j c} hc hl => ?_
    fit := fun j c hc hl => ?_ }
  · rcases hget hc with ⟨rfl, rfl⟩ | ⟨hj, hc⟩
    · exact ⟨b1, List.getElem?_set_self hfi, by simpa using hr⟩
    · obtain ⟨d, hd, hcd⟩ := h.get j c hc
      refine ⟨d, ?_, by simpa using hcd⟩
      rw [← hd]
      exact List.getElem?_set_ne fun e => hj (h.inj i j hi (List.getElem?_eq_some_iff.1 hc).1 e).symm
  · simp only [List.length_set]
    rcases hget' hc with ⟨rfl, -⟩ | ⟨-, hc'⟩
    · exact .inl ⟨i, hi, rfl⟩
    · exact h.dead j c hc' hl
  · obtain ⟨⟨e, k1⟩, k2⟩ := h.loc x hx
    refine ⟨⟨e, ?_⟩, by simpa using k2⟩
    rw [← k1]
    exact List.getElem?_set_ne (k2 i hi)
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hc
    rcases hget (by rw [List.getElem?_eq_getElem hj, e]) with ⟨-, rfl⟩ | ⟨-, hc⟩
    · rw [h4, h2]; exact h.wf a (List.mem_of_getElem? ha)
    · exact h.wf c (List.mem_of_getElem? hc)
  · rcases hget' hc with ⟨rfl, rfl⟩ | ⟨hj, hc'⟩ <;> rcases hget' hd with ⟨rfl, rfl⟩ | ⟨hk, hd'⟩
    · exact absurd rfl hjk
    · rw [e1, e2]; exact h.sep _ _ _ _ hjk hb hd' (e3 hlc) hld
    · rw [e1, e2]; exact h.sep _ _ _ _ hjk hc' hb hlc (e3 hld)
    · exact h.sep _ _ _ _ hjk hc' hd' hlc hld
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hc
    rcases hget (by rw [List.getElem?_eq_getElem hj, e]) with ⟨-, rfl⟩ | ⟨-, hc⟩
    · rw [h1]; exact h.words a (List.mem_of_getElem? ha)
    · exact h.words c (List.mem_of_getElem? hc)
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hc
    rcases hget (by rw [List.getElem?_eq_getElem hj, e]) with ⟨-, rfl⟩ | ⟨-, hc⟩
    · rw [h5]; exact h.unexp hst a (List.mem_of_getElem? ha)
    · exact h.unexp hst c (List.mem_of_getElem? hc)
  · obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hc
    rcases hget (by rw [List.getElem?_eq_getElem hj, e]) with ⟨-, rfl⟩ | ⟨-, hc⟩
    · rw [h2]; exact h.small a (List.mem_of_getElem? ha)
    · exact h.small c (List.mem_of_getElem? hc)
  · rcases hget hc with ⟨rfl, rfl⟩ | ⟨hj, hc'⟩
    · rw [h1, h2]; exact h.fit0 ha (h3 hl)
    · exact h.fit0 hc' hl
  · rcases hget' hc with ⟨rfl, rfl⟩ | ⟨hj, hc'⟩
    · rw [e1, e2]; exact h.fit _ _ hb (e3 hl)
    · exact h.fit _ _ hc' hl

theorem MR.storeBytes {X : Loc} {f : AllocId → AllocId} {m m' m1 : Mem} (h : MR st X f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {al : Nat} {bs cs : List MemByte} (hbs : BsR st f m.allocs.length bs cs)
    (hw : st = true → (al ≠ 0 ∧ al % 4 = 0 ∧ bs.length % 4 = 0) ∨ Plain bs cs)
    (hc : m.storeBytes p bs al = .ok m1) :
    Grow m m1 ∧ ∃ m1', m'.storeBytes q cs al = .ok m1' ∧ MR st X f m1 m1' ∧ Grow m' m1' := by
  unfold Mem.storeBytes at hc ⊢
  simp only [bind, Except.bind] at hc ⊢
  split at hc
  · cases hc
  rename_i r hr
  obtain ⟨i, o⟩ := r
  obtain ⟨a, ha, hp, hl, hk, hb1, hb2, hal, ho⟩ := Mem.check_some hr
  simp only [ha] at hc
  split at hc
  · cases hc
  rename_i hro
  cases hc
  have hlen := h.wf a (List.mem_of_getElem? ha)
  refine ⟨grow_set ha rfl rfl rfl id, ?_⟩
  rw [hbs.len, h.check hq hr]
  obtain ⟨b, hb, hab⟩ := h.get i a ha
  simp only [hb]
  rw [ite_eq_right (by rw [hab.ro]; exact hro)]
  refine ⟨_, rfl, h.set ha hb ?_ rfl rfl rfl id ?_, grow_set hb rfl rfl rfl id⟩
  · refine { hab with bytes := writeAt_BsR hab.bytes hbs (by omega) (fun hst => (hw hst).imp_left fun ⟨h0, h4, hs⟩ => ⟨?_, hs⟩) }
    have := mod_of_aligned hal h0 h4
    have := h.words a (List.mem_of_getElem? ha)
    omega
  · exact Mem.writeAt_length _ _ _ (by omega)

/-! ## Allocation -/

theorem foldl_min (g : Slot → Bool) : ∀ (l : List Slot) (b x : Nat),
    x ≤ l.foldl (fun b s => if s.live then min b s.base else b) b ↔ x ≤ b ∧ ∀ s ∈ l, s.live = true → x ≤ s.base
  | [], b, x => by simp
  | s :: l, b, x => by
    simp only [List.foldl_cons, foldl_min g l, List.forall_mem_cons]
    split
    · rename_i h; simp only [h, forall_const, Nat.le_min]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rename_i h; simp [h]

/-- The live objects have the same addresses and sizes. -/
theorem MR.slots {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') (hX : X.objs = []) (P : Nat → Nat → Prop) :
    (∀ s ∈ m.slots, s.live = true → P s.base s.size) ↔ ∀ s ∈ m'.slots, s.live = true → P s.base s.size := by
  unfold Mem.slots
  constructor
  · intro hp s hs hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hb
    have hb' : m'.allocs[j]? = some b := by rw [List.getElem?_eq_getElem hj, e]
    obtain ⟨i, hi, rfl⟩ := (h.dead j b hb' hl).resolve_right (by rw [hX]; simp)
    obtain ⟨b2, h1, h2⟩ := h.get i m.allocs[i] (List.getElem?_eq_getElem hi)
    rw [hb'] at h1; cases h1
    have := hp m.allocs[i].slot (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩) (h2.live.symm.trans hl)
    simpa [Allocation.slot, h2.base, h2.size] using this
  · intro hp s hs hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨b, h1, h2⟩ := h.get i a (by rw [List.getElem?_eq_getElem hi, e])
    have := hp b.slot (List.mem_map.2 ⟨_, List.mem_of_getElem? h1, rfl⟩) (h2.live.trans hl)
    simpa [Allocation.slot, h2.base, h2.size] using this

/-- The stack pointer of the oracle is the same. -/
theorem MR.sp {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') (hX : X.objs = []) (top : Nat) :
    Placement.sp top m'.slots = Placement.sp top m.slots := by
  unfold Placement.sp
  apply Nat.le_antisymm
  · rw [foldl_min (fun s => s.live)]
    have := (foldl_min (fun s => s.live) m'.slots (top / 16 * 16) _).1 (Nat.le_refl _)
    exact ⟨this.1, (h.slots hX (fun b _ => _ ≤ b)).2 this.2⟩
  · rw [foldl_min (fun s => s.live)]
    have := (foldl_min (fun s => s.live) m.slots (top / 16 * 16) _).1 (Nat.le_refl _)
    exact ⟨this.1, (h.slots hX (fun b _ => _ ≤ b)).1 this.2⟩

theorem MR.placed {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') (hX : X.objs = []) (s al : Nat) :
    m'.place .object m'.slots s al = m.place .object m.slots s al := by
  rw [h.place]
  obtain ⟨top, code, ht⟩ := h.stack
  rw [ht]
  simp only [Placement.stack, h.sp hX top]

theorem MR.fits {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') (hX : X.objs = []) {b s al : Nat}
    (hf : m.fits b s al = true) : m'.fits b s al = true := by
  have e := h.slots hX (fun x n => b + s < x ∨ x + n < b)
  have key : ∀ l : List Slot, (l.all fun x => !x.live || decide (b + s < x.base) || decide (x.base + x.size < b)) = true ↔
      ∀ x ∈ l, x.live = true → (b + s < x.base ∨ x.base + x.size < b) := fun l => by
    rw [List.all_eq_true]
    exact forall_congr' fun x => imp_congr_right fun _ => by cases x.live <;> simp
  have hfl := h.floor
  unfold Mem.fits at hf ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
  simp only [decide_eq_true_eq] at h2 h3 ⊢
  exact ⟨⟨⟨h1, by omega⟩, by rw [h.limit]; exact h3⟩, (key _).2 (e.1 ((key _).1 h4))⟩

theorem allocObject_eq (s al : Nat) (m : Mem) : Interp.allocObject s al m =
    match m.alloc .object s al false with
    | some (m', id) => .ok ((id, m'.allocs[id]!.base), m')
    | none => .error .outOfMemory := by
  unfold Interp.allocObject
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]
  rcases m.alloc .object s al false with _ | ⟨m', id⟩ <;> rfl

/-- A new object: at the same address in both memories (§6.2.4p6). -/
theorem MR.allocObject {X : Loc} {f : AllocId → AllocId} {m m' m1 : Mem} (h : MR st X f m m') (hX : X.objs = []) {s al : Nat} {id : AllocId} {b : Nat}
    (hs : s < 2147483648) (ha : Interp.allocObject s al m = .ok ((id, b), m1)) :
    id = m.allocs.length ∧ Grow m m1 ∧ m1.allocs.length = m.allocs.length + 1 ∧
      (∃ a, m1.allocs[id]? = some a ∧ a.kind = .object) ∧
      ∃ m1', Interp.allocObject s al m' = .ok ((m'.allocs.length, b), m1') ∧ Grow m' m1' ∧
        MR st X (fun i => if i = m.allocs.length then m'.allocs.length else f i) m1 m1' := by
  rw [allocObject_eq] at ha
  rw [allocObject_eq]
  cases hm : m.alloc .object s al false with
  | none => rw [hm] at ha; cases ha
  | some r =>
    obtain ⟨m2, id2⟩ := r
    rw [hm] at ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
    unfold Mem.alloc at hm
    dsimp only at hm
    split at hm
    rotate_left
    · cases hm
    rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    have hpl := h.placed hX (max s 1) (max al 1)
    generalize hb : m.place .object m.slots (max s 1) (max al 1) = b at *
    generalize ha : (⟨.object, b, max s 1, true, false, false,
      ([] ++ List.replicate (max s 1) MemByte.uninit).take (max s 1)⟩ : Allocation) = a at *
    have hself : (m.allocs ++ [a])[m.allocs.length]? = some a := by simp
    have hself' : (m'.allocs ++ [a])[m'.allocs.length]? = some a := by simp
    have hab : a.base = b := by rw [← ha]
    have hbase : ((m.allocs ++ [a])[m.allocs.length]!).base = b := by rw [getElem!_def, hself]; exact hab
    have hbase' : ((m'.allocs ++ [a])[m'.allocs.length]!).base = b := by rw [getElem!_def, hself']; exact hab
    have hm' : m'.alloc .object s al false = some ({ m' with allocs := m'.allocs ++ [a] }, m'.allocs.length) := by
      unfold Mem.alloc
      dsimp only
      rw [hpl, ite_eq_left (h.fits hX hf), ← ha]
    have hget : ∀ {l : List Allocation} {i : Nat} {c : Allocation}, l[i]? = some c → (l ++ [a])[i]? = some c :=
      fun h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
    have hinv : ∀ {l : List Allocation} {i : Nat} {c : Allocation}, (l ++ [a])[i]? = some c →
        (i < l.length ∧ l[i]? = some c) ∨ (i = l.length ∧ c = a) := fun {l i c} hc => by
      by_cases hi : i < l.length
      · rw [List.getElem?_append_left hi] at hc; exact .inl ⟨hi, hc⟩
      · have := (List.getElem?_eq_some_iff.1 hc).1
        simp only [List.length_append, List.length_singleton] at this
        obtain rfl : i = l.length := by omega
        simp only [List.getElem?_concat_length, Option.some.injEq] at hc
        exact .inr ⟨rfl, hc.symm⟩
    have hgrow : ∀ m : Mem, Grow m { m with allocs := m.allocs ++ [a] } := fun m =>
      ⟨fun i c hc => ⟨c, hget hc, rfl, rfl⟩, fun i c d hc hd => by
        have hd : (m.allocs ++ [a])[i]? = some d := hd
        rw [hget hc] at hd; cases hd; exact ⟨rfl, id⟩, rfl, rfl, rfl⟩
    have hsz : a.size = max s 1 := by rw [← ha]
    have hal : a.live = true := by rw [← ha]
    have hfit : max 4096 m.floor ≤ b ∧ b + max s 1 + 1 ≤ m.limit := by
      unfold Mem.fits at hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
      exact ⟨hf.1.1.2, hf.1.2⟩
    refine ⟨rfl, hgrow m, by simp, ⟨a, hself, by rw [← ha]⟩, { m' with allocs := m'.allocs ++ [a] }, ?_, hgrow m', ?_⟩
    · rw [hm']
      show Except.ok ((_, ((m'.allocs ++ [a])[m'.allocs.length]!).base), _) = _
      rw [hbase']
      congr 3
      exact hbase.symm
    · have hsame : ∀ i, i < m.allocs.length → (if i = m.allocs.length then m'.allocs.length else f i) = f i :=
        fun i hi => ite_eq_right (Nat.ne_of_lt hi)
      have hsep : (({ m' with allocs := m'.allocs ++ [a] } : Mem)).Sep := Mem.alloc_sep h.sep hm'
      refine { h with
        get := fun i c hc => ?_
        inj := fun i j hi hj hij => ?_
        dead := fun j c hc hl => ?_
        loc := fun x hx => ?_
        wf := fun c hc => ?_
        sep := hsep
        words := fun c hc => ?_
        unexp := fun hst c hc => ?_
        small := fun c hc => ?_
        fit0 := fun {i c} hc hl => ?_
        fit := fun i c hc hl => ?_ }
      · rcases hinv hc with ⟨hi, hc⟩ | ⟨rfl, rfl⟩
        · obtain ⟨d, h1, h2⟩ := h.get i c hc
          exact ⟨d, by simp only [ite_eq_right (Nat.ne_of_lt hi)]; exact hget h1, h2.ext (by simp) hsame⟩
        · refine ⟨c, by simp only [ite_true]; exact hself', ⟨rfl, rfl, rfl, rfl, rfl, Plain.bsR ⟨rfl, fun j b hb => ?_⟩, id⟩⟩
          left
          rw [← ha] at hb
          have := List.mem_of_mem_take (List.mem_of_getElem? hb)
          simp only [List.nil_append, List.mem_replicate] at this
          exact this.2
      · simp only [List.length_append, List.length_singleton] at hi hj
        have hlt : ∀ k, k < m.allocs.length → f k < m'.allocs.length := fun k hk => by
          obtain ⟨d, h1, -⟩ := h.get k _ (List.getElem?_eq_getElem hk)
          exact (List.getElem?_eq_some_iff.1 h1).1
        by_cases h1 : i = m.allocs.length <;> by_cases h2 : j = m.allocs.length
        · exact h1.trans h2.symm
        · have h3 := hlt j (by omega)
          simp only [h1, h2, ite_true, ite_false] at hij
          rw [← hij] at h3; exact absurd h3 (Nat.lt_irrefl _)
        · have h3 := hlt i (by omega)
          simp only [h1, h2, ite_true, ite_false] at hij
          rw [hij] at h3; exact absurd h3 (Nat.lt_irrefl _)
        · simp only [h1, h2, ite_false] at hij
          exact h.inj i j (by omega) (by omega) hij
      · simp only [List.length_append, List.length_singleton]
        rcases hinv hc with ⟨hj, hc⟩ | ⟨rfl, rfl⟩
        · obtain ⟨i, h1, h2⟩ := (h.dead j c hc hl).resolve_right (by rw [hX]; simp)
          exact .inl ⟨i, by omega, by rw [ite_eq_right (Nat.ne_of_lt h1)]; exact h2⟩
        · exact .inl ⟨m.allocs.length, by omega, by simp⟩
      · rw [hX] at hx; cases hx
      · rcases List.mem_append.1 hc with hc | hc
        · exact h.wf c hc
        · simp only [List.mem_singleton] at hc
          rw [hc, ← ha]; simp
      · rcases List.mem_append.1 hc with hc | hc
        · exact h.words c hc
        · simp only [List.mem_singleton] at hc
          rw [hc, hab, ← hb]
          obtain ⟨top, code, ht⟩ := h.stack
          rw [ht]; simp only [Placement.stack]; omega
      · rcases List.mem_append.1 hc with hc | hc
        · exact h.unexp hst c hc
        · simp only [List.mem_singleton] at hc
          rw [hc, ← ha]
      · rcases List.mem_append.1 hc with hc | hc
        · exact h.small c hc
        · simp only [List.mem_singleton] at hc
          rw [hc, hsz]; omega
      · rcases hinv hc with ⟨-, hc⟩ | ⟨rfl, rfl⟩
        · exact h.fit0 hc hl
        · rw [hab, hsz]; exact ⟨hfit.1, by show _ < m.limit; omega⟩
      · rcases hinv hc with ⟨-, hc⟩ | ⟨rfl, rfl⟩
        · exact h.fit i c hc hl
        · rw [hab, hsz]
          have := h.floor
          exact ⟨by show max 4096 m'.floor ≤ b; omega, by show _ < m.limit; omega⟩

/-- The end of a lifetime (§6.2.4p2). -/
theorem MR.kill {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {i : Nat} (hi : i < m.allocs.length) :
    MR st X f (m.kill i) (m'.kill (f i)) ∧ Grow m (m.kill i) ∧ Grow m' (m'.kill (f i)) := by
  have hk : ∀ (m : Mem) (i : Nat) a, m.allocs[i]? = some a →
      m.kill i = { m with allocs := m.allocs.set i { a with live := false } } := fun m i a ha => by
    unfold Mem.kill
    congr 1
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_modify]
    by_cases hj : i = j
    · subst hj
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, ha]; simp
    · rw [List.getElem?_set_ne hj]; simp [hj]
  have ha := List.getElem?_eq_getElem hi
  obtain ⟨b, hb, hr⟩ := h.get i _ ha
  rw [hk m i _ ha, hk m' (f i) _ hb]
  exact ⟨h.set ha hb { hr with live := rfl } rfl rfl rfl (fun h => by cases h) rfl,
    grow_set ha rfl rfl rfl (fun h => by cases h), grow_set hb rfl rfl rfl (fun h => by cases h)⟩

end safecc.Front.Wide
