-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Raw
import safecc.Compiler.RawFrame
import safecc.Compiler.SelStart

/-!
# Pass 7: relating the C memory to raw memory

The simulation proof of pass 7 (`safecc.Compiler.EraseProof`) relates the
abstract memory of the C semantics to the flat memory of the raw machine
(`safecc.Compiler.Raw`):

* an abstract byte to the raw byte with its value; an uninitialised byte
  to any byte (`BR`);
* a register value to its erasure: a pointer to its address, which lies
  below `2^XLEN` (`VR`);
* two memories (`MR`) when they have the same slots, limit, events and
  oracle, and every byte of a live object holds its value in raw memory.

It proves that the memory primitives keep `MR`: allocation and
deallocation change the slots the same way; a store changes the bytes of
one object, and leaves the others alone because live objects are separated
(`Mem.Sep`); a load reads related bytes.
-/

namespace safecc.Compiler.Erase

open safecc.C (Pointer MemByte Allocation AllocId Provenance Platform)

/-! ## Conditionals -/

theorem dpos {α : Sort _} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h := by simp [h]

theorem dneg {α : Sort _} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : ¬c) :
    dite c t e = e h := by simp [h]

theorem ipos {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : c) : ite c t e = t := by
  simp [h]

theorem ineg {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : ¬c) : ite c t e = e := by
  simp [h]

/-! ## Bytes and values -/

/-- An abstract byte and a raw byte that represents it. -/
def BR : MemByte → UInt8 → Prop
  | .byte v _, w => w = v
  | .uninit, _ | .indet, _ => True

/-- A value that is no pointer and carries no byte. -/
def _root_.safecc.C.Value.Plain : safecc.C.Value → Prop
  | .ptr _ | .byte .. => False
  | _ => True

/-- A register value that is no pointer and carries no byte. -/
def _root_.safecc.Compiler.Sel.Val.Plain : Sel.Val → Prop
  | .ptr _ | .byte .. => False
  | _ => True

/-- Lists of bytes, byte by byte. -/
def BRs (bs : List MemByte) (cs : List UInt8) : Prop :=
  bs.length = cs.length ∧ ∀ i (h1 : i < bs.length) (h2 : i < cs.length), BR bs[i] cs[i]

/-- A register value and its erasure. -/
inductive VR (X : Nat) : Sel.Val → Raw.Val → Prop
  | int (n : Nat) : VR X (.int n) (.int n)
  /-- What the value carries is erased; its word is the number. -/
  | byte (n : Nat) (i : AllocId) : VR X (.byte n (.prov i)) (.int n)
  /-- An indeterminate byte is whatever the machine has (§3.19.2). -/
  | indet (n N : Nat) : VR X (.byte n .indet) (.int N)
  | ptr (p : Pointer) (h : p.addr < 2 ^ X) : VR X (.ptr p) (.int p.addr)
  | agg {bs : List MemByte} {cs : List UInt8} (h : BRs bs cs) : VR X (.agg bs) (.agg cs)
  | undef : VR X .undef .undef

/-! ## Memories -/

/-- The C memory `m` and the raw memory `M`. -/
structure MR (m : safecc.C.Mem) (M : Raw.Mem) : Prop where
  slots : M.slots = m.slots
  limit : M.limit = m.limit
  events : M.events = m.events
  place : M.place = m.place
  frames : M.frames = m.frames
  bytes : ∀ (id : AllocId) (a : Allocation), m.allocs[id]? = some a → a.live = true →
    a.kind = .object →
    ∀ (i : Nat) (hi : i < a.bytes.length), BR a.bytes[i] (M.bytes (a.base + i))
  /-- The raw memory's functions are allocations of functions (§6.2.5p1). -/
  funs : ∀ i ∈ M.funs, ∃ a, m.allocs[i]? = some a ∧ a.kind ≠ .object
  floor : M.floor = m.floor

/-- A change of the C memory that keeps every allocation and its kind keeps
the functions of the raw memory functions. -/
theorem funs_keep {m m' : safecc.C.Mem} {F : List AllocId}
    (h : ∀ (i : Nat) (a : Allocation), m.allocs[i]? = some a →
      ∃ b : Allocation, m'.allocs[i]? = some b ∧ b.kind = a.kind)
    (hf : ∀ i ∈ F, ∃ a, m.allocs[i]? = some a ∧ a.kind ≠ .object) :
    ∀ i ∈ F, ∃ b, m'.allocs[i]? = some b ∧ b.kind ≠ .object := by
  intro i hi
  obtain ⟨a, ha, hk⟩ := hf i hi
  obtain ⟨b, hb, e⟩ := h i a ha
  exact ⟨b, hb, e ▸ hk⟩

/-- The allocations `fs` (those of the functions) exist and lie at
pairwise distinct addresses, so that an address determines the function
(§6.5.2.2p1). -/
def FunsOK (fs : List AllocId) (m : safecc.C.Mem) : Prop :=
  (∀ i ∈ fs, i < m.allocs.length) ∧
  ∀ i ∈ fs, ∀ j ∈ fs, ∀ (a b : Allocation), m.allocs[i]? = some a → m.allocs[j]? = some b →
    a.base = b.base → i = j

/-- What the proof needs of the C memory: allocations have their size in
bytes, live ones are separated, all lie below the limit, which lies below
`2^X` and below every device region, and the functions `fs` lie at
distinct addresses. -/
structure MInv (X : Nat) (pf : Platform) (fs : List AllocId) (m : safecc.C.Mem) : Prop where
  wf : m.WF
  sep : m.Sep
  bounded : m.Bounded
  limit : m.limit ≤ 2 ^ X
  devices : ∀ d ∈ pf.devices, m.limit ≤ d.1 ∨ d.1 + d.2 ≤ m.floor
  funs : FunsOK fs m

/-! ## Writing bytes -/

theorem writeAt_getElem (l bs : List MemByte) (off i : Nat) (h : off + bs.length ≤ l.length)
    (hi : i < (safecc.C.Mem.writeAt l off bs).length) :
    (safecc.C.Mem.writeAt l off bs)[i] =
      if hb : off ≤ i ∧ i < off + bs.length then bs[i - off]'(by omega)
      else l[i]'(by rw [safecc.C.Mem.writeAt_length l bs off h] at hi; exact hi) := by
  unfold safecc.C.Mem.writeAt at hi ⊢
  have ht : (l.take off).length = off := by simp; omega
  split
  · rename_i hb
    rw [List.getElem_append_left (by simp only [List.length_append, ht]; omega),
      List.getElem_append_right (by rw [ht]; omega)]
    simp only [ht]
  · rename_i hb
    by_cases h1 : i < off
    · rw [List.getElem_append_left (by simp only [List.length_append, ht]; omega),
        List.getElem_append_left (by rw [ht]; exact h1)]
      simp
    · rw [List.getElem_append_right (by simp only [List.length_append, ht]; omega)]
      simp only [List.getElem_drop, List.length_append, ht]
      congr 1
      omega

theorem read_getElem (M : Raw.Mem) (a n i : Nat) (h : i < (M.read a n).length) :
    (M.read a n)[i] = M.bytes (a + i) := by
  simp [Raw.Mem.read]

@[simp] theorem read_length (M : Raw.Mem) (a n : Nat) : (M.read a n).length = n := by
  simp [Raw.Mem.read]

theorem write_bytes (M : Raw.Mem) (a : Nat) (cs : List UInt8) (x : Nat) :
    (M.write a cs).bytes x = if h : a ≤ x ∧ x < a + cs.length then cs[x - a]'(by omega)
      else M.bytes x := by
  simp only [Raw.Mem.write]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · rfl

/-! ## Allocations -/

theorem getElem_of_mem_allocs {m : safecc.C.Mem} {id : AllocId} {a : Allocation}
    (h : m.allocs[id]? = some a) : a ∈ m.allocs := List.mem_of_getElem? h

/-- A load reads related bytes. -/
theorem loadBytes_rel {m : safecc.C.Mem} {M : Raw.Mem} (hr : MR m M) (hwf : m.WF) {p : Pointer}
    {n al : Nat} {bs : List MemByte} (h : m.loadBytes p n al = .ok bs) :
    BRs bs (M.read p.addr n) := by
  unfold safecc.C.Mem.loadBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hc
    obtain ⟨id, off⟩ := r
    obtain ⟨a, ha, -, hl, hk, hb1, hb2, -, hoff⟩ := safecc.C.Mem.check_some hc
    simp only [ha] at h
    cases h
    have hlen : a.bytes.length = a.size := hwf a (List.mem_of_getElem? ha)
    subst hoff
    refine ⟨by simp; omega, fun i h1 h2 => ?_⟩
    simp only [List.getElem_take, List.getElem_drop, read_getElem]
    have := hr.bytes id a ha hl hk (p.addr - a.base + i) (by simp at h1; omega)
    rw [show a.base + (p.addr - a.base + i) = p.addr + i by omega] at this
    exact this

/-- A store keeps the relation, and the invariant. -/
theorem storeBytes_rel {X : Nat} {pf : Platform} {fs : List AllocId} {m m' : safecc.C.Mem}
    {M : Raw.Mem} (hr : MR m M) (hi : MInv X pf fs m) {p : Pointer} {bs : List MemByte} {al : Nat}
    {cs : List UInt8} (hbc : BRs bs cs) (h : m.storeBytes p bs al = .ok m') :
    MR m' (M.write p.addr cs) := by
  unfold safecc.C.Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hc
  obtain ⟨id, off⟩ := r
  obtain ⟨a, ha, hp, hl, hk, hb1, hb2, -, hoff⟩ := safecc.C.Mem.check_some hc
  simp only [ha] at h
  split at h
  · cases h
  cases h
  subst hoff
  have hlen : a.bytes.length = a.size := hi.wf a (List.mem_of_getElem? ha)
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨?_, hr.limit, hr.events, hr.place, hr.frames, ?_, funs_keep (fun j c hc => ?_) hr.funs, hr.floor⟩
  rotate_right
  · simp only [List.getElem?_set]
    by_cases e : id = j
    · subst e
      rw [ha] at hc
      cases hc
      simp only [hid, ↓reduceIte]
      exact ⟨_, rfl, rfl⟩
    · exact ⟨c, by simp [e, hc], rfl⟩
  · show M.slots = _
    rw [hr.slots]
    simp only [safecc.C.Mem.slots]
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map, List.getElem?_set]
    by_cases e : id = j
    · subst e
      have ha' : m.allocs[id] = a := (List.getElem?_eq_some_iff.1 ha).2
      simp [hid, ha', Allocation.slot]
    · simp [e]
  · intro j b hb hlb hkb i hi'
    simp only [List.getElem?_set] at hb
    by_cases e : id = j
    · subst e
      simp only [hid, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      dsimp only at hi' ⊢
      have hw := safecc.C.Mem.writeAt_length a.bytes bs (p.addr - a.base) (by omega)
      rw [writeAt_getElem _ _ _ _ (by omega), write_bytes]
      by_cases hin : p.addr - a.base ≤ i ∧ i < p.addr - a.base + bs.length
      · rw [dpos hin, dpos (by rw [← hbc.1]; omega)]
        have := hbc.2 (i - (p.addr - a.base)) (by omega) (by rw [← hbc.1]; omega)
        have e : a.base + i - p.addr = i - (p.addr - a.base) := by omega
        simp only [e]
        exact this
      · rw [dneg hin, dneg (by rw [← hbc.1]; omega)]
        exact hr.bytes id a ha hl hk i (by rw [hw] at hi'; exact hi')
    · simp only [e, ↓reduceIte] at hb
      have hj := hi.sep id j a b e ha hb hl hlb
      have hlb' : b.bytes.length = b.size := hi.wf b (List.mem_of_getElem? hb)
      rw [write_bytes, dneg (by rw [← hbc.1]; omega)]
      exact hr.bytes j b hb hlb hkb i hi'

/-! ## Stores keep the invariant -/

/-- Actions keep existing allocations in place. -/
theorem Extends.place {m m' : safecc.C.Mem} (hx : safecc.C.Mem.Extends m m') {i : Nat}
    (hi : i < m.allocs.length) :
    m'.allocs[i]?.map (fun a => (a.base, a.size)) = m.allocs[i]?.map (fun a => (a.base, a.size)) := by
  obtain ⟨r, e⟩ := hx.places
  have := congrArg (fun l => l[i]?) e
  simp only [safecc.C.Mem.places] at this
  rw [List.getElem?_append_left (by simpa using hi)] at this
  simp only [List.getElem?_map] at this
  exact this.symm

theorem FunsOK.ext {fs : List AllocId} {m m' : safecc.C.Mem} (h : FunsOK fs m)
    (hx : safecc.C.Mem.Extends m m') : FunsOK fs m' := by
  have hlen : m.allocs.length ≤ m'.allocs.length := by
    have := hx.places.length_le
    simpa [safecc.C.Mem.places] using this
  refine ⟨fun i hi => Nat.lt_of_lt_of_le (h.1 i hi) hlen, ?_⟩
  intro i hi j hj a b ha hb hab
  have pa := Extends.place hx (h.1 i hi)
  have pb := Extends.place hx (h.1 j hj)
  rw [ha] at pa
  rw [hb] at pb
  cases ha0 : m.allocs[i]? with
  | none => rw [ha0] at pa; cases pa
  | some a0 =>
    cases hb0 : m.allocs[j]? with
    | none => rw [hb0] at pb; cases pb
    | some b0 =>
      rw [ha0] at pa
      rw [hb0] at pb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at pa pb
      exact h.2 i hi j hj a0 b0 ha0 hb0 (by rw [← pa.1, ← pb.1]; exact hab)

theorem MInv.of_ext {X : Nat} {pf : Platform} {fs : List AllocId} {m m' : safecc.C.Mem}
    (hi : MInv X pf fs m) (hx : safecc.C.Mem.Extends m m') (hw : m'.WF) (hs : m'.Sep) :
    MInv X pf fs m' :=
  ⟨hw, hs, hx.bounded hi.bounded, by rw [hx.limit]; exact hi.limit,
    fun d hd => by rw [hx.limit, hx.floor]; exact hi.devices d hd, hi.funs.ext hx⟩

theorem storeBytes_slots {m m' : safecc.C.Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : m'.slots = m.slots := by
  unfold safecc.C.Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hc
  obtain ⟨id, off⟩ := r
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  cases h
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  have ha' : m.allocs[id] = a := (List.getElem?_eq_some_iff.1 ha).2
  simp only [safecc.C.Mem.slots]
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_set]
  by_cases e : id = j
  · subst e
    simp [hid, ha', Allocation.slot]
  · simp [e]

theorem storeBytes_wf {m m' : safecc.C.Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (hw : m.WF) (h : m.storeBytes p bs al = .ok m') : m'.WF := by
  unfold safecc.C.Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hc
  obtain ⟨id, off⟩ := r
  obtain ⟨a, ha, -, -, -, hb1, hb2, -, hoff⟩ := safecc.C.Mem.check_some hc
  simp only [ha] at h
  split at h
  · cases h
  cases h
  subst hoff
  have hlen : a.bytes.length = a.size := hw a (List.mem_of_getElem? ha)
  intro b hb
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hb
  have hj' : j < m.allocs.length := by simpa using hj
  rw [List.getElem_set] at e
  split at e
  · subst e
    simp only
    rw [safecc.C.Mem.writeAt_length _ _ _ (by omega), hlen]
  · exact hw b (e ▸ List.getElem_mem hj')

theorem storeBytes_inv {X : Nat} {pf : Platform} {fs : List AllocId} {m m' : safecc.C.Mem}
    {p : Pointer} {bs : List MemByte} {al : Nat} (hi : MInv X pf fs m)
    (h : m.storeBytes p bs al = .ok m') : MInv X pf fs m' :=
  hi.of_ext (safecc.C.Mem.storeBytes_extends h) (storeBytes_wf hi.wf h)
    (hi.sep.of_slots (storeBytes_slots h))

/-! ## Making an object indeterminate -/

theorem write_read (M : Raw.Mem) (a n : Nat) : M.write a (M.read a n) = M := by
  cases M with
  | mk bytes slots limit events place =>
  simp only [Raw.Mem.write, Raw.Mem.read, List.length_map, List.length_range, Raw.Mem.mk.injEq,
    and_true]
  funext x
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  · rfl

/-- Whether a byte is indeterminate, so that any raw byte represents it. -/
def Vague (b : MemByte) : Prop := b = .uninit ∨ b = .indet

theorem Vague.br {b : MemByte} (h : Vague b) (w : UInt8) : BR b w := by
  rcases h with rfl | rfl <;> trivial

/-- The contents of an object that has not been stored to are indeterminate
(§6.2.4p6). -/
theorem freshBytes_vague (t : safecc.C.CType) (s : Nat) :
    ∀ b ∈ safecc.C.Interp.freshBytes t s, Vague b := by
  intro b hb
  unfold safecc.C.Interp.freshBytes at hb
  split at hb
  · exact .inr (List.mem_replicate.1 hb).2
  · cases hb

theorem staleBytes_vague (t : safecc.C.CType) (s : Nat) :
    ∀ b ∈ safecc.C.Interp.staleBytes t s, Vague b := by
  intro b hb
  have := (List.mem_replicate.1 hb).2
  split at this
  · exact .inr this
  · exact .inl this

/-- Storing indeterminate bytes relates to the unchanged raw memory: any
raw byte represents an indeterminate one (§6.2.4p6). -/
theorem storeBytes_uninit {X : Nat} {pf : Platform} {fs : List AllocId} {m m' : safecc.C.Mem}
    {M : Raw.Mem} (hr : MR m M) (hi : MInv X pf fs m) {p : Pointer} {bs : List MemByte} {al : Nat}
    (hv : ∀ b ∈ bs, Vague b) (h : m.storeBytes p bs al = .ok m') : MR m' M := by
  have := storeBytes_rel hr hi (cs := M.read p.addr bs.length) ⟨by simp, fun i h1 _ =>
    (hv _ (List.getElem_mem h1)).br _⟩ h
  rwa [write_read] at this

/-! ## Changes that keep where objects lie and what they hold -/

/-- `m'` differs from `m` at most in flags that the raw memory does not
see (exposure, read-only). -/
def Same (m m' : safecc.C.Mem) : Prop :=
  m'.allocs.length = m.allocs.length ∧
  ∀ (j : AllocId) (b : Allocation), m'.allocs[j]? = some b → ∃ a : Allocation,
    m.allocs[j]? = some a ∧ a.base = b.base ∧ a.size = b.size ∧ a.live = b.live ∧
      a.kind = b.kind ∧ a.bytes = b.bytes

theorem Same.slots {m m' : safecc.C.Mem} (h : Same m m') : m'.slots = m.slots := by
  have h1 := h.1
  apply List.ext_getElem?
  intro j
  simp only [safecc.C.Mem.slots, List.getElem?_map]
  cases hb : m'.allocs[j]? with
  | none =>
    have : m'.allocs.length ≤ j := List.getElem?_eq_none_iff.1 hb
    rw [List.getElem?_eq_none (by omega)]
  | some b =>
    obtain ⟨a, ha, e1, e2, e3, -⟩ := h.2 j b hb
    simp [ha, Allocation.slot, e1, e2, e3]

theorem Same.places {m m' : safecc.C.Mem} (h : Same m m') : m'.places = m.places := by
  have h1 := h.1
  apply safecc.C.Mem.places_ext
  · intro j a ha
    cases hb : m'.allocs[j]? with
    | none =>
      have : m'.allocs.length ≤ j := List.getElem?_eq_none_iff.1 hb
      have : j < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
      omega
    | some b =>
      obtain ⟨a', ha', e1, e2, -⟩ := h.2 j b hb
      rw [ha] at ha'
      cases ha'
      exact ⟨b, rfl, e1.symm, e2.symm⟩
  · intro j hj
    have : m.allocs.length ≤ j := List.getElem?_eq_none_iff.1 hj
    exact List.getElem?_eq_none (by omega)

theorem Same.wf {m m' : safecc.C.Mem} (h : Same m m') (hw : m.WF) : m'.WF := by
  intro b hb
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hb
  obtain ⟨a, ha, -, e2, -, -, e5⟩ := h.2 j b (by rw [← e]; exact List.getElem?_eq_getElem hj)
  rw [← e5, ← e2]
  exact hw a (List.mem_of_getElem? ha)

theorem Same.rel {m m' : safecc.C.Mem} {M : Raw.Mem} (h : Same m m') (hr : MR m M)
    (hl : m'.limit = m.limit) (he : m'.events = m.events) (hp : m'.place = m.place)
    (hf : m'.frames = m.frames) (hfl : m'.floor = m.floor) : MR m' M :=
  ⟨by rw [h.slots]; exact hr.slots, by rw [hl]; exact hr.limit, by rw [he]; exact hr.events,
    by rw [hp]; exact hr.place, by rw [hf]; exact hr.frames, fun j b hb hl hk i hi => by
      obtain ⟨a, ha, e1, -, e3, e4, e5⟩ := h.2 j b hb
      have := hr.bytes j a ha (e3 ▸ hl) (e4 ▸ hk) i (e5 ▸ hi)
      simp only [e5, e1] at this
      exact this,
    funs_keep (fun j a ha => by
      have hj : j < m'.allocs.length := by
        rw [h.1]; exact (List.getElem?_eq_some_iff.1 ha).1
      obtain ⟨a', ha', -, -, -, e4, -⟩ := h.2 j _ (List.getElem?_eq_getElem hj)
      rw [ha] at ha'
      cases ha'
      exact ⟨_, List.getElem?_eq_getElem hj, e4.symm⟩) hr.funs, by rw [hfl]; exact hr.floor⟩

theorem Same.inv {X : Nat} {pf : Platform} {fs : List AllocId} {m m' : safecc.C.Mem}
    (h : Same m m') (hi : MInv X pf fs m) (hl : m'.limit = m.limit) (he : m'.events = m.events)
    (hfl : m'.floor = m.floor) : MInv X pf fs m' :=
  hi.of_ext (safecc.C.Mem.Extends.of_eq he hl h.places hfl) (h.wf hi.wf) (hi.sep.of_slots h.slots)

theorem same_expose (m : safecc.C.Mem) (ids : List AllocId) : Same m (m.expose ids) := by
  refine ⟨by simp [safecc.C.Mem.expose], fun j b hb => ?_⟩
  simp only [safecc.C.Mem.expose, List.getElem?_map, List.getElem?_zipIdx] at hb
  cases ha : m.allocs[j]? with
  | none => simp [ha] at hb
  | some a =>
    simp only [ha, Option.map_some, Option.some.injEq] at hb
    refine ⟨a, rfl, ?_⟩
    split at hb <;> subst hb <;> simp

/-! ## Allocation -/

theorem fits_eq {m : safecc.C.Mem} {M : Raw.Mem} (hr : MR m M) (b s a : Nat) :
    M.fits b s a = m.fits b s a := by
  simp only [Raw.Mem.fits, safecc.C.Mem.fits, hr.slots, hr.limit, hr.floor]

/-- Allocation places the object at the same address in both memories. -/
theorem alloc_rel {m m' : safecc.C.Mem} {M : Raw.Mem} (hr : MR m M) {s al : Nat} {id : AllocId}
    {init : List MemByte} (hv : ∀ b ∈ init, Vague b)
    (h : m.alloc .object s al false init = some (m', id)) :
    ∃ M', M.alloc s al = some (M', id, m'.allocs[id]!.base) ∧ MR m' M' := by
  unfold safecc.C.Mem.alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    cases h
    unfold Raw.Mem.alloc
    dsimp only
    rw [hr.slots, hr.place, fits_eq hr, hf]
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq]
    refine ⟨_, ⟨rfl, ?_, ?_⟩, ?_⟩
    · simp [safecc.C.Mem.slots]
    · simp
    · refine ⟨?_, hr.limit, hr.events, rfl, hr.frames, ?_, funs_keep (fun j c hc => ?_) hr.funs, hr.floor⟩
      rotate_right
      · exact ⟨c, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hc).1]; exact hc,
          rfl⟩
      · simp [safecc.C.Mem.slots, Allocation.slot]
      · intro j b hb hl hk i hi
        by_cases hj : j < m.allocs.length
        · rw [List.getElem?_append_left hj] at hb
          exact hr.bytes j b hb hl hk i hi
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hb
          simp only [List.getElem?_singleton] at hb
          split at hb
          · cases hb
            refine Vague.br ?_ _
            rcases List.mem_append.1 (List.mem_of_mem_take (List.getElem_mem hi)) with h | h
            · exact hv _ h
            · exact .inl (List.mem_replicate.1 h).2
          · cases hb
  · cases h

theorem alloc_inv {X : Nat} {pf : Platform} {fs : List AllocId} {m m' : safecc.C.Mem}
    {s al : Nat} {id : AllocId} {init : List MemByte} (hi : MInv X pf fs m)
    (h : m.alloc .object s al false init = some (m', id)) : MInv X pf fs m' :=
  hi.of_ext (safecc.C.Mem.alloc_extends h) (safecc.C.Mem.alloc_wf hi.wf h)
    (safecc.C.Mem.alloc_sep hi.sep h)

/-! ## Deallocation -/

theorem kill_rel {m : safecc.C.Mem} {M : Raw.Mem} (hr : MR m M) (id : AllocId) :
    MR (m.kill id) (M.kill id) := by
  refine ⟨?_, hr.limit, hr.events, hr.place, hr.frames, ?_, funs_keep (fun j c hc => ?_) hr.funs, hr.floor⟩
  rotate_right
  · simp only [safecc.C.Mem.kill, List.getElem?_modify, hc]
    exact ⟨_, rfl, by split <;> rfl⟩
  · show M.slots.modify id _ = _
    rw [hr.slots]
    apply List.ext_getElem?
    intro j
    simp only [safecc.C.Mem.slots, safecc.C.Mem.kill, List.getElem?_map, List.getElem?_modify]
    cases m.allocs[j]? with
    | none => rfl
    | some a => simp only [Option.map_some]; split <;> rfl
  · intro j b hb hl hk i hi
    simp only [safecc.C.Mem.kill, List.getElem?_modify] at hb
    cases ha : m.allocs[j]? with
    | none => simp [ha] at hb
    | some a =>
      simp only [ha, Option.map_eq_map, Option.map_some, Option.some.injEq] at hb
      split at hb
      · subst hb; simp at hl
      · subst hb
        exact hr.bytes j a ha hl hk i hi

theorem kill_wf {m : safecc.C.Mem} (hw : m.WF) (id : AllocId) : (m.kill id).WF := by
  intro b hb
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hb
  simp only [safecc.C.Mem.kill, List.getElem_modify] at e
  have hj' : j < m.allocs.length := by simpa [safecc.C.Mem.kill] using hj
  split at e <;> subst e
  · exact hw m.allocs[j] (List.getElem_mem hj')
  · exact hw _ (List.getElem_mem hj')

theorem kill_inv {X : Nat} {pf : Platform} {fs : List AllocId} {m : safecc.C.Mem}
    (hi : MInv X pf fs m) (id : AllocId) : MInv X pf fs (m.kill id) :=
  hi.of_ext (safecc.C.Mem.Extends.of_eq rfl rfl (safecc.C.Mem.kill_places m id) rfl)
    (kill_wf hi.wf id) (safecc.C.Mem.kill_sep hi.sep id)

theorem killAll_rel {X : Nat} {pf : Platform} {fs : List AllocId} (ids : List AllocId)
    {m : safecc.C.Mem} {M : Raw.Mem} (hr : MR m M) (hi : MInv X pf fs m) :
    MR (ids.foldl safecc.C.Mem.kill m) (ids.foldl Raw.Mem.kill M) ∧
      MInv X pf fs (ids.foldl safecc.C.Mem.kill m) := by
  induction ids generalizing m M with
  | nil => exact ⟨hr, hi⟩
  | cons id ids ih => exact ih (kill_rel hr id) (kill_inv hi id)

end safecc.Compiler.Erase
