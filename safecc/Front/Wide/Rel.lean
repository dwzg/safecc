-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Values
import safecc.Compiler.Kit

/-!
# The memory of the core program and that of the lowered one

The relation of `docs/planning/11-wide.md`: every object of the core
program has a counterpart at the same address in the lowered one, with the
same bytes, except that the provenance of a byte may differ and that an
indeterminate byte may have a value; the other objects of the lowered
program are dead. Then the actions of the interpreter on bytes.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

/-! ## Bytes -/

/-- A byte and its counterpart. -/
def BR : MemByte → MemByte → Prop
  | .uninit, _ => True
  | .byte v _, b => ∃ p, b = .byte v p

def BsR : List MemByte → List MemByte → Prop
  | [], [] => True
  | b :: bs, c :: cs => BR b c ∧ BsR bs cs
  | _, _ => False

theorem BR.refl (b : MemByte) : BR b b := by cases b <;> first | trivial | exact ⟨_, rfl⟩

theorem BsR.refl : ∀ bs, BsR bs bs
  | [] => trivial
  | b :: bs => ⟨.refl b, .refl bs⟩

theorem BsR.length : ∀ {bs cs : List MemByte}, BsR bs cs → cs.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [BsR.length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem BsR.append : ∀ {as bs cs ds : List MemByte}, BsR as cs → BsR bs ds → BsR (as ++ bs) (cs ++ ds)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

theorem BsR.take : ∀ {bs cs : List MemByte} (n : Nat), BsR bs cs → BsR (bs.take n) (cs.take n)
  | [], [], n, _ => by cases n <;> trivial
  | _ :: _, _ :: _, 0, _ => trivial
  | _ :: _, _ :: _, n + 1, h => ⟨h.1, h.2.take n⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem BsR.drop : ∀ {bs cs : List MemByte} (n : Nat), BsR bs cs → BsR (bs.drop n) (cs.drop n)
  | [], [], n, _ => by cases n <;> trivial
  | _ :: _, _ :: _, 0, h => h
  | _ :: _, _ :: _, n + 1, h => h.2.drop n
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem BsR.values : ∀ {bs cs : List MemByte} {vs : List UInt8}, BsR bs cs → Mem.byteValues bs = .ok vs →
    Mem.byteValues cs = .ok vs
  | [], [], _, _, h => h
  | .uninit :: _, _ :: _, _, _, h => by simp only [Mem.byteValues] at h; cases h
  | .byte v _ :: bs, _ :: cs, vs, h, hv => by
    obtain ⟨⟨p, rfl⟩, h⟩ := h
    simp only [Mem.byteValues, bind, Except.bind] at hv ⊢
    split at hv
    · cases hv
    · rename_i ws hw
      rw [h.values hw]; exact hv
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

/-! ## Memories -/

/-- An allocation and its counterpart. -/
structure AR (a b : Allocation) : Prop where
  kind : b.kind = a.kind
  base : b.base = a.base
  size : b.size = a.size
  live : b.live = a.live
  ro : b.readOnly = a.readOnly
  bytes : BsR a.bytes b.bytes

/-- What a function of the lowering that is running has: its objects, by
their identifiers, and the bytes of the frames of the calls in progress
that the core program does not have. -/
structure Loc where
  objs : List (AllocId × Allocation) := []
  fr : Nat := 0

/-- The memory of the core program and that of the lowered one; `f` gives
the counterpart of an allocation, and `X` what the lowered program has
besides while a function of the lowering runs. -/
structure MR (X : Loc) (f : AllocId → AllocId) (m m' : Mem) : Prop where
  get : ∀ (i : Nat) a, m.allocs[i]? = some a → ∃ b, m'.allocs[f i]? = some b ∧ AR a b
  inj : ∀ i j : Nat, i < m.allocs.length → j < m.allocs.length → f i = f j → i = j
  dead : ∀ (j : Nat) b, m'.allocs[j]? = some b → b.live = true →
    (∃ i, i < m.allocs.length ∧ f i = j) ∨ ∃ a, (j, a) ∈ X.objs
  loc : ∀ x ∈ X.objs, (∃ e, m'.allocs[x.1]? = some { x.2 with exposed := e }) ∧
    ∀ i, i < m.allocs.length → f i ≠ x.1
  limit : m'.limit = m.limit
  events : m'.events = m.events
  place : m'.place = m.place
  frames : m'.frames = m.frames + X.fr
  floor : m'.floor = m.floor
  wf : m.WF
  sep : m'.Sep
  stack : ∃ top, m.place = .stack top
  lim32 : m.limit ≤ 4294967296
  fit : ∀ (i : Nat) a, m'.allocs[i]? = some a → a.live = true → max 4096 m.floor ≤ a.base ∧ a.base + a.size < m.limit

theorem MR.deadExt {X : Loc} {f : AllocId → AllocId} {m m' m'' : Mem} (h : MR X f m m') (hd : Dead m' m'') : MR X f m m'' := by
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

/-- A live object of the core program lies in the memory of the platform. -/
theorem MR.fit0 {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {i : Nat} {a : Allocation}
    (ha : m.allocs[i]? = some a) (hl : a.live = true) :
    max 4096 m.floor ≤ a.base ∧ a.base + a.size < m.limit := by
  obtain ⟨b, hb, hr⟩ := h.get i a ha
  have := h.fit (f i) b hb (hr.live.trans hl)
  rwa [hr.base, hr.size] at this

/-- Two addresses in the same live object: one candidate only. -/
theorem MR.same {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {i j : Nat} {a b : Allocation}
    (ha : m.allocs[i]? = some a) (hl : a.live = true) (hb : m'.allocs[j]? = some b) (hl' : b.live = true)
    {x : Nat} (h1 : a.base ≤ x) (h2 : x ≤ a.base + a.size) (h3 : b.base ≤ x) (h4 : x ≤ b.base + b.size) :
    j = f i ∧ AR a b := by
  obtain ⟨c, hc, hr⟩ := h.get i a ha
  by_cases hij : f i = j
  · rw [hij, hb] at hc; cases hc
    exact ⟨hij.symm, hr⟩
  · exfalso
    have := h.sep (f i) j c b hij hc hb (hr.live.trans hl) hl'
    have e1 := hr.base; have e2 := hr.size
    omega

/-- An access through a pointer with the same address is one to the
counterpart, or fails because of the provenance. -/
theorem MR.check {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {p q : Pointer} (hq : q.addr = p.addr)
    {n al : Nat} {i : AllocId} {o : Nat} (hc : m.check p n al = .ok (i, o)) :
    m'.check q n al = .ok (f i, o) ∨ ∃ u, m'.check q n al = .error u ∧ Lim (.ub u) := by
  obtain ⟨a, ha, hp, hl, hk, hb1, hb2, hal, rfl⟩ := Mem.check_some hc
  unfold Mem.check
  split
  · exact .inr ⟨_, rfl, trivial⟩
  · rename_i j hj
    split
    · exact .inr ⟨_, rfl, trivial⟩
    · rename_i b hb
      by_cases h1 : b.live = true
      · rw [ite_eq_right (by simp [h1])]
        by_cases h2 : b.kind = .object
        · rw [ite_eq_right (by simp [h2])]
          split
          · exact .inr ⟨_, rfl, trivial⟩
          · rename_i h3
            obtain ⟨rfl, hr⟩ := h.same ha hl hb h1 (x := p.addr) hb1 (by omega) (by omega) (by omega)
            rw [hq, ite_eq_right hal, hr.base]
            exact .inl rfl
        · rw [ite_eq_left (by simpa using h2)]
          exact .inr ⟨_, rfl, trivial⟩
      · rw [ite_eq_left (by simpa using h1)]
        exact .inr ⟨_, rfl, trivial⟩

theorem MR.loadBytes {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {p q : Pointer} (hq : q.addr = p.addr)
    {n al : Nat} {bs : List MemByte} (hc : m.loadBytes p n al = .ok bs) :
    bs.length = n ∧ ((∃ cs, m'.loadBytes q n al = .ok cs ∧ BsR bs cs) ∨
      ∃ u, m'.loadBytes q n al = .error u ∧ Lim (.ub u)) := by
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
  rcases h.check hq hr with e | ⟨u, e, hu⟩
  · obtain ⟨b, hb, hab⟩ := h.get i a ha
    rw [e]
    simp only [hb]
    exact .inl ⟨_, rfl, (hab.bytes.drop o).take n⟩
  · rw [e]; exact .inr ⟨u, rfl, hu⟩

/-- How the memory of the core program may change: allocations stay where
they are (§6.2.4p2). -/
structure Grow (m m1 : Mem) : Prop where
  get : ∀ (i : Nat) a, m.allocs[i]? = some a → ∃ b, m1.allocs[i]? = some b ∧ b.base = a.base ∧ b.kind = a.kind
  limit : m1.limit = m.limit

theorem Grow.refl (m : Mem) : Grow m m := ⟨fun _ a h => ⟨a, h, rfl, rfl⟩, rfl⟩

theorem Grow.trans {m m1 m2 : Mem} (h : Grow m m1) (h' : Grow m1 m2) : Grow m m2 :=
  ⟨fun i a ha => by
    obtain ⟨b, h1, h2, h3⟩ := h.get i a ha
    obtain ⟨c, h4, h5, h6⟩ := h'.get i b h1
    exact ⟨c, h4, h5.trans h2, h6.trans h3⟩, h'.limit.trans h.limit⟩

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
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]; exact ha, rfl, rfl⟩, rfl⟩

theorem Grow.base {ctx : Ctx Stmt} {m m1 : Mem} (h : Grow m m1) (hb : Fp.Base ctx m) : Fp.Base ctx m1 where
  limit := h.limit ▸ hb.limit
  funs c p hp := by
    obtain ⟨id, a, h1, h2, h3⟩ := hb.funs c p hp
    obtain ⟨b, h4, h5, -⟩ := h.get id a h2
    exact ⟨id, b, h1, h4, h5.trans h3⟩

theorem grow_set {m : Mem} {i : Nat} {a b : Allocation} (ha : m.allocs[i]? = some a) (h1 : b.base = a.base)
    (h2 : b.kind = a.kind) : Grow m { m with allocs := m.allocs.set i b } := by
  refine ⟨fun j c hc => ?_, rfl⟩
  by_cases hj : j = i
  · subst hj
    rw [ha] at hc; cases hc
    exact ⟨b, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, h1, h2⟩
  · exact ⟨c, by rw [← hc]; exact List.getElem?_set_ne (Ne.symm hj), rfl, rfl⟩

/-- An allocation and its counterpart are changed in the same way. -/
theorem MR.set {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {i : Nat} {a b a1 b1 : Allocation}
    (ha : m.allocs[i]? = some a) (hb : m'.allocs[f i]? = some b) (hr : AR a1 b1) (h1 : a1.base = a.base)
    (h2 : a1.size = a.size) (h3 : a1.live = true → a.live = true) (h4 : a1.bytes.length = a.bytes.length) :
    MR X f { m with allocs := m.allocs.set i a1 } { m' with allocs := m'.allocs.set (f i) b1 } := by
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
    fit := fun j c hc hl => ?_ }
  · rcases hget hc with ⟨rfl, rfl⟩ | ⟨hj, hc⟩
    · exact ⟨b1, List.getElem?_set_self hfi, hr⟩
    · obtain ⟨d, hd, hcd⟩ := h.get j c hc
      refine ⟨d, ?_, hcd⟩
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
  · rcases hget' hc with ⟨rfl, rfl⟩ | ⟨hj, hc'⟩
    · rw [e1, e2]; exact h.fit _ _ hb (e3 hl)
    · exact h.fit _ _ hc' hl

theorem writeAt_BsR {l l' bs cs : List MemByte} (h : BsR l l') (hb : BsR bs cs) (o : Nat) :
    BsR (Mem.writeAt l o bs) (Mem.writeAt l' o cs) := by
  unfold Mem.writeAt
  rw [hb.length]
  exact ((h.take o).append hb).append (h.drop _)

theorem MR.storeBytes {X : Loc} {f : AllocId → AllocId} {m m' m1 : Mem} (h : MR X f m m') {p q : Pointer}
    (hq : q.addr = p.addr) {al : Nat} {bs cs : List MemByte} (hbs : BsR bs cs)
    (hc : m.storeBytes p bs al = .ok m1) :
    Grow m m1 ∧ ((∃ m1', m'.storeBytes q cs al = .ok m1' ∧ MR X f m1 m1' ∧ Grow m' m1') ∨
      ∃ u, m'.storeBytes q cs al = .error u ∧ Lim (.ub u)) := by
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
  refine ⟨grow_set ha rfl rfl, ?_⟩
  rw [hbs.length]
  rcases h.check hq hr with e | ⟨u, e, hu⟩
  · obtain ⟨b, hb, hab⟩ := h.get i a ha
    rw [e]
    simp only [hb]
    rw [ite_eq_right (by rw [hab.ro]; exact hro)]
    refine .inl ⟨_, rfl, h.set ha hb ?_ rfl rfl id ?_, grow_set hb rfl rfl⟩
    · exact { hab with bytes := writeAt_BsR hab.bytes hbs o }
    · exact Mem.writeAt_length _ _ _ (by omega)
  · rw [e]; exact .inr ⟨u, rfl, hu⟩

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
theorem MR.slots {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') (hX : X.objs = []) (P : Nat → Nat → Prop) :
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

theorem MR.placed {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') (hX : X.objs = []) (s al : Nat) :
    m'.place m'.slots s al = m.place m.slots s al := by
  rw [h.place]
  obtain ⟨top, ht⟩ := h.stack
  rw [ht]
  have : Placement.sp top m'.slots = Placement.sp top m.slots := by
    unfold Placement.sp
    apply Nat.le_antisymm
    · rw [foldl_min (fun s => s.live)]
      have := (foldl_min (fun s => s.live) m'.slots (top / 16 * 16) _).1 (Nat.le_refl _)
      exact ⟨this.1, (h.slots hX (fun b _ => _ ≤ b)).2 this.2⟩
    · rw [foldl_min (fun s => s.live)]
      have := (foldl_min (fun s => s.live) m.slots (top / 16 * 16) _).1 (Nat.le_refl _)
      exact ⟨this.1, (h.slots hX (fun b _ => _ ≤ b)).1 this.2⟩
  simp only [Placement.stack, this]

theorem MR.fits {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') (hX : X.objs = []) (b s al : Nat) :
    m'.fits b s al = m.fits b s al := by
  unfold Mem.fits
  rw [h.floor, h.limit]
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have e := h.slots hX (fun x n => b + s < x ∨ x + n < b)
  have key : ∀ l : List Slot, (∀ x ∈ l, (!x.live || decide (b + s < x.base) || decide (x.base + x.size < b)) = true) ↔
      ∀ x ∈ l, x.live = true → (b + s < x.base ∨ x.base + x.size < b) := fun l =>
    forall_congr' fun x => imp_congr_right fun _ => by cases x.live <;> simp
  rw [key, key]
  exact e.symm

theorem allocObject_eq (s al : Nat) (m : Mem) : Interp.allocObject s al m =
    match m.alloc .object s al false with
    | some (m', id) => .ok ((id, m'.allocs[id]!.base), m')
    | none => .error .outOfMemory := by
  unfold Interp.allocObject
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]
  rcases m.alloc .object s al false with _ | ⟨m', id⟩ <;> rfl

/-- A new object: at the same address in both memories (§6.2.4p6). -/
theorem MR.allocObject {X : Loc} {f : AllocId → AllocId} {m m' m1 : Mem} (h : MR X f m m') (hX : X.objs = []) {s al : Nat} {id : AllocId} {b : Nat}
    (ha : Interp.allocObject s al m = .ok ((id, b), m1)) :
    id = m.allocs.length ∧ Grow m m1 ∧ m1.allocs.length = m.allocs.length + 1 ∧
      (∃ a, m1.allocs[id]? = some a ∧ a.kind = .object) ∧
      ∃ m1', Interp.allocObject s al m' = .ok ((m'.allocs.length, b), m1') ∧ Grow m' m1' ∧
        MR X (fun i => if i = m.allocs.length then m'.allocs.length else f i) m1 m1' := by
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
    generalize hb : m.place m.slots (max s 1) (max al 1) = b at *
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
      rw [hpl, h.fits hX, ite_eq_left hf, ← ha]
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
      ⟨fun i c hc => ⟨c, hget hc, rfl, rfl⟩, rfl⟩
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
    · have hsep : (({ m' with allocs := m'.allocs ++ [a] } : Mem)).Sep := Mem.alloc_sep h.sep hm'
      refine { h with
        get := fun i c hc => ?_
        inj := fun i j hi hj hij => ?_
        dead := fun j c hc hl => ?_
        loc := fun x hx => ?_
        wf := fun c hc => ?_
        sep := hsep
        fit := fun i c hc hl => ?_ }
      · rcases hinv hc with ⟨hi, hc⟩ | ⟨rfl, rfl⟩
        · obtain ⟨d, h1, h2⟩ := h.get i c hc
          exact ⟨d, by simp only [ite_eq_right (Nat.ne_of_lt hi)]; exact hget h1, h2⟩
        · exact ⟨c, by simp only [ite_true]; exact hself', ⟨rfl, rfl, rfl, rfl, rfl, .refl _⟩⟩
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
      · rcases hinv hc with ⟨-, hc⟩ | ⟨rfl, rfl⟩
        · exact h.fit i c hc hl
        · rw [hab, hsz]; exact ⟨hfit.1, by show _ < m.limit; omega⟩

/-- The end of a lifetime (§6.2.4p2). -/
theorem MR.kill {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {i : Nat} (hi : i < m.allocs.length) :
    MR X f (m.kill i) (m'.kill (f i)) ∧ Grow m (m.kill i) ∧ Grow m' (m'.kill (f i)) := by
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
  exact ⟨h.set ha hb { hr with live := rfl } rfl rfl (fun h => by cases h) rfl,
    grow_set ha rfl rfl, grow_set hb rfl rfl⟩

end safecc.Front.Wide
