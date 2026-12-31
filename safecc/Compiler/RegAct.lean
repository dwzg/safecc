-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.RegMem
import safecc.C.Interp

/-!
# Primitive actions commute with erasing registerised objects

For pass 3 (`safecc.Compiler.Registerise`): each primitive action of the C
semantics (`safecc.C.Interp`) that does not access an allocation in `R`
gives the same result, and the erased final memory, when run on the
erased memory (`RegMem.erase`).

`CommQ R Q x` states this for `x`, together with a postcondition `Q` on
its result. Allocation IDs in `R` always name existing allocations
(`Bounded`), so a fresh allocation is never in `R`.
-/

namespace safecc.Compiler.RegAct

open safecc.C (Mem Allocation AllocId Pointer Provenance MemByte Value CType Ctx Env Act Fault)
open safecc.C.Interp
open RegMem

/-! ## Good values and the memory invariant -/

/-- A provenance is *good*: empty, or an existing allocation outside `R`. -/
def PG (R : AllocId → Bool) (m : Mem) : Provenance → Prop
  | .empty => True
  | .alloc i => i < m.allocs.length ∧ R i = false

/-- A byte is good: uninitialised, or with a good provenance. -/
def BG (R : AllocId → Bool) (m : Mem) : MemByte → Prop
  | .uninit | .indet => True
  | .byte _ pr => PG R m pr

/-- A value is good: its pointers have good provenances, and so has a byte of
one. -/
def VG (R : AllocId → Bool) (m : Mem) : Value → Prop
  | .byte _ _ (.prov i) => PG R m (.alloc i)
  | .ptr p => PG R m p.prov
  | .agg bs => ∀ b ∈ bs, BG R m b
  | _ => True

/-- The memory invariant: `R` names existing allocations, stored bytes are
good, and no allocation in `R` is exposed (so integer-to-pointer
conversions never reach one, TS 6010). -/
structure Ok (R : AllocId → Bool) (m : Mem) : Prop where
  bounded : ∀ i, R i = true → i < m.allocs.length
  bytes : ∀ a ∈ m.allocs, ∀ b ∈ a.bytes, BG R m b
  exposed : ∀ (i : AllocId) a, m.allocs[i]? = some a → a.exposed = true → R i = false

variable {R : AllocId → Bool}

theorem PG.mono {m m' : Mem} {pr : Provenance} (h : PG R m pr)
    (hl : m.allocs.length ≤ m'.allocs.length) : PG R m' pr := by
  cases pr with
  | empty => trivial
  | alloc i => exact ⟨Nat.lt_of_lt_of_le h.1 hl, h.2⟩

theorem BG.mono {m m' : Mem} {b : MemByte} (h : BG R m b)
    (hl : m.allocs.length ≤ m'.allocs.length) : BG R m' b := by
  cases b with
  | uninit | indet => trivial
  | byte v pr => exact PG.mono (m := m) h hl

theorem VG.mono {m m' : Mem} {v : Value} (h : VG R m v)
    (hl : m.allocs.length ≤ m'.allocs.length) : VG R m' v := by
  cases v with
  | ptr p => exact PG.mono (m := m) h hl
  | agg bs => exact fun b hb => BG.mono (h b hb) hl
  | byte k x t =>
    cases t with
    | prov i => exact PG.mono (m := m) (pr := .alloc i) h hl
    | indet => trivial
  | _ => trivial

/-- A good pointer is outside `R`. -/
theorem PG.outside {m : Mem} {p : Pointer} (h : PG R m p.prov) : Outside R p := by
  intro i hi
  rw [hi] at h
  exact h.2

/-! ## The invariant under memory updates -/

theorem storeBytes_eq {m m' : Mem} {p : Pointer} {bs : List MemByte} {align : Nat}
    (h : m.storeBytes p bs align = .ok m') :
    ∃ (id : AllocId) (off : Nat) (a : Allocation), m.allocs[id]? = some a ∧
      m' = { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes off bs } } := by
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r _
    obtain ⟨id, off⟩ := r
    simp only at h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · cases h
        exact ⟨id, off, a, ha, rfl⟩

theorem mem_writeAt {l bs : List MemByte} {off : Nat} {b : MemByte}
    (h : b ∈ Mem.writeAt l off bs) : b ∈ l ∨ b ∈ bs := by
  unfold Mem.writeAt at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl (List.mem_of_mem_take h)
  · exact .inr h
  · exact .inl (List.mem_of_mem_drop h)

theorem Ok.store {m m' : Mem} {p : Pointer} {bs : List MemByte} {align : Nat} (ho : Ok R m)
    (hbs : ∀ b ∈ bs, BG R m b) (h : m.storeBytes p bs align = .ok m') :
    Ok R m' ∧ m.allocs.length = m'.allocs.length := by
  obtain ⟨id, off, a, ha, rfl⟩ := storeBytes_eq h
  have hl : (m.allocs.set id { a with bytes := Mem.writeAt a.bytes off bs }).length =
      m.allocs.length := List.length_set ..
  refine ⟨⟨?_, ?_, ?_⟩, hl.symm⟩
  · intro i hi; simp only [hl]; exact ho.bounded i hi
  · intro a' ha' b hb
    refine BG.mono ?_ (Nat.le_of_eq hl.symm)
    rcases List.mem_or_eq_of_mem_set ha' with ha' | rfl
    · exact ho.bytes a' ha' b hb
    · rcases mem_writeAt hb with hb | hb
      · exact ho.bytes a (List.mem_of_getElem? ha) b hb
      · exact hbs b hb
  · intro i a' ha' he
    simp only [List.getElem?_set] at ha'
    split at ha'
    · rename_i hi
      split at ha'
      · cases ha'
        subst hi
        exact ho.exposed _ a ha he
      · cases ha'
    · exact ho.exposed i a' ha' he

theorem Ok.alloc {m m' : Mem} {kind size align ro init} {id : AllocId} (ho : Ok R m)
    (hin : ∀ b ∈ init, BG R m b) (h : m.alloc kind size align ro init = some (m', id)) :
    Ok R m' ∧ m.allocs.length ≤ m'.allocs.length ∧ id = m.allocs.length := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨⟨fun i hi => by simp; exact Nat.lt_succ_of_lt (ho.bounded i hi), ?_, ?_⟩,
      by simp, rfl⟩
    · intro a ha b hb
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact BG.mono (ho.bytes a ha b hb) (by simp)
      · have := List.mem_of_mem_take hb
        rcases List.mem_append.1 this with this | this
        · exact BG.mono (hin b this) (by simp)
        · rw [List.mem_replicate] at this
          rw [this.2]; trivial
    · intro i a ha he
      rw [List.getElem?_append] at ha
      split at ha
      · exact ho.exposed i a ha he
      · simp only [List.getElem?_singleton] at ha
        split at ha
        · cases ha; cases he
        · cases ha
  · cases h

theorem Ok.kill {m : Mem} (ho : Ok R m) (id : AllocId) : Ok R (m.kill id) := by
  have hl : (m.kill id).allocs.length = m.allocs.length := by simp [Mem.kill]
  refine ⟨fun i hi => hl ▸ ho.bounded i hi, ?_, ?_⟩
  · intro a ha b hb
    refine BG.mono ?_ (Nat.le_of_eq hl.symm)
    simp only [Mem.kill] at ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    simp only [List.getElem_modify] at hb
    split at hb
    · exact ho.bytes _ (List.getElem_mem (by simpa using hj)) b hb
    · exact ho.bytes _ (List.getElem_mem (by simpa using hj)) b hb
  · intro i a ha he
    simp only [Mem.kill, List.getElem?_modify] at ha
    split at ha
    · rename_i hi
      subst hi
      cases hm : m.allocs[id]? with
      | none => simp [hm] at ha
      | some a0 =>
        simp only [hm] at ha
        obtain rfl := Option.some.inj ha
        exact ho.exposed id a0 hm he
    · exact ho.exposed i a (by simpa using ha) he

theorem Ok.expose {m : Mem} (ho : Ok R m) {ids : List AllocId} (hid : ∀ i ∈ ids, R i = false) :
    Ok R (m.expose ids) := by
  have hl : (m.expose ids).allocs.length = m.allocs.length := by simp [Mem.expose]
  refine ⟨fun i hi => hl ▸ ho.bounded i hi, ?_, ?_⟩
  · intro a ha b hb
    refine BG.mono ?_ (Nat.le_of_eq hl.symm)
    simp only [Mem.expose, List.mem_map] at ha
    obtain ⟨⟨a0, j⟩, hj, rfl⟩ := ha
    have ha0 := (List.mem_zipIdx hj).2.2
    have hm : a0 ∈ m.allocs := by rw [ha0]; exact List.getElem_mem _
    split at hb <;> exact ho.bytes a0 hm b hb
  · intro i a ha he
    simp only [Mem.expose, List.getElem?_map, List.getElem?_zipIdx] at ha
    cases hm : m.allocs[i]? with
    | none => simp [hm] at ha
    | some a0 =>
      simp only [hm, Option.map_some, Option.some.injEq, Nat.zero_add] at ha
      subst ha
      split at he
      · exact hid i (by simpa using ‹ids.contains i = true›)
      · exact ho.exposed i a0 hm he

theorem Ok.events {m : Mem} (ho : Ok R m) (evs : List safecc.C.Event) :
    Ok R { m with events := evs } :=
  ⟨ho.bounded, ho.bytes, ho.exposed⟩

/-! ## Registerised objects are left alone -/

/-- The base address and the bytes of an allocation: all that loading a
registerised object depends on. -/
def baseBytes (a : Allocation) : Nat × List MemByte := (a.base, a.bytes)

/-- No allocation in `R` changed its base or its bytes from `m` to `m'`. -/
def Keep (R : AllocId → Bool) (m m' : Mem) : Prop :=
  ∀ i : AllocId, R i = true → (m'.allocs[i]?).map baseBytes = (m.allocs[i]?).map baseBytes

theorem Keep.refl (m : Mem) : Keep R m m := fun _ _ => rfl

theorem Keep.trans {m1 m2 m3 : Mem} (h1 : Keep R m1 m2) (h2 : Keep R m2 m3) : Keep R m1 m3 :=
  fun i hi => (h2 i hi).trans (h1 i hi)

theorem Keep.of_get {m m' : Mem} (h : ∀ i : AllocId, R i = true → m'.allocs[i]? = m.allocs[i]?) :
    Keep R m m' := fun i hi => by rw [h i hi]

theorem keep_store {m m' : Mem} {p : Pointer} {bs : List MemByte} {align : Nat}
    (hp : Outside R p) (h : m.storeBytes p bs align = .ok m') : Keep R m m' :=
  Keep.of_get fun i hi => Mem.store_other h fun e => by
    have := hp i e; rw [hi] at this; cases this

theorem keep_kill (m : Mem) (id : AllocId) : Keep R m (m.kill id) := by
  intro i _
  simp only [Mem.kill, List.getElem?_modify]
  split <;> cases m.allocs[i]? <;> rfl

theorem keep_expose (m : Mem) (ids : List AllocId) : Keep R m (m.expose ids) := by
  intro i _
  simp only [Mem.expose, List.getElem?_map, List.getElem?_zipIdx]
  cases m.allocs[i]? with
  | none => rfl
  | some a => simp only [Option.map_some, Option.some.injEq]; split <;> rfl

theorem keep_events (m : Mem) (evs : List safecc.C.Event) : Keep R m { m with events := evs } :=
  Keep.refl m

/-! ## Commuting actions -/

/-- From a memory satisfying the invariant and `P`, the action `x`
commutes with erasing `R`; it keeps the invariant, does not remove
allocations, and its result satisfies `Q`. -/
def CommQ {α : Type} (R : AllocId → Bool) (P : Mem → Prop) (Q : α → Mem → Prop) (x : Act α) :
    Prop :=
  ∀ m, Ok R m → P m →
    x (erase R m) = (x m).map (fun (a, m1) => (a, erase R m1)) ∧
    ∀ a m1, x m = .ok (a, m1) →
      Ok R m1 ∧ Keep R m m1 ∧ m.allocs.length ≤ m1.allocs.length ∧ Q a m1

/-- `x` commutes with erasing `R` and keeps the invariant. -/
abbrev Comm {α : Type} (R : AllocId → Bool) (x : Act α) : Prop :=
  CommQ R (fun _ => True) (fun _ _ => True) x

/-- A property of memories that survives any step keeping the invariant
and not removing allocations, such as the goodness of a value. -/
def Stable (R : AllocId → Bool) (F : Mem → Prop) : Prop :=
  ∀ m m', F m → Ok R m' → m.allocs.length ≤ m'.allocs.length → F m'

theorem stable_VG (v : Value) : Stable R (fun m => VG R m v) :=
  fun _ _ h _ hl => VG.mono h hl

theorem stable_PG (pr : Provenance) : Stable R (fun m => PG R m pr) :=
  fun _ _ h _ hl => PG.mono h hl

theorem stable_const (c : Prop) : Stable R (fun _ => c) := fun _ _ h _ _ => h

theorem Stable.and {F G : Mem → Prop} (hf : Stable R F) (hg : Stable R G) :
    Stable R (fun m => F m ∧ G m) :=
  fun m m' h ho hl => ⟨hf m m' h.1 ho hl, hg m m' h.2 ho hl⟩

theorem commQ_mono {α : Type} {P P' : Mem → Prop} {Q Q' : α → Mem → Prop} {x : Act α}
    (h : CommQ R P Q x) (hp : ∀ m, P' m → P m) (hq : ∀ a m, Q a m → Q' a m) :
    CommQ R P' Q' x := by
  intro m ho hP
  obtain ⟨h1, h2⟩ := h m ho (hp m hP)
  exact ⟨h1, fun a m1 e => let ⟨o, k, l, q⟩ := h2 a m1 e; ⟨o, k, l, hq a m1 q⟩⟩

/-- The frame rule: a stable property is carried across an action. -/
theorem commQ_frame {α : Type} {P F : Mem → Prop} {Q : α → Mem → Prop} {x : Act α}
    (h : CommQ R P Q x) (hF : Stable R F) :
    CommQ R (fun m => P m ∧ F m) (fun a m => Q a m ∧ F m) x := by
  intro m ho hP
  obtain ⟨h1, h2⟩ := h m ho hP.1
  exact ⟨h1, fun a m1 e => let ⟨o, k, l, q⟩ := h2 a m1 e; ⟨o, k, l, q, hF m m1 hP.2 o l⟩⟩

/-- The frame rule for an action whose precondition is the frame. -/
theorem commQ_frame' {α : Type} {F : Mem → Prop} {Q : α → Mem → Prop} {x : Act α}
    (h : CommQ R F Q x) (hF : Stable R F) : CommQ R F (fun a m => Q a m ∧ F m) x :=
  commQ_mono (commQ_frame h hF) (fun _ h => ⟨h, h⟩) (fun _ _ h => h)

/-- A fact that follows from the precondition can be assumed. -/
theorem commQ_of_pre {α : Type} {P : Mem → Prop} {Q : α → Mem → Prop} {x : Act α} {c : Prop}
    (hc : ∀ m, P m → c) (h : c → CommQ R P Q x) : CommQ R P Q x := by
  intro m ho hP
  exact h (hc m hP) m ho hP

/-- A precondition that is a plain proposition can be assumed. -/
theorem commQ_assume {α : Type} {c : Prop} {Q : α → Mem → Prop} {x : Act α}
    (h : c → CommQ R (fun _ => True) Q x) : CommQ R (fun _ => c) Q x := by
  intro m ho hc
  exact h hc m ho trivial

theorem commQ_pure {α : Type} {P : Mem → Prop} {Q : α → Mem → Prop} {a : α}
    (h : ∀ m, Ok R m → P m → Q a m) : CommQ R P Q (pure a) := by
  intro m ho hP
  refine ⟨rfl, ?_⟩
  intro a' m1 e
  cases e
  exact ⟨ho, Keep.refl m, Nat.le_refl _, h m ho hP⟩

theorem commQ_throw {α : Type} {P : Mem → Prop} {Q : α → Mem → Prop} (f : Fault) :
    CommQ R P Q (throw f : Act α) := by
  intro m _ _
  refine ⟨rfl, ?_⟩
  intro a m1 e
  cases e

theorem commQ_stuck {α : Type} {P : Mem → Prop} {Q : α → Mem → Prop} (msg : String) :
    CommQ R P Q (stuck msg : Act α) := commQ_throw _

theorem commQ_liftUB {α : Type} {P : Mem → Prop} {Q : α → Mem → Prop}
    (x : Except safecc.C.UB α) (h : ∀ a m, Ok R m → x = .ok a → P m → Q a m) :
    CommQ R P Q (liftUB x) := by
  intro m ho hP
  cases x with
  | error e => exact ⟨rfl, fun a m1 e' => by cases e'⟩
  | ok a =>
    refine ⟨rfl, ?_⟩
    intro a' m1 e
    cases e
    exact ⟨ho, Keep.refl m, Nat.le_refl _, h a m ho rfl hP⟩

theorem commQ_bind {α β : Type} {P : Mem → Prop} {Q : α → Mem → Prop} {S : β → Mem → Prop}
    {x : Act α} {f : α → Act β}
    (hx : CommQ R P Q x) (hf : ∀ a, CommQ R (Q a) S (f a)) : CommQ R P S (x >>= f) := by
  intro m ho hP
  obtain ⟨h1, h2⟩ := hx m ho hP
  show StateT.bind x f (erase R m) = (StateT.bind x f m).map _ ∧
    ∀ a m1, StateT.bind x f m = .ok (a, m1) → _
  unfold StateT.bind
  rw [h1]
  cases hxm : x m with
  | error e =>
    refine ⟨rfl, ?_⟩
    intro a m1 e'
    simp [bind, Except.bind] at e'
  | ok r =>
    obtain ⟨a, m1⟩ := r
    obtain ⟨ho1, hk1, hl1, hq⟩ := h2 a m1 hxm
    obtain ⟨h3, h4⟩ := hf a m1 ho1 hq
    simp only [Except.map, bind, Except.bind]
    refine ⟨h3, fun b m2 e => ?_⟩
    obtain ⟨ho2, hk2, hl2, hs⟩ := h4 b m2 e
    exact ⟨ho2, hk1.trans hk2, Nat.le_trans hl1 hl2, hs⟩

/-- Reading the memory: the rest must not depend on the erased bytes. -/
theorem commQ_get_bind {β : Type} {P : Mem → Prop} {S : β → Mem → Prop} {f : Mem → Act β}
    (he : ∀ m, Ok R m → P m → f (erase R m) = f m)
    (hf : ∀ m0, CommQ R (fun m => P m ∧ m = m0) S (f m0)) :
    CommQ R P S (get >>= f) := by
  intro m ho hP
  show f (erase R m) (erase R m) = (f m m).map _ ∧ ∀ a m1, f m m = .ok (a, m1) → _
  rw [he m ho hP]
  exact hf m m ho ⟨hP, rfl⟩

theorem commQ_forIn {α β : Type} {I : Mem → Prop} (l : List α) (b : β)
    {f : α → β → Act (ForInStep β)}
    (hf : ∀ a ∈ l, ∀ b, CommQ R I (fun _ m => I m) (f a b)) :
    CommQ R I (fun _ m => I m) (forIn l b f) := by
  induction l generalizing b with
  | nil => exact commQ_pure fun _ _ h => h
  | cons a l ih =>
    rw [List.forIn_cons]
    refine commQ_bind (hf a List.mem_cons_self b) fun r => ?_
    cases r with
    | done b' => exact commQ_pure fun _ _ h => h
    | yield b' => exact ih b' fun a ha => hf a (List.mem_cons_of_mem _ ha)

theorem commQ_foldlM {α β : Type} {Q : β → Mem → Prop} (l : List α) (b : β)
    {f : β → α → Act β} (hf : ∀ b a, CommQ R (Q b) Q (f b a)) :
    CommQ R (Q b) Q (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact commQ_pure fun _ _ h => h
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact commQ_bind (hf b a) fun b' => ih b'

/-- Storing good bytes through a pointer outside `R`. -/
theorem commQ_store {p : Pointer} (hp : Outside R p) (bs : List MemByte) (align : Nat) :
    CommQ R (fun m => ∀ b ∈ bs, BG R m b) (fun _ _ => True)
      (get >>= fun m => liftUB (m.storeBytes p bs align) >>= fun m' => (set m' : Act Unit)) := by
  intro m ho hbs
  show (StateT.bind (liftUB ((erase R m).storeBytes p bs align)) (fun m' => set m')) (erase R m) =
    ((StateT.bind (liftUB (m.storeBytes p bs align)) (fun m' => set m')) m).map _ ∧ _
  rw [storeBytes_erase hp]
  cases hg : m.storeBytes p bs align with
  | error e =>
    refine ⟨rfl, fun a m1 e' => ?_⟩
    change StateT.bind (liftUB (m.storeBytes p bs align)) (fun m' => (set m' : Act Unit)) m = _ at e'
    unfold StateT.bind at e'; rw [hg] at e'; cases e'
  | ok m' =>
    refine ⟨rfl, ?_⟩
    intro a m1 e
    change StateT.bind (liftUB (m.storeBytes p bs align)) (fun m' => (set m' : Act Unit)) m = _ at e
    unfold StateT.bind at e; rw [hg] at e
    cases e
    obtain ⟨ho', hl⟩ := Ok.store ho hbs hg
    exact ⟨ho', keep_store hp hg, Nat.le_of_eq hl, trivial⟩

/-- Updating the memory with a total operation that commutes with erasure. -/
theorem comm_modify {P : Mem → Prop} {f : Mem → Mem}
    (he : ∀ m, Ok R m → f (erase R m) = erase R (f m)) (hok : ∀ m, Ok R m → Ok R (f m))
    (hk : ∀ m, Keep R m (f m)) (hl : ∀ m, m.allocs.length ≤ (f m).allocs.length) :
    CommQ R P (fun _ _ => True) (modify f : Act Unit) := by
  intro m ho _
  show (Except.ok ((), f (erase R m)) : Except Fault _) = .ok ((), erase R (f m)) ∧ _
  rw [he m ho]
  refine ⟨rfl, ?_⟩
  intro a m1 e
  cases e
  exact ⟨hok m ho, hk m, hl m, trivial⟩

/-! ## Good results of reading memory -/

theorem recoverProvenance_good {m : Mem} (ho : Ok R m) (addr : Nat) :
    PG R m (m.recoverProvenance addr) := by
  unfold Mem.recoverProvenance
  split
  · rename_i a i h
    have hmem := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    obtain ⟨-, hi, ha⟩ := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hi ha
    simp only [Bool.and_eq_true] at hp
    refine ⟨hi, ho.exposed i a ?_ hp.1.1.1⟩
    rw [ha]; exact List.getElem?_eq_getElem hi
  · trivial

theorem intToPtr_good {m : Mem} (ho : Ok R m) (v : Nat) : PG R m (m.intToPtr v).prov := by
  unfold Mem.intToPtr
  split
  · trivial
  · exact recoverProvenance_good ho v

theorem decodePtr_good {m : Mem} {bs : List MemByte} {q : Pointer} (ho : Ok R m)
    (hbs : ∀ b ∈ bs, BG R m b) (h : m.decodePtr bs = .ok q) : PG R m q.prov := by
  unfold Mem.decodePtr at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
        exact hbs _ List.mem_cons_self
      · cases h; trivial
    · cases h; trivial

theorem loadBytes_good {m : Mem} {p : Pointer} {n align : Nat} {bs : List MemByte}
    (ho : Ok R m) (h : m.loadBytes p n align = .ok bs) : ∀ b ∈ bs, BG R m b := by
  unfold Mem.loadBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i a ha
      cases h
      intro b hb
      exact ho.bytes a (List.mem_of_getElem? ha) b
        (List.mem_of_mem_drop (List.mem_of_mem_take hb))

/-! ## Primitive actions -/

section
variable {B : Type} (ctx : Ctx B) {P : Mem → Prop}

/-- Prove `CommQ` with a trivial postcondition for a `do` block of
actions known to commute. -/
syntax "comm_step" : tactic
macro_rules | `(tactic| comm_step) => `(tactic| split)
macro_rules | `(tactic| comm_step) => `(tactic| refine commQ_bind (Q := fun _ _ => True) ?_ fun _ => ?_)
macro_rules | `(tactic| comm_step) => `(tactic| exact commQ_throw _)
macro_rules | `(tactic| comm_step) => `(tactic| exact commQ_liftUB _ fun _ _ _ _ _ => trivial)
macro_rules | `(tactic| comm_step) => `(tactic| exact commQ_pure fun _ _ _ => trivial)
macro_rules | `(tactic| comm_step) => `(tactic| exact commQ_stuck _)

macro "comm" : tactic => `(tactic| repeat' comm_step)

theorem comm_sizeAlignOf (t : CType) : CommQ R P (fun _ _ => True) (sizeAlignOf ctx t) := by
  unfold sizeAlignOf; comm

theorem comm_tagInt (x : Int) (t : safecc.C.ByteTag) :
    CommQ R P (fun _ _ => True) (tagInt x t) := by
  unfold tagInt; comm

macro_rules | `(tactic| comm_step) => `(tactic| exact comm_tagInt _ _)

theorem comm_asInt (v : Value) : CommQ R P (fun _ _ => True) (asInt v) := by
  unfold asInt; comm

theorem comm_asPromInt (v : Value) : CommQ R P (fun _ _ => True) (asPromInt v) := by
  unfold asPromInt; comm

macro_rules | `(tactic| comm_step) => `(tactic| exact comm_asPromInt _)

theorem comm_asIntFor (k : safecc.C.IntKind) (v : Value) :
    CommQ R P (fun _ _ => True) (asIntFor k v) := by
  unfold asIntFor asInt; comm

theorem comm_opLeft (dm : safecc.C.DataModel) (ck : safecc.C.IntKind) (v : Value) :
    CommQ R P (fun _ _ => True) (opLeft dm ck v) := by
  unfold opLeft; comm

theorem comm_asPtr (v : Value) : CommQ R P (fun _ _ => True) (asPtr v) := by
  unfold asPtr; comm

theorem comm_asIntOf (k : safecc.C.IntKind) (v : Value) :
    CommQ R P (fun _ _ => True) (asIntOf k v) := by
  unfold asIntOf; comm

macro_rules | `(tactic| comm_step) => `(tactic| exact comm_asInt _)
macro_rules | `(tactic| comm_step) => `(tactic| exact comm_asIntOf _ _)
macro_rules | `(tactic| comm_step) => `(tactic| exact comm_asPtr _)
macro_rules | `(tactic| comm_step) => `(tactic| exact comm_sizeAlignOf _ _)

/-- `asPtr` of a good value gives a good pointer. -/
theorem commQ_asPtr {v : Value} : CommQ R (fun m => VG R m v) (fun p m => PG R m p.prov) (asPtr v) := by
  unfold asPtr
  split
  · exact commQ_pure fun m _ h => h
  · exact commQ_throw _
  · exact commQ_stuck _

/-- The value of good bytes is good. -/
theorem decodeIntVal_good {m : Mem} {dm : safecc.C.DataModel} {k : safecc.C.IntKind} {bs : List MemByte}
    {v : Value} (hbs : ∀ b ∈ bs, BG R m b) (h : decodeIntVal dm k bs = .ok v) : VG R m v := by
  unfold decodeIntVal at h
  split at h
  · rename_i x t ht
    cases h
    split at ht
    · unfold Mem.byteTag at ht
      split at ht
      · cases ht; exact hbs _ List.mem_cons_self
      · cases ht; trivial
      · cases ht
    · cases ht
  · cases hd : Mem.decodeInt dm k bs with
    | error e => rw [hd] at h; cases h
    | ok x => rw [hd] at h; cases h; trivial

/-- The byte of a good value is good. -/
theorem tagByte_good {m : Mem} {k : safecc.C.IntKind} {x : Int} {t : safecc.C.ByteTag}
    (h : VG R m (.byte k x t)) : ∀ b ∈ [Mem.tagByte x t], BG R m b := by
  intro b hb
  rw [List.mem_singleton.1 hb]
  cases t with
  | prov i => exact h
  | indet => trivial

theorem commQ_loadVal (t : CType) {p : Pointer} (hp : Outside R p) :
    CommQ R P (fun v m => VG R m v) (loadVal ctx t p) := by
  unfold loadVal
  refine commQ_bind (comm_sizeAlignOf ctx t) fun sa => ?_
  obtain ⟨s, a⟩ := sa
  refine commQ_get_bind (fun m _ _ => by simp only [loadBytes_erase hp, decodePtr_erase])
    fun m0 => ?_
  refine commQ_bind (Q := fun bs m => m = m0 ∧ ∀ b ∈ bs, BG R m b)
    (commQ_liftUB _ fun bs m ho h hm => ⟨hm.2, by obtain ⟨-, rfl⟩ := hm; exact loadBytes_good ho h⟩)
    fun bs => ?_
  split
  · exact commQ_liftUB _ fun v m _ h hm => decodeIntVal_good hm.2 h
  · refine commQ_bind (Q := fun q m => PG R m q.prov)
      (commQ_liftUB _ fun q m ho h hm => ?_) fun q => commQ_pure fun m _ (h : PG R m q.prov) => h
    obtain ⟨rfl, hbs⟩ := hm
    exact decodePtr_good ho hbs h
  · exact commQ_pure fun _ _ h => h.2
  · refine commQ_bind (commQ_liftUB _ fun _ _ _ _ _ => trivial) fun _ => ?_
    exact commQ_pure fun _ _ _ => trivial
  · refine commQ_bind (commQ_liftUB _ fun _ _ _ _ _ => trivial) fun _ => ?_
    exact commQ_pure fun _ _ _ => trivial
  · exact commQ_pure fun _ _ h => h.2
  · exact commQ_stuck _

theorem encodeVal_good {t : CType} {s : Nat} {v : Value} :
    CommQ R (fun m => VG R m v) (fun bs m => ∀ b ∈ bs, BG R m b) (encodeVal ctx t s v) := by
  unfold encodeVal
  split
  · refine commQ_pure fun m _ _ b hb => ?_
    simp only [Mem.encodeInt, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    trivial
  · split
    · exact commQ_pure fun m _ hv => tagByte_good hv
    · exact commQ_stuck _
  · refine commQ_pure fun m _ hv b hb => ?_
    simp only [Mem.encodePtr, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact hv
  · split
    · exact commQ_pure fun m _ hv => hv
    · exact commQ_stuck _
  · refine commQ_pure fun m _ _ b hb => ?_
    simp only [Mem.encodeInt, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    trivial
  · refine commQ_pure fun m _ _ b hb => ?_
    simp only [Mem.encodeInt, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    trivial
  · split
    · exact commQ_pure fun m _ hv => hv
    · exact commQ_stuck _
  · exact commQ_throw _
  · exact commQ_stuck _

theorem commQ_storeVal (t : CType) {p : Pointer} (hp : Outside R p) (v : Value) :
    CommQ R (fun m => VG R m v) (fun _ _ => True) (storeVal ctx t p v) := by
  unfold storeVal
  refine commQ_bind (commQ_frame' (comm_sizeAlignOf ctx t) (stable_VG v)) fun sa => ?_
  obtain ⟨s, a⟩ := sa
  dsimp only
  have hjp := fun bs : List MemByte => commQ_store hp bs a
  split
  · refine commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
      (commQ_pure fun m _ _ b hb => ?_) hjp
    simp only [Mem.encodeInt, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    trivial
  · split
    · exact commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
        (commQ_pure fun m _ h => tagByte_good h.2) hjp
    · exact commQ_bind (commQ_stuck _) hjp
  · refine commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
      (commQ_pure fun m _ h b hb => ?_) hjp
    simp only [Mem.encodePtr, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact h.2
  · split
    · exact commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
        (commQ_pure fun m _ h => h.2) hjp
    · exact commQ_bind (commQ_stuck _) hjp
  · refine commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
      (commQ_pure fun m _ _ b hb => ?_) hjp
    simp only [Mem.encodeInt, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    trivial
  · refine commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
      (commQ_pure fun m _ _ b hb => ?_) hjp
    simp only [Mem.encodeInt, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    trivial
  · split
    · exact commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
        (commQ_pure fun m _ h => h.2) hjp
    · exact commQ_bind (commQ_stuck _) hjp
  · exact commQ_bind (commQ_throw _) hjp
  · exact commQ_bind (commQ_stuck _) hjp

theorem commQ_truth {v : Value} : CommQ R P (fun _ _ => True) (truth v) := by
  unfold truth
  split
  · comm
  · comm
  · refine commQ_get_bind (fun m _ _ => by simp only [ptrEq_erase]) fun m0 => ?_
    comm
  · comm
  · comm

theorem exposeAddr_eq (p : Pointer) (m : Mem) :
    exposeAddr p m = .ok ((m.ptrToInt p).2, (m.ptrToInt p).1) := by
  change (match m.ptrToInt p with | (m', a) => (set m' >>= fun _ => pure a : Act Nat)) m = _
  cases m.ptrToInt p; rfl

theorem commQ_exposeAddr {p : Pointer} :
    CommQ R (fun m => PG R m p.prov) (fun _ _ => True) (exposeAddr p) := by
  intro m ho hp
  rw [exposeAddr_eq, exposeAddr_eq, ptrToInt_erase]
  refine ⟨rfl, ?_⟩
  intro a m1 e
  cases e
  unfold Mem.ptrToInt
  revert hp
  cases p.prov with
  | empty => intro; exact ⟨ho, Keep.refl m, Nat.le_refl _, trivial⟩
  | alloc i =>
    intro hp
    refine ⟨Ok.expose ho (by simpa using hp.2), keep_expose m _, by simp [Mem.expose], trivial⟩

theorem commQ_castVal (dst : CType) (v : Value) :
    CommQ R (fun m => VG R m v) (fun w m => VG R m w) (castVal ctx dst v) := by
  unfold castVal
  split
  · exact commQ_pure fun _ _ _ => trivial
  · exact commQ_throw _
  · refine commQ_bind commQ_truth fun _ => commQ_pure fun _ _ _ => trivial
  · exact commQ_pure fun _ _ _ => trivial
  · split
    · rename_i t _
      exact commQ_pure fun _ _ h => by cases t <;> exact h
    · exact commQ_bind (comm_tagInt _ _) fun _ => commQ_pure fun _ _ _ => trivial
  · refine commQ_bind (commQ_exposeAddr) fun _ => ?_
    comm
  · refine commQ_get_bind (fun m _ _ => by simp only [intToPtr_erase]) fun m0 => ?_
    refine commQ_pure fun m ho h => ?_
    obtain ⟨-, rfl⟩ := h
    exact intToPtr_good ho _
  · refine commQ_bind (comm_tagInt _ _) fun _ => ?_
    refine commQ_get_bind (fun m _ _ => by simp only [intToPtr_erase]) fun m0 => ?_
    refine commQ_pure fun m ho h => ?_
    obtain ⟨-, rfl⟩ := h
    exact intToPtr_good ho _
  · split
    · split
      · exact commQ_throw _
      · exact commQ_pure fun _ _ h => h
    · exact commQ_pure fun _ _ h => h
  · exact commQ_stuck _

theorem getElem!_erase_base (m : Mem) (i : AllocId) :
    (erase R m).allocs[i]!.base = m.allocs[i]!.base := by
  simp only [List.getElem!_eq_getElem?_getD, erase_get]
  cases m.allocs[i]? <;> simp

theorem allocObject_eq (s a : Nat) (init : List MemByte) (m : Mem) :
    allocObject s a init m = match m.alloc .object s a false init with
      | some (m', id) => .ok ((id, m'.allocs[id]!.base), m')
      | none => .error .outOfMemory := by
  change (match m.alloc .object s a false init with
    | some (m', id) => (set m' >>= fun _ => pure (id, m'.allocs[id]!.base) : Act (AllocId × Nat))
    | none => throw Fault.outOfMemory) m = _
  cases m.alloc .object s a false init with
  | none => rfl
  | some r => obtain ⟨m', id⟩ := r; rfl

/-- What an automatic object holds at first carries no provenance. -/
theorem freshBytes_good (m : Mem) (t : CType) (s : Nat) : ∀ b ∈ freshBytes t s, BG R m b := by
  intro b hb
  unfold freshBytes at hb
  split at hb
  · rw [(List.mem_replicate.1 hb).2]; trivial
  · cases hb

theorem commQ_allocObject (s a : Nat) {init : List MemByte} (hin : ∀ m, ∀ b ∈ init, BG R m b) :
    CommQ R P (fun r m => PG R m (.alloc r.1)) (allocObject s a init) := by
  intro m ho _
  have hR : R m.allocs.length = false := by
    cases hR : R m.allocs.length
    · rfl
    · exact absurd (ho.bounded _ hR) (Nat.lt_irrefl _)
  rw [allocObject_eq, allocObject_eq, alloc_erase R m _ _ _ _ _ hR]
  cases h : m.alloc .object s a false init with
  | none => exact ⟨rfl, fun r m1 e => by cases e⟩
  | some r =>
    obtain ⟨m', id⟩ := r
    refine ⟨?_, fun r m1 e => ?_⟩
    · simp only [Option.map_some, Except.map, getElem!_erase_base]
    · cases e
      obtain ⟨ho', hl, rfl⟩ := Ok.alloc ho (hin m) h
      refine ⟨ho', Keep.of_get fun j hj => Mem.alloc_preserves h (ho.bounded j hj), hl, ?_, ?_⟩
      · unfold Mem.alloc at h; dsimp only at h; split at h
        · cases h; simp
        · cases h
      · exact hR

theorem commQ_allocObjects (env : Env) (decls : List (safecc.C.Ident × CType)) :
    CommQ R P (fun r m => (∀ x q, (x, q) ∈ r.1 → (x, q) ∈ env ∨ PG R m q.prov) ∧
      ∀ i ∈ r.2, PG R m (.alloc i)) (allocObjects ctx env decls) := by
  unfold allocObjects
  refine commQ_mono (commQ_foldlM (Q := fun r m =>
      (∀ x q, (x, q) ∈ r.1 → (x, q) ∈ env ∨ PG R m q.prov) ∧ ∀ i ∈ r.2, PG R m (.alloc i))
      _ _ fun r xt => ?_) (fun m _ => ⟨fun x q h => .inl h, by simp⟩) (fun _ _ h => h)
  obtain ⟨env', ids⟩ := r
  obtain ⟨x, t⟩ := xt
  have hst : Stable R (fun m => (∀ x q, (x, q) ∈ env' → (x, q) ∈ env ∨ PG R m q.prov) ∧
      ∀ i ∈ ids, PG R m (.alloc i)) := by
    intro m m' h _ hl
    exact ⟨fun x q hq => (h.1 x q hq).imp_right fun h => PG.mono h hl,
      fun i hi => PG.mono (h.2 i hi) hl⟩
  refine commQ_bind (commQ_frame' (comm_sizeAlignOf ctx t) hst) fun sa => ?_
  obtain ⟨s, a⟩ := sa
  refine commQ_bind (commQ_frame (commQ_allocObject (P := fun _ => True) s a (freshBytes_good · t s)) hst) fun ib => ?_
  obtain ⟨id, base⟩ := ib
  refine commQ_pure fun m _ h => ⟨fun y q hq => ?_, fun i hi => ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩ | hq
    · exact .inr h.1
    · exact h.2.1 y q hq
  · simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact h.1
    · exact h.2.2 i hi

theorem foldl_kill_erase (ids : List AllocId) (m : Mem) :
    ids.foldl Mem.kill (erase R m) = erase R (ids.foldl Mem.kill m) := by
  induction ids generalizing m with
  | nil => rfl
  | cons i ids ih => simp only [List.foldl_cons, kill_erase]; exact ih _

theorem kill_length (m : Mem) (id : AllocId) : (m.kill id).allocs.length = m.allocs.length := by
  simp [Mem.kill]

theorem commQ_killAll (ids : List AllocId) : CommQ R P (fun _ _ => True) (killAll ids) := by
  unfold killAll
  refine comm_modify (fun m _ => ?_) (fun m ho => ?_) (fun m => ?_) (fun m => ?_)
  · exact foldl_kill_erase ids m
  · induction ids generalizing m with
    | nil => exact ho
    | cons i ids ih => exact ih _ (ho.kill i)
  · induction ids generalizing m with
    | nil => exact Keep.refl m
    | cons i ids ih => exact (keep_kill m i).trans (ih _)
  · induction ids generalizing m with
    | nil => exact Nat.le_refl _
    | cons i ids ih => exact Nat.le_trans (Nat.le_of_eq (kill_length m i).symm) (ih _)

/-- An action returning an integer value: its result is good. -/
theorem vg_int {m : Mem} (k : safecc.C.IntKind) (x : Int) : VG R m (.int k x) := trivial

theorem commQ_lookupVar (env : Env) (x : safecc.C.Ident) :
    CommQ R P (fun q _ => (env.lookup x <|> ctx.globals.lookup x) = some q)
      (lookupVar ctx env x) := by
  unfold lookupVar
  split
  · rename_i q h; exact commQ_pure fun _ _ _ => h
  · exact commQ_stuck _

theorem commQ_memberPtr (p : Pointer) (k : safecc.C.CompositeKind) (tag f : String) :
    CommQ R P (fun q _ => q.prov = p.prov) (memberPtr ctx p k tag f) := by
  unfold memberPtr
  split
  · exact commQ_pure fun _ _ _ => rfl
  · exact commQ_stuck _

theorem commQ_constVal (k : safecc.C.IntKind) (v : Int) :
    CommQ R P (fun w m => VG R m w) (constVal ctx k v) := by
  unfold constVal; comm

/-- The function pointers and globals of the context are good. -/
def CtxG (R : AllocId → Bool) (ctx : Ctx B) (m : Mem) : Prop :=
  (∀ x q, (x, q) ∈ ctx.funPtrs → PG R m q.prov) ∧ (∀ x q, (x, q) ∈ ctx.globals → PG R m q.prov)

theorem stable_CtxG : Stable R (CtxG R ctx) := fun _ _ h _ hl =>
  ⟨fun x q hq => PG.mono (h.1 x q hq) hl, fun x q hq => PG.mono (h.2 x q hq) hl⟩

theorem commQ_funcVal (f : safecc.C.Ident) :
    CommQ R (CtxG R ctx) (fun w m => VG R m w) (funcVal ctx f) := by
  unfold funcVal
  split
  · rename_i q h
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp h
    exact commQ_pure fun m _ hc => hc.1 f q (by rw [e]; simp)
  · exact commQ_stuck _

theorem commQ_unopVal (op : safecc.C.UnOp) (k : safecc.C.IntKind) (v : Value) :
    CommQ R P (fun w m => VG R m w) (unopVal ctx op k v) := by
  unfold unopVal; comm

theorem commQ_lnotVal (v : Value) : CommQ R P (fun w m => VG R m w) (lnotVal v) := by
  unfold lnotVal
  exact commQ_bind commQ_truth fun _ => commQ_pure fun _ _ _ => trivial

theorem commQ_truthVal (v : Value) : CommQ R P (fun w m => VG R m w) (truthVal v) := by
  unfold truthVal
  exact commQ_bind commQ_truth fun _ => commQ_pure fun _ _ _ => trivial

theorem commQ_binopVal (op : safecc.C.DataModel.ArithOp) (k : safecc.C.IntKind) (a : Int)
    (v : Value) : CommQ R P (fun w m => VG R m w) (binopVal ctx op k a v) := by
  unfold binopVal; comm

theorem commQ_cmpVal (op : safecc.C.DataModel.CmpOp) (k : safecc.C.IntKind) (a : Int)
    (v : Value) : CommQ R P (fun w m => VG R m w) (cmpVal op k a v) := by
  unfold cmpVal; comm

theorem commQ_ptrCmpVal (op : safecc.C.DataModel.CmpOp) (p : Pointer) (v : Value) :
    CommQ R P (fun w m => VG R m w) (ptrCmpVal op p v) := by
  unfold ptrCmpVal
  refine commQ_bind (comm_asPtr v) fun q => ?_
  refine commQ_get_bind (fun m _ _ => by simp only [ptrEq_erase, order_erase]) fun m0 => ?_
  comm

theorem ptrAdd_prov {m : Mem} {p q : Pointer} {n : Int} {s : Nat} (h : m.ptrAdd p n s = .ok q) :
    q.prov = p.prov := by
  unfold Mem.ptrAdd at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

/-- A pointer that moves keeps its provenance, also if that is none. -/
theorem move_prov {m : Mem} {w : Nat} {p q : Pointer} {n : Int} {s : Nat} (h : m.move w p n s = .ok q) :
    q.prov = p.prov := (Mem.move_addr h).1

theorem commQ_ptrAddVal (elem : CType) (p : Pointer) (v : Value) :
    CommQ R (fun m => PG R m p.prov) (fun w m => VG R m w) (ptrAddVal ctx elem p v) := by
  unfold ptrAddVal
  refine commQ_bind (commQ_frame' (comm_asInt v) (stable_PG p.prov)) fun n => ?_
  refine commQ_bind (commQ_frame (comm_sizeAlignOf ctx elem) (stable_PG p.prov)) fun sa => ?_
  obtain ⟨s, _⟩ := sa
  refine commQ_get_bind (fun m _ _ => by simp only [move_erase]) fun m0 => ?_
  refine commQ_bind (Q := fun q m => PG R m q.prov)
    (commQ_liftUB _ fun q m _ h hp => (move_prov h) ▸ hp.1.2) fun q => ?_
  exact commQ_pure fun m _ (h : PG R m q.prov) => h

theorem commQ_ptrDiffVal (elem : CType) (p : Pointer) (v : Value) :
    CommQ R P (fun w m => VG R m w) (ptrDiffVal ctx elem p v) := by
  unfold ptrDiffVal
  refine commQ_bind (comm_asPtr v) fun q => ?_
  refine commQ_bind (comm_sizeAlignOf ctx elem) fun sa => ?_
  obtain ⟨s, _⟩ := sa
  dsimp only
  split <;> (try refine commQ_bind (Q := fun _ m => P m) (commQ_throw _) fun _ => ?_)
  all_goals
    refine commQ_get_bind (fun m _ _ => by simp only [dist_erase]) fun m0 => ?_
    comm

theorem commQ_assignVal (t : CType) {p : Pointer} (hp : Outside R p) (v : Value) :
    CommQ R (fun m => VG R m v) (fun w m => VG R m w) (assignVal ctx t p v) := by
  unfold assignVal
  exact commQ_bind (commQ_storeVal ctx t hp v) fun _ => commQ_loadVal ctx t hp

theorem commQ_loadInt (k : safecc.C.IntKind) {p : Pointer} (hp : Outside R p) :
    CommQ R P (fun _ _ => True) (safecc.C.Interp.loadInt ctx k p) := by
  unfold safecc.C.Interp.loadInt
  exact commQ_bind (commQ_loadVal ctx _ hp) fun _ => comm_asInt _

theorem commQ_loadPtr (elem : CType) {p : Pointer} (hp : Outside R p) :
    CommQ R P (fun q m => PG R m q.prov) (safecc.C.Interp.loadPtr ctx elem p) := by
  unfold safecc.C.Interp.loadPtr
  exact commQ_bind (commQ_loadVal ctx _ hp) fun _ => commQ_asPtr

theorem commQ_assignOpVal (lk : safecc.C.IntKind) (op : safecc.C.DataModel.ArithOp)
    (ck : safecc.C.IntKind) (post : Bool) {p : Pointer} (hp : Outside R p) (old v : Value) :
    CommQ R (fun m => VG R m old) (fun w m => VG R m w) (assignOpVal ctx lk op ck post p old v) := by
  unfold assignOpVal
  refine commQ_bind (commQ_frame' (comm_opLeft _ _ old) (stable_VG old)) fun o => ?_
  refine commQ_bind (Q := fun _ m => VG R m old) ?_ fun r => ?_
  · refine commQ_mono (commQ_frame (Q := fun _ _ => True) (P := fun _ => True) ?_ (stable_VG old))
      (fun _ h => ⟨trivial, h.2⟩) fun _ _ h => h.2
    split <;> comm
  refine commQ_bind (commQ_liftUB (Q := fun _ m => VG R m old) _ fun _ _ _ _ h => h) fun res => ?_
  refine commQ_bind (Q := fun _ m => VG R m old)
    (commQ_mono (commQ_frame (P := fun _ => True) (commQ_mono (commQ_storeVal ctx _ hp _)
      (fun _ _ => trivial) fun _ _ h => h) (stable_VG old)) (fun _ h => ⟨trivial, h⟩) fun _ _ h => h.2)
    fun _ => ?_
  cases post
  · exact commQ_pure fun _ _ _ => trivial
  · exact commQ_pure fun _ _ h => h

theorem commQ_ptrAssignAddVal (elem : CType) (post : Bool) {p : Pointer} (hp : Outside R p)
    (old : Pointer) (v : Value) :
    CommQ R (fun m => PG R m old.prov) (fun w m => VG R m w)
      (ptrAssignAddVal ctx elem post p old v) := by
  unfold ptrAssignAddVal
  refine commQ_bind (commQ_frame' (comm_asInt v) (stable_PG old.prov)) fun n => ?_
  refine commQ_bind (commQ_frame (comm_sizeAlignOf ctx elem) (stable_PG old.prov)) fun sa => ?_
  obtain ⟨s, _⟩ := sa
  refine commQ_get_bind (fun m _ _ => by simp only [move_erase]) fun m0 => ?_
  refine commQ_bind (Q := fun q m => PG R m q.prov ∧ PG R m old.prov)
    (commQ_liftUB _ fun q m _ h hp => ⟨(move_prov h) ▸ hp.1.2, hp.1.2⟩) fun q => ?_
  refine commQ_bind (commQ_frame' (F := fun m => PG R m q.prov ∧ PG R m old.prov)
    (commQ_mono (commQ_storeVal ctx _ hp (.ptr q)) (fun _ h => h.1) fun _ _ h => h)
    ((stable_PG _).and (stable_PG _))) fun _ => ?_
  cases post
  · exact commQ_pure fun m _ h => h.2.1
  · exact commQ_pure fun m _ h => h.2.2

theorem commQ_emit (ev : safecc.C.Event) : CommQ R P (fun _ _ => True) (emit ev) := by
  unfold emit
  exact comm_modify (fun m _ => rfl) (fun m ho => ho.events _) (fun m => keep_events m _)
    (fun m => Nat.le_refl _)

theorem commQ_emitAccess (ev : Nat → Nat → Int → safecc.C.Event) (a s : Nat) (x : Int) :
    CommQ R P (fun _ _ => True) (emitAccess ctx ev a s x) := by
  unfold emitAccess
  exact comm_modify (fun m _ => rfl) (fun m ho => ho.events _) (fun m => keep_events m _)
    (fun m => Nat.le_refl _)

theorem commQ_uninitAt {p : Pointer} (hp : Outside R p) (t : CType) :
    CommQ R P (fun _ _ => True) (uninitAt ctx p t) := by
  unfold uninitAt
  refine commQ_bind (comm_sizeAlignOf ctx t) fun sa => ?_
  obtain ⟨s, a⟩ := sa
  refine commQ_mono (commQ_store hp _ a) (fun m _ b hb => ?_) fun _ _ h => h
  rw [(List.mem_replicate.1 hb).2]; split <;> trivial

theorem commQ_uninitVar (env : Env) (x : safecc.C.Ident) (t : CType)
    (h : ∀ q, (env.lookup x <|> ctx.globals.lookup x) = some q → Outside R q) :
    CommQ R P (fun _ _ => True) (uninitVar ctx env x t) := by
  unfold uninitVar
  exact commQ_bind (commQ_lookupVar ctx env x) fun q =>
    commQ_mono (P := fun _ => _ = some q) (commQ_assume fun hq => commQ_uninitAt ctx (h q hq) t)
      (fun _ h => h) fun _ _ h => h

theorem commQ_decodeVal (t : CType) (bs : List MemByte) :
    CommQ R (fun m => ∀ b ∈ bs, BG R m b) (fun w m => VG R m w) (decodeVal ctx t bs) := by
  unfold decodeVal
  refine commQ_get_bind (fun m _ _ => by simp only [decodePtr_erase]) fun m0 => ?_
  split
  · exact commQ_liftUB _ fun v m _ h hm => decodeIntVal_good hm.1 h
  · refine commQ_bind (Q := fun q m => PG R m q.prov)
      (commQ_liftUB _ fun q m ho h hm => ?_) fun q => commQ_pure fun m _ (h : PG R m q.prov) => h
    obtain ⟨hbs, rfl⟩ := hm
    exact decodePtr_good ho hbs h
  · exact commQ_pure fun _ _ h => h.1
  · comm
  · comm
  · exact commQ_pure fun _ _ h => h.1
  · exact commQ_stuck _

theorem commQ_regVal (t : CType) (v : Value) :
    CommQ R (fun m => VG R m v) (fun w m => VG R m w) (regVal ctx t v) := by
  unfold regVal
  refine commQ_bind (commQ_frame' (comm_sizeAlignOf ctx t) (stable_VG v)) fun sa => ?_
  obtain ⟨s, _⟩ := sa
  refine commQ_bind (commQ_mono (encodeVal_good ctx) (fun _ h => h.2) fun _ _ h => h) fun bs => ?_
  exact commQ_decodeVal ctx t bs

theorem commQ_volatileLoad (k : safecc.C.IntKind) {p : Pointer} (hp : Outside R p) :
    CommQ R P (fun w m => VG R m w) (volatileLoad ctx k p) := by
  unfold volatileLoad
  refine commQ_bind (comm_sizeAlignOf ctx _) fun sa => ?_
  obtain ⟨s, a⟩ := sa
  dsimp only
  split
  · split
    · refine commQ_bind (Q := fun _ _ => True) (commQ_throw _) fun _ => ?_
      refine commQ_get_bind (fun _ _ _ => rfl) fun m0 => ?_
      split
      · refine commQ_bind (Q := fun _ _ => True) ?_ fun x =>
          commQ_bind (commQ_emit _) fun _ => commQ_pure fun _ _ _ => trivial
        split
        · exact commQ_pure fun _ _ _ => trivial
        · exact commQ_throw _
      · exact commQ_bind (Q := fun _ _ => True) (commQ_pure fun _ _ _ => trivial) fun x =>
          commQ_bind (commQ_emit _) fun _ => commQ_pure fun _ _ _ => trivial
    · refine commQ_get_bind (fun _ _ _ => rfl) fun m0 => ?_
      split
      · refine commQ_bind (Q := fun _ _ => True) ?_ fun x =>
          commQ_bind (commQ_emit _) fun _ => commQ_pure fun _ _ _ => trivial
        split
        · exact commQ_pure fun _ _ _ => trivial
        · exact commQ_throw _
      · exact commQ_bind (Q := fun _ _ => True) (commQ_pure fun _ _ _ => trivial) fun x =>
          commQ_bind (commQ_emit _) fun _ => commQ_pure fun _ _ _ => trivial
  · refine commQ_bind (commQ_loadVal ctx _ hp) fun v => ?_
    refine commQ_bind (commQ_frame' (comm_asInt _) (stable_VG v)) fun _ => ?_
    exact commQ_bind (commQ_frame (P := fun _ => True) (commQ_emitAccess _ _ _ _ _) (stable_VG v)) fun _ =>
      commQ_pure fun _ _ h => h.2

theorem commQ_volatileStore (k : safecc.C.IntKind) {p : Pointer} (hp : Outside R p)
    (v : Value) : CommQ R (fun m => VG R m v) (fun w m => VG R m w) (volatileStore ctx k p v) := by
  unfold volatileStore
  refine commQ_bind (commQ_frame' (comm_sizeAlignOf ctx _) (stable_VG v)) fun sa => ?_
  obtain ⟨s, a⟩ := sa
  refine commQ_bind (Q := fun _ m => VG R m v)
    (commQ_mono (commQ_frame (P := fun _ => True) (comm_asIntFor k v) (stable_VG v))
      (fun _ h => ⟨trivial, h.2⟩) fun _ _ h => h.2) fun x => ?_
  dsimp only
  have hg : ∀ m, VG R m v → VG R m (convTag k (ctx.dm.convert k x) v) := by
    intro m h
    unfold convTag
    split
    · rename_i t
      cases t <;> exact h
    · trivial
  have hjp : ∀ u : Unit, CommQ R (fun m => VG R m v) (fun w m => VG R m w)
      (emitAccess ctx .vwrite p.addr s (ctx.dm.convert k x) >>= fun _ =>
        pure (convTag k (ctx.dm.convert k x) v)) :=
    fun _ => commQ_bind (commQ_frame' (commQ_emitAccess _ _ _ _ _) (stable_VG v)) fun _ =>
      commQ_pure fun m _ h => hg m h.2
  split
  · split
    · exact commQ_bind (commQ_throw _) hjp
    · exact hjp ()
  · exact commQ_bind (commQ_mono (commQ_frame' (F := fun m => VG R m v)
      (commQ_mono (commQ_storeVal ctx _ hp _) hg fun _ _ h => h) (stable_VG v)) (fun _ h => h)
      fun _ _ h => h.2) hjp

theorem commQ_asPtr' (v : Value) :
    CommQ R (fun m => VG R m v) (fun q m => VG R m (.ptr q)) (safecc.C.Interp.asPtr v) := by
  unfold safecc.C.Interp.asPtr
  split
  · exact commQ_pure fun _ _ h => h
  · exact commQ_throw _
  · exact commQ_throw _

theorem commQ_volatileRead (t : CType) {p : Pointer} (hp : Outside R p) :
    CommQ R P (fun w m => VG R m w) (volatileRead ctx t p) := by
  unfold volatileRead
  split
  · exact commQ_volatileLoad ctx _ hp
  · unfold volatilePtrLoad
    refine commQ_bind (comm_sizeAlignOf ctx _) fun sa => ?_
    obtain ⟨s, a⟩ := sa
    refine commQ_bind (commQ_loadVal ctx _ hp) fun v => ?_
    refine commQ_bind (commQ_asPtr' v) fun q => ?_
    exact commQ_bind (commQ_frame' (commQ_emit _) (stable_VG (.ptr q))) fun _ =>
      commQ_pure fun _ _ h => h.2
  · exact commQ_throw _

theorem commQ_volatileWrite (t : CType) {p : Pointer} (hp : Outside R p) (v : Value) :
    CommQ R (fun m => VG R m v) (fun w m => VG R m w) (volatileWrite ctx t p v) := by
  unfold volatileWrite
  split
  · exact commQ_volatileStore ctx _ hp v
  · unfold volatilePtrStore
    refine commQ_bind (commQ_frame' (comm_sizeAlignOf ctx _) (stable_VG v)) fun sa => ?_
    obtain ⟨s, a⟩ := sa
    refine commQ_bind (commQ_mono (commQ_asPtr' v) (fun _ h => h.2) fun _ _ h => h) fun q => ?_
    refine commQ_bind (commQ_frame' (commQ_storeVal ctx _ hp _) (stable_VG (.ptr q))) fun _ => ?_
    exact commQ_bind (commQ_mono (commQ_frame' (commQ_emit _) (stable_VG (.ptr q)))
      (fun _ h => h.2) fun _ _ h => h) fun _ => commQ_pure fun _ _ h => h.2
  · exact commQ_throw _

theorem ok_frames {m : Mem} (h : Ok R m) (n : Nat) : Ok R { m with frames := n } :=
  ⟨h.bounded, h.bytes, h.exposed⟩

theorem commQ_pushFrame (f : safecc.C.Fun B) : CommQ R P (fun _ _ => True) (pushFrame ctx f) := by
  intro m ho _
  have e : ∀ m' : Mem, pushFrame ctx f m' =
      if ctx.platform.frameRoom < m'.frames + ctx.platform.frame f.name then .error .outOfMemory
      else .ok ((), { m' with frames := m'.frames + ctx.platform.frame f.name }) := by
    intro m'
    unfold pushFrame
    show ((if ctx.platform.frameRoom < m'.frames + ctx.platform.frame f.name then
      throw Fault.outOfMemory else set { m' with frames := m'.frames + ctx.platform.frame f.name })
        : Act Unit) m' = _
    split <;> rfl
  rw [e, e]
  have hf : (erase R m).frames = m.frames := rfl
  rw [hf]
  by_cases hc : ctx.platform.frameRoom < m.frames + ctx.platform.frame f.name
  · simp only [hc, ↓reduceIte]
    exact ⟨rfl, fun _ _ h => by cases h⟩
  · simp only [hc, ↓reduceIte]
    refine ⟨rfl, fun a m1 h => ?_⟩
    cases h
    exact ⟨ok_frames ho _, fun _ _ => rfl, Nat.le_refl _, trivial⟩

theorem commQ_popFrame (f : safecc.C.Fun B) : CommQ R P (fun _ _ => True) (popFrame ctx f) :=
  comm_modify (fun _ _ => rfl) (fun _ ho => ok_frames ho _) (fun _ _ _ => rfl)
    (fun _ => Nat.le_refl _)

macro_rules | `(tactic| comm_step) => `(tactic| exact commQ_pushFrame _ _)

theorem commQ_lookupFun (p : Pointer) : CommQ R P (fun _ _ => True) (lookupFun ctx p) := by
  unfold lookupFun
  split
  · rename_i id _
    refine commQ_get_bind (fun m _ _ => ?_) fun m0 => ?_
    · simp only [erase_get]
      rcases h : m.allocs[id]? with _ | a <;> simp <;> cases List.lookup id ctx.funcs <;> simp
    · comm
  · comm

/-- An environment whose pointers are good. -/
def EnvG (R : AllocId → Bool) (m : Mem) (env : Env) : Prop := ∀ x q, (x, q) ∈ env → PG R m q.prov

theorem stable_EnvG (env : Env) : Stable R (fun m => EnvG R m env) :=
  fun _ _ h _ hl x q hq => PG.mono (h x q hq) hl

theorem EnvG.lookup {m : Mem} {env : Env} {x : safecc.C.Ident} {q : Pointer} (h : EnvG R m env)
    (hq : env.lookup x = some q) : PG R m q.prov := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hq
  exact h x q (by rw [e]; simp)

/-- The result of binding parameters: a good environment and good IDs. -/
def BindG (R : AllocId → Bool) (r : Env × List AllocId) (m : Mem) : Prop :=
  EnvG R m r.1 ∧ ∀ i ∈ r.2, PG R m (.alloc i)

theorem commQ_bindParams (fty fdty : CType) (params : List (safecc.C.Ident × CType))
    (args : List Value) :
    CommQ R (fun m => ∀ v ∈ args, VG R m v) (BindG R) (bindParams ctx fty fdty params args) := by
  unfold bindParams
  have hargs : Stable R (fun m => ∀ v ∈ args, VG R m v) :=
    fun _ _ h _ hl v hv => VG.mono (h v hv) hl
  dsimp only
  split <;> (try refine commQ_bind (Q := fun _ m => ∀ v ∈ args, VG R m v) (commQ_throw _) fun _ => ?_)
  all_goals
    refine commQ_bind (commQ_frame' (commQ_allocObjects (P := fun m => ∀ v ∈ args, VG R m v)
      ctx [] params) hargs) fun r => ?_
    obtain ⟨env, ids⟩ := r
    have hI : Stable R (fun m => (∀ v ∈ args, VG R m v) ∧ BindG R (env, ids) m) :=
      hargs.and fun _ _ h ho hl =>
        ⟨stable_EnvG env _ _ h.1 ho hl, fun i hi => PG.mono (h.2 i hi) hl⟩
    refine commQ_bind (Q := fun _ m => (∀ v ∈ args, VG R m v) ∧ BindG R (env, ids) m)
      (commQ_mono (commQ_forIn (I := fun m => (∀ v ∈ args, VG R m v) ∧ BindG R (env, ids) m)
        _ _ fun a ha b => ?_)
        (fun m h => ⟨h.2, fun x q hq => (h.1.1 x q hq).resolve_left (by simp), h.1.2⟩)
        fun _ _ h => h) fun _ => commQ_pure fun _ _ h => h.2
    obtain ⟨⟨x, t⟩, v⟩ := a
    have hv : v ∈ args := (List.of_mem_zip ha).2
    dsimp only
    split
    · rename_i p hp
      refine commQ_of_pre (fun m h => PG.outside (h.2.1.lookup hp)) fun hout => ?_
      exact commQ_bind (commQ_mono (commQ_frame' (commQ_mono (commQ_storeVal ctx t hout v)
        (fun m h => h.1 v hv) fun _ _ h => h) hI) (fun _ h => h) fun _ _ h => h.2)
        fun _ => commQ_pure fun _ _ h => h
    · exact commQ_bind (commQ_stuck _) fun _ => commQ_pure fun _ _ h => h

theorem commQ_enterFun (fty : CType) (fv : Value) (args : List Value) :
    CommQ R (fun m => ∀ v ∈ args, VG R m v) (fun r m => BindG R (r.2.1, r.2.2) m)
      (enterFun ctx fty fv args) := by
  unfold enterFun
  have hargs : Stable R (fun m => ∀ v ∈ args, VG R m v) :=
    fun _ _ h _ hl v hv => VG.mono (h v hv) hl
  refine commQ_bind (Q := fun _ m => ∀ v ∈ args, VG R m v) ?_ fun p => ?_
  · exact commQ_mono (commQ_frame' (F := fun m => ∀ v ∈ args, VG R m v) (comm_asPtr fv) hargs)
      (fun _ h => h) fun _ _ h => h.2
  refine commQ_bind (Q := fun _ m => ∀ v ∈ args, VG R m v) ?_ fun fd => ?_
  · exact commQ_mono (commQ_frame' (F := fun m => ∀ v ∈ args, VG R m v) (commQ_lookupFun ctx p)
      hargs) (fun _ h => h) fun _ _ h => h.2
  exact commQ_bind (commQ_bindParams ctx _ _ _ _) fun r => commQ_pure fun _ _ h => h

/-- An outcome whose value, if any, is good. -/
def OutG (R : AllocId → Bool) (m : Mem) : safecc.C.Outcome → Prop
  | .ret (some v) => VG R m v
  | _ => True

theorem comm_retCheck (t : CType) (v : Value) :
    CommQ R P (fun _ _ => True) (retCheck t v) := by
  unfold retCheck; comm

theorem commQ_leaveFun (fd : safecc.C.Fun B) (ids : List AllocId) (out : safecc.C.Outcome) :
    CommQ R (fun m => OutG R m out) (fun w m => VG R m w) (leaveFun ctx fd ids out) := by
  unfold leaveFun
  have hst : Stable R (fun m => OutG R m out) := by
    intro m m' h _ hl
    unfold OutG at h ⊢
    split
    · rename_i v; simp only at h; exact VG.mono h hl
    · trivial
  refine commQ_bind (commQ_frame' (commQ_popFrame ctx fd) hst) fun _ => ?_
  refine commQ_bind (commQ_mono (commQ_frame' (commQ_killAll ids) hst) (fun _ h => h.2)
    fun _ _ h => h) fun _ => ?_
  · split
    all_goals first
      | exact commQ_bind (commQ_frame (comm_retCheck _ _) (stable_VG _)) fun _ =>
          commQ_pure fun _ _ h => h.2
      | exact commQ_pure fun _ _ h => h.2
      | exact commQ_stuck _
      | (split <;> (try split) <;> exact commQ_pure fun _ _ _ => trivial)

end

end safecc.Compiler.RegAct
