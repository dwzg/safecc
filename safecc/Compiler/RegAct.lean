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
  | .uninit => True
  | .byte _ pr => PG R m pr

/-- A value is good: its pointers have good provenances. -/
def VG (R : AllocId → Bool) (m : Mem) : Value → Prop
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
  | uninit => trivial
  | byte v pr => exact PG.mono (m := m) h hl

theorem VG.mono {m m' : Mem} {v : Value} (h : VG R m v)
    (hl : m.allocs.length ≤ m'.allocs.length) : VG R m' v := by
  cases v with
  | ptr p => exact PG.mono (m := m) h hl
  | agg bs => exact fun b hb => BG.mono (h b hb) hl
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

theorem Ok.alloc {m m' : Mem} {kind size align ro} {id : AllocId} (ho : Ok R m)
    (h : m.alloc kind size align ro = some (m', id)) :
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
      · simp only [List.nil_append] at hb
        have := List.mem_of_mem_take hb
        rw [List.mem_replicate] at this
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

/-! ## Commuting actions -/

/-- From a memory satisfying the invariant and `P`, the action `x`
commutes with erasing `R`; it keeps the invariant, does not remove
allocations, and its result satisfies `Q`. -/
def CommQ {α : Type} (R : AllocId → Bool) (P : Mem → Prop) (Q : α → Mem → Prop) (x : Act α) :
    Prop :=
  ∀ m, Ok R m → P m →
    x (erase R m) = (x m).map (fun (a, m1) => (a, erase R m1)) ∧
    ∀ a m1, x m = .ok (a, m1) → Ok R m1 ∧ m.allocs.length ≤ m1.allocs.length ∧ Q a m1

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
  exact ⟨h1, fun a m1 e => let ⟨o, l, q⟩ := h2 a m1 e; ⟨o, l, hq a m1 q⟩⟩

/-- The frame rule: a stable property is carried across an action. -/
theorem commQ_frame {α : Type} {P F : Mem → Prop} {Q : α → Mem → Prop} {x : Act α}
    (h : CommQ R P Q x) (hF : Stable R F) :
    CommQ R (fun m => P m ∧ F m) (fun a m => Q a m ∧ F m) x := by
  intro m ho hP
  obtain ⟨h1, h2⟩ := h m ho hP.1
  exact ⟨h1, fun a m1 e => let ⟨o, l, q⟩ := h2 a m1 e; ⟨o, l, q, hF m m1 hP.2 o l⟩⟩

/-- The frame rule for an action whose precondition is the frame. -/
theorem commQ_frame' {α : Type} {F : Mem → Prop} {Q : α → Mem → Prop} {x : Act α}
    (h : CommQ R F Q x) (hF : Stable R F) : CommQ R F (fun a m => Q a m ∧ F m) x :=
  commQ_mono (commQ_frame h hF) (fun _ h => ⟨h, h⟩) (fun _ _ h => h)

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
  exact ⟨ho, Nat.le_refl _, h m ho hP⟩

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
    exact ⟨ho, Nat.le_refl _, h a m ho rfl hP⟩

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
    obtain ⟨ho1, hl1, hq⟩ := h2 a m1 hxm
    obtain ⟨h3, h4⟩ := hf a m1 ho1 hq
    simp only [Except.map, bind, Except.bind]
    refine ⟨h3, fun b m2 e => ?_⟩
    obtain ⟨ho2, hl2, hs⟩ := h4 b m2 e
    exact ⟨ho2, Nat.le_trans hl1 hl2, hs⟩

/-- Reading the memory: the rest must not depend on the erased bytes. -/
theorem commQ_get_bind {β : Type} {P : Mem → Prop} {S : β → Mem → Prop} {f : Mem → Act β}
    (he : ∀ m, Ok R m → P m → f (erase R m) = f m)
    (hf : ∀ m0, CommQ R (fun m => P m ∧ m = m0) S (f m0)) :
    CommQ R P S (get >>= f) := by
  intro m ho hP
  show f (erase R m) (erase R m) = (f m m).map _ ∧ ∀ a m1, f m m = .ok (a, m1) → _
  rw [he m ho hP]
  exact hf m m ho ⟨hP, rfl⟩

theorem comm_forIn {α β : Type} (l : List α) (b : β) {f : α → β → Act (ForInStep β)}
    (hf : ∀ a b, Comm R (f a b)) : Comm R (forIn l b f) := by
  induction l generalizing b with
  | nil => exact commQ_pure fun _ _ _ => trivial
  | cons a l ih =>
    rw [List.forIn_cons]
    refine commQ_bind (hf a b) fun r => ?_
    cases r with
    | done b' => exact commQ_pure fun _ _ _ => trivial
    | yield b' => exact ih b'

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
    exact ⟨ho', Nat.le_of_eq hl, trivial⟩

/-- Updating the memory with a total operation that commutes with erasure. -/
theorem comm_modify {P : Mem → Prop} {f : Mem → Mem}
    (he : ∀ m, Ok R m → f (erase R m) = erase R (f m)) (hok : ∀ m, Ok R m → Ok R (f m))
    (hl : ∀ m, m.allocs.length ≤ (f m).allocs.length) :
    CommQ R P (fun _ _ => True) (modify f : Act Unit) := by
  intro m ho _
  show (Except.ok ((), f (erase R m)) : Except Fault _) = .ok ((), erase R (f m)) ∧ _
  rw [he m ho]
  refine ⟨rfl, ?_⟩
  intro a m1 e
  cases e
  exact ⟨hok m ho, hl m, trivial⟩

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
    refine ⟨hi, ho.exposed i a ?_ hp.1.1.1.1⟩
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
      · cases h; exact intToPtr_good ho _
    · cases h; exact intToPtr_good ho _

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

macro "comm" : tactic => `(tactic| repeat' comm_step)

theorem comm_sizeAlignOf (t : CType) : CommQ R P (fun _ _ => True) (sizeAlignOf ctx t) := by
  unfold sizeAlignOf; comm

theorem comm_asInt (v : Value) : CommQ R P (fun _ _ => True) (asInt v) := by
  unfold asInt; comm

theorem comm_asPtr (v : Value) : CommQ R P (fun _ _ => True) (asPtr v) := by
  unfold asPtr; comm

/-- `asPtr` of a good value gives a good pointer. -/
theorem commQ_asPtr {v : Value} : CommQ R (fun m => VG R m v) (fun p m => PG R m p.prov) (asPtr v) := by
  unfold asPtr
  split
  · exact commQ_pure fun m _ h => h
  · exact commQ_throw _
  · exact commQ_stuck _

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
  · refine commQ_bind (commQ_liftUB _ fun _ _ _ _ _ => trivial) fun _ => ?_
    exact commQ_pure fun _ _ _ => trivial
  · refine commQ_bind (Q := fun q m => PG R m q.prov)
      (commQ_liftUB _ fun q m ho h hm => ?_) fun q => commQ_pure fun m _ (h : PG R m q.prov) => h
    obtain ⟨rfl, hbs⟩ := hm
    exact decodePtr_good ho hbs h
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
  · refine commQ_pure fun m _ hv b hb => ?_
    simp only [Mem.encodePtr, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact hv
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
  · refine commQ_bind (Q := fun (bs : List MemByte) m => ∀ b ∈ bs, BG R m b)
      (commQ_pure fun m _ h b hb => ?_) hjp
    simp only [Mem.encodePtr, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    exact h.2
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
  | empty => intro; exact ⟨ho, Nat.le_refl _, trivial⟩
  | alloc i =>
    intro hp
    refine ⟨Ok.expose ho (by simpa using hp.2), by simp [Mem.expose], trivial⟩

theorem commQ_castVal (dst : CType) (v : Value) :
    CommQ R (fun m => VG R m v) (fun w m => VG R m w) (castVal ctx dst v) := by
  unfold castVal
  split
  · exact commQ_pure fun _ _ _ => trivial
  · exact commQ_throw _
  · refine commQ_bind commQ_truth fun _ => commQ_pure fun _ _ _ => trivial
  · exact commQ_pure fun _ _ _ => trivial
  · refine commQ_bind (commQ_exposeAddr) fun _ => ?_
    comm
  · refine commQ_get_bind (fun m _ _ => by simp only [intToPtr_erase]) fun m0 => ?_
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

theorem allocObject_eq (s a : Nat) (m : Mem) :
    allocObject s a m = match m.alloc .object s a false with
      | some (m', id) => .ok ((id, m'.allocs[id]!.base), m')
      | none => .error .outOfMemory := by
  change (match m.alloc .object s a false with
    | some (m', id) => (set m' >>= fun _ => pure (id, m'.allocs[id]!.base) : Act (AllocId × Nat))
    | none => throw Fault.outOfMemory) m = _
  cases m.alloc .object s a false with
  | none => rfl
  | some r => obtain ⟨m', id⟩ := r; rfl

theorem commQ_allocObject (s a : Nat) :
    CommQ R P (fun r m => PG R m (.alloc r.1)) (allocObject s a) := by
  intro m ho _
  rw [allocObject_eq, allocObject_eq, alloc_erase]
  cases h : m.alloc .object s a false with
  | none => exact ⟨rfl, fun r m1 e => by cases e⟩
  | some r =>
    obtain ⟨m', id⟩ := r
    refine ⟨?_, fun r m1 e => ?_⟩
    · simp only [Option.map_some, Except.map, getElem!_erase_base]
    · cases e
      obtain ⟨ho', hl, rfl⟩ := Ok.alloc ho h
      refine ⟨ho', hl, ?_, ?_⟩
      · unfold Mem.alloc at h; dsimp only at h; split at h
        · cases h; simp
        · cases h
      · cases hR : R m.allocs.length
        · rfl
        · exact absurd (ho.bounded _ hR) (Nat.lt_irrefl _)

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
  refine commQ_bind (commQ_frame (commQ_allocObject (P := fun _ => True) s a) hst) fun ib => ?_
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
  refine comm_modify (fun m _ => ?_) (fun m ho => ?_) (fun m => ?_)
  · exact foldl_kill_erase ids m
  · induction ids generalizing m with
    | nil => exact ho
    | cons i ids ih => exact ih _ (ho.kill i)
  · induction ids generalizing m with
    | nil => exact Nat.le_refl _
    | cons i ids ih => exact Nat.le_trans (Nat.le_of_eq (kill_length m i).symm) (ih _)

end

end safecc.Compiler.RegAct
