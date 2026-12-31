-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# The trace only grows

Observable events (§5.1.2.3p6) are recorded by `Interp.emit`, which adds
one event to the memory's event list; no other action touches the list.
This module proves it for every primitive action (`Grows`), so that each
semantics built from them has a trace that only grows: a requirement of
`safecc.Compiler.FwdSim.preserves`.

The list is newest first, so growing means gaining a prefix: the old list
is a suffix of the new one.
-/

namespace safecc.C

namespace Mem

theorem storeBytes_events {m m' : Mem} {p : Pointer} {bs : List MemByte} {a : Nat}
    (h : m.storeBytes p bs a = .ok m') : m'.events = m.events := by
  unfold storeBytes at h
  revert h
  cases m.check p bs.length a with
  | error e => intro h; cases h
  | ok r =>
    obtain ⟨id, off⟩ := r
    simp only [bind, Except.bind]
    cases m.allocs[id]? with
    | none => intro h; cases h
    | some al =>
      simp only
      split
      · intro h; cases h
      · intro h; cases h; rfl

theorem alloc_events {m m' : Mem} {kind : AllocKind} {size align : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (h : m.alloc kind size align ro init = some (m', id)) :
    m'.events = m.events := by
  unfold alloc at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

@[simp] theorem kill_events (m : Mem) (id : AllocId) : (m.kill id).events = m.events := rfl

@[simp] theorem foldl_kill_events (m : Mem) (ids : List AllocId) :
    (ids.foldl kill m).events = m.events := by
  induction ids generalizing m with
  | nil => rfl
  | cons id ids ih => simp [List.foldl_cons, ih]

@[simp] theorem ptrToInt_events (m : Mem) (p : Pointer) : (m.ptrToInt p).1.events = m.events := by
  unfold ptrToInt; split <;> rfl

/-! ## Layout extension

Besides adding events, actions keep where existing allocations lie and
place new ones between the floor and the limit, which never change
(`Mem.fits`). So every allocation starts at or above the floor and ends
below the limit in every reachable memory (`Bounded`). -/

/-- Where the allocations lie: base and size, in ID order. -/
def places (m : Mem) : List (Nat × Nat) := m.allocs.map fun a => (a.base, a.size)

/-- `m'` comes from `m` by actions: more events, the same limit and floor,
existing allocations in place, new ones above the first page, at or above
the floor and below the limit. -/
structure Extends (m m' : Mem) : Prop where
  events : m.events <:+ m'.events
  limit : m'.limit = m.limit
  places : m.places <+: m'.places
  fresh : ∀ q ∈ m'.places.drop m.places.length, max 4096 m'.floor ≤ q.1 ∧ q.1 + q.2 < m'.limit
  floor : m'.floor = m.floor

/-- Every allocation starts at or above the floor and ends below the
limit. -/
def Bounded (m : Mem) : Prop := ∀ q ∈ m.places, m.floor ≤ q.1 ∧ q.1 + q.2 < m.limit

theorem Extends.refl (m : Mem) : Extends m m :=
  ⟨List.suffix_refl _, rfl, List.prefix_refl _, by simp, rfl⟩

theorem Extends.trans {m1 m2 m3 : Mem} (h1 : Extends m1 m2) (h2 : Extends m2 m3) :
    Extends m1 m3 := by
  obtain ⟨r1, e1⟩ := h1.places
  obtain ⟨r2, e2⟩ := h2.places
  refine ⟨h1.events.trans h2.events, h2.limit.trans h1.limit, ⟨r1 ++ r2, by rw [← e2, ← e1,
    List.append_assoc]⟩, ?_, h2.floor.trans h1.floor⟩
  intro q hq
  rw [← e2, ← e1, List.append_assoc, List.drop_left] at hq
  rcases List.mem_append.1 hq with hq | hq
  · have := h1.fresh q (by rw [← e1, List.drop_left]; exact hq)
    rw [h2.limit, h2.floor]; exact this
  · exact h2.fresh q (by rw [← e2, List.drop_left]; exact hq)

theorem Extends.bounded {m m' : Mem} (h : Extends m m') (hb : m.Bounded) : m'.Bounded := by
  intro q hq
  obtain ⟨r, e⟩ := h.places
  rw [← e] at hq
  rcases List.mem_append.1 hq with hq | hq
  · rw [h.limit, h.floor]; exact hb q hq
  · have := h.fresh q (by rw [← e, List.drop_left]; exact hq)
    omega

/-- No allocation starts in the first page: the null pointer, and an address
less than 4096 bytes after it, designates no object (§6.3.2.3p3). And each lies in the memory
of the program, between the floor and the limit. -/
def Paged (m : Mem) : Prop := ∀ q ∈ m.places, 4096 ≤ q.1 ∧ m.floor ≤ q.1 ∧ q.1 + q.2 < m.limit

/-- An allocation lies in no region of a device: both addresses are below it, by a page, or above it. -/
theorem Paged.off {m : Mem} (hm : m.Paged) {q : Nat × Nat} (hq : q ∈ m.places) {a : Nat} {x : Int}
    (h : oneRegion m.regions a x = true) :
    (a + 4096 ≤ q.1 ∧ x + 4096 ≤ q.1) ∨ (q.1 + q.2 < a ∧ ((q.1 + q.2 : Nat) : Int) < x) := by
  obtain ⟨-, h1, h2⟩ := hm q hq
  simp only [oneRegion, regions, Bool.and_eq_true, List.any_eq_true, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, d, ⟨-, h3⟩, ⟨h4, h5⟩, h6, h7⟩ := h
  omega

/-- A pointer that lies in an object, before it moves or after, moves as `ptrAdd` says: no region of a device is there. -/
theorem move_inv {w : Nat} {m : Mem} {p q : Pointer} {c : Int} {s : Nat} {b z : Nat} (h : m.move w p c s = .ok q)
    (hm : m.Paged) (ho : (b, z) ∈ m.places) (hi : (b ≤ p.addr ∧ p.addr ≤ b + z) ∨ (b ≤ q.addr ∧ q.addr ≤ b + z)) :
    m.ptrAdd p c s = .ok q := by
  have ha := (move_addr h).2
  rcases move_ok h with ⟨hb, -⟩ | h
  · simp only [regionStep, Bool.and_eq_true] at hb
    have := hm.off ho hb.1
    dsimp only at this
    omega
  · exact h

theorem objectOf_place {m : Mem} {p : Pointer} {i : AllocId} {a : Allocation} (h : m.objectOf p = .ok (i, a)) :
    p.prov = .alloc i ∧ m.places[i]? = some (a.base, a.size) := by
  unfold objectOf at h
  split at h
  · cases h
  · rename_i id hp
    cases ha : m.allocs[id]? with
    | none => simp only [ha] at h; cases h
    | some a' =>
      simp only [ha] at h
      repeat' split at h
      all_goals cases h
      exact ⟨hp, by simp [places, ha]⟩

/-- Two pointers that `ptrRel` compares lie in one object, or one past its end (§6.5.8p5). -/
theorem ptrRel_in {m : Mem} {p q : Pointer} {ab : Nat × Nat} (h : m.ptrRel p q = .ok ab) :
    ∃ id b s, p.prov = .alloc id ∧ q.prov = .alloc id ∧ m.places[id]? = some (b, s) ∧
      b ≤ p.addr ∧ p.addr ≤ b + s ∧ b ≤ q.addr ∧ q.addr ≤ b + s := by
  unfold ptrRel at h
  cases hp : m.objectOf p with
  | error e => rw [hp] at h; cases h
  | ok x =>
  cases hq : m.objectOf q with
  | error e => rw [hp, hq] at h; cases h
  | ok y =>
  obtain ⟨i, a⟩ := x
  obtain ⟨j, a'⟩ := y
  rw [hp, hq] at h
  simp only [bind, Except.bind] at h
  obtain ⟨h1, h2⟩ := objectOf_place hp
  split at h
  · cases h
  rename_i hij
  split at h
  · cases h
  rename_i hc
  have hij : i = j := Classical.not_not.mp hij
  subst hij
  exact ⟨i, a.base, a.size, h1, (objectOf_place hq).1, h2, by omega⟩

theorem Extends.paged {m m' : Mem} (h : Extends m m') (hb : m.Paged) : m'.Paged := by
  intro q hq
  obtain ⟨r, e⟩ := h.places
  rw [← e] at hq
  rcases List.mem_append.1 hq with hq | hq
  · rw [h.limit, h.floor]; exact hb q hq
  · have := h.fresh q (by rw [← e, List.drop_left]; exact hq)
    omega

/-- A memory with the same events, limit, floor and places. -/
theorem Extends.of_eq {m m' : Mem} (he : m'.events = m.events) (hl : m'.limit = m.limit)
    (hp : m'.places = m.places) (hf : m'.floor = m.floor) : Extends m m' :=
  ⟨by rw [he]; exact List.suffix_refl _, hl, by rw [hp]; exact List.prefix_refl _,
    by intro q hq; rw [hp] at hq; simp at hq, hf⟩

theorem places_ext {m m' : Mem}
    (h : ∀ (i : Nat) (a : Allocation), m.allocs[i]? = some a → ∃ a' : Allocation, m'.allocs[i]? = some a' ∧ a'.base = a.base ∧
      a'.size = a.size)
    (hn : ∀ i : Nat, m.allocs[i]? = none → m'.allocs[i]? = none) : m'.places = m.places := by
  apply List.ext_getElem?
  intro i
  simp only [places, List.getElem?_map]
  cases hi : m.allocs[i]? with
  | none => simp [hn i hi]
  | some a =>
    obtain ⟨a', h1, h2, h3⟩ := h i a hi
    rw [h1]; simp [h2, h3]

theorem storeBytes_extends {m m' : Mem} {p : Pointer} {bs : List MemByte} {a : Nat}
    (h : m.storeBytes p bs a = .ok m') : Extends m m' := by
  have e := storeBytes_events h
  unfold storeBytes at h
  revert h
  cases m.check p bs.length a with
  | error e => intro h; cases h
  | ok r =>
    obtain ⟨id, off⟩ := r
    simp only [bind, Except.bind]
    cases ha : m.allocs[id]? with
    | none => intro h; cases h
    | some al =>
      simp only
      split
      · intro h; cases h
      · intro h; cases h
        refine Extends.of_eq e rfl (places_ext ?_ ?_) rfl
        · intro i b hi
          simp only [List.getElem?_set]
          by_cases hid : id = i
          · subst hid
            rw [ha] at hi; cases hi
            have : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
            exact ⟨{ al with bytes := writeAt al.bytes off bs }, by simp [this], rfl, rfl⟩
          · exact ⟨b, by simp [hid, hi], rfl, rfl⟩
        · intro i hi
          simp only [List.getElem?_set]
          by_cases hid : id = i
          · subst hid; rw [ha] at hi; cases hi
          · simp [hid, hi]

theorem alloc_extends {m m' : Mem} {kind : AllocKind} {size align : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (h : m.alloc kind size align ro init = some (m', id)) :
    Extends m m' := by
  unfold alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    cases h
    unfold fits at hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    refine ⟨List.suffix_refl _, rfl, ⟨_, (List.map_append ..).symm⟩, ?_, rfl⟩
    intro q hq
    have hl : (m.allocs.map fun a => (a.base, a.size)).length = m.allocs.length :=
      List.length_map ..
    simp only [places, List.map_append, List.map_cons, List.map_nil, List.length_map] at hq
    rw [← hl, List.drop_left, List.mem_singleton] at hq
    rw [hq]
    simp only
    omega
  · cases h

@[simp] theorem kill_places (m : Mem) (id : AllocId) : (m.kill id).places = m.places := by
  apply places_ext
  · intro i a hi
    simp only [kill, List.getElem?_modify, hi]
    exact ⟨_, rfl, by split <;> rfl, by split <;> rfl⟩
  · intro i hi
    simp [kill, List.getElem?_modify, hi]

@[simp] theorem foldl_kill_places (m : Mem) (ids : List AllocId) :
    (ids.foldl kill m).places = m.places := by
  induction ids generalizing m with
  | nil => rfl
  | cons id ids ih => simp [List.foldl_cons, ih]

@[simp] theorem foldl_kill_limit (m : Mem) (ids : List AllocId) :
    (ids.foldl kill m).limit = m.limit := by
  induction ids generalizing m with
  | nil => rfl
  | cons id ids ih => simp only [List.foldl_cons, ih]; rfl

@[simp] theorem foldl_kill_floor (m : Mem) (ids : List AllocId) :
    (ids.foldl kill m).floor = m.floor := by
  induction ids generalizing m with
  | nil => rfl
  | cons id ids ih => simp only [List.foldl_cons, ih]; rfl

@[simp] theorem expose_places (m : Mem) (ids : List AllocId) :
    (m.expose ids).places = m.places := by
  simp only [places, expose, List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 m.allocs]
  rw [List.map_map]
  congr 1
  funext x
  simp only [Function.comp]
  split <;> rfl

@[simp] theorem ptrToInt_places (m : Mem) (p : Pointer) :
    (m.ptrToInt p).1.places = m.places := by
  unfold ptrToInt; split <;> simp

@[simp] theorem ptrToInt_limit (m : Mem) (p : Pointer) :
    (m.ptrToInt p).1.limit = m.limit := by
  unfold ptrToInt; split <;> rfl

end Mem

namespace Interp

/-- The action `x` only adds events, and extends the memory's layout
(`Mem.Extends`). (A structure, so that tactics do not unfold it.) -/
structure Grows {α : Type} (x : Act α) : Prop where
  ext : ∀ m a m', x m = .ok (a, m') → Mem.Extends m m'

theorem Grows.prop {α : Type} {x : Act α} (h : Grows x) {m : Mem} {a : α} {m' : Mem}
    (hx : x m = .ok (a, m')) : m.events <:+ m'.events := (h.ext _ _ _ hx).events

theorem grows_pure {α : Type} (a : α) : Grows (pure a : Act α) := by
  constructor; intro m b m' h; cases h; exact Mem.Extends.refl _

theorem grows_throw {α : Type} (f : Fault) : Grows (throw f : Act α) := by
  constructor; intro m b m' h; cases h

theorem grows_get : Grows (get : Act Mem) := by
  constructor; intro m b m' h; cases h; exact Mem.Extends.refl _

theorem grows_bind {α β : Type} {x : Act α} {f : α → Act β} (hx : Grows x)
    (hf : ∀ a, Grows (f a)) : Grows (x >>= f) := by
  constructor; intro m b m' h
  have : (x >>= f) m = (match x m with
      | .ok (a, m1) => f a m1
      | .error e => .error e) := by
    show (do let (a, m1) ← x m; f a m1) = _
    cases x m <;> rfl
  rw [this] at h
  revert h
  cases hx' : x m with
  | error e => intro h; cases h
  | ok p => intro h; exact (hx.ext _ _ _ hx').trans ((hf _).ext _ _ _ h)

theorem grows_liftUB {α : Type} (x : Except UB α) : Grows (liftUB x) := by
  unfold liftUB; split
  · exact grows_pure _
  · exact grows_throw _

theorem grows_stuck {α : Type} (msg : String) : Grows (stuck msg : Act α) := grows_throw _

/-- Reading the memory, then setting it to a memory with the same events. -/
theorem grows_get_set {α : Type} {f : Mem → Act α}
    (h : ∀ m a m', f m m = .ok (a, m') → Mem.Extends m m') : Grows (get >>= f) := by
  constructor; intro m a m' hm; exact h m a m' hm

theorem grows_set_same {m0 : Mem} {g : Except UB Mem}
    (hg : ∀ m', g = .ok m' → Mem.Extends m0 m') :
    ∀ a m', (Interp.liftUB g >>= fun x => (set x : Act Unit)) m0 = .ok (a, m') →
      Mem.Extends m0 m' := by
  intro a m' h
  revert h
  unfold Interp.liftUB
  cases hgv : g with
  | error e => intro h; cases h
  | ok m2 => intro h; cases h; exact hg _ hgv

theorem grows_modify_same {f : Mem → Mem} (hf : ∀ m, Mem.Extends m (f m)) :
    Grows (modify f : Act Unit) := by
  constructor; intro m a m' h; cases h; exact hf m

theorem grows_forIn {α β : Type} (l : List α) (b : β) {f : α → β → Act (ForInStep β)}
    (hf : ∀ a b, Grows (f a b)) : Grows (forIn l b f) := by
  induction l generalizing b with
  | nil => exact grows_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine grows_bind (hf a b) fun r => ?_
    cases r with
    | done b => exact grows_pure _
    | yield b => exact ih b

theorem grows_foldlM {α β : Type} (l : List α) (b : β) {f : β → α → Act β}
    (hf : ∀ b a, Grows (f b a)) : Grows (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact grows_pure _
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact grows_bind (hf b a) ih

/-- One step of a `Grows` proof. Lemmas proved below add rules. -/
syntax "grows_step" : tactic

macro_rules | `(tactic| grows_step) => `(tactic| assumption)
macro_rules | `(tactic| grows_step) => `(tactic| split)
macro_rules | `(tactic| grows_step) => `(tactic| intro)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible apply grows_bind)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_get)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_liftUB _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_stuck _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_throw _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_pure _)

/-- Prove `Grows` for a `do` block built from actions known to grow. -/
macro "grows" : tactic => `(tactic| repeat' grows_step)

variable {B : Type} (ctx : Ctx B)

theorem grows_sizeAlignOf (t : CType) : Grows (sizeAlignOf ctx t) := by unfold sizeAlignOf; grows
theorem grows_tagInt (x : Int) (t : ByteTag) : Grows (tagInt x t) := by unfold tagInt; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_tagInt _ _)
theorem grows_asInt (v : Value) : Grows (asInt v) := by unfold asInt; grows
theorem grows_asPromInt (v : Value) : Grows (asPromInt v) := by unfold asPromInt; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_asPromInt _)
theorem grows_asIntFor (k : IntKind) (v : Value) : Grows (asIntFor k v) := by
  unfold asIntFor asInt; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_asIntFor _ _)
theorem grows_opLeft (dm : DataModel) (ck : IntKind) (v : Value) : Grows (opLeft dm ck v) := by
  unfold opLeft; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_opLeft _ _ _)
theorem grows_asIntOf (k : IntKind) (v : Value) : Grows (asIntOf k v) := by
  unfold asIntOf; grows
theorem grows_caseCheck (dm : DataModel) (cs : List Int) (v : Value) :
    Grows (caseCheck dm cs v) := by unfold caseCheck; grows
theorem grows_asPtr (v : Value) : Grows (asPtr v) := by unfold asPtr; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_sizeAlignOf _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_asInt _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_asIntOf _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_caseCheck _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_asPtr _)

theorem grows_loadVal (t : CType) (p : Pointer) : Grows (loadVal ctx t p) := by
  unfold loadVal; grows


/-- Store a memory computed from the current one with the same events. -/
theorem grows_store {f : Mem → Except UB Mem} (hf : ∀ m m', f m = .ok m' → Mem.Extends m m') :
    Grows (get >>= fun m => Interp.liftUB (f m) >>= fun x => (set x : Act Unit)) := by
  constructor
  intro m a m' h
  exact grows_set_same (hf m) a m' h

macro_rules | `(tactic| grows_step) => `(tactic|
  (apply grows_store; intro _ _ h; exact Mem.storeBytes_extends h))

theorem grows_storeVal (t : CType) (p : Pointer) (v : Value) : Grows (storeVal ctx t p v) := by
  unfold storeVal; grows

theorem grows_truth (v : Value) : Grows (truth v) := by unfold truth; grows

theorem grows_regVal (t : CType) (v : Value) : Grows (regVal ctx t v) := by
  unfold regVal encodeVal decodeVal; grows

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_loadVal _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_storeVal _ _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_truth _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_regVal _ _ _)

theorem grows_exposeAddr (p : Pointer) : Grows (exposeAddr p) := by
  constructor
  intro m a m' h
  cases h
  split
  · exact Mem.Extends.of_eq rfl rfl (Mem.expose_places _ _) rfl
  · exact Mem.Extends.refl _

theorem grows_allocObject (s a : Nat) (init : List MemByte) : Grows (allocObject s a init) := by
  constructor
  intro m r m' h
  unfold allocObject at h
  have e : ∀ {β : Type} (f : Mem → Act β), (get >>= f) m = f m m := fun _ => rfl
  rw [e] at h
  revert h
  cases hm : m.alloc AllocKind.object s a false init with
  | none => intro h; cases h
  | some p =>
    obtain ⟨m2, id⟩ := p
    intro h
    cases h
    exact Mem.alloc_extends hm

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_exposeAddr _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_allocObject _ _ _)

theorem grows_castVal (dst : CType) (v : Value) : Grows (castVal ctx dst v) := by
  unfold castVal; grows

theorem grows_allocObjects (env : Env) (decls : List (Ident × CType)) :
    Grows (allocObjects ctx env decls) := by
  unfold allocObjects
  apply grows_foldlM
  grows

theorem grows_killAll (ids : List AllocId) : Grows (killAll ids) :=
  grows_modify_same fun _ => Mem.Extends.of_eq (by simp) (by simp) (by simp) (by simp)

theorem grows_emit (ev : Event) : Grows (emit ev) := by
  constructor
  intro m a m' h
  cases h
  exact ⟨⟨[ev], rfl⟩, rfl, List.prefix_refl _, fun q hq => (by
    rw [List.drop_eq_nil_of_le (by simp [Mem.places])] at hq
    cases hq), rfl⟩

theorem grows_emitAccess (ev : Nat → Nat → Int → Event) (a s : Nat) (x : Int) :
    Grows (emitAccess ctx ev a s x) := by
  constructor
  intro m a m' h
  cases h
  exact ⟨⟨accessEvents _ ev _ s x, rfl⟩, rfl, List.prefix_refl _, fun q hq => (by
    rw [List.drop_eq_nil_of_le (by simp [Mem.places])] at hq
    cases hq), rfl⟩

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_castVal _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_allocObjects _ _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_killAll _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_emit _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_emitAccess _ _ _ _ _)

theorem grows_pushFrame (f : Fun B) : Grows (pushFrame ctx f) := by
  unfold pushFrame
  apply grows_get_set
  intro m a m' h
  by_cases hc : ctx.platform.frameRoom < m.frames + ctx.platform.frame f.name
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, ↓reduceIte] at h
    cases h
    exact Mem.Extends.of_eq rfl rfl rfl rfl

theorem grows_popFrame (f : Fun B) : Grows (popFrame ctx f) :=
  grows_modify_same fun _ => Mem.Extends.of_eq rfl rfl rfl rfl

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_pushFrame _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_popFrame _ _)

theorem grows_lookupFun (p : Pointer) : Grows (lookupFun ctx p) := by unfold lookupFun; grows
theorem grows_lookupVar (env : Env) (x : Ident) : Grows (lookupVar ctx env x) := by
  unfold lookupVar; grows
theorem grows_memberPtr (p : Pointer) (k : CompositeKind) (tag f : String) :
    Grows (memberPtr ctx p k tag f) := by unfold memberPtr; grows
theorem grows_constVal (k : IntKind) (v : Int) : Grows (constVal ctx k v) := by
  unfold constVal; grows
theorem grows_funcVal (f : Ident) : Grows (funcVal ctx f) := by unfold funcVal; grows
theorem grows_unopVal (op : UnOp) (k : IntKind) (v : Value) : Grows (unopVal ctx op k v) := by
  unfold unopVal; grows
theorem grows_lnotVal (v : Value) : Grows (lnotVal v) := by unfold lnotVal; grows
theorem grows_truthVal (v : Value) : Grows (truthVal v) := by unfold truthVal; grows
theorem grows_binopVal (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) :
    Grows (binopVal ctx op k a v) := by unfold binopVal; grows
theorem grows_cmpVal (op : DataModel.CmpOp) (k : IntKind) (a : Int) (v : Value) :
    Grows (cmpVal op k a v) := by
  unfold cmpVal; grows
theorem grows_ptrCmpVal (op : DataModel.CmpOp) (p : Pointer) (v : Value) :
    Grows (ptrCmpVal op p v) := by unfold ptrCmpVal; grows
theorem grows_ptrAddVal (elem : CType) (p : Pointer) (v : Value) :
    Grows (ptrAddVal ctx elem p v) := by unfold ptrAddVal; grows
theorem grows_ptrDiffVal (elem : CType) (p : Pointer) (v : Value) :
    Grows (ptrDiffVal ctx elem p v) := by unfold ptrDiffVal; grows
theorem grows_assignVal (t : CType) (p : Pointer) (v : Value) : Grows (assignVal ctx t p v) := by
  unfold assignVal; grows
theorem grows_loadInt (k : IntKind) (p : Pointer) : Grows (loadInt ctx k p) := by
  unfold loadInt; grows
theorem grows_loadPtr (elem : CType) (p : Pointer) : Grows (loadPtr ctx elem p) := by
  unfold loadPtr; grows
theorem grows_assignOpVal (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
    (p : Pointer) (old v : Value) : Grows (assignOpVal ctx lk op ck post p old v) := by
  unfold assignOpVal; grows
theorem grows_ptrAssignAddVal (elem : CType) (post : Bool) (p old : Pointer) (v : Value) :
    Grows (ptrAssignAddVal ctx elem post p old v) := by unfold ptrAssignAddVal; grows
theorem grows_bindParams (fty fdty : CType) (params : List (Ident × CType)) (args : List Value) :
    Grows (bindParams ctx fty fdty params args) := by
  unfold bindParams
  repeat' (first | apply grows_forIn | grows_step)

macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_lookupFun _ _)
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_bindParams _ _ _ _ _)

theorem grows_enterFun (fty : CType) (fv : Value) (args : List Value) :
    Grows (enterFun ctx fty fv args) := by unfold enterFun; grows
theorem grows_retCheck (t : CType) (v : Value) : Grows (retCheck t v) := by
  unfold retCheck; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_retCheck _ _)

theorem grows_leaveFun (fd : Fun B) (ids : List AllocId) (o : Outcome) :
    Grows (leaveFun ctx fd ids o) := by unfold leaveFun; grows
theorem grows_volatileLoad (k : IntKind) (p : Pointer) : Grows (volatileLoad ctx k p) := by
  unfold volatileLoad; grows
theorem grows_volatileStore (k : IntKind) (p : Pointer) (v : Value) :
    Grows (volatileStore ctx k p v) := by unfold volatileStore; grows
theorem grows_volatileRead (t : CType) (p : Pointer) : Grows (volatileRead ctx t p) := by
  unfold volatileRead; split
  · exact grows_volatileLoad _ _ _
  · unfold volatilePtrLoad; grows
  · unfold stuck; grows
theorem grows_volatileWrite (t : CType) (p : Pointer) (v : Value) :
    Grows (volatileWrite ctx t p v) := by
  unfold volatileWrite; split
  · exact grows_volatileStore _ _ _ _
  · unfold volatilePtrStore; grows
  · unfold stuck; grows
theorem asIntOf_self (k : IntKind) (x : Int) : asIntOf k (.int k x) = pure x := by
  simp [asIntOf]

/-- `caseCheck` reads nothing and changes nothing. -/
theorem caseCheck_ok {dm : DataModel} {cs : List Int} {v : Value} {u : Unit} {m m' : Mem}
    (h : caseCheck dm cs v m = .ok (u, m')) :
    m' = m ∧ ∀ M, caseCheck dm cs v M = .ok ((), M) := by
  unfold caseCheck at h ⊢
  cases v with
  | int k x =>
    by_cases hc : (cs.all fun c => decide (dm.inRange k c)) = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases h; exact ⟨rfl, fun _ => rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | _ => cases h; exact ⟨rfl, fun _ => rfl⟩

/-- A check that passes for a list of constants passes for any sublist. -/
theorem caseCheck_sub {dm : DataModel} {cs cs' : List Int} {v : Value} {m : Mem}
    (hs : ∀ c ∈ cs', c ∈ cs) (h : caseCheck dm cs v m = .ok ((), m)) :
    caseCheck dm cs' v m = .ok ((), m) := by
  unfold caseCheck at h ⊢
  cases v with
  | int k x =>
    simp only at h ⊢
    cases hc : cs.all fun c => decide (dm.inRange k c) with
    | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | true =>
      have hc' : (cs'.all fun c => decide (dm.inRange k c)) = true := by
        simp only [List.all_eq_true] at hc ⊢
        exact fun c hm => hc c (hs c hm)
      simp only [hc', ↓reduceIte]; rfl
  | byte _ _ _ | ptr _ | agg _ | void | missing => rfl

theorem grows_switchTarget (dm : DataModel) (body : Stmt) (v : Value) :
    Grows (switchTarget dm body v) := by
  unfold switchTarget; grows
macro_rules | `(tactic| grows_step) => `(tactic| with_reducible exact grows_lookupVar _ _ _)

theorem grows_uninitVar (env : Env) (x : Ident) (t : CType) : Grows (uninitVar ctx env x t) := by
  unfold uninitVar uninitAt; grows

end Interp

end safecc.C
