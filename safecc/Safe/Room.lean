-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Call
import safecc.Compiler.StackMem
import safecc.Compiler.EraseRel

/-!
# A bound on the memory a program takes

An implementation has finitely much memory (§5.2.4.1 sets no minimum for
the objects with automatic storage duration or the depth of calls), and a
program that asks for more than there is fails with `Fault.outOfMemory`.
This module gives a bound that is computed from the program, and proves
that a program within the bound never asks for more.

Memory is asked for in two places, both on entry and given back on exit:

* the objects of a block and the parameters of a call (§6.2.4p6,
  §6.9.1p10), which the stack oracle (`Placement.stack`) puts below the
  lowest live object; and
* the frame of a call (`Platform.frame`), counted against the platform's
  room for frames (`Platform.frameRoom`).

`needS` and `needRv` give what a statement or an expression takes at most,
as a pair: bytes below the stack pointer, and bytes of frames. A block
takes its objects and what its body takes; a statement of several parts
takes the most a part takes, as their lifetimes do not overlap; a call
takes what the called function takes: its parameters, its frame and its
body (`needFun`). Calls must name the function (an expression other than
a function's name has no bound), and the functions must not call each
other in a cycle: `needOf` computes the needs of all functions in as many
rounds as there are functions, and a function on a cycle never gets one.

The theorem (`fineAll`) is about the interpreter, and so about every
program, in the safe profile or not: with room for what the computation
needs (`Room`), it does not run out of memory, and when it completes,
every live object was live before and the frames are as they were
(`Back`). `safecc.Safe.Thm` uses it to discharge the one hypothesis of
the safe profile's theorem.
-/

namespace safecc.Safe

open safecc.C safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)
open safecc.Compiler.StackProof (lowStep sp_def low_le_init low_le low_cases)

/-! ## What the primitive actions keep -/

/-- `m'` has the objects of `m` where they were, with their lifetimes,
and the same frames: what every action keeps that neither starts nor ends
a lifetime or a call. -/
structure Keeps (m m' : Mem) : Prop where
  slots : m'.slots = m.slots
  frames : m'.frames = m.frames
  place : m'.place = m.place
  floor : m'.floor = m.floor
  limit : m'.limit = m.limit

theorem Keeps.refl (m : Mem) : Keeps m m := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {m1 m2 m3 : Mem} (h1 : Keeps m1 m2) (h2 : Keeps m2 m3) : Keeps m1 m3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h2.4.trans h1.4, h2.5.trans h1.5⟩

/-- The result of an action that keeps the layout and does not run out of
memory. -/
def CalmAt {α : Type} (m : Mem) (r : Except Fault (α × Mem)) : Prop :=
  match r with
  | .ok (_, m') => Keeps m m'
  | .error f => f ≠ .outOfMemory

/-- The action `x` keeps the layout (`Keeps`) and does not run out of
memory. (A structure, so that tactics do not unfold it.) -/
structure Calm {α : Type} (x : Act α) : Prop where
  run : ∀ m, CalmAt m (x m)

section

variable {α β : Type}

theorem calm_pure (a : α) : Calm (pure a : Act α) := ⟨fun m => Keeps.refl m⟩

theorem calm_ub (u : UB) : Calm (throw (Fault.ub u) : Act α) :=
  ⟨fun _ => show Fault.ub u ≠ .outOfMemory from fun h => by cases h⟩

theorem calm_stuck (msg : String) : Calm (stuck msg : Act α) :=
  ⟨fun _ => show Fault.stuck msg ≠ .outOfMemory from fun h => by cases h⟩

theorem calm_get : Calm (get : Act Mem) := ⟨fun m => Keeps.refl m⟩

theorem calm_bind {x : Act α} {f : α → Act β} (hx : Calm x) (hf : ∀ a, Calm (f a)) :
    Calm (x >>= f) := by
  constructor
  intro m
  rw [Act_bind_apply]
  have h1 := hx.run m
  cases hxm : x m with
  | error e => rw [hxm] at h1; exact h1
  | ok r =>
    rw [hxm] at h1
    have h2 := (hf r.1).run r.2
    show CalmAt m (f r.1 r.2)
    cases hf2 : f r.1 r.2 with
    | error e => rw [hf2] at h2; exact h2
    | ok q => rw [hf2] at h2; exact Keeps.trans h1 h2

theorem calm_liftUB (x : Except UB α) : Calm (liftUB x) := by
  unfold liftUB; split
  · exact calm_pure _
  · exact calm_ub _

/-- Store a memory computed from the current one with the same layout. -/
theorem calm_store {f : Mem → Except UB Mem} (hf : ∀ m m', f m = .ok m' → Keeps m m') :
    Calm (get >>= fun m => liftUB (f m) >>= fun x => (set x : Act Unit)) := by
  constructor
  intro m
  show CalmAt m ((liftUB (f m) >>= fun x => (set x : Act Unit)) m)
  unfold liftUB
  cases hg : f m with
  | error e => exact show Fault.ub e ≠ .outOfMemory from fun h => by cases h
  | ok m2 => exact hf m m2 hg

theorem calm_modify {f : Mem → Mem} (hf : ∀ m, Keeps m (f m)) : Calm (modify f : Act Unit) :=
  ⟨fun m => hf m⟩

theorem calm_forIn (l : List α) (b : β) {f : α → β → Act (ForInStep β)}
    (hf : ∀ a b, Calm (f a b)) : Calm (forIn l b f) := by
  induction l generalizing b with
  | nil => exact calm_pure _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine calm_bind (hf a b) fun r => ?_
    cases r with
    | done b => exact calm_pure _
    | yield b => exact ih b

end

/-- One step of a `Calm` proof. Lemmas proved below add rules. -/
syntax "calm_step" : tactic

macro_rules | `(tactic| calm_step) => `(tactic| assumption)
macro_rules | `(tactic| calm_step) => `(tactic| split)
macro_rules | `(tactic| calm_step) => `(tactic| intro)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible apply calm_bind)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_get)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_liftUB _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_stuck _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_ub _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_pure _)

/-- Prove `Calm` for a `do` block built from calm actions. -/
macro "calm" : tactic => `(tactic| repeat' calm_step)

theorem storeBytes_keeps {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (h : m.storeBytes p bs al = .ok m') : Keeps m m' := by
  have hs := safecc.Compiler.Erase.storeBytes_slots h
  unfold Mem.storeBytes at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact ⟨hs, rfl, rfl, rfl, rfl⟩

macro_rules | `(tactic| calm_step) => `(tactic|
  (apply calm_store; intro _ _ h; exact storeBytes_keeps h))

section

variable {B : Type} (ctx : Ctx B)

theorem calm_sizeAlignOf (t : CType) : Calm (sizeAlignOf ctx t) := by unfold sizeAlignOf; calm
theorem calm_tagInt (x : Int) (t : ByteTag) : Calm (tagInt x t) := by unfold tagInt; calm
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_tagInt _ _)
theorem calm_asPromInt (v : Value) : Calm (asPromInt v) := by unfold asPromInt; calm
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_asPromInt _)
theorem calm_asIntFor (k : IntKind) (v : Value) : Calm (asIntFor k v) := by
  unfold asIntFor asInt; calm
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_asIntFor _ _)
theorem calm_opLeft (dm : DataModel) (ck : IntKind) (v : Value) : Calm (opLeft dm ck v) := by
  unfold opLeft; calm
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_opLeft _ _ _)
theorem calm_asInt (v : Value) : Calm (asInt v) := by unfold asInt; calm
theorem calm_asIntOf (k : IntKind) (v : Value) : Calm (asIntOf k v) := by unfold asIntOf; calm
theorem calm_caseCheck (dm : DataModel) (cs : List Int) (v : Value) :
    Calm (caseCheck dm cs v) := by unfold caseCheck; calm
theorem calm_asPtr (v : Value) : Calm (asPtr v) := by unfold asPtr; calm

macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_sizeAlignOf _ _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_asInt _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_asIntOf _ _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_caseCheck _ _ _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_asPtr _)

theorem calm_loadVal (t : CType) (p : Pointer) : Calm (loadVal ctx t p) := by
  unfold loadVal; calm
theorem calm_storeVal (t : CType) (p : Pointer) (v : Value) : Calm (storeVal ctx t p v) := by
  unfold storeVal; calm
theorem calm_truth (v : Value) : Calm (truth v) := by unfold truth; calm

macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_loadVal _ _ _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_storeVal _ _ _ _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_truth _)

theorem calm_exposeAddr (p : Pointer) : Calm (exposeAddr p) := by
  constructor
  intro m
  show Keeps m (m.ptrToInt p).1
  unfold Mem.ptrToInt
  split
  · exact ⟨(safecc.Compiler.Erase.same_expose m _).slots, rfl, rfl, rfl, rfl⟩
  · exact Keeps.refl _

theorem calm_emit (ev : Event) : Calm (emit ev) :=
  calm_modify fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem calm_emitAccess (ev : Nat → Nat → Int → Event) (a s : Nat) (x : Int) :
    Calm (emitAccess ctx ev a s x) :=
  calm_modify fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_exposeAddr _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_emit _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_emitAccess _ _ _ _ _)

theorem calm_castVal (dst : CType) (v : Value) : Calm (castVal ctx dst v) := by
  unfold castVal; calm
theorem calm_lookupVar (env : Env) (x : Ident) : Calm (lookupVar ctx env x) := by
  unfold lookupVar; calm
theorem calm_memberPtr (p : Pointer) (k : CompositeKind) (tag f : String) :
    Calm (memberPtr ctx p k tag f) := by unfold memberPtr; calm
theorem calm_constVal (k : IntKind) (v : Int) : Calm (constVal ctx k v) := by
  unfold constVal; calm
theorem calm_funcVal (f : Ident) : Calm (funcVal ctx f) := by unfold funcVal; calm
theorem calm_unopVal (op : UnOp) (k : IntKind) (v : Value) : Calm (unopVal ctx op k v) := by
  unfold unopVal; calm
theorem calm_lnotVal (v : Value) : Calm (lnotVal v) := by unfold lnotVal; calm
theorem calm_truthVal (v : Value) : Calm (truthVal v) := by unfold truthVal; calm
theorem calm_binopVal (op : DataModel.ArithOp) (k : IntKind) (a : Int) (v : Value) :
    Calm (binopVal ctx op k a v) := by unfold binopVal; calm
theorem calm_cmpVal (op : DataModel.CmpOp) (k : IntKind) (a : Int) (v : Value) :
    Calm (cmpVal op k a v) := by unfold cmpVal; calm
theorem calm_ptrCmpVal (op : DataModel.CmpOp) (p : Pointer) (v : Value) :
    Calm (ptrCmpVal op p v) := by unfold ptrCmpVal; calm
theorem calm_ptrAddVal (elem : CType) (p : Pointer) (v : Value) :
    Calm (ptrAddVal ctx elem p v) := by unfold ptrAddVal; calm
theorem calm_ptrDiffVal (elem : CType) (p : Pointer) (v : Value) :
    Calm (ptrDiffVal ctx elem p v) := by unfold ptrDiffVal; calm
theorem calm_assignVal (t : CType) (p : Pointer) (v : Value) : Calm (assignVal ctx t p v) := by
  unfold assignVal; calm
theorem calm_loadInt (k : IntKind) (p : Pointer) : Calm (loadInt ctx k p) := by
  unfold loadInt; calm
theorem calm_loadPtr (elem : CType) (p : Pointer) : Calm (loadPtr ctx elem p) := by
  unfold loadPtr; calm
theorem calm_assignOpVal (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
    (p : Pointer) (old v : Value) : Calm (assignOpVal ctx lk op ck post p old v) := by
  unfold assignOpVal; calm
theorem calm_ptrAssignAddVal (elem : CType) (post : Bool) (p old : Pointer) (v : Value) :
    Calm (ptrAssignAddVal ctx elem post p old v) := by unfold ptrAssignAddVal; calm
theorem calm_retCheck (t : CType) (v : Value) : Calm (retCheck t v) := by
  unfold retCheck; calm
theorem calm_volatileLoad (k : IntKind) (p : Pointer) : Calm (volatileLoad ctx k p) := by
  unfold volatileLoad; calm
theorem calm_volatileStore (k : IntKind) (p : Pointer) (v : Value) :
    Calm (volatileStore ctx k p v) := by unfold volatileStore; calm
theorem calm_volatileRead (t : CType) (p : Pointer) : Calm (volatileRead ctx t p) := by
  unfold volatileRead; split
  · exact calm_volatileLoad ctx _ _
  · unfold volatilePtrLoad; calm
  · calm
theorem calm_volatileWrite (t : CType) (p : Pointer) (v : Value) :
    Calm (volatileWrite ctx t p v) := by
  unfold volatileWrite; split
  · exact calm_volatileStore ctx _ _ _
  · unfold volatilePtrStore; calm
  · calm
theorem calm_switchTarget (dm : DataModel) (body : Stmt) (v : Value) :
    Calm (switchTarget dm body v) := by unfold switchTarget; calm

macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_lookupVar _ _ _)
macro_rules | `(tactic| calm_step) => `(tactic| with_reducible exact calm_retCheck _ _)

theorem calm_uninitVar (env : Env) (x : Ident) (t : CType) : Calm (uninitVar ctx env x t) := by
  unfold uninitVar uninitAt; calm

end

/-! ## Room for objects and frames -/

/-- `m'` is a memory `m` comes back to once what was taken since has been
given back: every live object was there in `m`, live, at the same place
(the lifetimes of the objects of blocks and calls nest, §6.2.4p6), and
the frames are those of `m`. -/
structure Back (m m' : Mem) : Prop where
  live : ∀ (j : Nat) (s : C.Slot), m'.slots[j]? = some s → s.live = true → m.slots[j]? = some s
  frames : m'.frames = m.frames
  place : m'.place = m.place
  floor : m'.floor = m.floor
  limit : m'.limit = m.limit

theorem Back.refl (m : Mem) : Back m m := ⟨fun _ _ h _ => h, rfl, rfl, rfl, rfl⟩

theorem Back.trans {m1 m2 m3 : Mem} (h1 : Back m1 m2) (h2 : Back m2 m3) : Back m1 m3 :=
  ⟨fun j s h hl => h1.live j s (h2.live j s h hl) hl, h2.2.trans h1.2, h2.3.trans h1.3,
    h2.4.trans h1.4, h2.5.trans h1.5⟩

theorem Keeps.back {m m' : Mem} (h : Keeps m m') : Back m m' :=
  ⟨fun j s hs _ => by rw [← h.slots]; exact hs, h.2, h.3, h.4, h.5⟩

/-- With fewer live objects the stack pointer of the oracle is not lower
(`Placement.sp`). -/
theorem sp_mono {top : Nat} {S S' : List C.Slot}
    (h : ∀ (j : Nat) (s : C.Slot), S'[j]? = some s → s.live = true → S[j]? = some s) :
    Placement.sp top S ≤ Placement.sp top S' := by
  rw [sp_def, sp_def]
  rcases low_cases S' (top / 16 * 16) with e | ⟨s, hs, hl, e⟩
  · rw [e]; exact low_le_init _ _
  · rw [e]
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
    exact low_le S _ (List.mem_of_getElem? (h j s hj hl)) hl

/-- The memory `m` has room for `r.1` more bytes of objects below the
stack pointer of the oracle `Placement.stack top`, down to the floor of
the platform's memory and the first page (`Mem.fits`), and for `r.2` more
bytes of frames, up to `R`: the limits of the implementation
(§5.2.4.1). -/
structure Room (top R : Nat) (m : Mem) (r : Nat × Nat) : Prop where
  place : ∃ code, m.place = Placement.stack top code
  limit : top ≤ m.limit
  sp : max 4096 m.floor + r.1 ≤ Placement.sp top m.slots
  frames : m.frames + r.2 ≤ R

theorem Room.back {top R : Nat} {m m' : Mem} {r : Nat × Nat} (h : Room top R m r)
    (hb : Back m m') : Room top R m' r :=
  ⟨by rw [hb.place]; exact h.place, by rw [hb.limit]; exact h.limit,
    by rw [hb.floor]; exact Nat.le_trans h.sp (sp_mono hb.live),
    by rw [hb.frames]; exact h.frames⟩

theorem Room.mono {top R : Nat} {m : Mem} {r r' : Nat × Nat} (h : Room top R m r)
    (h1 : r'.1 ≤ r.1) (h2 : r'.2 ≤ r.2) : Room top R m r' :=
  ⟨h.place, h.limit, by have := h.sp; omega, by have := h.frames; omega⟩

/-- What an object of `s` bytes takes at most below the stack pointer
(§6.2.4p6): the oracle leaves a byte free above it and rounds its address
down to a multiple of 16 (`Placement.stack`). -/
def objCost (s : Nat) : Nat := max s 1 + 16

/-- With room for it, the stack oracle's place for an object fits
(§6.2.4p6). -/
theorem alloc_room {top R : Nat} {m : Mem} {r : Nat × Nat} {s al : Nat} (h : Room top R m r)
    (hc : objCost s ≤ r.1) (hal : 16 % max al 1 = 0) (init : List MemByte) :
    ∃ a : Allocation,
      m.alloc .object s al false init = some ({ m with allocs := m.allocs ++ [a] }, m.allocs.length) ∧
      Room top R { m with allocs := m.allocs ++ [a] } (r.1 - objCost s, r.2) := by
  have hsp := h.sp
  have htop : Placement.sp top m.slots ≤ top / 16 * 16 := by rw [sp_def]; exact low_le_init _ _
  have hlim := h.limit
  have hlive : ∀ a ∈ m.slots, a.live = true → Placement.sp top m.slots ≤ a.base :=
    fun a ha hl => by rw [sp_def]; exact low_le _ _ ha hl
  unfold objCost at hc ⊢
  generalize hP : Placement.sp top m.slots = P at hsp htop hlive
  have hfit : m.fits ((P - max s 1 - 1) / 16 * 16) (max s 1) (max al 1) = true := by
    unfold Mem.fits
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun a ha => ?_⟩
    · exact Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal) (Nat.dvd_mul_left _ _))
    · omega
    · omega
    · cases hl : a.live with
      | false => exact .inl (.inl rfl)
      | true => have := hlive a ha hl; exact .inl (.inr (by omega))
  refine ⟨{ kind := .object, base := (P - max s 1 - 1) / 16 * 16, size := max s 1, live := true,
            readOnly := false, exposed := false,
            bytes := (init ++ List.replicate (max s 1) MemByte.uninit).take (max s 1) }, ?_, ?_⟩
  · obtain ⟨code, hp⟩ := h.place
    unfold Mem.alloc
    simp only [hp, Placement.stack, hP, hfit, ↓reduceIte]
  · refine ⟨h.place, hlim, ?_, h.frames⟩
    have e : ∀ a : Allocation, Placement.sp top (Mem.slots { m with allocs := m.allocs ++ [a] }) =
        lowStep P a.slot := by
      intro a
      rw [← hP, sp_def, sp_def]
      simp [Mem.slots, List.foldl_append]
    rw [e]
    simp only [lowStep, Allocation.slot, ↓reduceIte]
    omega

/-- What the objects of a list of declarations take at most below the
stack pointer (`objCost`), if each has a size and an alignment that
divides 16 (§6.2.8p2), the alignment the oracle gives. -/
def declCost (dm : DataModel) (tenv : TypeEnv) : List (Ident × CType) → Option Nat
  | [] => some 0
  | d :: ds =>
    match sizeAlign dm tenv d.2, declCost dm tenv ds with
    | some (s, a), some c => if 16 % max a 1 = 0 then some (c + objCost s) else none
    | _, _ => none

/-- `m'` is `m` with more objects, those of `ids` among them, and nothing
else changed. -/
structure Grown (m m' : Mem) (ids : List AllocId) : Prop where
  slots : ∃ new, m'.slots = m.slots ++ new
  ids : ∀ j, m.slots.length ≤ j → j < m'.slots.length → j ∈ ids
  frames : m'.frames = m.frames
  place : m'.place = m.place
  floor : m'.floor = m.floor
  limit : m'.limit = m.limit

/-- The result of allocating objects that cost `c` with room for them:
they are there, and the room is less by `c`; or the action failed, but
not for want of memory. -/
def AllocAt (top R : Nat) (m : Mem) (r : Nat × Nat) (c : Nat) (ids0 : List AllocId)
    (res : Except Fault ((Env × List AllocId) × Mem)) : Prop :=
  match res with
  | .ok (q, m') => Room top R m' (r.1 - c, r.2) ∧ Grown m m' q.2 ∧ ∀ j ∈ ids0, j ∈ q.2
  | .error e => e ≠ .outOfMemory

theorem allocAt_step {top R : Nat} {m : Mem} {r : Nat × Nat} {c' s : Nat} {ids0 : List AllocId}
    {al : Allocation} {res : Except Fault ((Env × List AllocId) × Mem)} (hle : c' + objCost s ≤ r.1)
    (h : AllocAt top R { m with allocs := m.allocs ++ [al] } (r.1 - objCost s, r.2) c'
      (m.allocs.length :: ids0) res) : AllocAt top R m r (c' + objCost s) ids0 res := by
  cases res with
  | error e => exact h
  | ok q =>
    obtain ⟨q, m'⟩ := q
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1.mono (by dsimp only; omega) (Nat.le_refl _), ⟨?_, ?_, h2.frames, h2.place,
      h2.floor, h2.limit⟩, fun j hj => h3 j (List.mem_cons_of_mem _ hj)⟩
    · obtain ⟨new, hn⟩ := h2.slots
      refine ⟨al.slot :: new, ?_⟩
      rw [hn]
      simp [Mem.slots]
    · intro j hj1 hj2
      by_cases e : j = m.allocs.length
      · subst e; exact h3 _ List.mem_cons_self
      · refine h2.ids j ?_ hj2
        simp only [Mem.slots, List.length_map, List.length_append, List.length_cons,
          List.length_nil] at hj1 ⊢
        omega

theorem roomFold {dm : DataModel} {tenv : TypeEnv} {top R : Nat}
    (f : Env × List AllocId → Ident × CType → Act (Env × List AllocId))
    (hf : ∀ env ids x t m s a, sizeAlign dm tenv t = some (s, a) → f (env, ids) (x, t) m =
      (allocObject s a (freshBytes t s) >>= fun r =>
        pure ((x, ⟨.alloc r.1, r.2⟩) :: env, r.1 :: ids)) m) :
    ∀ (decls : List (Ident × CType)) (env : Env) (ids0 : List AllocId) (m : Mem)
      (r : Nat × Nat) (c : Nat), Room top R m r → declCost dm tenv decls = some c → c ≤ r.1 →
      AllocAt top R m r c ids0 (decls.foldlM f (env, ids0) m)
  | [], env, ids0, m, r, c, hr, hc, _ => by
    cases hc
    exact ⟨hr.mono (Nat.le_refl _) (Nat.le_refl _), ⟨⟨[], by simp⟩, fun j h1 h2 => by omega,
      rfl, rfl, rfl, rfl⟩, fun j hj => hj⟩
  | (x, t) :: ds, env, ids0, m, r, c, hr, hc, hle => by
    simp only [declCost] at hc
    split at hc
    · rename_i s a c' hS hD
      split at hc
      · rename_i hal
        cases hc
        obtain ⟨al, halloc, hr1⟩ := alloc_room (s := s) hr (by omega) hal (freshBytes t s)
        rw [List.foldlM_cons, Act_bind_apply, hf _ _ _ _ _ _ _ hS, Act_bind_apply, allocObject_eq,
          halloc]
        exact allocAt_step hle (roomFold f hf ds _ _ _ _ c' hr1 hD (by dsimp only; omega))
      · cases hc
    · cases hc

section

variable {B : Type} (ctx : Ctx B)

/-- The objects of a block or the parameters of a call, with room for
them (§6.2.4p6). -/
theorem allocObjects_room {top R : Nat} {m : Mem} {r : Nat × Nat} {c : Nat}
    {decls : List (Ident × CType)} (env : Env) (hr : Room top R m r)
    (hc : declCost ctx.dm ctx.tenv decls = some c) (hle : c ≤ r.1) :
    AllocAt top R m r c [] (allocObjects ctx env decls m) := by
  unfold allocObjects
  refine roomFold (dm := ctx.dm) (tenv := ctx.tenv) _ (fun env ids x t m s a h => ?_) decls env []
    m r c hr hc hle
  show (sizeAlignOf ctx t >>= _) m = _
  unfold sizeAlignOf
  rw [h]
  rfl

end

/-! ## The end of lifetimes -/

theorem kill_slots (m : Mem) (x : AllocId) (i : Nat) :
    (m.kill x).slots[i]? =
      (m.slots[i]?).map fun s => if i = x then { s with live := false } else s := by
  simp only [Mem.kill, Mem.slots, List.getElem?_map, List.getElem?_modify]
  cases m.allocs[i]? with
  | none => rfl
  | some s =>
    by_cases h1 : x = i
    · subst h1; simp [Allocation.slot]
    · simp [h1, Ne.symm h1]

theorem kills_slots (ids : List AllocId) (m : Mem) (i : Nat) :
    (ids.foldl Mem.kill m).slots[i]? =
      (m.slots[i]?).map fun s => if i ∈ ids then { s with live := false } else s := by
  induction ids generalizing m with
  | nil => simp
  | cons x ids ih =>
    rw [List.foldl_cons, ih, kill_slots]
    cases m.slots[i]? with
    | none => rfl
    | some s =>
      simp only [Option.map_some, List.mem_cons]
      by_cases h1 : i = x
      · subst h1; simp
      · by_cases h2 : i ∈ ids <;> simp [h1, h2]

theorem kills_fields (ids : List AllocId) (m : Mem) :
    (ids.foldl Mem.kill m).frames = m.frames ∧ (ids.foldl Mem.kill m).place = m.place ∧
      (ids.foldl Mem.kill m).floor = m.floor ∧ (ids.foldl Mem.kill m).limit = m.limit := by
  induction ids generalizing m with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x ids ih => exact ih (m.kill x)

/-- Objects are allocated, a computation gives back what it took, and
the lifetime of the objects ends: every live object was live at the
start. -/
theorem live_around {m m1 m2 : Mem} {ids : List AllocId}
    (hs : ∃ new, m1.slots = m.slots ++ new)
    (hids : ∀ j, m.slots.length ≤ j → j < m1.slots.length → j ∈ ids)
    (hb : ∀ (j : Nat) (s : C.Slot), m2.slots[j]? = some s → s.live = true → m1.slots[j]? = some s) :
    ∀ (j : Nat) (s : C.Slot), (ids.foldl Mem.kill m2).slots[j]? = some s → s.live = true →
      m.slots[j]? = some s := by
  intro j s hj hl
  rw [kills_slots] at hj
  cases h2 : m2.slots[j]? with
  | none => rw [h2] at hj; cases hj
  | some s2 =>
    rw [h2] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    by_cases hi : j ∈ ids
    · simp only [hi, ↓reduceIte] at hj
      subst hj
      cases hl
    · simp only [hi, ↓reduceIte] at hj
      subst hj
      have h1 := hb j s2 h2 hl
      have hlt : j < m1.slots.length := (List.getElem?_eq_some_iff.1 h1).1
      have hlt' : j < m.slots.length := by
        by_cases h : m.slots.length ≤ j
        · exact absurd (hids j h hlt) hi
        · omega
      obtain ⟨new, hn⟩ := hs
      rw [hn, List.getElem?_append_left hlt'] at h1
      exact h1

/-! ## Calls -/

section

variable {B : Type} (ctx : Ctx B)

/-- Objects are allocated, then a calm action runs. -/
theorem allocAt_then {top R : Nat} {m : Mem} {r : Nat × Nat} {c : Nat}
    {x : Act (Env × List AllocId)} {L : Env × List AllocId → Act PUnit}
    (h : AllocAt top R m r c [] (x m)) (hL : ∀ q, Calm (L q)) :
    AllocAt top R m r c [] ((x >>= fun q => L q >>= fun _ => pure (q.1, q.2)) m) := by
  rw [Act_bind_apply]
  cases hx : x m with
  | error e => rw [hx] at h; exact h
  | ok q =>
    obtain ⟨q, m1⟩ := q
    rw [hx] at h
    obtain ⟨hr1, hg1, h0⟩ := h
    show AllocAt top R m r c [] ((L q >>= fun _ => pure (q.1, q.2)) m1)
    rw [Act_bind_apply]
    have h2 := (hL q).run m1
    cases hl : L q m1 with
    | error e => rw [hl] at h2; exact h2
    | ok u =>
      rw [hl] at h2
      exact ⟨hr1.back h2.back, ⟨by rw [h2.slots]; exact hg1.slots,
        by rw [h2.slots]; exact hg1.ids, h2.frames.trans hg1.frames, h2.place.trans hg1.place,
        h2.floor.trans hg1.floor, h2.limit.trans hg1.limit⟩, h0⟩

/-- The parameters of a call, with room for them (§6.9.1p10). -/
theorem bindParams_room {top R : Nat} {m : Mem} {r : Nat × Nat} {c : Nat} (fty fdty : CType)
    {params : List (Ident × CType)} (args : List Value) (hr : Room top R m r)
    (hc : declCost ctx.dm ctx.tenv params = some c) (hle : c ≤ r.1) :
    AllocAt top R m r c [] (bindParams ctx fty fdty params args m) := by
  unfold bindParams
  by_cases hmis : (!callable fdty fty ∨ params.length != args.length)
  · simp only [hmis]
    exact show Fault.ub UB.callMismatch ≠ .outOfMemory from fun h => by cases h
  · simp only [hmis, ↓reduceIte]
    exact allocAt_then (allocObjects_room ctx [] hr hc hle)
      (fun q => calm_forIn _ _ (fun a b => by calm))

theorem pushFrame_eq {fd : Fun B} {m : Mem}
    (h : m.frames + ctx.platform.frame fd.name ≤ ctx.platform.frameRoom) :
    pushFrame ctx fd m = .ok ((), { m with frames := m.frames + ctx.platform.frame fd.name }) := by
  unfold pushFrame
  rw [bind_eq (show (get : Act Mem) m = .ok (m, m) from rfl)]
  simp only [show ¬ ctx.platform.frameRoom < m.frames + ctx.platform.frame fd.name by omega,
    ↓reduceIte]
  rfl

/-- The function a pointer designates is the one the context has for its
allocation, and with room for its frame the call takes it
(§6.5.2.2p1). -/
theorem lookupFun_room {top : Nat} {m : Mem} {r : Nat × Nat} {p : Pointer} {id : AllocId}
    {fd : Fun B} (hr : Room top ctx.platform.frameRoom m r) (hp : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (hfr : ctx.platform.frame fd.name ≤ r.2) :
    lookupFun ctx p m = .ok (fd, { m with frames := m.frames + ctx.platform.frame fd.name }) ∨
      ∃ u, lookupFun ctx p m = .error (.ub u) := by
  unfold lookupFun
  simp only [hp]
  rw [bind_eq (show (get : Act Mem) m = .ok (m, m) from rfl)]
  simp only [hf]
  cases ha : m.allocs[id]? with
  | none => exact .inr ⟨_, rfl⟩
  | some a =>
    by_cases hb : (a.base == p.addr) = true
    · simp only [hb, ↓reduceIte]
      left
      rw [bind_eq (pushFrame_eq ctx (by have := hr.frames; omega))]
      rfl
    · simp only [hb]
      exact .inr ⟨_, rfl⟩

/-- Entering a function with room for its frame and its parameters
(§6.5.2.2p4): the frame is taken and the parameters are allocated, or the
call fails, but not for want of memory. -/
theorem enterFun_room {top : Nat} {m : Mem} {r : Nat × Nat} {p : Pointer} {id : AllocId}
    {fd : Fun B} {c : Nat} (fty : CType) (args : List Value)
    (hr : Room top ctx.platform.frameRoom m r) (hp : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (hc : declCost ctx.dm ctx.tenv fd.params = some c)
    (hle : c ≤ r.1) (hfr : ctx.platform.frame fd.name ≤ r.2) :
    match enterFun ctx fty (.ptr p) args m with
    | .ok (q, m1) => q.1 = fd ∧
        Room top ctx.platform.frameRoom m1 (r.1 - c, r.2 - ctx.platform.frame fd.name) ∧
        Grown { m with frames := m.frames + ctx.platform.frame fd.name } m1 q.2.2
    | .error e => e ≠ .outOfMemory := by
  unfold enterFun
  rw [bind_eq (show asPtr (.ptr p) m = .ok (p, m) from rfl)]
  rcases lookupFun_room ctx hr hp hf hfr with h | ⟨u, h⟩
  · rw [bind_eq h, Act_bind_apply]
    have hr0 : Room top ctx.platform.frameRoom
        { m with frames := m.frames + ctx.platform.frame fd.name }
        (r.1, r.2 - ctx.platform.frame fd.name) :=
      ⟨hr.place, hr.limit, hr.sp, by have := hr.frames; show m.frames + _ + _ ≤ _; omega⟩
    have hb := bindParams_room ctx fty fd.type args hr0 hc hle
    cases hx : bindParams ctx fty fd.type fd.params args _ with
    | error e => rw [hx] at hb; exact hb
    | ok q =>
      obtain ⟨q, m1⟩ := q
      rw [hx] at hb
      exact ⟨rfl, hb.1, hb.2.1⟩
  · rw [Act_bind_apply, h]
    exact show Fault.ub u ≠ .outOfMemory from fun h => by cases h

/-- Leaving a function: its frame is given back and the lifetime of its
parameters ends (`leaveMem`), or the return fails, but not for want of
memory. -/
theorem leaveFun_room (fd : Fun B) (ids : List AllocId) (out : Outcome) (m : Mem) :
    CalmAt (leaveMem ctx fd ids m) (leaveFun ctx fd ids out m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq (ctx := ctx) fd m), bind_eq (killAll_eq ids _)]
  exact Calm.run (by calm) _

end

/-! ## Computations with room -/

theorem toStop_ne {f : Fault} (h : f ≠ .outOfMemory) : f.toStop ≠ .outOfMemory := by
  cases f with
  | outOfMemory => exact absurd rfl h
  | ub u => exact fun h => by cases h
  | stuck msg => exact fun h => by cases h

/-- The result of a computation that gave back what it took (`Back`), or
stopped, but not for want of memory. -/
def Tame {α : Type} (m : Mem) (res : Except Stop (α × Mem)) : Prop :=
  match res with
  | .ok (_, m') => Back m m'
  | .error e => e ≠ .outOfMemory

/-- The computation `x` is content with the room `r`: started in a memory
with that much room, it does not run out of memory, and it gives back
what it takes. -/
def Fine {α : Type} (top R : Nat) (r : Nat × Nat) (x : M α) : Prop :=
  ∀ m, Room top R m r → Tame m (x m)

section

variable {α β : Type} {top R : Nat} {r : Nat × Nat}

theorem Fine.bindP {x : M α} {f : α → M β} {P : α → Prop} (hx : Fine top R r x)
    (hp : ∀ m a m', x m = .ok (a, m') → P a) (hf : ∀ a, P a → Fine top R r (f a)) :
    Fine top R r (x >>= f) := by
  intro m hm
  rw [M_bind_apply]
  have h1 := hx m hm
  cases hxm : x m with
  | error e => rw [hxm] at h1; exact h1
  | ok q =>
    obtain ⟨a, m1⟩ := q
    rw [hxm] at h1
    have h2 := hf a (hp m a m1 hxm) m1 (hm.back h1)
    show Tame m (f a m1)
    cases hfm : f a m1 with
    | error e => rw [hfm] at h2; exact h2
    | ok q' => rw [hfm] at h2; exact Back.trans h1 h2

theorem Fine.bind {x : M α} {f : α → M β} (hx : Fine top R r x) (hf : ∀ a, Fine top R r (f a)) :
    Fine top R r (x >>= f) :=
  hx.bindP (P := fun _ => True) (fun _ _ _ _ => trivial) (fun a _ => hf a)

theorem Fine.pure (a : α) : Fine top R r (pure a : M α) := fun m _ => Back.refl m

theorem Fine.act {x : Act α} (h : Calm x) : Fine top R r (act x) := by
  intro m _
  unfold C.act
  have := h.run m
  cases hx : x m with
  | error e => rw [hx] at this; exact toStop_ne this
  | ok q => rw [hx] at this; exact this.back

theorem Fine.fuel : Fine top R r (throw Stop.outOfFuel : M α) :=
  fun _ _ => show Stop.outOfFuel ≠ .outOfMemory from fun h => by cases h

end

/-! ## What a computation takes -/

/-- What two computations take that run one after the other (§5.1.2.3p3,
§6.5.2.2p10): the more of each, of objects and of frames. -/
def both (x y : Option (Nat × Nat)) : Option (Nat × Nat) :=
  match x, y with
  | some a, some b => some (max a.1 b.1, max a.2 b.2)
  | _, _ => none

/-- The need `x` is known and within the room `r`. -/
def Within (r : Nat × Nat) (x : Option (Nat × Nat)) : Prop :=
  ∃ n, x = some n ∧ n.1 ≤ r.1 ∧ n.2 ≤ r.2

theorem within_both {r : Nat × Nat} {x y : Option (Nat × Nat)} :
    Within r (both x y) ↔ Within r x ∧ Within r y := by
  constructor
  · rintro ⟨n, hn, h1, h2⟩
    cases x with
    | none => cases hn
    | some a =>
      cases y with
      | none => cases hn
      | some b =>
        cases hn
        dsimp only at h1 h2
        exact ⟨⟨a, rfl, by omega, by omega⟩, ⟨b, rfl, by omega, by omega⟩⟩
  · rintro ⟨⟨a, rfl, h1, h2⟩, ⟨b, rfl, h3, h4⟩⟩
    exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩

theorem within_zero (r : Nat × Nat) : Within r (some (0, 0)) :=
  ⟨_, rfl, Nat.zero_le _, Nat.zero_le _⟩

theorem not_within_none {r : Nat × Nat} : ¬ Within r none := fun ⟨_, h, _⟩ => by cases h

mutual

/-- What the evaluation of an expression takes at most: what the
functions it calls take (`cal`), the most of them, as one call returns
before the next (§6.5.2.2p10). A call through an expression other than
the name of a function has no bound. -/
def needRv (cal : Ident → Option (Nat × Nat)) : Expr → Option (Nat × Nat)
  | .intConst _ _ | .nullPtr _ | .var _ | .funcAddr _ => some (0, 0)
  | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e
  | .cast _ _ e | .vload _ e => needRv cal e
  | .binop _ _ e1 e2 | .cmp _ _ e1 e2 | .ptrCmp _ e1 e2 | .ptrAdd _ e1 e2 | .ptrDiff _ e1 e2
  | .logAnd e1 e2 | .logOr e1 e2 | .assign _ e1 e2 | .assignOp _ _ _ _ e1 e2
  | .ptrAssignAdd _ _ e1 e2 | .vstore _ e1 e2 | .comma e1 e2 =>
    both (needRv cal e1) (needRv cal e2)
  | .cond c e1 e2 => both (needRv cal c) (both (needRv cal e1) (needRv cal e2))
  | .call _ f args =>
    match f with
    | .funcAddr g => both (needArgs cal args) (cal g)
    | _ => none

/-- What the evaluation of the arguments of a call takes at most
(§6.5.2.2p10). -/
def needArgs (cal : Ident → Option (Nat × Nat)) : List Expr → Option (Nat × Nat)
  | [] => some (0, 0)
  | e :: es => both (needRv cal e) (needArgs cal es)

end

/-- What an optional expression takes at most: the condition or the step
of a `for` statement (§6.8.5.3), the expression of a `return`
(§6.8.6.4). -/
def needO (cal : Ident → Option (Nat × Nat)) : Option Expr → Option (Nat × Nat)
  | none => some (0, 0)
  | some e => needRv cal e

/-- A need with `c` more bytes of objects: those of a block around the
computation (§6.2.4p6). -/
def addObj (c : Option Nat) (x : Option (Nat × Nat)) : Option (Nat × Nat) :=
  match c, x with
  | some c, some n => some (n.1 + c, n.2)
  | _, _ => none

theorem within_addObj {r : Nat × Nat} {c : Option Nat} {x : Option (Nat × Nat)}
    (h : Within r (addObj c x)) : ∃ c', c = some c' ∧ c' ≤ r.1 ∧ Within (r.1 - c', r.2) x := by
  obtain ⟨n, hn, h1, h2⟩ := h
  cases c with
  | none => cases hn
  | some c' =>
    cases x with
    | none => cases hn
    | some a =>
      cases hn
      dsimp only at h1 h2
      exact ⟨c', rfl, by omega, a, rfl, by dsimp only; omega, h2⟩

/-- What the execution of a statement takes at most: a block takes its
objects for as long as its body runs (§6.2.4p6), and the parts of a
statement run one after the other. -/
def needS (dm : DataModel) (tenv : TypeEnv) (cal : Ident → Option (Nat × Nat)) :
    Stmt → Option (Nat × Nat)
  | .skip | .break | .continue | .goto _ | .uninit _ _ => some (0, 0)
  | .expr e => needRv cal e
  | .return e => needO cal e
  | .seq s1 s2 => both (needS dm tenv cal s1) (needS dm tenv cal s2)
  | .ite c s1 s2 => both (needRv cal c) (both (needS dm tenv cal s1) (needS dm tenv cal s2))
  | .while c b | .doWhile b c | .switch _ c b => both (needRv cal c) (needS dm tenv cal b)
  | .for c st b => both (needO cal c) (both (needO cal st) (needS dm tenv cal b))
  | .block decls b => addObj (declCost dm tenv decls) (needS dm tenv cal b)
  | .labeled _ s => needS dm tenv cal s

/-- What a call of a function takes at most: its parameters
(§6.9.1p10), its frame (`Platform.frame`), and what its body takes. -/
def needFun (dm : DataModel) (tenv : TypeEnv) (frame : Ident → Nat)
    (cal : Ident → Option (Nat × Nat)) (fd : FunDef) : Option (Nat × Nat) :=
  match declCost dm tenv fd.params, needS dm tenv cal fd.body with
  | some c, some n => some (n.1 + c, n.2 + frame fd.name)
  | _, _ => none

theorem within_needFun {dm : DataModel} {tenv : TypeEnv} {frame : Ident → Nat}
    {cal : Ident → Option (Nat × Nat)} {fd : FunDef} {r : Nat × Nat}
    (h : Within r (needFun dm tenv frame cal fd)) :
    ∃ c, declCost dm tenv fd.params = some c ∧ c ≤ r.1 ∧ frame fd.name ≤ r.2 ∧
      Within (r.1 - c, r.2 - frame fd.name) (needS dm tenv cal fd.body) := by
  obtain ⟨n, hn, h1, h2⟩ := h
  unfold needFun at hn
  split at hn
  · rename_i c a hc ha
    cases hn
    dsimp only at h1 h2
    exact ⟨c, hc, by omega, by omega, a, ha, by dsimp only; omega, by dsimp only; omega⟩
  · cases hn

/-- The needs of the functions after `k` rounds: in each round a function
gets its need if the functions it calls had theirs in the round before.
A function that calls no other has its need after the first round, and a
function on a cycle of calls (§6.5.2.2p11) never gets one. -/
def needTab (dm : DataModel) (tenv : TypeEnv) (frame : Ident → Nat) (funs : List FunDef) :
    Nat → List (Ident × Option (Nat × Nat))
  | 0 => []
  | k + 1 =>
    let tab := needTab dm tenv frame funs k
    funs.map fun fd => (fd.name, needFun dm tenv frame (fun g => (tab.lookup g).join) fd)

/-- The need of the function `g` after `k` rounds (`needTab`). -/
def needOf (dm : DataModel) (tenv : TypeEnv) (frame : Ident → Nat) (funs : List FunDef)
    (k : Nat) (g : Ident) : Option (Nat × Nat) :=
  ((needTab dm tenv frame funs k).lookup g).join

theorem lookup_map_name {β : Type} (F : FunDef → β) (funs : List FunDef) (g : Ident) :
    (funs.map fun fd => (fd.name, F fd)).lookup g =
      (funs.find? (fun fd => fd.name == g)).map F := by
  induction funs with
  | nil => rfl
  | cons fd fs ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons]
    rw [show (g == fd.name) = (fd.name == g) from BEq.comm]
    cases fd.name == g
    · simpa using ih
    · rfl

theorem needOf_succ (dm : DataModel) (tenv : TypeEnv) (frame : Ident → Nat) (funs : List FunDef)
    (k : Nat) (g : Ident) :
    needOf dm tenv frame funs (k + 1) g =
      (funs.find? (fun fd => fd.name == g)).bind
        (needFun dm tenv frame (needOf dm tenv frame funs k)) := by
  show ((funs.map fun fd => (fd.name,
    needFun dm tenv frame (needOf dm tenv frame funs k) fd)).lookup g).join = _
  rw [lookup_map_name]
  cases funs.find? (fun fd => fd.name == g) <;> rfl

/-! ## The interpreter -/

section

variable (ctx : Ctx Stmt) (funs : List FunDef) (top : Nat)

/-- The need of a function of the program after `k` rounds, with the
frames of the platform. -/
abbrev cal (k : Nat) : Ident → Option (Nat × Nat) :=
  needOf ctx.dm ctx.tenv ctx.platform.frame funs k

/-- The context has each function of the program at the allocation its
name designates (§6.3.2.1p4). -/
def FunTable : Prop :=
  ∀ g fd, funs.find? (fun fd => fd.name == g) = some fd →
    ∃ p id, ctx.funPtrs.lookup g = some p ∧ p.prov = .alloc id ∧ ctx.funcs.lookup id = some fd

/-- Every evaluation function at one fuel is content with the room for
what `needRv`, `needArgs`, `needOf` and `needS` say it takes, after any
number of rounds. -/
structure FineAll (fuel : Nat) : Prop where
  rv : ∀ k env e r, Within r (needRv (cal ctx funs k) e) →
    Fine top ctx.platform.frameRoom r (evalRv ctx env fuel e)
  lv : ∀ k env e r, Within r (needRv (cal ctx funs k) e) →
    Fine top ctx.platform.frameRoom r (evalLv ctx env fuel e)
  args : ∀ k env es r, Within r (needArgs (cal ctx funs k) es) →
    Fine top ctx.platform.frameRoom r (evalArgs ctx env fuel es)
  call : ∀ k g p fty vs r, ctx.funPtrs.lookup g = some p → Within r (cal ctx funs k g) →
    Fine top ctx.platform.frameRoom r (callFun ctx fuel fty (.ptr p) vs)
  stmt : ∀ k env s tgt r, Within r (needS ctx.dm ctx.tenv (cal ctx funs k) s) →
    Fine top ctx.platform.frameRoom r (execStmt ctx env fuel s tgt)

variable {ctx funs top}

theorem fineAll_zero : FineAll ctx funs top 0 :=
  ⟨fun _ _ _ _ _ => Fine.fuel, fun _ _ _ _ _ => Fine.fuel, fun _ _ _ _ _ => Fine.fuel,
   fun _ _ _ _ _ _ _ _ => Fine.fuel, fun _ _ _ _ _ _ => Fine.fuel⟩

theorem evalRv_funcAddr_ok {env : Env} {fuel : Nat} {g : Ident} {m m' : Mem} {v : Value}
    (h : evalRv ctx env fuel (.funcAddr g) m = .ok (v, m')) :
    ∃ p, v = .ptr p ∧ ctx.funPtrs.lookup g = some p := by
  cases fuel with
  | zero => cases h
  | succ n =>
    have h' : act (funcVal ctx g) m = .ok (v, m') := h
    unfold C.act funcVal at h'
    cases hl : ctx.funPtrs.lookup g with
    | none => rw [hl] at h'; cases h'
    | some p => rw [hl] at h'; cases h'; exact ⟨p, rfl, rfl⟩

theorem fine_lv {fuel : Nat} (ih : FineAll ctx funs top fuel) (k : Nat) (env : Env) (e : Expr)
    (r : Nat × Nat) (h : Within r (needRv (cal ctx funs k) e)) :
    Fine top ctx.platform.frameRoom r (evalLv ctx env (fuel + 1) e) := by
  cases e with
  | var x => exact Fine.act (calm_lookupVar ctx env x)
  | deref e =>
    simp only [needRv] at h
    exact (ih.rv k env e r h).bind fun v => Fine.act (calm_asPtr v)
  | member e ck tag f =>
    simp only [needRv] at h
    exact (ih.lv k env e r h).bind fun p => Fine.act (calm_memberPtr ctx p ck tag f)
  | _ => exact Fine.act (calm_stuck _)

theorem fine_rv {fuel : Nat} (ih : FineAll ctx funs top fuel) (k : Nat) (env : Env) (e : Expr)
    (r : Nat × Nat) (h : Within r (needRv (cal ctx funs k) e)) :
    Fine top ctx.platform.frameRoom r (evalRv ctx env (fuel + 1) e) := by
  cases e with
  | intConst k' v => exact Fine.act (calm_constVal ctx k' v)
  | nullPtr t => exact Fine.pure _
  | var x => exact Fine.act (calm_stuck _)
  | deref e => exact Fine.act (calm_stuck _)
  | member e ck tag f => exact Fine.act (calm_stuck _)
  | load t e =>
    simp only [needRv] at h
    exact (ih.lv k env e r h).bind fun p => Fine.act (calm_loadVal ctx t p)
  | addrOf e =>
    simp only [needRv] at h
    exact (ih.lv k env e r h).bind fun p => Fine.pure _
  | decay e =>
    simp only [needRv] at h
    exact (ih.lv k env e r h).bind fun p => Fine.pure _
  | funcAddr f => exact Fine.act (calm_funcVal ctx f)
  | unop op k' e =>
    simp only [needRv] at h
    exact (ih.rv k env e r h).bind fun v => Fine.act (calm_unopVal ctx op k' v)
  | lnot e =>
    simp only [needRv] at h
    exact (ih.rv k env e r h).bind fun v => Fine.act (calm_lnotVal v)
  | binop op k' e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun v1 => (Fine.act (calm_asIntOf k' v1)).bind fun a =>
      (ih.rv k env e2 r h.2).bind fun v2 => Fine.act (calm_binopVal ctx op k' a v2)
  | cmp op k' e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun v1 => (Fine.act (calm_asIntOf k' v1)).bind fun a =>
      (ih.rv k env e2 r h.2).bind fun v2 => Fine.act (calm_cmpVal op k' a v2)
  | ptrCmp op e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun v1 => (Fine.act (calm_asPtr v1)).bind fun a =>
      (ih.rv k env e2 r h.2).bind fun v2 => Fine.act (calm_ptrCmpVal op a v2)
  | ptrAdd elem e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun v1 => (Fine.act (calm_asPtr v1)).bind fun a =>
      (ih.rv k env e2 r h.2).bind fun v2 => Fine.act (calm_ptrAddVal ctx elem a v2)
  | ptrDiff elem e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun v1 => (Fine.act (calm_asPtr v1)).bind fun a =>
      (ih.rv k env e2 r h.2).bind fun v2 => Fine.act (calm_ptrDiffVal ctx elem a v2)
  | cast src dst e =>
    simp only [needRv] at h
    exact (ih.rv k env e r h).bind fun v => Fine.act (calm_castVal ctx dst v)
  | logAnd e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun v1 => (Fine.act (calm_truth v1)).bind fun b => by
      cases b
      · exact Fine.pure _
      · exact (ih.rv k env e2 r h.2).bind fun v2 => Fine.act (calm_truthVal v2)
  | logOr e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun v1 => (Fine.act (calm_truth v1)).bind fun b => by
      cases b
      · exact (ih.rv k env e2 r h.2).bind fun v2 => Fine.act (calm_truthVal v2)
      · exact Fine.pure _
  | cond c e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env c r h.1).bind fun v => (Fine.act (calm_truth v)).bind fun b =>
      ih.rv k env _ r (by cases b <;> first | exact h.2.1 | exact h.2.2)
  | assign t lhs rhs =>
    simp only [needRv, within_both] at h
    exact (ih.lv k env lhs r h.1).bind fun p => (ih.rv k env rhs r h.2).bind fun v =>
      Fine.act (calm_assignVal ctx t p v)
  | assignOp lk op ck post lhs rhs =>
    simp only [needRv, within_both] at h
    exact (ih.lv k env lhs r h.1).bind fun p => (ih.rv k env rhs r h.2).bind fun v =>
      (Fine.act (calm_loadVal ctx (.int lk) p)).bind fun old => Fine.act (calm_assignOpVal ctx lk op ck post p old v)
  | ptrAssignAdd elem post lhs n =>
    simp only [needRv, within_both] at h
    exact (ih.lv k env lhs r h.1).bind fun p =>
      (ih.rv k env n r h.2).bind fun v =>
      (Fine.act (calm_loadPtr ctx elem p)).bind fun old => Fine.act (calm_ptrAssignAddVal ctx elem post p old v)
  | vload k' e =>
    simp only [needRv] at h
    exact (ih.lv k env e r h).bind fun p => Fine.act (calm_volatileRead ctx k' p)
  | vstore k' lhs rhs =>
    simp only [needRv, within_both] at h
    exact (ih.lv k env lhs r h.1).bind fun p => (ih.rv k env rhs r h.2).bind fun v =>
      Fine.act (calm_volatileWrite ctx k' p v)
  | comma e1 e2 =>
    simp only [needRv, within_both] at h
    exact (ih.rv k env e1 r h.1).bind fun _ => ih.rv k env e2 r h.2
  | call fty f args =>
    cases f with
    | funcAddr g =>
      simp only [needRv, within_both] at h
      refine Fine.bindP (P := fun fv => ∃ p, fv = .ptr p ∧ ctx.funPtrs.lookup g = some p)
        (ih.rv k env (.funcAddr g) r (by simp only [needRv]; exact within_zero r))
        (fun m a m' hm => evalRv_funcAddr_ok hm) ?_
      rintro fv ⟨p, rfl, hp⟩
      exact (ih.args k env args r h.1).bind fun vs => ih.call k g p fty vs r hp h.2
    | _ => exact (not_within_none (by simpa only [needRv] using h)).elim

theorem fine_args {fuel : Nat} (ih : FineAll ctx funs top fuel) (k : Nat) (env : Env)
    (es : List Expr) (r : Nat × Nat) (h : Within r (needArgs (cal ctx funs k) es)) :
    Fine top ctx.platform.frameRoom r (evalArgs ctx env (fuel + 1) es) := by
  cases es with
  | nil => exact Fine.pure _
  | cons e es =>
    simp only [needArgs, within_both] at h
    exact (ih.rv k env e r h.1).bind fun v => (ih.args k env es r h.2).bind fun vs => Fine.pure _

/-- A call (§6.5.2.2): with room for what the function takes, its frame
and its parameters are there, its body is content with the rest, and on
return the frame and the parameters are given back. -/
theorem fine_call (htab : FunTable ctx funs) {fuel : Nat} (ih : FineAll ctx funs top fuel)
    (k : Nat) (g : Ident) (p : Pointer) (fty : CType) (vs : List Value) (r : Nat × Nat)
    (hp : ctx.funPtrs.lookup g = some p) (h : Within r (cal ctx funs k g)) :
    Fine top ctx.platform.frameRoom r (callFun ctx (fuel + 1) fty (.ptr p) vs) := by
  cases k with
  | zero => exact (not_within_none h).elim
  | succ k =>
    have h' : Within r ((funs.find? (fun fd => fd.name == g)).bind
        (needFun ctx.dm ctx.tenv ctx.platform.frame (cal ctx funs k))) := by
      rw [← needOf_succ]; exact h
    cases hfind : funs.find? (fun fd => fd.name == g) with
    | none => rw [hfind] at h'; exact (not_within_none h').elim
    | some fd =>
      rw [hfind] at h'
      obtain ⟨c, hc, hle, hfr, hbody⟩ := within_needFun h'
      obtain ⟨p', id, hp', hprov, hfuncs⟩ := htab g fd hfind
      rw [hp] at hp'
      cases hp'
      intro m hm
      show Tame m ((act (enterFun ctx fty (.ptr p) vs) >>= fun q =>
        execStmt ctx q.2.1 fuel q.1.body none >>= fun out =>
          act (leaveFun ctx q.1 q.2.2 out)) m)
      rw [act_bind_apply]
      have he := enterFun_room ctx fty vs hm hprov hfuncs hc hle hfr
      cases hx : enterFun ctx fty (.ptr p) vs m with
      | error e => rw [hx] at he; exact toStop_ne he
      | ok q =>
        obtain ⟨⟨fd', env, ids⟩, m1⟩ := q
        rw [hx] at he
        obtain ⟨hfd, hr1, hg1⟩ := he
        dsimp only at hfd hg1
        subst hfd
        show Tame m ((execStmt ctx env fuel fd'.body none >>= fun out =>
          act (leaveFun ctx fd' ids out)) m1)
        rw [M_bind_apply]
        have hs := ih.stmt k env fd'.body none _ hbody m1 hr1
        cases hb : execStmt ctx env fuel fd'.body none m1 with
        | error e => rw [hb] at hs; exact hs
        | ok q2 =>
          obtain ⟨out, m2⟩ := q2
          rw [hb] at hs
          show Tame m (act (leaveFun ctx fd' ids out) m2)
          unfold C.act
          have hl := leaveFun_room ctx fd' ids out m2
          cases hlv : leaveFun ctx fd' ids out m2 with
          | error e => rw [hlv] at hl; exact toStop_ne hl
          | ok q3 =>
            obtain ⟨v, m3⟩ := q3
            rw [hlv] at hl
            have hk := kills_fields ids { m2 with frames := m2.frames - ctx.platform.frame fd'.name }
            have hbk : Back m1 m2 := hs
            show Back m m3
            refine ⟨fun j s hj hlive => ?_, ?_, ?_, ?_, ?_⟩
            · rw [hl.slots] at hj
              exact live_around (m := m) (m1 := m1)
                (m2 := { m2 with frames := m2.frames - ctx.platform.frame fd'.name })
                hg1.slots hg1.ids hbk.live j s hj hlive
            · rw [hl.frames]
              refine hk.1.trans ?_
              show m2.frames - _ = m.frames
              rw [hbk.frames, hg1.frames]
              show m.frames + _ - _ = _
              omega
            · rw [hl.place]; exact hk.2.1.trans (hbk.place.trans hg1.place)
            · rw [hl.floor]; exact hk.2.2.1.trans (hbk.floor.trans hg1.floor)
            · rw [hl.limit]; exact hk.2.2.2.trans (hbk.limit.trans hg1.limit)

/-- A block (§6.8.2), entered at its start or by a jump to a label inside
it: with room for its objects and for what its body takes, the objects
are there, and their lifetime ends when the block is left (§6.2.4p6). -/
theorem fine_block {fuel : Nat} (ih : FineAll ctx funs top fuel) (k : Nat) (env : Env)
    (decls : List (Ident × CType)) (body : Stmt) (tgt : Option Label) (r : Nat × Nat)
    (h : Within r (needS ctx.dm ctx.tenv (cal ctx funs k) (.block decls body))) :
    Fine top ctx.platform.frameRoom r (do
      let q ← act (allocObjects ctx env decls)
      let o ← execStmt ctx q.1 fuel body tgt
      act (killAll q.2)
      pure o) := by
  simp only [needS] at h
  obtain ⟨c, hc, hle, hbody⟩ := within_addObj h
  intro m hm
  rw [act_bind_apply]
  have ha := allocObjects_room ctx env hm hc hle
  cases hx : allocObjects ctx env decls m with
  | error e => rw [hx] at ha; exact toStop_ne ha
  | ok q =>
    obtain ⟨⟨env1, ids⟩, m1⟩ := q
    rw [hx] at ha
    obtain ⟨hr1, hg1, -⟩ := ha
    show Tame m ((execStmt ctx env1 fuel body tgt >>= fun o =>
      act (killAll ids) >>= fun _ => pure o) m1)
    rw [M_bind_apply]
    have hs := ih.stmt k env1 body tgt _ hbody m1 hr1
    cases hb : execStmt ctx env1 fuel body tgt m1 with
    | error e => rw [hb] at hs; exact hs
    | ok q2 =>
      obtain ⟨o, m2⟩ := q2
      rw [hb] at hs
      show Tame m ((act (killAll ids) >>= fun _ => pure o) m2)
      rw [act_bind_apply, killAll_eq]
      have hk := kills_fields ids m2
      have hbk : Back m1 m2 := hs
      exact (⟨live_around hg1.slots hg1.ids hbk.live, hk.1.trans (hbk.frames.trans hg1.frames),
        hk.2.1.trans (hbk.place.trans hg1.place), hk.2.2.1.trans (hbk.floor.trans hg1.floor),
        hk.2.2.2.trans (hbk.limit.trans hg1.limit)⟩ : Back m (ids.foldl Mem.kill m2))

theorem fine_stmt {fuel : Nat} (ih : FineAll ctx funs top fuel) (k : Nat) (env : Env) (s : Stmt)
    (tgt : Option Label) (r : Nat × Nat)
    (h : Within r (needS ctx.dm ctx.tenv (cal ctx funs k) s)) :
    Fine top ctx.platform.frameRoom r (execStmt ctx env (fuel + 1) s tgt) := by
  -- the `goto` handler at the end of every statement runs the statement
  -- again, from the label
  refine Fine.bind ?_ (fun o => by
    cases o with
    | goto l =>
      dsimp only
      split
      · exact ih.stmt k env s _ r h
      · exact Fine.pure _
    | _ => exact Fine.pure _)
  have h0 := h
  cases s with
  | skip =>
    cases tgt with
    | none => exact Fine.pure _
    | some l => exact Fine.act (calm_stuck _)
  | expr e =>
    simp only [needS] at h
    cases tgt with
    | none => exact (ih.rv k env e r h).bind fun _ => Fine.pure _
    | some l => exact Fine.act (calm_stuck _)
  | seq s1 s2 =>
    simp only [needS, within_both] at h
    cases tgt with
    | none =>
      exact (ih.stmt k env s1 none r h.1).bind fun o => by
        cases o <;> first | exact ih.stmt k env s2 none r h.2 | exact Fine.pure _
    | some l =>
      show Fine top _ r (if s1.hasLabel l = true then _ else _)
      split
      · exact (ih.stmt k env s1 (some l) r h.1).bind fun o => by
          cases o <;> first | exact ih.stmt k env s2 none r h.2 | exact Fine.pure _
      · exact ih.stmt k env s2 (some l) r h.2
  | ite c s1 s2 =>
    simp only [needS, within_both] at h
    cases tgt with
    | none =>
      exact (ih.rv k env c r h.1).bind fun v => (Fine.act (calm_truth v)).bind fun b =>
        ih.stmt k env _ none r (by cases b <;> first | exact h.2.1 | exact h.2.2)
    | some l =>
      exact ih.stmt k env _ (some l) r (by split <;> first | exact h.2.1 | exact h.2.2)
  | «while» c body =>
    simp only [needS, within_both] at h
    cases tgt with
    | none =>
      exact (ih.rv k env c r h.1).bind fun v => (Fine.act (calm_truth v)).bind fun b => by
        cases b
        · exact Fine.pure _
        · exact (ih.stmt k env body none r h.2).bind fun o => by
            cases o <;> first | exact ih.stmt k env _ none r h0 | exact Fine.pure _
    | some l =>
      exact (ih.stmt k env body (some l) r h.2).bind fun o => by
        cases o <;> first | exact ih.stmt k env _ none r h0 | exact Fine.pure _
  | doWhile body c =>
    simp only [needS, within_both] at h
    exact (ih.stmt k env body tgt r h.2).bind fun o => by
      cases o <;> first
        | exact Fine.pure _
        | exact (ih.rv k env c r h.1).bind fun v => (Fine.act (calm_truth v)).bind fun b => by
            cases b
            · exact Fine.pure _
            · exact ih.stmt k env _ none r h0
  | «for» cond step body =>
    simp only [needS, within_both] at h
    obtain ⟨hc, hst, hb⟩ := h
    have hloop : Fine top ctx.platform.frameRoom r (match step with
        | some st => do
          let _ ← evalRv ctx env fuel st
          execStmt ctx env fuel (.for cond step body) none
        | none => execStmt ctx env fuel (.for cond step body) none) := by
      cases step with
      | none => exact ih.stmt k env _ none r h0
      | some st =>
        exact (ih.rv k env st r (by simpa only [needO] using hst)).bind fun _ =>
          ih.stmt k env _ none r h0
    cases cond with
    | none =>
      exact (ih.stmt k env body tgt r hb).bind fun o => by
        cases o <;> first | exact hloop | exact Fine.pure _
    | some c =>
      cases tgt with
      | some l =>
        exact (ih.stmt k env body (some l) r hb).bind fun o => by
          cases o <;> first | exact hloop | exact Fine.pure _
      | none =>
        exact (ih.rv k env c r (by simpa only [needO] using hc)).bind fun v =>
          (Fine.act (calm_truth v)).bind fun b => by
            cases b
            · exact Fine.pure _
            · exact (ih.stmt k env body none r hb).bind fun o => by
                cases o <;> first | exact hloop | exact Fine.pure _
  | «break» =>
    cases tgt with
    | none => exact Fine.pure _
    | some l => exact Fine.act (calm_stuck _)
  | «continue» =>
    cases tgt with
    | none => exact Fine.pure _
    | some l => exact Fine.act (calm_stuck _)
  | «return» e =>
    cases tgt with
    | some l => cases e <;> exact Fine.act (calm_stuck _)
    | none =>
      cases e with
      | none => exact Fine.pure _
      | some e =>
        simp only [needS, needO] at h
        exact (ih.rv k env e r h).bind fun _ => Fine.pure _
  | block decls body => exact fine_block ih k env decls body tgt r h
  | labeled l s =>
    simp only [needS] at h
    cases tgt with
    | none => exact ih.stmt k env s none r h
    | some l' => exact ih.stmt k env s _ r h
  | switch k' e body =>
    simp only [needS, within_both] at h
    cases tgt with
    | none =>
      exact (ih.rv k env e r h.1).bind fun v =>
        (Fine.act (calm_switchTarget ctx.dm body v)).bind fun t => by
          cases t with
          | none => exact Fine.pure _
          | some l =>
            exact (ih.stmt k env body (some l) r h.2).bind fun o => by
              cases o <;> exact Fine.pure _
    | some l =>
      exact (ih.stmt k env body (some l) r h.2).bind fun o => by
        cases o <;> exact Fine.pure _
  | goto l =>
    cases tgt with
    | none => exact Fine.pure _
    | some l => exact Fine.act (calm_stuck _)
  | uninit x t =>
    cases tgt with
    | none => exact (Fine.act (calm_uninitVar ctx env x t)).bind fun _ => Fine.pure _
    | some l => exact Fine.act (calm_stuck _)

/-- **No computation within its bound runs out of memory.** With room
for what `needRv`, `needArgs`, `needOf` and `needS` say it takes, an
evaluation does not fail with `outOfMemory`, whatever the fuel, and gives
back what it took. -/
theorem fineAll (htab : FunTable ctx funs) : ∀ fuel, FineAll ctx funs top fuel
  | 0 => fineAll_zero
  | fuel + 1 =>
    have ih := fineAll htab fuel
    ⟨fine_rv ih, fine_lv ih, fine_args ih, fine_call htab ih, fine_stmt ih⟩

end

end safecc.Safe
