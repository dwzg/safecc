-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Check

/-!
# The safe profile: what holds while a program runs

The check follows a *scope*: the objects in scope with their types, and
whether each has been assigned. This module says what a scope means for
the interpreter's environment and memory (`Vars`): every object the scope
lists is a live integer object of its own allocation, of the size and
alignment of its type (§6.2.4p2, §6.2.5p20, §6.2.8p1), and holds an
integer where the scope says it is assigned (§6.3.2.1p2). So a read, a
write and a declaration reached again (§6.2.4p6) are defined on it
(`loadVal_int`, `storeVal_int`, `uninitAt_int`), and change no other
allocation.

Every allocation has a type, the one it was allocated for (`Typing`). What
a computation leaves alone is said with it (`Frame`): an allocation its
function did not make stays an object of its type, with what was assigned
still assigned (`Pres`), whoever stores into it.

An object of pointer type of a function, once assigned, holds a null
pointer (§6.3.2.3p3) or a pointer to an object of the type it points to
(`SlotP`, `PointeeN`, `Pointee`, §6.5.3.2p4): a subobject of an
allocation made before the function's own, every integer object of
which is assigned. So the object is there for as long as the pointer
lives (§6.2.4p2), and an lvalue that starts from it (`RootPtr`) is read
and stored like one that starts from a name (`Vars.find_obj`). No
expression changes an object of pointer type (`Frame.ptr`); a statement
may change those of the function itself (`FrameS`).

A parameter declared with `__counted_by` points to the first of as many
elements as its count says (`Vars.elems_of`): each is such a subobject,
at the pointer's address plus a multiple of the element's size
(§6.5.6p8). The values of the counts of the running function are part of
the ghost state (`Typing.cnt`); the parameter that is a count holds that
value and is not stored to (`Var.frozen`, `Fixed`). An lvalue may start
from an element as from the object a pointer points to (`RootPtr`).

The value of a structure is the bytes of an object of its type, with an
integer where each integer object of the type lies (`AggVal`, §6.2.6.1).
A store of such a value to a subobject assigns the integer objects of the
subobject (`Var.fill`, `Vars.find_objs`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp

/-! ## Scopes -/

/-- What holds of `Γ` holds of `Δ`: the same objects, and every object
and every integer object of an aggregate assigned that is assigned in `Γ`. -/
def Le : Scope → Scope → Prop
  | [], [] => True
  | v :: Γ, w :: Δ =>
    v.name = w.name ∧ v.kind = w.kind ∧ v.agg = w.agg ∧ v.rof = w.rof ∧
      (v.init = true → w.init = true) ∧ (∀ i, v.has i = true → w.has i = true) ∧
      (v.init = false → ∀ a, v.tgt = some a → w.tgt = some a ∧ w.init = false) ∧ Le Γ Δ
  | _, _ => False

theorem Le.refl : ∀ Γ : Scope, Le Γ Γ
  | [] => trivial
  | _ :: Γ => ⟨rfl, rfl, rfl, rfl, id, fun _ => id, fun h _ ha => ⟨ha, h⟩, Le.refl Γ⟩

theorem Le.trans : ∀ {Γ Δ Θ : Scope}, Le Γ Δ → Le Δ Θ → Le Γ Θ
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, _ :: _, h1, h2 =>
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
      fun h => h2.2.2.2.2.1 (h1.2.2.2.2.1 h), fun i h => h2.2.2.2.2.2.1 i (h1.2.2.2.2.2.1 i h),
      fun h a ha => (h1.2.2.2.2.2.2.1 h a ha).elim fun hb hi => h2.2.2.2.2.2.2.1 hi a hb,
      h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

theorem Le.append : ∀ {Γ Δ Γ' Δ' : Scope}, Le Γ Δ → Le Γ' Δ' → Le (Γ ++ Γ') (Δ ++ Δ')
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, _, _, h, h' =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      Le.append h.2.2.2.2.2.2.2 h'⟩

theorem le_spec : ∀ {Γ Δ : Scope}, Γ.le Δ = true → Le Γ Δ
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [Scope.le] at h
  | _ :: _, [], h => by simp [Scope.le] at h
  | v :: Γ, w :: Δ, h => by
    simp only [Scope.le, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true] at h
    have hi : v.init = true → w.init = true := fun hv => by
      rcases h.1.1.1.2 with h' | h'
      · rw [hv] at h'; cases h'
      · exact h'
    refine ⟨h.1.1.1.1.1, h.1.1.1.1.2.1, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2, hi, fun i hv => ?_,
      fun hv a ha => ?_, le_spec h.2⟩
    · simp only [Var.has, Bool.or_eq_true] at hv ⊢
      rcases hv with hv | hv
      · exact .inl (hi hv)
      · exact h.1.1.2 i (List.contains_iff_mem.mp hv)
    · rcases h.1.2 with (h' | h') | ⟨h1, h2⟩
      · rw [hv] at h'; cases h'
      · rw [ha] at h'; cases h'
      · exact ⟨h1 ▸ ha, h2⟩

theorem meet_le : ∀ {Γ Δ M : Scope}, Scope.meet Γ Δ = some M → Le M Γ ∧ Le M Δ
  | [], [], M, h => by cases h; exact ⟨trivial, trivial⟩
  | [], _ :: _, _, h => by simp [Scope.meet] at h
  | _ :: _, [], _, h => by simp [Scope.meet] at h
  | v :: Γ, w :: Δ, M, h => by
    simp only [Scope.meet] at h
    split at h
    · rename_i hvw
      cases hm : Scope.meet Γ Δ with
      | none => rw [hm] at h; cases h
      | some M' =>
        rw [hm] at h
        cases h
        obtain ⟨h1, h2⟩ := meet_le hm
        refine ⟨⟨rfl, rfl, rfl, rfl, fun hi => ?_, fun i hi => ?_, fun _ a ha => ?_, h1⟩,
          ⟨hvw.1, hvw.2.1, hvw.2.2.1, hvw.2.2.2, fun hi => ?_, fun i hi => ?_, fun _ a ha => ?_, h2⟩⟩
        · simp only [Bool.and_eq_true] at hi; exact hi.1
        · simp only [Var.has, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
            List.mem_filter] at hi ⊢
          rcases hi with hi | hi
          · exact .inl hi.1
          · exact .inr hi.1
        · dsimp only at ha
          split at ha
          · rename_i hc
            exact ⟨ha, hc.1⟩
          · cases ha
        · simp only [Bool.and_eq_true] at hi; exact hi.2
        · simp only [Var.has, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
            List.mem_filter] at hi ⊢
          rcases hi with hi | hi
          · exact .inl hi.2
          · exact .inr hi.2
        · dsimp only at ha
          split at ha
          · rename_i hc
            exact ⟨hc.2.2 ▸ ha, hc.2.1⟩
          · cases ha
    · cases h

/-- Where two flows meet, what holds of the result holds of each. -/
theorem flow_meet {f g r : Flow} (h : Flow.meet f g = .ok r) :
    (∀ Γ, f = some Γ → ∃ M, r = some M ∧ Le M Γ) ∧ (∀ Γ, g = some Γ → ∃ M, r = some M ∧ Le M Γ) := by
  cases f with
  | none =>
    cases h
    exact ⟨nofun, fun Γ e => ⟨Γ, e, Le.refl Γ⟩⟩
  | some Γ =>
    cases g with
    | none =>
      cases h
      exact ⟨fun Γ' e => ⟨Γ', e, Le.refl Γ'⟩, nofun⟩
    | some Δ =>
      simp only [Flow.meet] at h
      cases hm : Scope.meet Γ Δ with
      | none => rw [hm] at h; cases h
      | some M =>
        rw [hm] at h
        cases h
        obtain ⟨h1, h2⟩ := meet_le hm
        exact ⟨fun _ e => by cases e; exact ⟨M, rfl, h1⟩, fun _ e => by cases e; exact ⟨M, rfl, h2⟩⟩

theorem flow_back {Γ : Scope} {f : Flow} (h : Flow.back Γ f = .ok ()) :
    ∀ Δ, f = some Δ → Le Γ Δ := by
  intro Δ e
  subst e
  simp only [Flow.back] at h
  split at h
  · rename_i hl; exact le_spec hl
  · cases h

/-- Every way of leaving a statement that `a` has, `b` has, holding at
most what `a` holds there. -/
def Out.Sub (a b : Out) : Prop :=
  (∀ Γ, a.norm = some Γ → ∃ M, b.norm = some M ∧ Le M Γ) ∧
  (∀ Γ, a.brk = some Γ → ∃ M, b.brk = some M ∧ Le M Γ) ∧
  (∀ Γ, a.cont = some Γ → ∃ M, b.cont = some M ∧ Le M Γ) ∧
  (∀ l Γ, (l, Γ) ∈ a.gotos → ∃ M, (l, M) ∈ b.gotos ∧ Le M Γ) ∧
  (∀ Γ, Γ ∈ a.rets → ∃ M, M ∈ b.rets ∧ Le M Γ)

theorem Out.join_sub {a b c : Out} (h : a.join b = .ok c) : a.Sub c ∧ b.Sub c := by
  unfold Out.join at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i n hn
  split at h
  · cases h
  rename_i k hk
  split at h
  · cases h
  rename_i d hd
  cases h
  exact ⟨⟨(flow_meet hn).1, (flow_meet hk).1, (flow_meet hd).1,
      fun l Γ h => ⟨Γ, List.mem_append_left _ h, Le.refl _⟩,
      fun Γ h => ⟨Γ, List.mem_append_left _ h, Le.refl _⟩⟩,
    ⟨(flow_meet hn).2, (flow_meet hk).2, (flow_meet hd).2,
      fun l Γ h => ⟨Γ, List.mem_append_right _ h, Le.refl _⟩,
      fun Γ h => ⟨Γ, List.mem_append_right _ h, Le.refl _⟩⟩⟩

/-- The ways of leaving a `switch` (§6.8.4.2): the meet over its labels,
from the way past the body. -/
theorem fold_join {f : Label → Except String Out} : ∀ (ls : List Label) (o0 o : Out),
    ls.foldlM (fun acc l => do let ol ← f l; acc.join ol) o0 = .ok o →
    o0.Sub o ∧ ∀ l ∈ ls, ∃ ol, f l = .ok ol ∧ ol.Sub o
  | [], o0, o, h => by
    cases h
    exact ⟨⟨fun Γ e => ⟨Γ, e, Le.refl Γ⟩, fun Γ e => ⟨Γ, e, Le.refl Γ⟩,
      fun Γ e => ⟨Γ, e, Le.refl Γ⟩, fun _ Γ e => ⟨Γ, e, Le.refl Γ⟩,
      fun Γ e => ⟨Γ, e, Le.refl Γ⟩⟩, nofun⟩
  | l :: ls, o0, o, h => by
    rw [List.foldlM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    rename_i acc hacc
    split at hacc
    · cases hacc
    rename_i ol hol
    obtain ⟨h0, h1⟩ := Out.join_sub hacc
    obtain ⟨h2, h3⟩ := fold_join ls acc o h
    have tr : ∀ {a : Out}, a.Sub acc → a.Sub o := fun ha =>
      ⟨fun Γ e => by
        obtain ⟨M, hM, hl⟩ := ha.1 Γ e
        obtain ⟨N, hN, hl'⟩ := h2.1 M hM
        exact ⟨N, hN, hl'.trans hl⟩,
      fun Γ e => by
        obtain ⟨M, hM, hl⟩ := ha.2.1 Γ e
        obtain ⟨N, hN, hl'⟩ := h2.2.1 M hM
        exact ⟨N, hN, hl'.trans hl⟩,
      fun Γ e => by
        obtain ⟨M, hM, hl⟩ := ha.2.2.1 Γ e
        obtain ⟨N, hN, hl'⟩ := h2.2.2.1 M hM
        exact ⟨N, hN, hl'.trans hl⟩,
      fun l Γ e => by
        obtain ⟨M, hM, hl⟩ := ha.2.2.2.1 l Γ e
        obtain ⟨N, hN, hl'⟩ := h2.2.2.2.1 l M hM
        exact ⟨N, hN, hl'.trans hl⟩,
      fun Γ e => by
        obtain ⟨M, hM, hl⟩ := ha.2.2.2.2 Γ e
        obtain ⟨N, hN, hl'⟩ := h2.2.2.2.2 M hM
        exact ⟨N, hN, hl'.trans hl⟩⟩
    refine ⟨tr h0, fun l' hl' => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact ⟨ol, hol, tr h1⟩
    · exact h3 l' hl'

/-! ## Objects -/

/-- The bytes `bs` represent the integer `v` of the type `k` (§6.2.6.2), and
none of them carries anything else: the profile stores integers only as
integers, so an lvalue of character type reads the plain number
(`Interp.decodeIntVal`). -/
def Reads (dm : DataModel) (k : IntKind) (bs : List MemByte) (v : Int) : Prop :=
  Mem.decodeInt dm k bs = .ok v ∧ ∀ k', Mem.byteTag dm k' bs = none

theorem Reads.read {dm : DataModel} {k : IntKind} {bs : List MemByte} {v : Int}
    (h : Reads dm k bs v) : Interp.decodeIntVal dm k bs = .ok (.int k v) := by
  unfold Interp.decodeIntVal
  rw [h.2, ite_self, h.1]; rfl

section

variable (dm : DataModel) (tenv : TypeEnv)

/-- Allocation `id` of `m` is a live, writable object of the integer type
`k`, at `p`; it holds an integer if `init`. -/
def Holds (m : Mem) (k : IntKind) (init : Bool) (id : AllocId) (p : Pointer) : Prop :=
  ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    a.readOnly = false ∧ a.size = dm.sizeOf k ∧ a.bytes.length = dm.sizeOf k ∧
    a.base % dm.sizeOf k = 0 ∧ (init = true → ∃ v, Reads dm k a.bytes v)

/-- Allocation `id` of `m` is a live object of the integer type `k`, at
`p`, which the program does not assign: it may be read-only (§6.7.3p6).
It holds an integer if `init`. -/
def HoldsR (m : Mem) (k : IntKind) (init : Bool) (id : AllocId) (p : Pointer) : Prop :=
  ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    a.size = dm.sizeOf k ∧ a.bytes.length = dm.sizeOf k ∧
    a.base % dm.sizeOf k = 0 ∧ (init = true → ∃ v, Reads dm k a.bytes v)

/-- Allocation `id` of `m` is a live object of the aggregate type `T` of
the profile (`okType`), at `p`: of the size of the type, aligned as the
type requires (§6.2.8p1), and below the end of the address range, so that
the address of every byte of it is the value of a pointer. It is writable
unless `ro`: then it may be read-only (§6.7.3p6). The integer object at
offset `o` of it (`Leaf`) holds an integer if `init o`. -/
def HoldsG (m : Mem) (T : CType) (init : Nat → Bool) (ro : Bool) (id : AllocId) (p : Pointer) :
    Prop :=
  ∃ a S A, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    (ro = false → a.readOnly = false) ∧ okType dm tenv depth T = true ∧
    sizeAlign dm tenv T = some (S, A) ∧ a.size = S ∧ a.bytes.length = S ∧ a.base % A = 0 ∧
    a.base + S < 2 ^ (8 * dm.sizeofPointer) ∧
    ∀ o k, Leaf dm tenv T o k → init o = true →
      ∃ v, Reads dm k ((a.bytes.drop o).take (dm.sizeOf k)) v

/-- The bytes `bs` are a value of the type `T` of the profile (§6.2.6.1):
as many as an object of the type has, and where an integer object of the
type lies they represent an integer. What the other bytes are, the
padding of a structure, does not matter (§6.2.6.1p6). -/
def AggVal (T : CType) (bs : List MemByte) : Prop :=
  ∃ S A, sizeAlign dm tenv T = some (S, A) ∧ bs.length = S ∧
    ∀ o k, Leaf dm tenv T o k →
      ∃ v, Reads dm k ((bs.drop o).take (dm.sizeOf k)) v

/-- The ghost typing of the allocations: the type of the object each was
allocated for. An object of the profile is accessed with that type only
(§6.5p7), which is what lets two designations of one object, its name and
a pointer to it (§6.5.3.2p3), agree about what it holds.

With it goes what each count of the running function is (`cnt`): the
value the call gave the parameter of that name, which says how many
elements a parameter declared with `__counted_by` points to. The function
does not assign the parameter, so that is its value for the whole call
(§6.9.1p10).

And with it the pointer the call gave each out-parameter of the running
function (`Var.out`), by the allocation of the parameter (`op`): the
function does not assign the parameter either, and its caller looks at
the object it points to when the function returns.

And while the rest of an expression `(P = l, e)` is evaluated that keeps
the address of the lvalue `l` in the elaborator's object `P` (`Var.adr`),
that address, with the subobject it is of (`adr`). -/
structure Typing where
  /-- The type of the object each allocation was made for. -/
  ty : AllocId → CType
  /-- The value of each count of the running function, by its name. -/
  cnt : Ident → Int := fun _ => 0
  /-- The pointer the call gave each out-parameter, by its allocation. -/
  op : AllocId → Pointer := fun _ => Pointer.null
  /-- The pointer the call gave each parameter of the running function
  that is a pointer to a function (`Var.fn`), with the type of the
  function, by its name. -/
  fn : Ident → Option (CType × Pointer) := fun _ => none
  /-- The address the elaborator's object holds, with its place. -/
  adr : Option (Place × Pointer) := none

instance : CoeFun Typing (fun _ => AllocId → CType) := ⟨Typing.ty⟩

/-- From `m` to `m'`, allocation `id` keeps what it holds as an object of
type `T`: whichever of its integer objects were assigned still are. -/
def Pres (T : CType) (id : AllocId) (m m' : Mem) : Prop :=
  ∀ (b : Nat → Bool) (ro : Bool) (p : Pointer),
    HoldsG dm tenv m T b ro id p → HoldsG dm tenv m' T b ro id p

/-- `q` points to an object of type `U` (§6.5.3.2p4): a subobject (`Sub`)
of an object allocated before allocation `n`, every integer object of
which is assigned; writable unless `c`. -/
def Pointee (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (c : Bool) (q : Pointer) : Prop :=
  ∃ idt base o, idt < n ∧ q = ⟨.alloc idt, base + o⟩ ∧ Sub dm tenv (Θ idt) o U ∧
    HoldsG dm tenv m (Θ idt) (fun _ => true) c idt ⟨.alloc idt, base⟩

/-- Allocation `id` of `m` is a live, writable object at `p` with the size
and the alignment of a pointer (§6.2.5p28): a parameter of pointer type,
before its argument is stored in it and after (§6.9.1p10). -/
def CellP (m : Mem) (id : AllocId) (p : Pointer) : Prop :=
  ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    a.readOnly = false ∧ a.size = dm.sizeofPointer ∧ a.bytes.length = dm.sizeofPointer ∧
    a.base % dm.sizeofPointer = 0

/-- Allocation `id` of `m` holds the representation of the pointer `q`
(§6.2.6.1), whose address is a value of a pointer. -/
def HoldsP (m : Mem) (id : AllocId) (q : Pointer) : Prop :=
  ∃ a, m.allocs[id]? = some a ∧ a.bytes = Mem.encodePtr dm.sizeofPointer q ∧
    q.addr < 2 ^ (8 * dm.sizeofPointer)

/-- `q` is a null pointer (§6.3.2.3p3), or it points to an object of
type `U` (`Pointee`). -/
def PointeeN (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (c : Bool) (q : Pointer) : Prop :=
  q = Pointer.null ∨ Pointee dm tenv Θ n m U c q

/-- `q` points to an object of type `U` that the function fills (an
out-parameter, `Var.out`): a subobject (`Sub`) of an object allocated
before allocation `n`, writable, whose integer objects at the offsets `B`
has, from the start of the subobject, are assigned. -/
def PointeeO (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (B : Nat → Bool) (q : Pointer) :
    Prop :=
  ∃ idt base o, idt < n ∧ q = ⟨.alloc idt, base + o⟩ ∧ Sub dm tenv (Θ idt) o U ∧
    HoldsG dm tenv m (Θ idt) (fun j => decide (o ≤ j) && B (j - o)) false idt ⟨.alloc idt, base⟩

/-- The object of an out-parameter (allocation `id`) holds the pointer
the call gave it (`Typing.op`): a null pointer, or one to an object of
type `U` whose integer objects at the offsets `B` has are assigned. -/
def OutP (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (B : Nat → Bool) (id : AllocId) : Prop :=
  HoldsP dm m id (Θ.op id) ∧ (Θ.op id = Pointer.null ∨ PointeeO dm tenv Θ n m U B (Θ.op id))

/-- The argument for an out-parameter of the type pointer to `U`
(`Var.out`): a null pointer (§6.3.2.3p3), or a pointer to an object of
the type `U` allocated before the function's own objects, which the
function may assign (`PointeeO`) and which may be unassigned. -/
def OutArg (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (q : Pointer) : Prop :=
  q = Pointer.null ∨ PointeeO dm tenv Θ n m U (fun _ => false) q

/-- What a call leaves at the argument for an out-parameter: a null
pointer, or a pointer to an object of the type `U` all of whose integer
objects are assigned. -/
def OutDone (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (q : Pointer) : Prop :=
  q = Pointer.null ∨
    PointeeO dm tenv Θ n m U (fun o => (leaves dm tenv depth U).any fun l => l.1 == o) q

/-- An object of pointer type: the room for a pointer, and once it is
assigned, a null pointer or a pointer to an object of type `U` in it. -/
def SlotP (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (init ro : Bool) (id : AllocId)
    (p : Pointer) : Prop :=
  CellP dm m id p ∧ (init = true → ∃ qv, HoldsP dm m id qv ∧ PointeeN dm tenv Θ n m U ro qv)

/-- Which integer objects of the object of an entry the scope says are
assigned. -/
def Var.ini (v : Var) : Nat → Bool :=
  match v.agg with
  | none => fun _ => v.init
  | some _ => v.has

/-- The type the allocation of an entry has in the ghost typing: the
entry's type, except for a count (`Var.frozen`), which has `void` there.
That is no type of an object of the profile, so no pointer points to the
count and no store changes it (`Frame.ptr`). -/
def Var.gty (v : Var) : CType := if v.frozen then .void else v.ty

/-- Allocation `id` of `m` holds the integer `K` as a value of the type
`k` (§6.2.6.2). -/
def Fixed (m : Mem) (k : IntKind) (K : Int) (id : AllocId) : Prop :=
  ∃ a, m.allocs[id]? = some a ∧ Reads dm k a.bytes K

/-- Allocation `id` of `m` holds a pointer to the first of `K` objects of
type `U` that lie one after the other (§6.5.6p8): the pointer `i` elements
on points to an object of type `U`, for every `i` less than `K`. This is
what `__counted_by` says of a parameter, with `K` the value of its count.
Where `K` is not greater than zero, the pointer may be null or point one
past the last element of an array (§6.5.6p8); it is aligned for `U` all
the same (§6.2.8p1, §6.3.2.3p7). -/
def Elems (Θ : Typing) (n : Nat) (m : Mem) (U : CType) (ro : Bool) (K : Int) (id : AllocId) :
    Prop :=
  ∃ qv s al, HoldsP dm m id qv ∧ sizeAlign dm tenv U = some (s, al) ∧ qv.addr % al = 0 ∧
    ∀ i : Nat, (i : Int) < K → Pointee dm tenv Θ n m U ro ⟨qv.prov, qv.addr + i * s⟩

/-- What `__counted_by` adds to the object of an entry: a count holds the
value the typing has for its name (`Typing.cnt`), or the value the scope
has for it, for the counter of a loop the check follows (`Var.val`,
`unroll`); and a pointer that is
counted by a name points to as many elements as the typing has for that
name (`Elems`). And what an out-parameter holds (`OutP`): the pointer the
call gave it, to an object of which the integer objects the entry has
(`Var.has`) are assigned. -/
def Extra (Θ : Typing) (n : Nat) (m : Mem) (v : Var) (id : AllocId) : Prop :=
  (v.frozen = true → Fixed dm m v.kind (v.val.getD (Θ.cnt v.name)) id) ∧
    (∀ c q U, v.cnt = some c → v.agg = some (.pointer q U) → v.init = true →
      Elems dm tenv Θ n m U v.ro (Θ.cnt c) id ∧ Θ.op id = Pointer.null) ∧
    (∀ q U, v.out = true → v.agg = some (.pointer q U) →
      v.ro = false ∧ OutP dm tenv Θ n m U v.has id) ∧
    (∀ q U, v.agg = some (.pointer q U) → v.ro = q.const) ∧
    ∀ q U, v.fn = true → v.agg = some (.pointer q U) →
      ∃ p, Θ.fn v.name = some (U, p) ∧ HoldsP dm m id p

/-- The object of an entry of a scope: allocated for the entry's type
(`Typing`, `Var.gty`), and an integer object or an aggregate of them,
writable unless the entry is `const`; or a pointer to an object of the
profile, writable through the pointer unless the entry says the pointer
points to a `const` type (`SlotP`). With it, what `__counted_by` says of
the entry (`Extra`). -/
def Slot (Θ : Typing) (n : Nat) (m : Mem) (v : Var) (id : AllocId) (p : Pointer) : Prop :=
  (Θ id = v.gty ∧
    match v.agg with
    | some (.pointer _ U) => SlotP dm tenv Θ n m U (v.init && v.cnt.isNone) v.ro id p
    | _ => HoldsG dm tenv m v.ty v.ini v.ro id p) ∧ Extra dm tenv Θ n m v id

/-- The type the allocation of the elaborator's object for an address
(`Var.adr`) has in the ghost typing where the object holds nothing the
check knows: a type of the profile that needs more bytes than the object
has. So no object of the profile is there (`HoldsG`), no pointer points to
it, and what is kept of the objects of the types of the profile (`Pres`)
says nothing of it: an expression may assign it (`Frame`). -/
def adrTy : CType := .array (.int .uchar) (dm.sizeofPointer + 1)

/-- The elaborator's object for an address (`Var.adr`): it has room for a
pointer. If it holds the address of the subobject `r`, that is the one of
the typing (`Typing.adr`), and the typing has `void`
for the object, so that nothing changes it (`Frame.ptr`), as for a count
(`Var.gty`); so it has in a function that is called then (`Adr.lock`). -/
def AdrSlot (Θ : Typing) (m : Mem) (h : Adr) (id : AllocId) (p : Pointer) : Prop :=
  CellP dm m id p ∧
    match h with
    | .free => Θ id = adrTy dm
    | .held r => Θ id = .void ∧ ∃ q, Θ.adr = some (r, q) ∧ HoldsP dm m id q
    | .lock => Θ id = .void

/-- The object of an entry of a scope: one of the program (`Slot`), or the
elaborator's object for an address (`AdrSlot`). -/
def Ent (Θ : Typing) (n : Nat) (m : Mem) (v : Var) (id : AllocId) (p : Pointer) : Prop :=
  match v.adr with
  | none => Slot dm tenv Θ n m v id p
  | some h => v.agg = none ∧ AdrSlot dm Θ m h id p

/-- The allocations of the objects of an environment. -/
def ids : Env → List AllocId
  | [] => []
  | (_, p) :: env =>
    match p.prov with
    | .alloc i => i :: ids env
    | .empty => ids env

/-- What the object `id` of an entry of pointer type holds where the entry
says it points to an object of the function (`Var.tgt`): the address
the environment `env` of the entries deeper in the scope has for the
object at that position, counted from the outermost (`Scope.pos`). -/
def AtOK (m : Mem) (v : Var) (id : AllocId) (env : Env) : Prop :=
  v.init = false → v.out = false → ∀ x k, v.tgt = some (x, k) →
    (∃ q U, v.agg = some (.pointer q U)) ∧ ∃ a, env.reverse[k]? = some (x, a) ∧ HoldsP dm m id a

/-- The scope holds of the environment in the memory: the entries name the
objects of the environment in order, each object is as its entry says, and
no two share an allocation. -/
def Vars (Θ : Typing) (n : Nat) (m : Mem) : Scope → Env → Prop
  | [], [] => True
  | v :: Γ, (x, p) :: env =>
    v.name = x ∧ (∃ id, Ent dm tenv Θ n m v id p ∧ id ∉ ids env ∧ AtOK dm m v id env) ∧
      Vars Θ n m Γ env
  | _, _ => False

variable {dm tenv}
variable {Θ Θ' : Typing} {n n' : Nat}

theorem Holds.weaken {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : Holds dm m k true id p) : Holds dm m k b id p := by
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h5, h6, h7, h8, fun _ => h9 rfl⟩

theorem Holds.of_eq {m m' : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : Holds dm m k b id p) (he : m'.allocs[id]? = m.allocs[id]?) : Holds dm m' k b id p := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rw [he]; exact h1, h2⟩

theorem Holds.prov {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : Holds dm m k b id p) : p.prov = .alloc id := by
  obtain ⟨a, -, rfl, -⟩ := h; rfl

theorem Holds.lt {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : Holds dm m k b id p) : id < m.allocs.length := by
  obtain ⟨a, h1, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 h1).1

theorem Holds.mono {m : Mem} {k : IntKind} {b b' : Bool} {id : AllocId} {p : Pointer}
    (h : Holds dm m k b id p) (hb : b' = true → b = true) : Holds dm m k b' id p := by
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h5, h6, h7, h8, fun e => h9 (hb e)⟩

theorem HoldsG.mono {m : Mem} {T : CType} {b b' : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p)
    (hb : ∀ o k, Leaf dm tenv T o k → b' o = true → b o = true) :
    HoldsG dm tenv m T b' ro id p := by
  obtain ⟨a, S, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨a, S, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun o k hl e => h12 o k hl (hb o k hl e)⟩

/-- An aggregate may be read whether it is writable or not. -/
theorem HoldsG.toR {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p) : HoldsG dm tenv m T b true id p := by
  obtain ⟨a, S, A, h1, h2, h3, h4, -, h6⟩ := h
  exact ⟨a, S, A, h1, h2, h3, h4, nofun, h6⟩

/-- An object the program may assign is one it may leave alone
(§6.3.2.3p2). -/
theorem HoldsG.mono_ro {m : Mem} {T : CType} {b : Nat → Bool} {ro ro' : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p) (hr : ro' = false → ro = false) :
    HoldsG dm tenv m T b ro' id p := by
  obtain ⟨a, S, A, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨a, S, A, h1, h2, h3, h4, fun e => h5 (hr e), h6⟩

theorem HoldsG.of_eq {m m' : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p) (he : m'.allocs[id]? = m.allocs[id]?) :
    HoldsG dm tenv m' T b ro id p := by
  obtain ⟨a, S, A, h1, h2⟩ := h
  exact ⟨a, S, A, by rw [he]; exact h1, h2⟩

theorem HoldsG.ok {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p) : okType dm tenv depth T = true := by
  obtain ⟨a, S, A, -, -, -, -, -, h6, -⟩ := h
  exact h6

/-- The type of an aggregate of the profile is one of the profile. -/
theorem HoldsG.wf {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p) : Wf dm tenv T := by
  obtain ⟨a, S, A, -, -, -, -, -, h6, -⟩ := h
  exact okType_wf _ _ h6

/-- A writable object may be read. -/
theorem Holds.toR {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : Holds dm m k b id p) : HoldsR dm m k b id p := by
  obtain ⟨a, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩

theorem HoldsR.mono {m : Mem} {k : IntKind} {b b' : Bool} {id : AllocId} {p : Pointer}
    (h : HoldsR dm m k b id p) (hb : b' = true → b = true) : HoldsR dm m k b' id p := by
  obtain ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h6, h7, h8, fun e => h9 (hb e)⟩

/-- A readable object that is writable. -/
theorem Holds.ofR {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : HoldsR dm m k b id p) (hro : ∀ a, m.allocs[id]? = some a → a.readOnly = false) :
    Holds dm m k b id p := by
  obtain ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, hro a h1, h6, h7, h8, h9⟩

theorem HoldsG.lt {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p) : id < m.allocs.length := by
  obtain ⟨a, S, A, h1, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 h1).1

/-! ### Integer objects as objects of an integer type -/

theorem okType_int (k : IntKind) : okType dm tenv depth (.int k) = true := by
  simp [depth, okType]

theorem okType_pointer (q : Quals) (U : CType) : okType dm tenv depth (.pointer q U) = false := by
  simp [depth, okType]

theorem okType_void : okType dm tenv depth .void = false := by
  simp [depth, okType]

/-- An integer type has one integer object, itself. -/
theorem Leaf.int_inv {k k' : IntKind} {o : Nat} (h : Leaf dm tenv (.int k) o k') :
    o = 0 ∧ k' = k := by
  cases h; exact ⟨rfl, rfl⟩

theorem HoldsG.toHoldsR {m : Mem} {k : IntKind} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m (.int k) b ro id p) : HoldsR dm m k (b 0) id p := by
  obtain ⟨a, S, A, h1, h2, h3, h4, -, -, h7, h8, h9, h10, -, h12⟩ := h
  simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at h7
  obtain ⟨rfl, rfl⟩ := h7
  refine ⟨a, h1, h2, h3, h4, h8, h9, h10, fun e => ?_⟩
  obtain ⟨v, hv⟩ := h12 0 k (.int k) e
  rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h9)] at hv
  exact ⟨v, hv⟩

theorem HoldsG.toHolds {m : Mem} {k : IntKind} {b : Nat → Bool} {id : AllocId} {p : Pointer}
    (h : HoldsG dm tenv m (.int k) b false id p) : Holds dm m k (b 0) id p := by
  have hr := h.toHoldsR
  obtain ⟨a, S, A, h1, -, -, -, h5, -⟩ := h
  exact Holds.ofR hr fun a' ha' => by rw [h1] at ha'; cases ha'; exact h5 rfl

/-- An integer object that lay below the end of the address range, in a
memory where it is an integer object at the same place. -/
theorem HoldsG.ofHoldsR {m m' : Mem} {k : IntKind} {b : Nat → Bool} {b' ro ro' : Bool}
    {id : AllocId} {p : Pointer} (h0 : HoldsG dm tenv m (.int k) b ro id p)
    (h : HoldsR dm m' k b' id p)
    (hro : ro' = false → ∀ a, m'.allocs[id]? = some a → a.readOnly = false) :
    HoldsG dm tenv m' (.int k) (fun _ => b') ro' id p := by
  obtain ⟨a0, S, A, -, h2, -, -, -, -, h7, -, -, -, h11, -⟩ := h0
  simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at h7
  obtain ⟨rfl, rfl⟩ := h7
  obtain ⟨a, g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  have hb : a.base = a0.base := by
    rw [h2] at g2
    exact (Pointer.mk.inj g2).2.symm
  refine ⟨a, dm.sizeOf k, dm.sizeOf k, g1, g2, g3, g4, fun e => hro e a g1, okType_int k,
    by simp [sizeAlign], g5, g6, g7, by rw [hb]; exact h11, fun o k' hl e => ?_⟩
  obtain ⟨rfl, rfl⟩ := hl.int_inv
  obtain ⟨v, hv⟩ := g8 e
  exact ⟨v, by rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq g6)]; exact hv⟩

/-! ### What an allocation keeps -/

theorem Pres.refl (T : CType) (id : AllocId) (m : Mem) : Pres dm tenv T id m m :=
  fun _ _ _ h => h

theorem Pres.trans {T : CType} {id : AllocId} {m m1 m2 : Mem} (h1 : Pres dm tenv T id m m1)
    (h2 : Pres dm tenv T id m1 m2) : Pres dm tenv T id m m2 :=
  fun b ro p h => h2 b ro p (h1 b ro p h)

theorem Pres.of_eq {T : CType} {id : AllocId} {m m' : Mem}
    (he : m'.allocs[id]? = m.allocs[id]?) : Pres dm tenv T id m m' :=
  fun _ _ _ h => h.of_eq he

/-- An integer object that has been assigned keeps whatever it held as
one. -/
theorem Pres.of_holds {m m' : Mem} {k : IntKind} {b0 : Nat → Bool} {ro0 : Bool} {id : AllocId}
    {p : Pointer} (h0 : HoldsG dm tenv m (.int k) b0 ro0 id p) (h' : Holds dm m' k true id p) :
    Pres dm tenv (.int k) id m m' := by
  intro b ro q h
  have e : q = p := by
    have ⟨a, S, A, h1, h2, _⟩ := h
    have ⟨a', S', A', h1', h2', _⟩ := h0
    rw [h1] at h1'
    cases h1'
    rw [h2, h2']
  subst e
  refine (HoldsG.ofHoldsR (ro' := ro) h h'.toR fun _ a ha => ?_).mono fun _ _ _ _ => rfl
  obtain ⟨a', g1, -, -, -, g5, -⟩ := h'
  rw [g1] at ha
  cases ha
  exact g5

theorem CellP.of_eq {m m' : Mem} {id : AllocId} {p : Pointer} (h : CellP dm m id p)
    (he : m'.allocs[id]? = m.allocs[id]?) : CellP dm m' id p := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rw [he]; exact h1, h2⟩

theorem CellP.prov {m : Mem} {id : AllocId} {p : Pointer} (h : CellP dm m id p) :
    p.prov = .alloc id := by
  obtain ⟨a, -, rfl, -⟩ := h
  rfl

theorem HoldsP.of_eq {m m' : Mem} {id : AllocId} {q : Pointer} (h : HoldsP dm m id q)
    (he : m'.allocs[id]? = m.allocs[id]?) : HoldsP dm m' id q := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rw [he]; exact h1, h2⟩

/-- The representation of a pointer whose address is a value of a pointer
is read as that pointer (§6.2.6.1p4). -/
theorem decodePtr_encodePtr (m : Mem) {s : Nat} {q : Pointer} (hs : 0 < s)
    (h : q.addr < 2 ^ (8 * s)) : m.decodePtr (Mem.encodePtr s q) = .ok q := by
  have h' : q.addr < 256 ^ s := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]; exact h
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  unfold Mem.decodePtr Mem.encodePtr
  rw [Mem.byteValues_map]
  have hl : Mem.leValue (Mem.leBytes (s' + 1) q.addr) = q.addr := by
    rw [Mem.leValue_leBytes, Nat.mod_eq_of_lt h']
  simp only [bind, Except.bind, hl, pure, Except.pure]
  rw [show Mem.leBytes (s' + 1) q.addr = UInt8.ofNat (q.addr % 256) :: Mem.leBytes s' (q.addr / 256)
    from rfl]
  simp

/-- An allocation holds the representation of one pointer. -/
theorem HoldsP.unique (hptr : 0 < dm.sizeofPointer) {m : Mem} {id : AllocId} {q q' : Pointer}
    (h : HoldsP dm m id q) (h' : HoldsP dm m id q') : q = q' := by
  obtain ⟨a, h1, h2, h3⟩ := h
  obtain ⟨a', h1', h2', h3'⟩ := h'
  rw [h1] at h1'
  cases h1'
  have e1 := decodePtr_encodePtr m hptr h3
  have e2 := decodePtr_encodePtr m hptr h3'
  rw [← h2] at e1
  rw [← h2', e1] at e2
  cases e2
  rfl

/-- The object a pointer points to, when one allocation has changed: an
allocation of the function's own (from `n` on), which no pointer points
to, or one that kept what it held. -/
theorem Pointee.upd {m m' : Mem} {U : CType} {c : Bool} {q : Pointer} {id : AllocId}
    (h : Pointee dm tenv Θ n m U c q) (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : Pointee dm tenv Θ n m' U c q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  refine ⟨idt, base, o, hlt, rfl, hs, ?_⟩
  by_cases e : idt = id
  · subst e
    rcases hp with hp | hp
    · omega
    · exact hp _ _ _ hh
  · exact hh.of_eq (ho idt e)

theorem Pointee.pres {m m' : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : Pointee dm tenv Θ n m U c q) (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') :
    Pointee dm tenv Θ n m' U c q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  exact ⟨idt, base, o, hlt, rfl, hs, hn idt hlt _ _ _ hh⟩

/-- Two typings give each allocation before `n` one type, but for those
where no object of the first typing is: a pointer of the profile points to
none of these (`Pointee`). -/
def Agree (dm : DataModel) (tenv : TypeEnv) (Θ Θ' : Typing) (n : Nat) (m : Mem) : Prop :=
  ∀ i, i < n → Θ' i = Θ i ∨ ∀ b ro p, ¬ HoldsG dm tenv m (Θ i) b ro i p

theorem Agree.of_eq {m : Mem} (h : ∀ i, i < n → Θ' i = Θ i) : Agree dm tenv Θ Θ' n m :=
  fun i hi => .inl (h i hi)

theorem Pointee.agree {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : Pointee dm tenv Θ n m U c q) (hn : Agree dm tenv Θ Θ' n m) :
    Pointee dm tenv Θ' n m U c q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  rcases hn idt hlt with e | e
  · exact ⟨idt, base, o, hlt, rfl, by rw [e]; exact hs, by rw [e]; exact hh⟩
  · exact absurd hh (e _ _ _)

theorem Pointee.retype {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : Pointee dm tenv Θ n m U c q) (hn : ∀ i, i < n → Θ' i = Θ i) :
    Pointee dm tenv Θ' n m U c q := h.agree (.of_eq hn)

theorem Pointee.mono_n {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : Pointee dm tenv Θ n m U c q) (hn : n ≤ n') : Pointee dm tenv Θ n' m U c q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  exact ⟨idt, base, o, Nat.lt_of_lt_of_le hlt hn, rfl, hs, hh⟩

/-- A pointer to a non-`const` type is one to a `const` type
(§6.3.2.3p2). -/
theorem Pointee.mono_ro {m : Mem} {U : CType} {c c' : Bool} {q : Pointer}
    (h : Pointee dm tenv Θ n m U c q) (hc : c' = false → c = false) :
    Pointee dm tenv Θ n m U c' q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, a, S, A, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨idt, base, o, hlt, rfl, hs, a, S, A, h1, h2, h3, h4, fun e => h5 (hc e), h6⟩

/-- The pointer to a subobject of the object a pointer points to
(§6.5.2.3p4, §6.5.2.1p2). -/
theorem Pointee.sub {m : Mem} {T U : CType} {c : Bool} {q : Pointer} {o : Nat}
    (h : Pointee dm tenv Θ n m T c q) (hs : Sub dm tenv T o U) :
    Pointee dm tenv Θ n m U c ⟨q.prov, q.addr + o⟩ := by
  obtain ⟨idt, base, o0, hlt, rfl, hs0, hh⟩ := h
  exact ⟨idt, base, o0 + o, hlt, by rw [Nat.add_assoc], hs0.trans hs, hh⟩

/-- The address of the object a pointer points to is a value of a pointer
(§6.2.5p28): the object lies below the end of the address range. -/
theorem Pointee.addr_lt {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : Pointee dm tenv Θ n m U c q) : q.addr < 2 ^ (8 * dm.sizeofPointer) := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  have hw := hh.wf
  obtain ⟨a, S, A, -, hp, -, -, -, -, hS, -, -, -, hlim, -⟩ := hh
  cases hp
  obtain ⟨-, s', a', -, hle, -, -⟩ := hs.bounds hw hS
  show a.base + o < _
  omega

theorem PointeeN.upd {m m' : Mem} {U : CType} {c : Bool} {q : Pointer} {id : AllocId}
    (h : PointeeN dm tenv Θ n m U c q) (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : PointeeN dm tenv Θ n m' U c q :=
  h.imp_right fun h => h.upd ho hp

theorem PointeeN.pres {m m' : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : PointeeN dm tenv Θ n m U c q) (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') :
    PointeeN dm tenv Θ n m' U c q :=
  h.imp_right fun h => h.pres hn

theorem PointeeN.agree {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : PointeeN dm tenv Θ n m U c q) (hn : Agree dm tenv Θ Θ' n m) :
    PointeeN dm tenv Θ' n m U c q :=
  h.imp_right fun h => h.agree hn

theorem PointeeN.retype {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : PointeeN dm tenv Θ n m U c q) (hn : ∀ i, i < n → Θ' i = Θ i) :
    PointeeN dm tenv Θ' n m U c q :=
  h.imp_right fun h => h.retype hn

theorem PointeeN.mono_n {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : PointeeN dm tenv Θ n m U c q) (hn : n ≤ n') : PointeeN dm tenv Θ n' m U c q :=
  h.imp_right fun h => h.mono_n hn

theorem PointeeN.mono_ro {m : Mem} {U : CType} {c c' : Bool} {q : Pointer}
    (h : PointeeN dm tenv Θ n m U c q) (hc : c' = false → c = false) :
    PointeeN dm tenv Θ n m U c' q :=
  h.imp_right fun h => h.mono_ro hc

theorem PointeeN.addr_lt {m : Mem} {U : CType} {c : Bool} {q : Pointer}
    (h : PointeeN dm tenv Θ n m U c q) : q.addr < 2 ^ (8 * dm.sizeofPointer) := by
  rcases h with rfl | h
  · exact Nat.two_pow_pos _
  · exact h.addr_lt

theorem SlotP.upd {m m' : Mem} {U : CType} {b ro : Bool} {j id : AllocId} {p : Pointer}
    (h : SlotP dm tenv Θ n m U b ro j p) (he : m'.allocs[j]? = m.allocs[j]?)
    (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : SlotP dm tenv Θ n m' U b ro j p :=
  ⟨h.1.of_eq he, fun e => (h.2 e).elim fun qv hq =>
    ⟨qv, hq.1.of_eq he, hq.2.imp_right fun h => h.upd ho hp⟩⟩

theorem SlotP.pres {m m' : Mem} {U : CType} {b ro : Bool} {id : AllocId} {p : Pointer}
    (h : SlotP dm tenv Θ n m U b ro id p) (he : m'.allocs[id]? = m.allocs[id]?)
    (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') : SlotP dm tenv Θ n m' U b ro id p :=
  ⟨h.1.of_eq he, fun e => (h.2 e).elim fun qv hq =>
    ⟨qv, hq.1.of_eq he, hq.2.imp_right fun h => h.pres hn⟩⟩

theorem SlotP.agree {m : Mem} {U : CType} {b ro : Bool} {id : AllocId} {p : Pointer}
    (h : SlotP dm tenv Θ n m U b ro id p) (hn : Agree dm tenv Θ Θ' n m) :
    SlotP dm tenv Θ' n m U b ro id p :=
  ⟨h.1, fun e => (h.2 e).elim fun qv hq => ⟨qv, hq.1, hq.2.agree hn⟩⟩

theorem SlotP.retype {m : Mem} {U : CType} {b ro : Bool} {id : AllocId} {p : Pointer}
    (h : SlotP dm tenv Θ n m U b ro id p) (hn : ∀ i, i < n → Θ' i = Θ i) :
    SlotP dm tenv Θ' n m U b ro id p :=
  ⟨h.1, fun e => (h.2 e).elim fun qv hq => ⟨qv, hq.1, hq.2.imp_right fun h => h.retype hn⟩⟩

theorem SlotP.mono_n {m : Mem} {U : CType} {b ro : Bool} {id : AllocId} {p : Pointer}
    (h : SlotP dm tenv Θ n m U b ro id p) (hn : n ≤ n') : SlotP dm tenv Θ n' m U b ro id p :=
  ⟨h.1, fun e => (h.2 e).elim fun qv hq => ⟨qv, hq.1, hq.2.imp_right fun h => h.mono_n hn⟩⟩

theorem SlotP.weaken {m : Mem} {U : CType} {b b' ro : Bool} {id : AllocId} {p : Pointer}
    (h : SlotP dm tenv Θ n m U b ro id p) (hb : b' = true → b = true) :
    SlotP dm tenv Θ n m U b' ro id p :=
  ⟨h.1, fun e => h.2 (hb e)⟩

theorem PointeeO.upd {m m' : Mem} {U : CType} {B : Nat → Bool} {q : Pointer} {id : AllocId}
    (h : PointeeO dm tenv Θ n m U B q) (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : PointeeO dm tenv Θ n m' U B q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  refine ⟨idt, base, o, hlt, rfl, hs, ?_⟩
  by_cases e : idt = id
  · subst e
    rcases hp with hp | hp
    · omega
    · exact hp _ _ _ hh
  · exact hh.of_eq (ho idt e)

theorem PointeeO.pres {m m' : Mem} {U : CType} {B : Nat → Bool} {q : Pointer}
    (h : PointeeO dm tenv Θ n m U B q) (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') :
    PointeeO dm tenv Θ n m' U B q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  exact ⟨idt, base, o, hlt, rfl, hs, hn idt hlt _ _ _ hh⟩

theorem PointeeO.agree {m : Mem} {U : CType} {B : Nat → Bool} {q : Pointer}
    (h : PointeeO dm tenv Θ n m U B q) (hn : Agree dm tenv Θ Θ' n m) :
    PointeeO dm tenv Θ' n m U B q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  rcases hn idt hlt with e | e
  · exact ⟨idt, base, o, hlt, rfl, by rw [e]; exact hs, by rw [e]; exact hh⟩
  · exact absurd hh (e _ _ _)

theorem PointeeO.retype {m : Mem} {U : CType} {B : Nat → Bool} {q : Pointer}
    (h : PointeeO dm tenv Θ n m U B q) (hn : ∀ i, i < n → Θ' i = Θ i) :
    PointeeO dm tenv Θ' n m U B q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  exact ⟨idt, base, o, hlt, rfl, by rw [hn idt hlt]; exact hs, by rw [hn idt hlt]; exact hh⟩

theorem PointeeO.mono_n {m : Mem} {U : CType} {B : Nat → Bool} {q : Pointer}
    (h : PointeeO dm tenv Θ n m U B q) (hn : n ≤ n') : PointeeO dm tenv Θ n' m U B q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  exact ⟨idt, base, o, Nat.lt_of_lt_of_le hlt hn, rfl, hs, hh⟩

/-- Fewer integer objects assigned. -/
theorem PointeeO.mono {m : Mem} {U : CType} {B B' : Nat → Bool} {q : Pointer}
    (h : PointeeO dm tenv Θ n m U B q) (hb : ∀ o, B' o = true → B o = true) :
    PointeeO dm tenv Θ n m U B' q := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  refine ⟨idt, base, o, hlt, rfl, hs, hh.mono fun j _ _ e => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e ⊢
  exact ⟨e.1, hb _ e.2⟩

theorem OutP.upd {m m' : Mem} {U : CType} {B : Nat → Bool} {j id : AllocId}
    (h : OutP dm tenv Θ n m U B j) (he : m'.allocs[j]? = m.allocs[j]?)
    (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : OutP dm tenv Θ n m' U B j :=
  ⟨h.1.of_eq he, h.2.imp_right fun h => h.upd ho hp⟩

theorem OutP.pres {m m' : Mem} {U : CType} {B : Nat → Bool} {id : AllocId}
    (h : OutP dm tenv Θ n m U B id) (he : m'.allocs[id]? = m.allocs[id]?)
    (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') : OutP dm tenv Θ n m' U B id :=
  ⟨h.1.of_eq he, h.2.imp_right fun h => h.pres hn⟩

theorem OutP.agree {m : Mem} {U : CType} {B : Nat → Bool} {id : AllocId}
    (h : OutP dm tenv Θ n m U B id) (hn : Agree dm tenv Θ Θ' n m) (ho : Θ'.op = Θ.op) :
    OutP dm tenv Θ' n m U B id := by
  unfold OutP
  rw [ho]
  exact ⟨h.1, h.2.imp_right fun h => h.agree hn⟩

theorem OutP.mono_n {m : Mem} {U : CType} {B : Nat → Bool} {id : AllocId}
    (h : OutP dm tenv Θ n m U B id) (hn : n ≤ n') : OutP dm tenv Θ n' m U B id :=
  ⟨h.1, h.2.imp_right fun h => h.mono_n hn⟩

theorem OutP.mono {m : Mem} {U : CType} {B B' : Nat → Bool} {id : AllocId}
    (h : OutP dm tenv Θ n m U B id) (hb : ∀ o, B' o = true → B o = true) :
    OutP dm tenv Θ n m U B' id :=
  ⟨h.1, h.2.imp_right fun h => h.mono hb⟩

theorem PointeeO.addr_lt {m : Mem} {U : CType} {B : Nat → Bool} {q : Pointer}
    (h : PointeeO dm tenv Θ n m U B q) : q.addr < 2 ^ (8 * dm.sizeofPointer) := by
  obtain ⟨idt, base, o, hlt, rfl, hs, hh⟩ := h
  have hw := hh.wf
  obtain ⟨a, S, A, -, hp, -, -, -, -, hS, -, -, -, hlim, -⟩ := hh
  cases hp
  obtain ⟨-, s', a', -, hle, -, -⟩ := hs.bounds hw hS
  show a.base + o < _
  omega

theorem PointeeO.of_eq {m m' : Mem} {U : CType} {B : Nat → Bool} {q : Pointer}
    (h : PointeeO dm tenv Θ n m U B q) (hm : ∀ j, j < n → m'.allocs[j]? = m.allocs[j]?)
    (hΘ : ∀ i, i < n → Θ' i = Θ i) : PointeeO dm tenv Θ' n m' U B q :=
  (h.pres fun j hj => Pres.of_eq (hm j hj)).retype hΘ

theorem OutArg.addr_lt {m : Mem} {U : CType} {q : Pointer} (h : OutArg dm tenv Θ n m U q) :
    q.addr < 2 ^ (8 * dm.sizeofPointer) := by
  rcases h with rfl | h
  · exact Nat.two_pow_pos _
  · exact h.addr_lt

theorem OutArg.of_eq {m m' : Mem} {U : CType} {q : Pointer} (h : OutArg dm tenv Θ n m U q)
    (hm : ∀ j, j < n → m'.allocs[j]? = m.allocs[j]?) (hΘ : ∀ i, i < n → Θ' i = Θ i) :
    OutArg dm tenv Θ' n m' U q :=
  h.imp_right fun h => h.of_eq hm hΘ

theorem OutArg.upd {m m' : Mem} {U : CType} {q : Pointer} {id : AllocId}
    (h : OutArg dm tenv Θ n m U q) (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hn : n ≤ id) : OutArg dm tenv Θ n m' U q :=
  h.imp_right fun h => h.upd ho (.inl hn)

theorem OutDone.of_eq {m m' : Mem} {U : CType} {q : Pointer} (h : OutDone dm tenv Θ n m U q)
    (hm : ∀ j, j < n → m'.allocs[j]? = m.allocs[j]?) (hΘ : ∀ i, i < n → Θ' i = Θ i) :
    OutDone dm tenv Θ' n m' U q :=
  h.imp_right fun h => h.of_eq hm hΘ

theorem OutDone.pres {m m' : Mem} {U : CType} {q : Pointer} (h : OutDone dm tenv Θ n m U q)
    (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') : OutDone dm tenv Θ n m' U q :=
  h.imp_right fun h => h.pres hn

/-! ### What `__counted_by` adds -/

/-- A count is an integer the program does not assign. -/
theorem Var.frozen_agg {v : Var} (h : v.frozen = true) : v.agg = none := by
  simp only [Var.frozen, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.2

theorem Var.frozen_ro {v : Var} (h : v.frozen = true) : v.ro = true := by
  simp only [Var.frozen, Bool.and_eq_true] at h
  exact h.1.2

theorem Var.not_frozen_agg {v : Var} {T : CType} (h : v.agg = some T) : v.frozen = false := by
  simp [Var.frozen, h]

theorem Var.not_frozen_ro {v : Var} (h : v.ro = false) : v.frozen = false := by
  simp [Var.frozen, h]

theorem Var.not_frozen_fix {v : Var} (h : v.fix = false) : v.frozen = false := by
  simp [Var.frozen, h]

/-- A function is not an object (§6.2.5p1). -/
theorem okType_fn {d : Nat} {U : CType} (h : isFn U = true) : okType dm tenv d U = false := by
  cases U <;> cases d <;> simp_all [isFn, okType]

theorem Var.gty_eq {v : Var} (h : v.frozen = false) : v.gty = v.ty := by
  simp [Var.gty, h]

theorem Var.gty_frozen {v : Var} (h : v.frozen = true) : v.gty = .void := by
  simp [Var.gty, h]

theorem Var.frozen_congr {v w : Var} (hl : v.agg = w.agg) (hr : v.rof = w.rof) :
    v.frozen = w.frozen := by
  simp only [Var.rof, Prod.mk.injEq] at hr
  simp only [Var.frozen, hl, hr.1, hr.2.1]

theorem Fixed.of_eq {m m' : Mem} {k : IntKind} {K : Int} {id : AllocId} (h : Fixed dm m k K id)
    (he : m'.allocs[id]? = m.allocs[id]?) : Fixed dm m' k K id := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rw [he]; exact h1, h2⟩

theorem Elems.upd {m m' : Mem} {U : CType} {ro : Bool} {K : Int} {j id : AllocId}
    (h : Elems dm tenv Θ n m U ro K j) (he : m'.allocs[j]? = m.allocs[j]?)
    (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : Elems dm tenv Θ n m' U ro K j := by
  obtain ⟨qv, s, al, h1, h2, ha, h3⟩ := h
  exact ⟨qv, s, al, h1.of_eq he, h2, ha, fun i hi => (h3 i hi).upd ho hp⟩

theorem Elems.pres {m m' : Mem} {U : CType} {ro : Bool} {K : Int} {id : AllocId}
    (h : Elems dm tenv Θ n m U ro K id) (he : m'.allocs[id]? = m.allocs[id]?)
    (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') : Elems dm tenv Θ n m' U ro K id := by
  obtain ⟨qv, s, al, h1, h2, ha, h3⟩ := h
  exact ⟨qv, s, al, h1.of_eq he, h2, ha, fun i hi => (h3 i hi).pres hn⟩

theorem Elems.agree {m : Mem} {U : CType} {ro : Bool} {K : Int} {id : AllocId}
    (h : Elems dm tenv Θ n m U ro K id) (hn : Agree dm tenv Θ Θ' n m) :
    Elems dm tenv Θ' n m U ro K id := by
  obtain ⟨qv, s, al, h1, h2, ha, h3⟩ := h
  exact ⟨qv, s, al, h1, h2, ha, fun i hi => (h3 i hi).agree hn⟩

theorem Elems.mono_n {m : Mem} {U : CType} {ro : Bool} {K : Int} {id : AllocId}
    (h : Elems dm tenv Θ n m U ro K id) (hn : n ≤ n') : Elems dm tenv Θ n' m U ro K id := by
  obtain ⟨qv, s, al, h1, h2, ha, h3⟩ := h
  exact ⟨qv, s, al, h1, h2, ha, fun i hi => (h3 i hi).mono_n hn⟩

/-- `__counted_by` says nothing of an entry that is neither a count nor a
pointer. -/
theorem Extra.triv {m : Mem} {v : Var} {id : AllocId} (hfz : v.frozen = false)
    (hnp : ∀ q U, v.agg ≠ some (.pointer q U)) : Extra dm tenv Θ n m v id :=
  ⟨fun h => (by rw [hfz] at h; cases h), fun _ q U _ hl => absurd hl (hnp q U),
    fun q U _ hl => absurd hl (hnp q U), fun q U hl => absurd hl (hnp q U),
    fun q U _ hl => absurd hl (hnp q U)⟩

/-- Nor of one that is not declared with it, and is not an
out-parameter or a pointer to a function. -/
theorem Extra.plain {m : Mem} {v : Var} {id : AllocId} (hfx : v.fix = false)
    (hcn : v.cnt = none) (hout : v.out = false)
    (hro : ∀ q U, v.agg = some (.pointer q U) → v.ro = q.const) (hfn : v.fn = false) :
    Extra dm tenv Θ n m v id :=
  ⟨fun h => (by rw [Var.not_frozen_fix hfx] at h; cases h),
    fun c _ _ e => (by rw [hcn] at e; cases e), fun _ _ e => (by rw [hout] at e; cases e), hro,
    fun _ _ e => (by rw [hfn] at e; cases e)⟩

theorem Extra.upd {m m' : Mem} {v : Var} {j id : AllocId} (h : Extra dm tenv Θ n m v j)
    (he : m'.allocs[j]? = m.allocs[j]?) (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : Extra dm tenv Θ n m' v j :=
  ⟨fun hf => (h.1 hf).of_eq he,
    fun c q U hc hl hi => ⟨(h.2.1 c q U hc hl hi).1.upd he ho hp, (h.2.1 c q U hc hl hi).2⟩,
    fun q U hc hl => ⟨(h.2.2.1 q U hc hl).1, (h.2.2.1 q U hc hl).2.upd he ho hp⟩, h.2.2.2.1,
    fun q U hf hl => (h.2.2.2.2 q U hf hl).imp fun _ h => ⟨h.1, h.2.of_eq he⟩⟩

theorem Extra.pres {m m' : Mem} {v : Var} {id : AllocId} (h : Extra dm tenv Θ n m v id)
    (he : m'.allocs[id]? = m.allocs[id]?) (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') :
    Extra dm tenv Θ n m' v id :=
  ⟨fun hf => (h.1 hf).of_eq he,
    fun c q U hc hl hi => ⟨(h.2.1 c q U hc hl hi).1.pres he hn, (h.2.1 c q U hc hl hi).2⟩,
    fun q U hc hl => ⟨(h.2.2.1 q U hc hl).1, (h.2.2.1 q U hc hl).2.pres he hn⟩, h.2.2.2.1,
    fun q U hf hl => (h.2.2.2.2 q U hf hl).imp fun _ h => ⟨h.1, h.2.of_eq he⟩⟩

theorem Extra.agree {m : Mem} {v : Var} {id : AllocId} (h : Extra dm tenv Θ n m v id)
    (hn : Agree dm tenv Θ Θ' n m) (hc : ∀ c, Θ'.cnt c = Θ.cnt c) (hop : Θ'.op = Θ.op)
    (hfn : Θ'.fn = Θ.fn) :
    Extra dm tenv Θ' n m v id :=
  ⟨fun hf => (by rw [hc]; exact h.1 hf),
    fun c q U hcn hl hi => (by
      rw [hc, hop]; exact ⟨(h.2.1 c q U hcn hl hi).1.agree hn, (h.2.1 c q U hcn hl hi).2⟩),
    fun q U hc hl => ⟨(h.2.2.1 q U hc hl).1, (h.2.2.1 q U hc hl).2.agree hn hop⟩, h.2.2.2.1,
    fun q U hf hl => by rw [hfn]; exact h.2.2.2.2 q U hf hl⟩

theorem Extra.mono_n {m : Mem} {v : Var} {id : AllocId} (h : Extra dm tenv Θ n m v id)
    (hn : n ≤ n') : Extra dm tenv Θ n' m v id :=
  ⟨h.1, fun c q U hc hl hi => ⟨(h.2.1 c q U hc hl hi).1.mono_n hn, (h.2.1 c q U hc hl hi).2⟩,
    fun q U hc hl => ⟨(h.2.2.1 q U hc hl).1, (h.2.2.1 q U hc hl).2.mono_n hn⟩, h.2.2.2⟩

/-! ### The object of an entry -/

/-- An entry is a pointer, or it is not. -/
theorem Var.ptr_cases (v : Var) :
    (∃ q U, v.agg = some (.pointer q U)) ∨ ∀ q U, v.agg ≠ some (.pointer q U) := by
  cases h : v.agg with
  | none => exact .inr fun _ _ e => by cases e
  | some T =>
    cases T with
    | pointer q U => exact .inl ⟨q, U, rfl⟩
    | _ => exact .inr fun _ _ e => by cases e

/-- The object of an entry of pointer type. -/
theorem Slot.ptr_iffx {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {q : Quals} {U : CType}
    (hl : v.agg = some (.pointer q U)) :
    Slot dm tenv Θ n m v id p ↔
      (Θ id = v.ty ∧ SlotP dm tenv Θ n m U (v.init && v.cnt.isNone) v.ro id p) ∧
        Extra dm tenv Θ n m v id := by
  unfold Slot
  rw [Var.gty_eq (Var.not_frozen_agg hl)]
  simp only [hl]

/-- The object of an entry of pointer type that is not declared with
`__counted_by` and is not an out-parameter. -/
theorem Slot.ptr_iff {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {q : Quals} {U : CType}
    (hl : v.agg = some (.pointer q U)) (hc : v.cnt = none) (ho : v.out = false)
    (hro : v.ro = q.const) (hfn : v.fn = false) :
    Slot dm tenv Θ n m v id p ↔ Θ id = v.ty ∧ SlotP dm tenv Θ n m U v.init v.ro id p := by
  rw [Slot.ptr_iffx hl, hc]
  simp only [Option.isNone_none, Bool.and_true]
  exact ⟨fun h => h.1, fun h => ⟨h, fun hf => (by rw [Var.not_frozen_agg hl] at hf; cases hf),
    fun c _ _ e => (by rw [hc] at e; cases e), fun _ _ e => (by rw [ho] at e; cases e),
    fun q' U' e => by rw [hl] at e; cases e; exact hro, fun _ _ e => by rw [hfn] at e; cases e⟩⟩

/-- An entry of pointer type is `const` where the type it points to is. -/
theorem Slot.ro_ptr {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {q : Quals} {U : CType}
    (h : Slot dm tenv Θ n m v id p) (hl : v.agg = some (.pointer q U)) : v.ro = q.const :=
  ((Slot.ptr_iffx hl).1 h).2.2.2.2.1 q U hl

/-- The object of an entry that is not a pointer. -/
theorem Slot.obj_iffx {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (hnp : ∀ q U, v.agg ≠ some (.pointer q U)) :
    Slot dm tenv Θ n m v id p ↔
      (Θ id = v.gty ∧ HoldsG dm tenv m v.ty v.ini v.ro id p) ∧ Extra dm tenv Θ n m v id := by
  unfold Slot
  split
  · rename_i q U heq
    exact absurd heq (hnp q U)
  · rfl

/-- The object of an entry that is neither a pointer nor a count. -/
theorem Slot.obj_iff {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (hnp : ∀ q U, v.agg ≠ some (.pointer q U)) (hfz : v.frozen = false) :
    Slot dm tenv Θ n m v id p ↔ Θ id = v.ty ∧ HoldsG dm tenv m v.ty v.ini v.ro id p := by
  rw [Slot.obj_iffx hnp, Var.gty_eq hfz]
  exact ⟨fun h => h.1, fun h => ⟨h, Extra.triv hfz hnp⟩⟩

/-- The allocation of an object of a scope. -/
theorem Slot.alloc {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) :
    ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.kind = .object := by
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · obtain ⟨⟨-, ⟨a, h1, h2, -, h4, -⟩, -⟩, -⟩ := (Slot.ptr_iffx hl).1 h
    exact ⟨a, h1, h2, h4⟩
  · obtain ⟨⟨-, a, S, A, h1, h2, -, h4, -⟩, -⟩ := (Slot.obj_iffx hnp).1 h
    exact ⟨a, h1, h2, h4⟩

theorem Slot.prov {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) : p.prov = .alloc id := by
  obtain ⟨a, -, rfl, -⟩ := h.alloc; rfl

/-- What `__counted_by` says of the object of an entry. -/
theorem Slot.extra {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) : Extra dm tenv Θ n m v id := h.2

/-- The object of an entry when another allocation has changed
(`Pointee.upd`). -/
theorem Slot.upd {m m' : Mem} {v : Var} {j id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v j p) (hj : j ≠ id)
    (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : Slot dm tenv Θ n m' v j p := by
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.ptr_iffx hl).1 h
    exact (Slot.ptr_iffx hl).2 ⟨⟨hs, h1.upd (ho j hj) ho hp⟩, hx.upd (ho j hj) ho hp⟩
  · obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.obj_iffx hnp).1 h
    exact (Slot.obj_iffx hnp).2 ⟨⟨hs, h1.of_eq (ho j hj)⟩, hx.upd (ho j hj) ho hp⟩

/-- The object of an entry when every allocation keeps what it held, and
those that hold pointers and counts are as they were. -/
theorem Slot.pres {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (hp : Pres dm tenv (Θ id) id m m')
    (hptr : okType dm tenv depth (Θ id) = false → m'.allocs[id]? = m.allocs[id]?)
    (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m') : Slot dm tenv Θ n m' v id p := by
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.ptr_iffx hl).1 h
    have hty : v.ty = .pointer q U := by simp only [Var.ty, hl]
    have he := hptr (by rw [hs, hty]; exact okType_pointer q U)
    exact (Slot.ptr_iffx hl).2 ⟨⟨hs, h1.pres he hn⟩, hx.pres he hn⟩
  · cases hfz : v.frozen with
    | true =>
      obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.obj_iffx hnp).1 h
      have he := hptr (by rw [hs, Var.gty_frozen hfz]; exact okType_void)
      exact (Slot.obj_iffx hnp).2 ⟨⟨hs, h1.of_eq he⟩, hx.pres he hn⟩
    | false =>
      obtain ⟨hs, h1⟩ := (Slot.obj_iff hnp hfz).1 h
      have h1' := hp _ _ _ (by rw [hs]; exact h1)
      rw [hs] at h1'
      exact (Slot.obj_iff hnp hfz).2 ⟨hs, h1'⟩

theorem Slot.of_eq {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (he : m'.allocs[id]? = m.allocs[id]?)
    (hn : ∀ i, i < n → m'.allocs[i]? = m.allocs[i]?) : Slot dm tenv Θ n m' v id p :=
  h.pres (Pres.of_eq he) (fun _ => he) fun j hj => Pres.of_eq (hn j hj)

/-- Another typing that agrees on the object and on the allocations
pointers may point to, where what `__counted_by` says holds of it too. -/
theorem Slot.retype_with {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (he : Θ' id = Θ id) (hn : Agree dm tenv Θ Θ' n m)
    (hx' : Extra dm tenv Θ' n m v id) : Slot dm tenv Θ' n m v id p := by
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · obtain ⟨⟨hs, h1⟩, -⟩ := (Slot.ptr_iffx hl).1 h
    exact (Slot.ptr_iffx hl).2 ⟨⟨he.trans hs, h1.agree hn⟩, hx'⟩
  · obtain ⟨⟨hs, h1⟩, -⟩ := (Slot.obj_iffx hnp).1 h
    exact (Slot.obj_iffx hnp).2 ⟨⟨he.trans hs, h1⟩, hx'⟩

/-- Another typing that agrees on the object, on the allocations pointers
may point to, and on the counts. -/
theorem Slot.agree {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (he : Θ' id = Θ id) (hn : Agree dm tenv Θ Θ' n m)
    (hc : ∀ c, Θ'.cnt c = Θ.cnt c) (hop : Θ'.op = Θ.op) (hfn : Θ'.fn = Θ.fn) :
    Slot dm tenv Θ' n m v id p :=
  h.retype_with he hn (h.2.agree hn hc hop hfn)

theorem Slot.retype {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (he : Θ' id = Θ id) (hn : ∀ i, i < n → Θ' i = Θ i)
    (hc : ∀ c, Θ'.cnt c = Θ.cnt c) (hop : Θ'.op = Θ.op) (hfn : Θ'.fn = Θ.fn) :
    Slot dm tenv Θ' n m v id p :=
  h.agree he (.of_eq hn) hc hop hfn

/-- Another typing for an entry of which `__counted_by` says nothing, and
that is not an out-parameter or a pointer to a function. -/
theorem Slot.retype_plain {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (hfx : v.fix = false) (hcn : v.cnt = none)
    (hout : v.out = false) (hfn : v.fn = false)
    (he : Θ' id = Θ id) (hn : ∀ i, i < n → Θ' i = Θ i) : Slot dm tenv Θ' n m v id p :=
  h.retype_with he (.of_eq hn) (Extra.plain hfx hcn hout h.extra.2.2.2.1 hfn)

theorem Slot.mono_n {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (hn : n ≤ n') : Slot dm tenv Θ n' m v id p := by
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.ptr_iffx hl).1 h
    exact (Slot.ptr_iffx hl).2 ⟨⟨hs, h1.mono_n hn⟩, hx.mono_n hn⟩
  · obtain ⟨hh, hx⟩ := (Slot.obj_iffx hnp).1 h
    exact (Slot.obj_iffx hnp).2 ⟨hh, hx.mono_n hn⟩

/-- The object of an entry of a scope may be read. -/
theorem Slot.toR {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (hl : v.agg = none) : HoldsR dm m v.kind v.init id p := by
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
  have h1 := ((Slot.obj_iffx hnp).1 h).1.2
  simp only [Var.ty, Var.ini, hl] at h1
  exact h1.toHoldsR

/-- The integer object of an entry the program may assign. -/
theorem Slot.toHolds {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (hl : v.agg = none) (hro : v.ro = false) :
    Holds dm m v.kind v.init id p := by
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
  have h1 := ((Slot.obj_iffx hnp).1 h).1.2
  simp only [Var.ty, Var.ini, hl, hro] at h1
  exact h1.toHolds

/-- The aggregate of an entry of a scope. -/
theorem Slot.toG {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {T : CType}
    (h : Slot dm tenv Θ n m v id p) (hl : v.agg = some T) (hnp : ∀ q U, T ≠ .pointer q U) :
    Θ id = T ∧ HoldsG dm tenv m T v.has v.ro id p := by
  have hnp' : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by
    rw [hl] at e
    exact hnp q U (Option.some.inj e)
  have h1 := (Slot.obj_iff hnp' (Var.not_frozen_agg hl)).1 h
  simpa only [Var.ty, Var.ini, hl] using h1

theorem Slot.ofHoldsG {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {T : CType}
    (hl : v.agg = some T) (hnp : ∀ q U, T ≠ .pointer q U) (hs : Θ id = T)
    (h : HoldsG dm tenv m T v.has v.ro id p) : Slot dm tenv Θ n m v id p := by
  have hnp' : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by
    rw [hl] at e
    exact hnp q U (Option.some.inj e)
  refine (Slot.obj_iff hnp' (Var.not_frozen_agg hl)).2 ?_
  simpa only [Var.ty, Var.ini, hl] using And.intro hs h

/-- An integer object as the object of an entry of integer type that is
not a count. -/
theorem Slot.ofInt {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (hl : v.agg = none)
    (hfz : v.frozen = false) (hs : Θ id = .int v.kind)
    (h : HoldsG dm tenv m (.int v.kind) (fun _ => v.init) v.ro id p) :
    Slot dm tenv Θ n m v id p := by
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
  refine (Slot.obj_iff hnp hfz).2 ?_
  simpa only [Var.ty, Var.ini, hl] using And.intro hs h

/-- The integer object of an entry after a store into it. -/
theorem Slot.setHolds {m m' : Mem} {v v' : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m v id p) (hl : v.agg = none) (hl' : v'.agg = none)
    (hk : v'.kind = v.kind) (hfz : v.frozen = false) (hfz' : v'.frozen = false)
    (h' : Holds dm m' v.kind v'.init id p) :
    Slot dm tenv Θ n m' v' id p := by
  have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
  obtain ⟨hs, h1⟩ := (Slot.obj_iff hnp hfz).1 h
  simp only [Var.ty, Var.ini, hl] at hs h1
  refine Slot.ofInt hl' hfz' (by rw [hk]; exact hs) ?_
  rw [hk]
  refine HoldsG.ofHoldsR h1 h'.toR fun _ a ha => ?_
  obtain ⟨a', g1, -, -, -, g5, -⟩ := h'
  rw [g1] at ha
  cases ha
  exact g5

/-- An object the program does not assign, made read-only (§6.7.3p6): it
is the object of its entry as before. -/
theorem Slot.readOnly {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer} {a : Allocation}
    (h : Slot dm tenv Θ n m v id p) (hnp : ∀ q U, v.agg ≠ some (.pointer q U))
    (hro : v.ro = true) (ha : m.allocs[id]? = some a)
    (ha' : m'.allocs[id]? = some { a with readOnly := true }) : Slot dm tenv Θ n m' v id p := by
  obtain ⟨⟨hs, a0, S, A, h1, h2, h3, h4, -, h6⟩, hx⟩ := (Slot.obj_iffx hnp).1 h
  rw [ha] at h1
  cases h1
  refine (Slot.obj_iffx hnp).2
    ⟨⟨hs, _, S, A, ha', h2, h3, h4, (fun e => by rw [hro] at e; cases e), h6⟩,
      fun hf => ?_, fun _ q U _ hl => absurd hl (hnp q U), fun q U _ hl => absurd hl (hnp q U),
      fun q U hl => absurd hl (hnp q U), fun q U _ hl => absurd hl (hnp q U)⟩
  obtain ⟨a1, g1, g2⟩ := hx.1 hf
  rw [ha] at g1
  cases g1
  exact ⟨_, ha', g2⟩

theorem Var.ini_le {v w : Var} (hl : v.agg = w.agg) (hi : v.init = true → w.init = true)
    (hd : ∀ i, v.has i = true → w.has i = true) (o : Nat) : v.ini o = true → w.ini o = true := by
  cases h : w.agg with
  | none => simpa only [Var.ini, hl, h] using hi
  | some T => simpa only [Var.ini, hl, h] using hd o

/-- An entry with the same type and the same name that claims no more. -/
theorem Slot.weaken {m : Mem} {v w : Var} {id : AllocId} {p : Pointer}
    (h : Slot dm tenv Θ n m w id p)
    (hk : v.kind = w.kind) (hl : v.agg = w.agg) (hr : v.rof = w.rof) (hnm : v.name = w.name)
    (hi : v.init = true → w.init = true) (hd : ∀ i, v.has i = true → w.has i = true) :
    Slot dm tenv Θ n m v id p := by
  have hty : v.ty = w.ty := by simp only [Var.ty, hl, hk]
  have hfz := Var.frozen_congr hl hr
  have hgty : v.gty = w.gty := by simp only [Var.gty, hfz, hty]
  simp only [Var.rof, Prod.mk.injEq] at hr
  obtain ⟨hro, -, hcnt, hval, hout, hfn, -⟩ := hr
  have hx' : Extra dm tenv Θ n m w id → Extra dm tenv Θ n m v id := fun hx =>
    ⟨fun hf => (by rw [hk, hnm, hval]; exact hx.1 (hfz ▸ hf)),
      fun c q U hc hl' hi' => (by
        rw [hro]; exact hx.2.1 c q U (hcnt ▸ hc) (hl ▸ hl') (hi hi')),
      fun q U ho hl' => ⟨hro ▸ (hx.2.2.1 q U (hout ▸ ho) (hl ▸ hl')).1,
        (hx.2.2.1 q U (hout ▸ ho) (hl ▸ hl')).2.mono hd⟩,
      fun q U hl' => hro ▸ hx.2.2.2.1 q U (hl ▸ hl'),
      fun q U hf hl' => hnm ▸ hx.2.2.2.2 q U (hfn ▸ hf) (hl ▸ hl')⟩
  rcases w.ptr_cases with ⟨q, U, hw⟩ | hnp
  · obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.ptr_iffx hw).1 h
    exact (Slot.ptr_iffx (hl.trans hw)).2
      ⟨⟨hs.trans hty.symm, by
        rw [hro]
        exact h1.weaken fun e => by
          simp only [Bool.and_eq_true] at e ⊢
          exact ⟨hi e.1, hcnt ▸ e.2⟩⟩, hx' hx⟩
  · obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.obj_iffx hnp).1 h
    refine (Slot.obj_iffx fun q U e => hnp q U (hl.symm.trans e)).2
      ⟨⟨hs.trans hgty.symm, ?_⟩, hx' hx⟩
    rw [hty, hro]
    exact h1.mono fun o _ _ => Var.ini_le hl hi hd o

/-! ### Entries -/

theorem Ent.slot {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Ent dm tenv Θ n m v id p)
    (ha : v.adr = none) : Slot dm tenv Θ n m v id p := by
  unfold Ent at h; rw [ha] at h; exact h

theorem Ent.of_slot {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Slot dm tenv Θ n m v id p)
    (ha : v.adr = none) : Ent dm tenv Θ n m v id p := by
  unfold Ent; rw [ha]; exact h

theorem Ent.adr {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {r : Adr}
    (h : Ent dm tenv Θ n m v id p) (ha : v.adr = some r) : AdrSlot dm Θ m r id p := by
  unfold Ent at h; rw [ha] at h; exact h.2

theorem Ent.adr_agg {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {r : Adr}
    (h : Ent dm tenv Θ n m v id p) (ha : v.adr = some r) : v.agg = none := by
  unfold Ent at h; rw [ha] at h; exact h.1

theorem Ent.of_adr {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {r : Adr}
    (hl : v.agg = none) (h : AdrSlot dm Θ m r id p) (ha : v.adr = some r) :
    Ent dm tenv Θ n m v id p := by
  unfold Ent; rw [ha]; exact ⟨hl, h⟩

theorem Ent.alloc {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Ent dm tenv Θ n m v id p) :
    ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.kind = .object := by
  cases ha : v.adr with
  | none => exact (h.slot ha).alloc
  | some r =>
    obtain ⟨⟨a, h1, h2, -, h4, -⟩, -⟩ := h.adr ha
    exact ⟨a, h1, h2, h4⟩

theorem Ent.prov {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Ent dm tenv Θ n m v id p) :
    p.prov = .alloc id := by
  obtain ⟨a, -, rfl, -⟩ := h.alloc; rfl

theorem AdrSlot.of_eq {m m' : Mem} {r : Adr} {id : AllocId} {p : Pointer}
    (h : AdrSlot dm Θ m r id p) (he : m'.allocs[id]? = m.allocs[id]?) : AdrSlot dm Θ m' r id p := by
  refine ⟨h.1.of_eq he, ?_⟩
  cases r with
  | free => exact h.2
  | held r =>
    obtain ⟨-, h1, q, h2, h3⟩ := h
    exact ⟨h1, q, h2, h3.of_eq he⟩
  | lock => exact h.2

/-- The object of an entry when another allocation has changed
(`Slot.upd`). -/
theorem Ent.upd {m m' : Mem} {v : Var} {j id : AllocId} {p : Pointer}
    (h : Ent dm tenv Θ n m v j p) (hj : j ≠ id)
    (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?)
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m') : Ent dm tenv Θ n m' v j p := by
  cases ha : v.adr with
  | none => exact .of_slot ((h.slot ha).upd hj ho hp) ha
  | some r => exact .of_adr (h.adr_agg ha) ((h.adr ha).of_eq (ho j hj)) ha

/-- The object of an entry when every allocation keeps what it held
(`Slot.pres`), and an object for a pointer stays one. -/
theorem Ent.pres {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Ent dm tenv Θ n m v id p) (hp : Pres dm tenv (Θ id) id m m')
    (hptr : okType dm tenv depth (Θ id) = false → m'.allocs[id]? = m.allocs[id]?)
    (hn : ∀ j, j < n → Pres dm tenv (Θ j) j m m')
    (hcell : ∀ p, CellP dm m id p → CellP dm m' id p) : Ent dm tenv Θ n m' v id p := by
  cases ha : v.adr with
  | none => exact .of_slot ((h.slot ha).pres hp hptr hn) ha
  | some r =>
    refine .of_adr (h.adr_agg ha) ?_ ha
    have h' := h.adr ha
    cases r with
    | free => exact ⟨hcell p h'.1, h'.2⟩
    | held r => exact h'.of_eq (hptr (by rw [h'.2.1]; exact okType_void))
    | lock => exact ⟨hcell p h'.1, h'.2⟩

/-- Another typing that agrees on the object, on the allocations pointers
may point to, on the counts, and on the address the elaborator's object
holds. -/
theorem Ent.retype {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Ent dm tenv Θ n m v id p) (he : Θ' id = Θ id) (hn : ∀ i, i < n → Θ' i = Θ i)
    (hc : ∀ c, Θ'.cnt c = Θ.cnt c) (hop : Θ'.op = Θ.op) (hfn : Θ'.fn = Θ.fn)
    (hadr : Θ'.adr = Θ.adr) : Ent dm tenv Θ' n m v id p := by
  cases ha : v.adr with
  | none => exact .of_slot ((h.slot ha).retype he hn hc hop hfn) ha
  | some r =>
    refine .of_adr (h.adr_agg ha) ?_ ha
    have h' := h.adr ha
    cases r with
    | free => exact ⟨h'.1, he.trans h'.2⟩
    | held r => exact ⟨h'.1, he.trans h'.2.1, by rw [hadr]; exact h'.2.2⟩
    | lock => exact ⟨h'.1, he.trans h'.2⟩

/-- Another typing for an entry of which `__counted_by` says nothing, and
that is no out-parameter, no pointer to a function and does not hold an
address the check knows. -/
theorem Ent.retype_plain {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Ent dm tenv Θ n m v id p) (hfx : v.fix = false) (hcn : v.cnt = none)
    (hout : v.out = false) (hfn : v.fn = false) (hadr : ∀ r, v.adr ≠ some (.held r))
    (he : Θ' id = Θ id) (hn : ∀ i, i < n → Θ' i = Θ i) : Ent dm tenv Θ' n m v id p := by
  cases ha : v.adr with
  | none => exact .of_slot ((h.slot ha).retype_plain hfx hcn hout hfn he hn) ha
  | some r =>
    refine .of_adr (h.adr_agg ha) ?_ ha
    have h' := h.adr ha
    cases r with
    | free => exact ⟨h'.1, he.trans h'.2⟩
    | held r => exact absurd ha (hadr r)
    | lock => exact ⟨h'.1, he.trans h'.2⟩

theorem Ent.mono_n {m : Mem} {v : Var} {id : AllocId} {p : Pointer}
    (h : Ent dm tenv Θ n m v id p) (hn : n ≤ n') : Ent dm tenv Θ n' m v id p := by
  cases ha : v.adr with
  | none => exact .of_slot ((h.slot ha).mono_n hn) ha
  | some r => exact .of_adr (h.adr_agg ha) (h.adr ha) ha

theorem Var.adr_congr {v w : Var} (hr : v.rof = w.rof) : v.adr = w.adr := by
  simp only [Var.rof, Prod.mk.injEq] at hr
  exact hr.2.2.2.2.2.2

/-- An entry with the same type and the same name that claims no more
(`Slot.weaken`). -/
theorem Ent.weaken {m : Mem} {v w : Var} {id : AllocId} {p : Pointer}
    (h : Ent dm tenv Θ n m w id p)
    (hk : v.kind = w.kind) (hl : v.agg = w.agg) (hr : v.rof = w.rof) (hnm : v.name = w.name)
    (hi : v.init = true → w.init = true) (hd : ∀ i, v.has i = true → w.has i = true) :
    Ent dm tenv Θ n m v id p := by
  have hadr := Var.adr_congr hr
  cases ha : w.adr with
  | none => exact .of_slot ((h.slot ha).weaken hk hl hr hnm hi hd) (hadr.trans ha)
  | some r => exact .of_adr (hl.trans (h.adr_agg ha)) (h.adr ha) (hadr.trans ha)

/-- An entry a name finds is one of the program. -/
theorem Scope.find_cons_eq {w v : Var} {Γ : Scope} {x : Ident} (hx : (w.name == x) = true)
    (h : Scope.find (w :: Γ) x = some v) : w.adr = none ∧ w = v := by
  simp only [Scope.find, hx, ↓reduceIte] at h
  split at h
  · rename_i ha
    cases h
    exact ⟨by simpa using ha, rfl⟩
  · cases h

theorem Scope.find_cons_ne {w : Var} {Γ : Scope} {x : Ident} (hx : (w.name == x) = false) :
    Scope.find (w :: Γ) x = Scope.find Γ x := by
  simp only [Scope.find, hx, Bool.false_eq_true, ↓reduceIte]

/-- A name finds the innermost entry of that name (§6.2.1p4) in a scope
without the elaborator's object. -/
theorem Scope.find_eq_find? {x : Ident} : ∀ {Γ : Scope}, (∀ v ∈ Γ, v.adr = none) →
    Scope.find Γ x = List.find? (fun v => v.name == x) Γ
  | [], _ => rfl
  | v :: Γ, h => by
    have ih := Scope.find_eq_find? (x := x) fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp only [Scope.find, List.find?_cons, h v List.mem_cons_self, Option.isNone_none, ↓reduceIte, ih]
    cases v.name == x <;> rfl

theorem Scope.find_mem : ∀ {Γ : Scope} {x : Ident} {w : Var}, Γ.find x = some w → w ∈ Γ
  | [], _, _, h => by simp [Scope.find] at h
  | v :: Γ, x, w, h => by
    cases hv : (v.name == x) with
    | true =>
      obtain ⟨-, rfl⟩ := Scope.find_cons_eq hv h
      exact List.mem_cons_self
    | false => exact List.mem_cons_of_mem _ (Scope.find_mem (by rwa [Scope.find_cons_ne hv] at h))

/-- What a name finds is an entry of the scope that is an object of the
program. -/
theorem Scope.find_adr : ∀ {Γ : Scope} {x : Ident} {w : Var}, Γ.find x = some w → w.adr = none
  | [], _, _, h => by simp [Scope.find] at h
  | v :: Γ, x, w, h => by
    cases hv : (v.name == x) with
    | true =>
      obtain ⟨ha, rfl⟩ := Scope.find_cons_eq hv h
      exact ha
    | false => exact Scope.find_adr (by rwa [Scope.find_cons_ne hv] at h)

theorem AtOK.of_ptr {m m' : Mem} {v : Var} {id : AllocId} {env : Env} (h : AtOK dm m v id env)
    (he : ∀ q U, v.agg = some (.pointer q U) → m'.allocs[id]? = m.allocs[id]?) :
    AtOK dm m' v id env := fun hi ho x k ht => by
  obtain ⟨⟨q, U, hl⟩, a, h1, h2⟩ := h hi ho x k ht
  exact ⟨⟨q, U, hl⟩, a, h1, h2.of_eq (he q U hl)⟩

theorem AtOK.of_eq {m m' : Mem} {v : Var} {id : AllocId} {env : Env} (h : AtOK dm m v id env)
    (he : m'.allocs[id]? = m.allocs[id]?) : AtOK dm m' v id env :=
  h.of_ptr fun _ _ _ => he

/-- An entry that is assigned, or that points to no object of the
function, has nothing to say. -/
theorem AtOK.none {m : Mem} {v : Var} {id : AllocId} {env : Env} (h : v.init = true ∨ v.tgt = none) :
    AtOK dm m v id env := fun hi _ x k ht => by
  rcases h with h | h
  · rw [hi] at h; cases h
  · rw [ht] at h; cases h

/-- What holds of a stronger entry (`Le`). -/
theorem AtOK.weaken {m : Mem} {v w : Var} {id : AllocId} {env : Env} (h : AtOK dm m w id env)
    (hagg : v.agg = w.agg) (hout : v.out = w.out)
    (hl : v.init = false → ∀ a, v.tgt = some a → w.tgt = some a ∧ w.init = false) :
    AtOK dm m v id env := fun hi ho x k ht => by
  obtain ⟨h1, h2⟩ := hl hi _ ht
  obtain ⟨⟨q, U, hq⟩, h3⟩ := h h2 (hout ▸ ho) x k h1
  exact ⟨⟨q, U, hagg.trans hq⟩, h3⟩

theorem Vars.weaken {m : Mem} : ∀ {Γ Δ : Scope} {env : Env}, Le Γ Δ →
    Vars dm tenv Θ n m Δ env → Vars dm tenv Θ n m Γ env
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | v :: Γ, w :: Δ, (x, p) :: env, hl, h => by
    obtain ⟨hn, hk, hlen, hro, hi, hd, htg, hl'⟩ := hl
    obtain ⟨hx, ⟨id, hh, hid, hat⟩, ht⟩ := h
    exact ⟨hn.trans hx, ⟨id, hh.weaken hk hlen hro hn hi hd, hid, hat.weaken hlen (congrArg (fun r => r.2.2.2.2.1) hro) htg⟩,
      Vars.weaken hl' ht⟩

/-- A memory in which every object of the environment keeps what it held
(`Slot.pres`). -/
theorem Vars.pres {m m' : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env →
    (∀ i ∈ ids env, Pres dm tenv (Θ i) i m m') →
    (∀ i ∈ ids env, okType dm tenv depth (Θ i) = false → m'.allocs[i]? = m.allocs[i]?) →
    (∀ j, j < n → Pres dm tenv (Θ j) j m m') →
    (∀ i p, CellP dm m i p → CellP dm m' i p) → Vars dm tenv Θ n m' Γ env
  | [], [], _, _, _, _, _ => trivial
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, he, hq, hn, hc => by
    obtain ⟨hx, ⟨id, hh, hid, hat⟩, ht⟩ := h
    have hp := hh.prov
    have hmem : id ∈ ids ((x, p) :: env) := by simp only [ids, hp]; exact List.mem_cons_self
    have hsub : ∀ i ∈ ids env, i ∈ ids ((x, p) :: env) := fun i hi => by
      simp only [ids, hp]; exact List.mem_cons_of_mem _ hi
    have hat' : AtOK dm m' v id env := fun hi ho y k htg => by
      obtain ⟨⟨q, U, hl⟩, -⟩ := hat hi ho y k htg
      cases ha : v.adr with
      | none =>
        exact hat.of_eq (hq id hmem (by
          rw [((Slot.ptr_iffx hl).1 (hh.slot ha)).1.1]
          simp [Var.ty, hl, okType_pointer])) hi ho y k htg
      | some r => rw [hh.adr_agg ha] at hl; cases hl
    exact ⟨hx, ⟨id, hh.pres (he id hmem) (hq id hmem) hn (hc id), hid, hat'⟩,
      Vars.pres ht (fun i hi => he i (hsub i hi)) (fun i hi => hq i (hsub i hi)) hn hc⟩

/-- A memory that agrees on the objects of the environment and on the
allocations pointers may point to. -/
theorem Vars.of_eq {m m' : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env →
    (∀ i ∈ ids env, m'.allocs[i]? = m.allocs[i]?) →
    (∀ i, i < n → m'.allocs[i]? = m.allocs[i]?) → Vars dm tenv Θ n m' Γ env
  | [], [], _, _, _ => trivial
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, he, hn => by
    obtain ⟨hx, ⟨id, hh, hid, hat⟩, ht⟩ := h
    have hp := hh.prov
    have hmem : id ∈ ids ((x, p) :: env) := by simp only [ids, hp]; exact List.mem_cons_self
    have e := he id hmem
    exact ⟨hx, ⟨id, hh.pres (Pres.of_eq e) (fun _ => e) (fun j hj => Pres.of_eq (hn j hj))
        fun _ hc => hc.of_eq e, hid, hat.of_eq e⟩,
      Vars.of_eq ht (fun i hi => he i (by simp only [ids, hp]; exact List.mem_cons_of_mem _ hi)) hn⟩

/-- When one allocation changes that is not of the environment
(`Slot.upd`). -/
theorem Vars.upd {m m' : Mem} {id : AllocId} : ∀ {Γ : Scope} {env : Env},
    Vars dm tenv Θ n m Γ env → id ∉ ids env → (∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?) →
    (n ≤ id ∨ Pres dm tenv (Θ id) id m m') → Vars dm tenv Θ n m' Γ env
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, hid, ho, hp => by
    obtain ⟨hx, ⟨j, hh, hj, hat⟩, ht⟩ := h
    have hpv := hh.prov
    have hne : j ≠ id := fun e => hid (by simp only [ids, hpv]; exact e ▸ List.mem_cons_self)
    exact ⟨hx, ⟨j, hh.upd hne ho hp, hj, hat.of_eq (ho j hne)⟩,
      Vars.upd ht (fun hi => hid (by simp only [ids, hpv]; exact List.mem_cons_of_mem _ hi)) ho hp⟩

/-- Another typing that agrees on the objects of the environment and on
the allocations pointers may point to. -/
theorem Vars.retype {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env →
    (∀ i ∈ ids env, Θ' i = Θ i) → (∀ i, i < n → Θ' i = Θ i) → (∀ c, Θ'.cnt c = Θ.cnt c) →
    Θ'.op = Θ.op → Θ'.fn = Θ.fn → Θ'.adr = Θ.adr → Vars dm tenv Θ' n m Γ env
  | [], [], _, _, _, _, _, _, _ => trivial
  | [], _ :: _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, he, hn, hc, hop, hfn, hadr => by
    obtain ⟨hx, ⟨id, hh, hid⟩, ht⟩ := h
    have hp := hh.prov
    exact ⟨hx, ⟨id, hh.retype (he id (by simp only [ids, hp]; exact List.mem_cons_self)) hn hc hop
      hfn hadr, hid⟩,
      Vars.retype ht (fun i hi => he i (by simp only [ids, hp]; exact List.mem_cons_of_mem _ hi))
        hn hc hop hfn hadr⟩

/-- A scope of which `__counted_by` says nothing, with no out-parameter
and no pointer to a function, and where the elaborator's object for an
address (`Var.adr`) holds nothing the check knows: the objects of static storage duration. -/
def NoCounts (Γ : Scope) : Prop :=
  ∀ v ∈ Γ, v.fix = false ∧ v.cnt = none ∧ v.out = false ∧ v.fn = false ∧ ∀ r, v.adr ≠ some (.held r)

/-- Another typing for a scope of which `__counted_by` says nothing: the
counts of the typing do not matter to it. -/
theorem Vars.retype_plain {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env →
    NoCounts Γ → (∀ i ∈ ids env, Θ' i = Θ i) → (∀ i, i < n → Θ' i = Θ i) →
    Vars dm tenv Θ' n m Γ env
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, hpl, he, hn => by
    obtain ⟨hx, ⟨id, hh, hid⟩, ht⟩ := h
    have hp := hh.prov
    obtain ⟨hfx, hcn, hout, hfn, hadr⟩ := hpl v List.mem_cons_self
    exact ⟨hx, ⟨id, hh.retype_plain hfx hcn hout hfn hadr
        (he id (by simp only [ids, hp]; exact List.mem_cons_self)) hn, hid⟩,
      Vars.retype_plain ht (fun w hw => hpl w (List.mem_cons_of_mem _ hw))
        (fun i hi => he i (by simp only [ids, hp]; exact List.mem_cons_of_mem _ hi)) hn⟩

theorem Vars.mono_n {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env → n ≤ n' →
    Vars dm tenv Θ n' m Γ env
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | v :: Γ, (x, p) :: env, h, hn => by
    obtain ⟨hx, ⟨id, hh, hid⟩, ht⟩ := h
    exact ⟨hx, ⟨id, hh.mono_n hn, hid⟩, Vars.mono_n ht hn⟩

theorem Vars.kind {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env →
    ∀ i ∈ ids env, ∃ a, m.allocs[i]? = some a ∧ a.kind = .object
  | [], [], _, _, hi => by simp [ids] at hi
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, i, hi => by
    obtain ⟨-, ⟨id, hh, -⟩, ht⟩ := h
    simp only [ids, hh.prov, List.mem_cons] at hi
    rcases hi with rfl | hi
    · obtain ⟨a, h1, -, h4⟩ := hh.alloc
      exact ⟨a, h1, h4⟩
    · exact Vars.kind ht i hi

theorem Vars.ids_lt {m : Mem} {Γ : Scope} {env : Env} (h : Vars dm tenv Θ n m Γ env) (i : Nat)
    (hi : i ∈ ids env) : i < m.allocs.length := by
  obtain ⟨a, ha, -⟩ := h.kind i hi
  exact (List.getElem?_eq_some_iff.1 ha).1

/-- Leaving a block: the scope without the block's objects holds of the
environment without them. -/
theorem Vars.drop {m : Mem} : ∀ {news : Env} {Γ : Scope} {env : Env},
    Vars dm tenv Θ n m Γ (news ++ env) → Vars dm tenv Θ n m (Γ.drop news.length) env
  | [], _, _, h => h
  | _ :: _, [], _, h => h.elim
  | (_, _) :: news, _ :: _, _, h => Vars.drop (news := news) h.2.2

/-- The object a name denotes, and what assigning it does to the scope's
meaning: in a memory where no other allocation changed, and where the
allocation is one of the function's own or kept what it held (so that the
pointers to it stay as they are), the scope with the object assigned holds
if the object is as an assigned object of its entry, and the scope itself
if the object is as the scope says. -/
theorem Vars.find {m : Mem} : ∀ {Γ : Scope} {env : Env} {x : Ident} {v : Var},
    Vars dm tenv Θ n m Γ env → Γ.find x = some v →
    ∃ id p, env.lookup x = some p ∧ Slot dm tenv Θ n m v id p ∧ id ∈ ids env ∧
      ∀ m' : Mem, (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        (n ≤ id ∨ Pres dm tenv (Θ id) id m m') →
        (Slot dm tenv Θ n m' { v with init := true } id p →
          Vars dm tenv Θ n m' (Γ.assign x) env) ∧
        (Slot dm tenv Θ n m' v id p → (∀ q U, v.agg = some (.pointer q U) → v.tgt = none) →
          Vars dm tenv Θ n m' Γ env)
  | [], _, _, _, _, hf => by simp [Scope.find] at hf
  | _ :: _, [], _, _, h, _ => h.elim
  | w :: Γ, (y, p) :: env, x, v, h, hf => by
    obtain ⟨hy, ⟨id, hh, hid, hat⟩, ht⟩ := h
    by_cases hwx : (w.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      refine ⟨id, p, by simp only [List.lookup, hxy], hh.slot hadr,
        by simp only [ids, hh.prov]; exact List.mem_cons_self, fun m' ho hp => ?_⟩
      have ht' := Vars.upd ht hid ho hp
      simp only [Scope.assign, hwx, ↓reduceIte]
      refine ⟨fun hm' => ⟨hy, ⟨id, .of_slot hm' hadr, hid, AtOK.none (.inl rfl)⟩, ht'⟩,
        fun hm' hpt => ⟨hy, ⟨id, .of_slot hm' hadr, hid, fun hi ho x k htg => ?_⟩, ht'⟩⟩
      obtain ⟨⟨q, U, hl⟩, -⟩ := hat hi ho x k htg
      rw [hpt q U hl] at htg
      cases htg
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf
      obtain ⟨id', p', hl, hh', hid', hm⟩ := Vars.find ht hf
      have hne : id' ≠ id := fun e => hid (e ▸ hid')
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      refine ⟨id', p', by simp only [List.lookup, hxy]; exact hl, hh',
        by simp only [ids, hh.prov]; exact List.mem_cons_of_mem _ hid', fun m' ho hp => ?_⟩
      simp only [Scope.assign, hwx', Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun hm' => ⟨hy, ⟨id, hh.upd hne.symm ho hp, hid, hat.of_eq (ho id hne.symm)⟩,
          (hm m' ho hp).1 hm'⟩,
        fun hm' hpt => ⟨hy, ⟨id, hh.upd hne.symm ho hp, hid, hat.of_eq (ho id hne.symm)⟩,
          (hm m' ho hp).2 hm' hpt⟩⟩

/-- The integer object a name denotes, to read. -/
theorem Vars.read_scalar {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {v : Var}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.scalar x = some v) :
    ∃ id p, env.lookup x = some p ∧ HoldsR dm m v.kind v.init id p := by
  unfold Scope.scalar at hf
  split at hf
  · rename_i w hw
    split at hf
    · rename_i hlen
      cases hf
      obtain ⟨id, p, h1, h2, -, -⟩ := h.find hw
      exact ⟨id, p, h1, h2.toR hlen⟩
    · cases hf
  · cases hf

theorem Var.has_init {v : Var} (h : v.init = true) (i : Nat) : v.has i = true := by
  simp [Var.has, h]

theorem Var.mark_name (v : Var) (c : Option Nat) : (v.mark dm tenv c).name = v.name := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_kind (v : Var) (c : Option Nat) : (v.mark dm tenv c).kind = v.kind := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_agg (v : Var) (c : Option Nat) : (v.mark dm tenv c).agg = v.agg := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_ro (v : Var) (c : Option Nat) : (v.mark dm tenv c).ro = v.ro := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_adr (v : Var) (c : Option Nat) : (v.mark dm tenv c).adr = v.adr := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Scope.mark_none : ∀ (Γ : Scope) (x : Ident), Scope.mark dm tenv Γ x none = Γ
  | [], _ => rfl
  | v :: Γ, x => by
    simp only [Scope.mark]
    split
    · rfl
    · rw [Scope.mark_none Γ x]

/-- A store into an integer object of an aggregate. -/
theorem Var.mark_np {v : Var} {T : CType} (hl : v.agg = some T) (hnp : ∀ q U, T ≠ .pointer q U)
    (c : Nat) : v.mark dm tenv (some c) =
      if v.init then v
      else if leafCount tenv depth T ≤ (v.add c).length ∧
          (leaves dm tenv depth T).all (fun p => (v.add c).contains p.1) then
        { v with init := true, done := [] }
      else { v with done := v.add c } := by
  cases T with
  | pointer q U => exact absurd rfl (hnp q U)
  | _ => simp only [Var.mark, hl]

/-- A store into an integer object of the object an out-parameter points
to. -/
theorem Var.mark_ptr {v : Var} {q : Quals} {U : CType} (hl : v.agg = some (.pointer q U))
    (c : Nat) : v.mark dm tenv (some c) = if v.init then v else { v with done := v.add c } := by
  simp only [Var.mark, hl]

/-- The integer objects of an aggregate that count as assigned after a
store to the one at offset `i`, which the check knows if `c` is not
`none`: that one, and those that were. -/
theorem Var.mark_has {v : Var} {c : Option Nat} {T : CType} {i j : Nat} {k : IntKind}
    (hl : v.agg = some T) (hc : ∀ c', c = some c' → i = c')
    (hj : (j, k) ∈ leaves dm tenv depth T) (h : (v.mark dm tenv c).has j = true) :
    j = i ∨ v.has j = true := by
  cases c with
  | none => exact .inr h
  | some c =>
    rw [hc c rfl]
    have hadd : (v.add c).contains j = true → j = c ∨ v.has j = true := fun e => by
      unfold Var.add at e
      split at e
      · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inr e)
      · simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at e
        rcases e with e | e
        · exact .inl e
        · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inr e)
    by_cases hp : ∃ q U, T = .pointer q U
    · obtain ⟨q, U, rfl⟩ := hp
      rw [Var.mark_ptr hl] at h
      split at h
      · exact .inr h
      · simp only [Var.has, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inl h)
        · exact hadd h
    rw [Var.mark_np hl (fun q U e => hp ⟨q, U, e⟩)] at h
    split at h
    · exact .inr h
    · split at h
      · rename_i hall
        exact hadd (List.all_eq_true.mp hall.2 (j, k) hj)
      · simp only [Var.has, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inl h)
        · exact hadd h

theorem Var.mark_out (v : Var) (c : Option Nat) : (v.mark dm tenv c).out = v.out := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_tgt (v : Var) (c : Option Nat) : (v.mark dm tenv c).tgt = v.tgt := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_init_false {v : Var} {c : Option Nat} (h : (v.mark dm tenv c).init = false) :
    v.init = false := by
  unfold Var.mark at h
  repeat' split at h
  all_goals simp_all

/-- An entry that is assigned or an out-parameter if it is a pointer has
nothing to say (`AtOK`) of an entry like it that is no more assigned,
whatever the memory. -/
theorem AtOK.vac {m m' : Mem} {v v' : Var} {id : AllocId} {env : Env} (h : AtOK dm m v id env)
    (hpo : ∀ q U, v.agg = some (.pointer q U) → v.init = true ∨ v.out = true)
    (hout : v'.out = v.out) (htg : v'.tgt = v.tgt)
    (hin : v'.init = false → v.init = false) : AtOK dm m' v' id env := fun hi ho x k ht => by
  have hi' := hin hi
  have ho' : v.out = false := hout ▸ ho
  obtain ⟨⟨q, U, hl⟩, -⟩ := h hi' ho' x k (htg ▸ ht)
  rcases hpo q U hl with h1 | h1
  · rw [hi'] at h1; cases h1
  · rw [ho'] at h1; cases h1

/-- An entry that designates an object (`Var.obj`): if a pointer, one
that is assigned or an out-parameter. -/
theorem Var.obj_po {v : Var} {T : CType} (h : v.obj = some T) :
    ∀ q U, v.agg = some (.pointer q U) → v.init = true ∨ v.out = true := by
  intro q U hl
  simp only [Var.obj, hl] at h
  cases hi : v.init <;> cases ho : v.out <;> simp_all

/-- The object a name denotes, and what assigning an integer object of it
does to the scope's meaning (`Vars.find`). -/
theorem Vars.find_mark {m : Mem} : ∀ {Γ : Scope} {env : Env} {x : Ident} {v : Var},
    Vars dm tenv Θ n m Γ env → Γ.find x = some v →
    (∀ q U, v.agg = some (.pointer q U) → v.init = true ∨ v.out = true) →
    ∃ id p, env.lookup x = some p ∧ Slot dm tenv Θ n m v id p ∧ id ∈ ids env ∧
      ∀ (m' : Mem) (c : Option Nat), (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        (n ≤ id ∨ Pres dm tenv (Θ id) id m m') →
        Slot dm tenv Θ n m' (v.mark dm tenv c) id p →
        Vars dm tenv Θ n m' (Scope.mark dm tenv Γ x c) env
  | [], _, _, _, _, hf, _ => by simp [Scope.find] at hf
  | _ :: _, [], _, _, h, _, _ => h.elim
  | w :: Γ, (y, p) :: env, x, v, h, hf, hpo => by
    obtain ⟨hy, ⟨id, hh, hid, hat⟩, ht⟩ := h
    by_cases hwx : (w.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      refine ⟨id, p, by simp only [List.lookup, hxy], hh.slot hadr,
        by simp only [ids, hh.prov]; exact List.mem_cons_self, fun m' c ho hp hm' => ?_⟩
      have ht' := Vars.upd ht hid ho hp
      simp only [Scope.mark, hwx, ↓reduceIte]
      exact ⟨(Var.mark_name _ c).trans hy, ⟨id, .of_slot hm' ((Var.mark_adr _ c).trans hadr), hid, hat.vac hpo
        (Var.mark_out _ c) (Var.mark_tgt _ c) Var.mark_init_false⟩, ht'⟩
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf
      obtain ⟨id', p', hl, hh', hid', hm⟩ := Vars.find_mark ht hf hpo
      have hne : id' ≠ id := fun e => hid (e ▸ hid')
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      refine ⟨id', p', by simp only [List.lookup, hxy]; exact hl, hh',
        by simp only [ids, hh.prov]; exact List.mem_cons_of_mem _ hid', fun m' c ho hp hm' => ?_⟩
      simp only [Scope.mark, hwx', Bool.false_eq_true, ↓reduceIte]
      exact ⟨hy, ⟨id, hh.upd hne.symm ho hp, hid, hat.of_eq (ho id hne.symm)⟩, hm m' c ho hp hm'⟩

/-! ## What a computation leaves alone -/

/-- No allocation is exposed: the program has converted no pointer to an
integer (§6.3.2.3p6). So a pointer made from an integer has no provenance
(`Mem.recoverProvenance`, §6.3.2.3p5): it reaches a device or nothing. -/
def Hid (m : Mem) : Prop := ∀ a ∈ m.allocs, a.exposed = false

theorem Hid.recover {m : Mem} (h : Hid m) (addr : Nat) : m.recoverProvenance addr = .empty := by
  unfold Mem.recoverProvenance
  rw [List.find?_eq_none.2 ?_]
  intro x hx
  have hm : x.1 ∈ m.allocs := by
    obtain ⟨a, i⟩ := x
    exact (List.mem_zipIdx hx).2.2 ▸ List.getElem_mem _
  simp [h x.1 hm]

/-- A pointer made from an integer that is not 0 has no provenance. -/
theorem Hid.intToPtr {m : Mem} (h : Hid m) {v : Nat} (hv : v ≠ 0) : m.intToPtr v = ⟨.empty, v⟩ := by
  simp [Mem.intToPtr, hv, h.recover]

theorem Hid.set {m : Mem} {id : AllocId} {a : Allocation} (ha : m.allocs[id]? = some a)
    (bs : List MemByte) (h : Hid m) :
    Hid { m with allocs := m.allocs.set id { a with bytes := bs } } := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact h a (List.mem_of_getElem? ha)

theorem Hid.alloc {m m' : Mem} {kind : AllocKind} {s al : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (ha : m.alloc kind s al ro init = some (m', id)) (h : Hid m) : Hid m' := by
  unfold Mem.alloc at ha
  dsimp only at ha
  split at ha
  · cases ha
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · cases List.mem_singleton.1 hx; rfl
  · cases ha

theorem Hid.kill {m : Mem} (id : AllocId) (h : Hid m) : Hid (m.kill id) := by
  intro x hx
  unfold Mem.kill at hx
  dsimp only at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_modify]
  have := h (m.allocs[i]'(by simpa using hi)) (List.getElem_mem _)
  split <;> simpa using this

theorem Hid.storeBytes {m m' : Mem} {p : Pointer} {bs : List MemByte} {al : Nat}
    (hs : m.storeBytes p bs al = .ok m') (h : Hid m) : Hid m' := by
  unfold Mem.storeBytes at hs
  cases hc : m.check p bs.length al with
  | error e => simp [hc, bind, Except.bind] at hs
  | ok r =>
    obtain ⟨id, off⟩ := r
    simp only [hc, bind, Except.bind] at hs
    cases ha : m.allocs[id]? with
    | none => simp [ha] at hs
    | some a =>
      simp only [ha] at hs
      split at hs
      · cases hs
      · cases hs
        exact Hid.set ha _ h

theorem Hid.readOnly {m : Mem} (id : AllocId) (h : Hid m) :
    Hid { m with allocs := m.allocs.modify id fun a => { a with readOnly := true } } := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_modify]
  have := h (m.allocs[i]'(by simpa using hi)) (List.getElem_mem _)
  split <;> simpa using this

/-- From `m` to `m'`: no allocation went away, the end of the address
range is where it was (`Mem.limit`), every allocation before `n` keeps
what it held as an object of its type (`Pres`), the allocations that
hold pointers and those of functions are as they were, a live object with
room for a pointer stays one (`CellP`: the elaborator's object for an
address, which an expression may assign, `adrTy`), and none has become
exposed (`Hid`). The allocations
before `n` are those a function did not make itself: the objects of
static storage duration and the objects of its callers, which it reaches
by name or through a pointer. -/
structure Frame (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m m' : Mem) :
    Prop where
  len : m.allocs.length ≤ m'.allocs.length
  pres : ∀ j, j < n → Pres dm tenv (Θ j) j m m'
  limit : m'.limit = m.limit
  ptr : ∀ j, j < m.allocs.length → okType dm tenv depth (Θ j) = false →
    m'.allocs[j]? = m.allocs[j]?
  fn : ∀ (j : AllocId) (a : Allocation), m.allocs[j]? = some a → a.kind ≠ .object → m'.allocs[j]? = some a
  hid : Hid m → Hid m'
  cell : ∀ i p, CellP dm m i p → CellP dm m' i p

theorem Frame.refl (Θ : Typing) (n : Nat) (m : Mem) : Frame dm tenv Θ n m m :=
  ⟨Nat.le_refl _, fun _ _ => Pres.refl _ _ _, rfl, fun _ _ _ => rfl, fun _ _ h _ => h, id,
    fun _ _ h => h⟩

theorem Frame.trans {m m1 m2 : Mem} (h1 : Frame dm tenv Θ n m m1)
    (h2 : Frame dm tenv Θ n m1 m2) : Frame dm tenv Θ n m m2 :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj => (h1.2 j hj).trans (h2.2 j hj), h2.3.trans h1.3,
    fun j hj hk => (h2.ptr j (Nat.lt_of_lt_of_le hj h1.1) hk).trans (h1.ptr j hj hk),
    fun j a ha hk => h2.fn j a (h1.fn j a ha hk) hk, fun h => h2.hid (h1.hid h),
    fun i p h => h2.cell i p (h1.cell i p h)⟩

/-- No allocation of `m` has changed. -/
theorem Frame.of_same {m m' : Mem} (hl : m.allocs.length ≤ m'.allocs.length)
    (hs : ∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) (hlim : m'.limit = m.limit)
    (hh : Hid m → Hid m') :
    Frame dm tenv Θ n m m' :=
  ⟨hl, fun j _ _ _ _ h => h.of_eq (hs j h.lt), hlim, fun j hj _ => hs j hj,
    fun j a ha _ => by rw [hs j (List.getElem?_eq_some_iff.1 ha).1]; exact ha, hh,
    fun i _ h => h.of_eq (hs i (by
      obtain ⟨a, ha, -⟩ := h
      exact (List.getElem?_eq_some_iff.1 ha).1))⟩

/-- The same allocations, and another trace: an access to a device
(§5.1.2.3p6). -/
theorem Frame.events (Θ : Typing) (n : Nat) (m : Mem) (evs : List Event) :
    Frame dm tenv Θ n m { m with events := evs } :=
  ⟨Nat.le_refl _, fun _ _ _ _ _ h => h, rfl, fun _ _ _ => rfl, fun _ _ h _ => h, id,
    fun _ _ h => h⟩

theorem Frame.mono_n {m m' : Mem} (h : Frame dm tenv Θ n' m m') (hn : n ≤ n') :
    Frame dm tenv Θ n m m' :=
  ⟨h.1, fun j hj => h.2 j (Nat.lt_of_lt_of_le hj hn), h.3, h.ptr, h.fn, h.hid, h.cell⟩

/-- Another typing that agrees on the allocations of `m`. -/
theorem Frame.retype {m m' : Mem} (h : Frame dm tenv Θ n m m')
    (he : ∀ i, i < m.allocs.length → Θ' i = Θ i) (hn : n ≤ m.allocs.length) :
    Frame dm tenv Θ' n m m' :=
  ⟨h.1, fun j hj => by rw [he j (Nat.lt_of_lt_of_le hj hn)]; exact h.2 j hj, h.3,
    fun j hj hk => h.ptr j hj (by rw [← he j hj]; exact hk), h.fn, h.hid, h.cell⟩

/-- A computation between an entry that only adds allocations and an exit
that changes none of the allocations there were at the entry: a block
with its objects (§6.2.4p6), a call with its parameters (§6.9.1p10). -/
theorem Frame.around {m m1 m2 m3 : Mem} (h : Frame dm tenv Θ n m1 m2)
    (hl1 : m.allocs.length ≤ m1.allocs.length)
    (hs1 : ∀ j, j < m.allocs.length → m1.allocs[j]? = m.allocs[j]?) (hlim1 : m1.limit = m.limit)
    (hl3 : m3.allocs.length = m2.allocs.length)
    (hs3 : ∀ j, j < m.allocs.length → m3.allocs[j]? = m2.allocs[j]?) (hlim3 : m3.limit = m2.limit)
    (hn : n ≤ m.allocs.length) (hh1 : Hid m → Hid m1) (hh3 : Hid m2 → Hid m3) :
    Frame dm tenv Θ n m m3 := by
  refine ⟨by have := h.1; omega, fun j hj => ?_, hlim3.trans (h.3.trans hlim1),
    fun j hj hk => ?_, fun j a ha hk => ?_, fun hh => hh3 (h.hid (hh1 hh)),
    fun i p hc => ?_⟩
  · exact ((Pres.of_eq (hs1 j (by omega))).trans (h.2 j hj)).trans (Pres.of_eq (hs3 j (by omega)))
  · rw [hs3 j hj, h.ptr j (by omega) hk, hs1 j hj]
  · have hj := (List.getElem?_eq_some_iff.1 ha).1
    rw [hs3 j hj]
    exact h.fn j a (by rw [hs1 j hj]; exact ha) hk
  · have hi : i < m.allocs.length := by
      obtain ⟨a, ha, -⟩ := hc
      exact (List.getElem?_eq_some_iff.1 ha).1
    exact (h.cell i p (hc.of_eq (hs1 i hi))).of_eq (hs3 i hi)

/-- What a statement of a function leaves as it was: as `Frame`, except
that the objects of pointer type of the function itself (from `n` on)
may change. A statement assigns them (§6.5.16.1p2) and makes them anew
where their declaration is reached (§6.2.4p6); no expression does, so an
lvalue keeps the object it starts from while the rest of its expression
is evaluated (`RootPtr.frame`). -/
structure FrameS (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m m' : Mem) :
    Prop where
  len : m.allocs.length ≤ m'.allocs.length
  pres : ∀ j, j < n → Pres dm tenv (Θ j) j m m'
  limit : m'.limit = m.limit
  ptr : ∀ j, j < m.allocs.length → okType dm tenv depth (Θ j) = false →
    (j < n ∨ isPtr (Θ j) = false) → m'.allocs[j]? = m.allocs[j]?
  fn : ∀ (j : AllocId) (a : Allocation), m.allocs[j]? = some a → a.kind ≠ .object → m'.allocs[j]? = some a
  hid : Hid m → Hid m'
  cell : ∀ i p, CellP dm m i p → CellP dm m' i p

theorem Frame.toS {m m' : Mem} (h : Frame dm tenv Θ n m m') : FrameS dm tenv Θ n m m' :=
  ⟨h.1, h.2, h.3, fun j hj hk _ => h.ptr j hj hk, h.fn, h.hid, h.cell⟩

theorem FrameS.refl (Θ : Typing) (n : Nat) (m : Mem) : FrameS dm tenv Θ n m m :=
  (Frame.refl Θ n m).toS

theorem FrameS.trans {m m1 m2 : Mem} (h1 : FrameS dm tenv Θ n m m1)
    (h2 : FrameS dm tenv Θ n m1 m2) : FrameS dm tenv Θ n m m2 :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj => (h1.2 j hj).trans (h2.2 j hj), h2.3.trans h1.3,
    fun j hj hk hc => (h2.ptr j (Nat.lt_of_lt_of_le hj h1.1) hk hc).trans (h1.ptr j hj hk hc),
    fun j a ha hk => h2.fn j a (h1.fn j a ha hk) hk, fun h => h2.hid (h1.hid h),
    fun i p h => h2.cell i p (h1.cell i p h)⟩

/-- A statement of a function that starts where every allocation is one
its callers made: for them, it is a `Frame`. -/
theorem FrameS.toFrame {m m' : Mem} (h : FrameS dm tenv Θ n m m') (hn : m.allocs.length ≤ n) :
    Frame dm tenv Θ n m m' :=
  ⟨h.1, h.2, h.3, fun j hj hk => h.ptr j hj hk (.inl (Nat.lt_of_lt_of_le hj hn)), h.fn, h.hid, h.cell⟩

theorem FrameS.mono_n {m m' : Mem} (h : FrameS dm tenv Θ n' m m') (hn : n ≤ n') :
    FrameS dm tenv Θ n m m' :=
  ⟨h.1, fun j hj => h.2 j (Nat.lt_of_lt_of_le hj hn), h.3,
    fun j hj hk hc => h.ptr j hj hk (hc.imp_left fun e => Nat.lt_of_lt_of_le e hn), h.fn, h.hid, h.cell⟩

theorem FrameS.retype {m m' : Mem} (h : FrameS dm tenv Θ n m m')
    (he : ∀ i, i < m.allocs.length → Θ' i = Θ i) (hn : n ≤ m.allocs.length) :
    FrameS dm tenv Θ' n m m' :=
  ⟨h.1, fun j hj => by rw [he j (Nat.lt_of_lt_of_le hj hn)]; exact h.2 j hj, h.3,
    fun j hj hk hc => h.ptr j hj (by rw [← he j hj]; exact hk) (by rw [← he j hj]; exact hc),
    h.fn, h.hid, h.cell⟩

/-- `Frame.around` for a statement. -/
theorem FrameS.around {m m1 m2 m3 : Mem} (h : FrameS dm tenv Θ n m1 m2)
    (hl1 : m.allocs.length ≤ m1.allocs.length)
    (hs1 : ∀ j, j < m.allocs.length → m1.allocs[j]? = m.allocs[j]?) (hlim1 : m1.limit = m.limit)
    (hl3 : m3.allocs.length = m2.allocs.length)
    (hs3 : ∀ j, j < m.allocs.length → m3.allocs[j]? = m2.allocs[j]?) (hlim3 : m3.limit = m2.limit)
    (hn : n ≤ m.allocs.length) (hh1 : Hid m → Hid m1) (hh3 : Hid m2 → Hid m3) :
    FrameS dm tenv Θ n m m3 := by
  refine ⟨by have := h.1; omega, fun j hj => ?_, hlim3.trans (h.3.trans hlim1),
    fun j hj hk hc => ?_, fun j a ha hk => ?_, fun hh => hh3 (h.hid (hh1 hh)),
    fun i p hc => ?_⟩
  · exact ((Pres.of_eq (hs1 j (by omega))).trans (h.2 j hj)).trans (Pres.of_eq (hs3 j (by omega)))
  · rw [hs3 j hj, h.ptr j (by omega) hk hc, hs1 j hj]
  · have hj := (List.getElem?_eq_some_iff.1 ha).1
    rw [hs3 j hj]
    exact h.fn j a (by rw [hs1 j hj]; exact ha) hk
  · have hi : i < m.allocs.length := by
      obtain ⟨a, ha, -⟩ := hc
      exact (List.getElem?_eq_some_iff.1 ha).1
    exact (h.cell i p (hc.of_eq (hs1 i hi))).of_eq (hs3 i hi)

/-- One allocation changed, no more than its bytes, and none has become
exposed. -/
structure Upd (id : AllocId) (m m' : Mem) : Prop where
  len : m'.allocs.length = m.allocs.length
  same : ∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?
  limit : m'.limit = m.limit
  hid : Hid m → Hid m'
  cell : ∀ dm i p, CellP dm m i p → CellP dm m' i p

/-- Other bytes in one allocation, as many. -/
theorem Upd.set {m : Mem} {id : AllocId} {a : Allocation} (ha : m.allocs[id]? = some a)
    (bs : List MemByte) (hl : bs.length = a.bytes.length) :
    Upd id m { m with allocs := m.allocs.set id { a with bytes := bs } } := by
  have hs : ∀ j, j ≠ id →
      ({ m with allocs := m.allocs.set id { a with bytes := bs } } : Mem).allocs[j]? = m.allocs[j]? :=
    fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]
  refine ⟨by simp, hs, rfl, Hid.set ha bs, fun dm i p hc => ?_⟩
  by_cases e : i = id
  · subst e
    obtain ⟨a', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
    rw [ha] at h1
    cases h1
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    exact ⟨{ a with bytes := bs }, by simp [hlt], h2, h3, h4, h5, h6, hl.trans h7, h8⟩
  · exact hc.of_eq (hs i e)

/-- A change of one allocation, an object of the profile's types: one of
the function's own, or one that kept what it held. -/
theorem Upd.frame {id : AllocId} {m m' : Mem} (h : Upd id m m')
    (hp : n ≤ id ∨ Pres dm tenv (Θ id) id m m')
    (hok : okType dm tenv depth (Θ id) = true)
    (hobj : ∃ a, m.allocs[id]? = some a ∧ a.kind = .object) : Frame dm tenv Θ n m m' := by
  refine ⟨Nat.le_of_eq h.1.symm, fun j hj => ?_, h.3, fun j _ hk => h.2 j fun e => ?_,
    fun j a ha hk => ?_, h.hid, h.cell dm⟩
  · by_cases e : j = id
    · subst e
      rcases hp with hp | hp
      · omega
      · exact hp
    · exact Pres.of_eq (h.2 j e)
  · rw [e, hok] at hk
    cases hk
  · rw [h.2 j fun e => ?_]
    · exact ha
    · obtain ⟨a', ha', hk'⟩ := hobj
      rw [e, ha'] at ha
      cases ha
      exact hk hk'

/-- A change of one allocation of the function's own that holds a
pointer: a statement may make it (`FrameS`). -/
theorem Upd.frameS {id : AllocId} {m m' : Mem} (h : Upd id m m') (hn : n ≤ id)
    (hp : isPtr (Θ id) = true)
    (hobj : ∃ a, m.allocs[id]? = some a ∧ a.kind = .object) : FrameS dm tenv Θ n m m' := by
  refine ⟨Nat.le_of_eq h.1.symm,
    fun j hj => Pres.of_eq (h.2 j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hn))), h.3,
    fun j _ _ hc => h.2 j fun e => ?_, fun j a ha hk => ?_, h.hid, h.cell dm⟩
  · subst e
    rcases hc with hc | hc
    · omega
    · rw [hp] at hc; cases hc
  · rw [h.2 j fun e => ?_]
    · exact ha
    · obtain ⟨a', ha', hk'⟩ := hobj
      rw [e, ha'] at ha
      cases ha
      exact hk hk'

/-- The integer object a name denotes, if the program may assign it, and
the scope and the frame after a store into it (`Vars.find`). -/
theorem Vars.find_scalar {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {v : Var}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.scalar x = some v) (hro : v.ro = false) :
    ∃ id p, env.lookup x = some p ∧ Holds dm m v.kind v.init id p ∧ id ∈ ids env ∧
      ∀ m' : Mem, Upd id m m' → Holds dm m' v.kind true id p →
        Vars dm tenv Θ n m' (Γ.assign x) env ∧ Frame dm tenv Θ n m m' := by
  unfold Scope.scalar at hf
  split at hf
  · rename_i w hw
    split at hf
    · rename_i hlen
      cases hf
      obtain ⟨id, p, h1, h2, h3, h4⟩ := h.find hw
      refine ⟨id, p, h1, h2.toHolds hlen hro, h3, fun m' hu hh => ?_⟩
      have hnp : ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by rw [hlen] at e; cases e
      have hfz := Var.not_frozen_ro hro
      obtain ⟨hs, hG⟩ := (Slot.obj_iff hnp hfz).1 h2
      simp only [Var.ty, Var.ini, hlen] at hs hG
      have hp : Pres dm tenv (Θ id) id m m' := by rw [hs]; exact Pres.of_holds hG hh
      obtain ⟨a, ha, -, hk⟩ := h2.alloc
      exact ⟨(h4 m' hu.2 (.inr hp)).1 (h2.setHolds (v' := { v with init := true }) hlen hlen rfl
          hfz (Var.not_frozen_ro (v := { v with init := true }) hro) hh),
        hu.frame (.inr hp) (by rw [hs]; exact okType_int _) ⟨a, ha, hk⟩⟩
    · cases hf
  · cases hf

/-- The aggregate a name denotes, and the scope and the frame after a
store into an integer object of it (`Var.mark`), in a memory where no
other allocation changed and the aggregate kept what it held. -/
theorem Vars.find_agg {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {w : Var} {T : CType}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hl : w.agg = some T)
    (hnp : ∀ q U, T ≠ .pointer q U) :
    ∃ id p, env.lookup x = some p ∧ HoldsG dm tenv m T w.has w.ro id p ∧ id ∈ ids env ∧
      ∀ (m' : Mem) (c : Option Nat), Upd id m m' → Pres dm tenv T id m m' →
        HoldsG dm tenv m' T (w.mark dm tenv c).has w.ro id p →
        Vars dm tenv Θ n m' (Scope.mark dm tenv Γ x c) env ∧ Frame dm tenv Θ n m m' := by
  obtain ⟨id, p, h1, h2, h3, h4⟩ := h.find_mark hf fun q U e => absurd (hl.symm.trans e) (by
    intro e'; cases e'; exact hnp q U rfl)
  obtain ⟨hs, hG⟩ := h2.toG hl hnp
  refine ⟨id, p, h1, hG, h3, fun m' c hu hp hh => ?_⟩
  have hp' : Pres dm tenv (Θ id) id m m' := by rw [hs]; exact hp
  obtain ⟨a, ha, -, hk⟩ := h2.alloc
  refine ⟨h4 m' c hu.2 (.inr hp') ?_, hu.frame (.inr hp') (by rw [hs]; exact hG.ok) ⟨a, ha, hk⟩⟩
  refine Slot.ofHoldsG ((Var.mark_agg w c).trans hl) hnp hs ?_
  rw [Var.mark_ro]
  exact hh

/-! ## The object an lvalue starts from -/

theorem Var.obj_np {v : Var} (h : ∀ q U, v.agg ≠ some (.pointer q U)) : v.obj = v.agg := by
  unfold Var.obj
  split
  · rename_i q U e
    exact absurd e (h q U)
  · rfl

theorem Var.obj_ptr' {v : Var} {q : Quals} {U T : CType} (h : v.agg = some (.pointer q U))
    (ho : v.obj = some T) : (v.init || v.out) = true ∧ U = T := by
  simp only [Var.obj, h] at ho
  split at ho
  · rename_i hi
    exact ⟨hi, Option.some.inj ho⟩
  · cases ho

/-- A pointer that is not an out-parameter is assigned where it points to
an object. -/
theorem Var.obj_ptr {v : Var} {q : Quals} {U T : CType} (h : v.agg = some (.pointer q U))
    (ho : v.obj = some T) (hout : v.out = false) : v.init = true ∧ U = T := by
  obtain ⟨hi, e⟩ := Var.obj_ptr' h ho
  rw [hout, Bool.or_false] at hi
  exact ⟨hi, e⟩

theorem Var.mark_init (v : Var) (c : Option Nat) (h : v.init = true) : v.mark dm tenv c = v := by
  cases c with
  | none => rfl
  | some c =>
    simp only [Var.mark, h, ↓reduceIte]
    split <;> rfl

theorem Scope.mark_init : ∀ {Γ : Scope} {x : Ident} {w : Var} (c : Option Nat),
    Γ.find x = some w → w.init = true → Scope.mark dm tenv Γ x c = Γ
  | [], _, _, _, hf, _ => by simp [Scope.find] at hf
  | v :: Γ, x, w, c, hf, hi => by
    by_cases hvx : (v.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hvx hf
      simp only [Scope.mark, hvx, ↓reduceIte, Var.mark_init _ c hi]
    · have hvx' : (v.name == x) = false := by simpa using hvx
      rw [Scope.find_cons_ne hvx'] at hf
      simp only [Scope.mark, hvx', Bool.false_eq_true, ↓reduceIte, Scope.mark_init c hf hi]

/-- What holds of an aggregate and stays so when an integer object of it
is assigned holds once a subobject of it is assigned as a whole. -/
theorem Var.fill_ind {P : Var → Prop} (hP : ∀ (v : Var) (c : Option Nat), P v → P (v.mark dm tenv c))
    (v : Var) (o : Option Nat) (U : CType) (h : P v) : P (v.fill dm tenv o U) := by
  cases o with
  | none => exact h
  | some o =>
    simp only [Var.fill]
    generalize leaves dm tenv depth U = L
    induction L generalizing v with
    | nil => exact h
    | cons l L ih => exact ih _ (hP v _ h)

theorem Var.fill_name (v : Var) (o : Option Nat) (U : CType) :
    (v.fill dm tenv o U).name = v.name :=
  Var.fill_ind (P := fun w => w.name = v.name) (fun w c e => (Var.mark_name w c).trans e) v o U rfl

theorem Var.fill_agg (v : Var) (o : Option Nat) (U : CType) :
    (v.fill dm tenv o U).agg = v.agg :=
  Var.fill_ind (P := fun w => w.agg = v.agg) (fun w c e => (Var.mark_agg w c).trans e) v o U rfl

theorem Var.fill_ro (v : Var) (o : Option Nat) (U : CType) :
    (v.fill dm tenv o U).ro = v.ro :=
  Var.fill_ind (P := fun w => w.ro = v.ro) (fun w c e => (Var.mark_ro w c).trans e) v o U rfl

theorem Var.fill_adr (v : Var) (o : Option Nat) (U : CType) :
    (v.fill dm tenv o U).adr = v.adr :=
  Var.fill_ind (P := fun w => w.adr = v.adr) (fun w c e => (Var.mark_adr w c).trans e) v o U rfl

theorem Var.fill_init (v : Var) (o : Option Nat) (U : CType) (h : v.init = true) :
    v.fill dm tenv o U = v :=
  Var.fill_ind (P := fun w => w = v) (fun w c e => by rw [e]; exact Var.mark_init v c h) v o U rfl

theorem Scope.fill_init : ∀ {Γ : Scope} {x : Ident} {w : Var} (c : Option Nat) (U : CType),
    Γ.find x = some w → w.init = true → Scope.fill dm tenv Γ x c U = Γ
  | [], _, _, _, _, hf, _ => by simp [Scope.find] at hf
  | v :: Γ, x, w, c, U, hf, hi => by
    by_cases hvx : (v.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hvx hf
      simp only [Scope.fill, hvx, ↓reduceIte, Var.fill_init _ c U hi]
    · have hvx' : (v.name == x) = false := by simpa using hvx
      rw [Scope.find_cons_ne hvx'] at hf
      simp only [Scope.fill, hvx', Bool.false_eq_true, ↓reduceIte, Scope.fill_init c U hf hi]

/-- The integer objects of an aggregate that count as assigned after a
store to its subobject of type `U` at offset `o`, which the check knows if
`c` is not `none`: those of the subobject, and those that were. -/
theorem Var.fill_has {v : Var} {c : Option Nat} {U T : CType} {o j : Nat} {k : IntKind}
    (hl : v.agg = some T) (hc : ∀ c', c = some c' → o = c')
    (hj : (j, k) ∈ leaves dm tenv depth T) (h : (v.fill dm tenv c U).has j = true) :
    (∃ l ∈ leaves dm tenv depth U, j = o + l.1) ∨ v.has j = true := by
  cases c with
  | none => exact .inr h
  | some c =>
    rw [hc c rfl]
    simp only [Var.fill] at h
    generalize leaves dm tenv depth U = L at h ⊢
    induction L generalizing v with
    | nil => exact .inr h
    | cons l L ih =>
      rcases ih ((Var.mark_agg v _).trans hl) h with ⟨l', hl', e⟩ | h'
      · exact .inl ⟨l', List.mem_cons_of_mem _ hl', e⟩
      · rcases Var.mark_has hl (fun _ e => Option.some.inj e) hj h' with e | e
        · exact .inl ⟨l, List.mem_cons_self, e⟩
        · exact .inr e

/-- Where the scope says that a subobject of type `U` at offset `o` has a
value (`Var.holds`), every integer object of the subobject is assigned. -/
theorem Var.holds_has {v : Var} {c : Option Nat} {U : CType} {o j : Nat} {k : IntKind}
    (hc : ∀ c', c = some c' → o = c') (h : v.holds dm tenv c U = true)
    (hl : Leaf dm tenv U j k) : v.has (o + j) = true := by
  simp only [Var.holds, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Var.has_init h _
  · cases c with
    | none => cases h
    | some c =>
      rw [hc c rfl]
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      simp only [Var.has, Bool.or_eq_true]
      exact .inr (h.2 (j, k) (hl.mem_leaves _ h.1))

/-- The object a name denotes, and what assigning a subobject of it as a
whole does to the scope's meaning (`Vars.find_mark`). -/
theorem Vars.find_fill {m : Mem} : ∀ {Γ : Scope} {env : Env} {x : Ident} {v : Var},
    Vars dm tenv Θ n m Γ env → Γ.find x = some v →
    (∀ q U, v.agg = some (.pointer q U) → v.init = true ∨ v.out = true) →
    ∃ id p, env.lookup x = some p ∧ Slot dm tenv Θ n m v id p ∧ id ∈ ids env ∧
      ∀ (m' : Mem) (c : Option Nat) (U : CType), (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        (n ≤ id ∨ Pres dm tenv (Θ id) id m m') →
        Slot dm tenv Θ n m' (v.fill dm tenv c U) id p →
        Vars dm tenv Θ n m' (Scope.fill dm tenv Γ x c U) env
  | [], _, _, _, _, hf, _ => by simp [Scope.find] at hf
  | _ :: _, [], _, _, h, _, _ => h.elim
  | w :: Γ, (y, p) :: env, x, v, h, hf, hpo => by
    obtain ⟨hy, ⟨id, hh, hid, hat⟩, ht⟩ := h
    by_cases hwx : (w.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      refine ⟨id, p, by simp only [List.lookup, hxy], hh.slot hadr,
        by simp only [ids, hh.prov]; exact List.mem_cons_self, fun m' c U ho hp hm' => ?_⟩
      have ht' := Vars.upd ht hid ho hp
      simp only [Scope.fill, hwx, ↓reduceIte]
      have hfi := Var.fill_ind (dm := dm) (tenv := tenv) (P := fun u => u.agg = w.agg ∧ u.out = w.out ∧ u.tgt = w.tgt ∧
        (u.init = false → w.init = false)) (fun u c ⟨h1, h2, h3, h4⟩ =>
          ⟨(Var.mark_agg u c).trans h1, (Var.mark_out u c).trans h2, (Var.mark_tgt u c).trans h3,
            fun h => h4 (Var.mark_init_false h)⟩) w c U ⟨rfl, rfl, rfl, fun h => h⟩
      exact ⟨(Var.fill_name _ c U).trans hy, ⟨id, .of_slot hm' ((Var.fill_adr _ c U).trans hadr), hid,
        hat.vac hpo hfi.2.1 hfi.2.2.1 hfi.2.2.2⟩, ht'⟩
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf
      obtain ⟨id', p', hl, hh', hid', hm⟩ := Vars.find_fill ht hf hpo
      have hne : id' ≠ id := fun e => hid (e ▸ hid')
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      refine ⟨id', p', by simp only [List.lookup, hxy]; exact hl, hh',
        by simp only [ids, hh.prov]; exact List.mem_cons_of_mem _ hid', fun m' c U ho hp hm' => ?_⟩
      simp only [Scope.fill, hwx', Bool.false_eq_true, ↓reduceIte]
      exact ⟨hy, ⟨id, hh.upd hne.symm ho hp, hid, hat.of_eq (ho id hne.symm)⟩, hm m' c U ho hp hm'⟩

/-- The pointer `q0` to the object an lvalue of the profile starts from
(`Place.root`): the object the name denotes, if the name denotes an
integer object or an aggregate; what the object holds, if it is a pointer
(§6.5.3.2p4), or an object of the type the pointer points to in the
allocation the pointer points into (§6.5.6p8): an element after that one,
for a pointer declared with `__counted_by`. Unless the pointer is the one
an out-parameter was given (`Typing.op`), the object is one of the type
the pointer points to, writable unless that type is `const`. -/
def RootPtr (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (env : Env) (m : Mem)
    (x : Ident) (q0 : Pointer) : Prop :=
  ∃ px id, env.lookup x = some px ∧ px.prov = .alloc id ∧
    ((okType dm tenv depth (Θ id) = true ∧ q0 = px) ∨
      (okType dm tenv depth (Θ id) = false ∧ id < m.allocs.length ∧ ∃ qv, HoldsP dm m id qv ∧
        ((q0 = qv ∧ qv ≠ Pointer.null ∧ (Θ.op id = Pointer.null →
          ∃ q U, Θ id = .pointer q U ∧ Pointee dm tenv Θ n m U q.const q0)) ∨
          ∃ q U idt base o, Θ id = .pointer q U ∧ Θ.op id = Pointer.null ∧ idt < n ∧
          qv.prov = .alloc idt ∧
          q0 = ⟨.alloc idt, base + o⟩ ∧ Sub dm tenv (Θ idt) o U ∧
          HoldsG dm tenv m (Θ idt) (fun _ => true) q.const idt ⟨.alloc idt, base⟩)))

theorem Var.isPtr_ty {v : Var} (h : isPtr v.ty = true) : ∃ q U, v.agg = some (.pointer q U) := by
  unfold Var.ty at h
  split at h
  · cases h
  · rename_i T hT
    cases T with
    | pointer q U => exact ⟨q, U, hT⟩
    | _ => cases h

theorem Var.not_isPtr_ty {v : Var} (h : isPtr v.ty = false) :
    ∀ q U, v.agg ≠ some (.pointer q U) := fun q U e => by
  simp [Var.ty, e, isPtr] at h

/-- The object a name denotes that is not a pointer: an object of the
entry's type, as the scope says. -/
theorem Vars.find_root {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {w : Var}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hnp : isPtr w.ty = false)
    (hfz : w.frozen = false) :
    ∃ id base, env.lookup x = some ⟨.alloc id, base⟩ ∧ Θ id = w.ty ∧
      HoldsG dm tenv m w.ty w.ini w.ro id ⟨.alloc id, base⟩ := by
  obtain ⟨id, p, h1, h2, -⟩ := h.find hf
  obtain ⟨hs, hG⟩ := (Slot.obj_iff (Var.not_isPtr_ty hnp) hfz).1 h2
  have ⟨a, S, A, ha, hp, _⟩ := hG
  subst hp
  exact ⟨id, a.base, h1, hs, hG⟩

theorem Var.ty_of_obj {v : Var} {T : CType} (hnp : isPtr v.ty = false) (ho : v.obj = some T) :
    v.ty = T := by
  rw [Var.obj_np (Var.not_isPtr_ty hnp)] at ho
  simp only [Var.ty, ho]

theorem Var.ini_init {v : Var} (h : v.init = true) (o : Nat) : v.ini o = true := by
  cases ha : v.agg with
  | none => simpa only [Var.ini, ha] using h
  | some T => simpa only [Var.ini, ha] using Var.has_init h o

/-- The object a name denotes is where an lvalue that is the name starts
from. -/
theorem RootPtr.of_obj {env : Env} {m : Mem} {x : Ident} {id : AllocId} {base : Nat}
    (hl : env.lookup x = some ⟨.alloc id, base⟩) (hok : okType dm tenv depth (Θ id) = true) :
    RootPtr dm tenv Θ n env m x ⟨.alloc id, base⟩ :=
  ⟨_, id, hl, rfl, .inl ⟨hok, rfl⟩⟩

theorem RootPtr.obj {env : Env} {m : Mem} {x : Ident} {q0 : Pointer}
    {id : AllocId} {base : Nat}
    (h : RootPtr dm tenv Θ n env m x q0) (hl : env.lookup x = some ⟨.alloc id, base⟩)
    (hok : okType dm tenv depth (Θ id) = true) : q0 = ⟨.alloc id, base⟩ := by
  obtain ⟨px, id', h1, h2, h3⟩ := h
  rw [hl] at h1
  cases h1
  cases h2
  rcases h3 with ⟨-, rfl⟩ | ⟨hk, -⟩
  · rfl
  · rw [hok] at hk
    cases hk

/-- The pointer a name denotes that has been assigned: the object is the
room for a pointer and holds one, to an object of the type the entry says
(§6.5.3.2p4). -/
theorem Vars.find_ptr {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {w : Var} {T : CType}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hp : isPtr w.ty = true)
    (ho : w.obj = some T) (hout : w.out = false) (hcnt : w.cnt = none) :
    ∃ id p qv, env.lookup x = some p ∧ CellP dm m id p ∧ HoldsP dm m id qv ∧
      PointeeN dm tenv Θ n m T w.ro qv ∧ (qv ≠ Pointer.null → RootPtr dm tenv Θ n env m x qv) := by
  obtain ⟨id, p, h1, h2, -⟩ := h.find hf
  obtain ⟨q, U, hl⟩ := Var.isPtr_ty hp
  have hro := h2.ro_ptr hl
  obtain ⟨⟨hs, hcell, hval⟩, -⟩ := (Slot.ptr_iffx hl).1 h2
  obtain ⟨hinit, rfl⟩ := Var.obj_ptr hl ho hout
  obtain ⟨qv, hP, hPt⟩ := hval (by rw [hinit, hcnt]; rfl)
  have hlt : id < m.allocs.length := by
    obtain ⟨a, ha, -⟩ := hcell
    exact (List.getElem?_eq_some_iff.1 ha).1
  have hty : Θ id = .pointer q U := by rw [hs]; simp only [Var.ty, hl]
  refine ⟨id, p, qv, h1, hcell, hP, hPt, fun hnn => ⟨p, id, h1, h2.prov,
    .inr ⟨by rw [hty]; exact okType_pointer q U, hlt, qv, hP,
      .inl ⟨rfl, hnn, fun _ => ⟨q, U, hty, ?_⟩⟩⟩⟩⟩
  rw [← hro]
  exact hPt.resolve_left hnn

/-- The pointer a name of a pointer holds that may be read, whether or
not it points to an object (`__counted_by`: it may point one past the
last element, §6.5.6p8). -/
theorem Vars.find_held {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {w : Var} {T : CType}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hp : isPtr w.ty = true)
    (ho : w.obj = some T) (hout : w.out = false) :
    ∃ id p qv, env.lookup x = some p ∧ CellP dm m id p ∧ HoldsP dm m id qv := by
  obtain ⟨id, p, h1, h2, -⟩ := h.find hf
  obtain ⟨q, U, hl⟩ := Var.isPtr_ty hp
  obtain ⟨⟨-, hcell, hval⟩, hx⟩ := (Slot.ptr_iffx hl).1 h2
  obtain ⟨hinit, -⟩ := Var.obj_ptr hl ho hout
  cases hc : w.cnt with
  | none =>
    obtain ⟨qv, hP, -⟩ := hval (by rw [hinit, hc]; rfl)
    exact ⟨id, p, qv, h1, hcell, hP⟩
  | some c =>
    obtain ⟨⟨qv, -, -, hP, -⟩, -⟩ := hx.2.1 c q U hc hl hinit
    exact ⟨id, p, qv, h1, hcell, hP⟩

/-- The pointer an out-parameter holds: the one the call gave it
(`Typing.op`), a null pointer or one to the object it fills, from which an
lvalue may start (`RootPtr`). -/
theorem Vars.find_out {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {w : Var} {q : Quals}
    {U : CType} (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w)
    (hl : w.agg = some (.pointer q U)) (hout : w.out = true) :
    ∃ id p, env.lookup x = some p ∧ CellP dm m id p ∧ HoldsP dm m id (Θ.op id) ∧
      (Θ.op id = Pointer.null ∨ PointeeO dm tenv Θ n m U w.has (Θ.op id)) ∧
      (Θ.op id ≠ Pointer.null → RootPtr dm tenv Θ n env m x (Θ.op id)) := by
  obtain ⟨id, p, h1, h2, -⟩ := h.find hf
  obtain ⟨⟨hs, hcell, -⟩, hx⟩ := (Slot.ptr_iffx hl).1 h2
  obtain ⟨-, hP, hq⟩ := hx.2.2.1 q U hout hl
  have hlt : id < m.allocs.length := by
    obtain ⟨a, ha, -⟩ := hcell
    exact (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨id, p, h1, hcell, hP, hq, fun hnn => ⟨p, id, h1, h2.prov,
    .inr ⟨?_, hlt, _, hP, .inl ⟨rfl, hnn, fun e => absurd e hnn⟩⟩⟩⟩
  rw [hs]
  simp only [Var.ty, hl]
  exact okType_pointer q U

/-- The pointer a name denotes that is counted by `c` (`__counted_by`):
the pointer `i` elements on points to an object of the type the entry
says, for every `i` less than the count, and an lvalue may start from it
(`RootPtr`). -/
theorem Vars.find_elem {m : Mem} {Γ : Scope} {env : Env} {x c : Ident} {w : Var} {T : CType}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hp : isPtr w.ty = true)
    (ho : w.obj = some T) (hc : w.cnt = some c) (hout : w.out = false) :
    ∃ id p qv s al, env.lookup x = some p ∧ CellP dm m id p ∧ HoldsP dm m id qv ∧
      sizeAlign dm tenv T = some (s, al) ∧ qv.addr % al = 0 ∧
      ∀ i : Nat, (i : Int) < Θ.cnt c →
        Pointee dm tenv Θ n m T w.ro ⟨qv.prov, qv.addr + i * s⟩ ∧
        RootPtr dm tenv Θ n env m x ⟨qv.prov, qv.addr + i * s⟩ := by
  obtain ⟨id, p, h1, h2, -⟩ := h.find hf
  obtain ⟨q, U, hl⟩ := Var.isPtr_ty hp
  obtain ⟨⟨hs, hcell, -⟩, hx⟩ := (Slot.ptr_iffx hl).1 h2
  obtain ⟨hinit, rfl⟩ := Var.obj_ptr hl ho hout
  obtain ⟨⟨qv, s, al, hP, hsz, hal, hall⟩, hop⟩ := hx.2.1 c q U hc hl hinit
  have hlt : id < m.allocs.length := by
    obtain ⟨a, ha, -⟩ := hcell
    exact (List.getElem?_eq_some_iff.1 ha).1
  have hty : Θ id = .pointer q U := by rw [hs]; simp only [Var.ty, hl]
  refine ⟨id, p, qv, s, al, h1, hcell, hP, hsz, hal, fun i hi => ⟨hall i hi, p, id, h1, h2.prov,
    .inr ⟨by rw [hty]; exact okType_pointer q U, hlt, qv, hP, .inr ?_⟩⟩⟩
  obtain ⟨idt, base, o, hlti, e, hsub, hh⟩ := hall i hi
  refine ⟨q, U, idt, base, o, hty, hop, hlti, congrArg Pointer.prov e, e, hsub, ?_⟩
  rw [← h2.ro_ptr hl]
  exact hh

/-- The object of a name that denotes a pointer is typed as one that
holds a pointer: no computation changes it (`Frame.ptr`). -/
theorem Vars.find_ptrTy {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {w : Var}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hp : isPtr w.ty = true) :
    ∃ id p, env.lookup x = some p ∧ p.prov = .alloc id ∧ id < m.allocs.length ∧
      okType dm tenv depth (Θ id) = false := by
  obtain ⟨id, p, h1, h2, -⟩ := h.find hf
  obtain ⟨q, U, hl⟩ := Var.isPtr_ty hp
  obtain ⟨⟨hs, hcell, -⟩, -⟩ := (Slot.ptr_iffx hl).1 h2
  have hlt : id < m.allocs.length := by
    obtain ⟨a, ha, -⟩ := hcell
    exact (List.getElem?_eq_some_iff.1 ha).1
  have hty : Θ id = .pointer q U := by rw [hs]; simp only [Var.ty, hl]
  exact ⟨id, p, h1, h2.prov, hlt, by rw [hty]; exact okType_pointer q U⟩

/-- The object where a name that denotes a pointer is: one of the
allocations there are, typed as one that holds a pointer. -/
theorem Vars.ptr_cell {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {w : Var}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hp : isPtr w.ty = true)
    {id : AllocId} {p : Pointer} (hl : env.lookup x = some p) (hcell : CellP dm m id p) :
    id < m.allocs.length ∧ okType dm tenv depth (Θ id) = false := by
  obtain ⟨id', p', hl', hprov, hlt, hok⟩ := h.find_ptrTy hf hp
  rw [hl] at hl'
  cases hl'
  have h1 := hcell.prov
  rw [hprov] at h1
  cases h1
  exact ⟨hlt, hok⟩

/-- The elements a counted pointer points to (`Vars.find_elem`), from the
pointer its object holds. -/
theorem Vars.elems_of (hptr : 0 < dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env}
    {x c : Ident} {w : Var} {T : CType} (h : Vars dm tenv Θ n m Γ env)
    (hf : Γ.find x = some w) (hp : isPtr w.ty = true) (ho : w.obj = some T)
    (hc : w.cnt = some c) (hout : w.out = false) {id : AllocId} {p qv : Pointer}
    (hl : env.lookup x = some p)
    (hcell : CellP dm m id p) (hP : HoldsP dm m id qv) :
    ∃ s al, sizeAlign dm tenv T = some (s, al) ∧ ∀ i : Nat, (i : Int) < Θ.cnt c →
      Pointee dm tenv Θ n m T w.ro ⟨qv.prov, qv.addr + i * s⟩ ∧
      RootPtr dm tenv Θ n env m x ⟨qv.prov, qv.addr + i * s⟩ := by
  obtain ⟨id', p', qv', s, al, hl', hcell', hP', hsz, -, hall⟩ := h.find_elem hf hp ho hc hout
  rw [hl] at hl'
  cases hl'
  have e : id' = id := by
    have h1 := hcell.prov
    have h2 := hcell'.prov
    rw [h1] at h2
    cases h2
    rfl
  subst e
  cases HoldsP.unique hptr hP hP'
  exact ⟨s, al, hsz, hall⟩

/-- The object an lvalue starts from, where the name it starts from
denotes a pointer: an object of the type the entry says the pointer
points to (§6.5.3.2p4). -/
theorem Vars.root_pointee (hptr : 0 < dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env}
    {x : Ident} {w : Var} {T : CType} {q0 : Pointer}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w) (hp : isPtr w.ty = true)
    (ho : w.obj = some T) (hout : w.out = false) (hr : RootPtr dm tenv Θ n env m x q0) :
    Pointee dm tenv Θ n m T w.ro q0 := by
  obtain ⟨id, p, h1, h2, -⟩ := h.find hf
  obtain ⟨q, U, hl⟩ := Var.isPtr_ty hp
  have hro := h2.ro_ptr hl
  obtain ⟨⟨hs, -, hval⟩, hx⟩ := (Slot.ptr_iffx hl).1 h2
  obtain ⟨hinit, rfl⟩ := Var.obj_ptr hl ho hout
  have hty : Θ id = .pointer q U := by rw [hs]; simp only [Var.ty, hl]
  obtain ⟨px, id', hl', hprov', hcase⟩ := hr
  rw [h1] at hl'
  cases hl'
  have e : id' = id := by
    have := h2.prov
    rw [hprov'] at this
    cases this
    rfl
  subst e
  rcases hcase with ⟨hk, -⟩ | ⟨-, -, qv', hP', hq⟩
  · rw [hty, okType_pointer] at hk
    cases hk
  rw [hro]
  rcases hq with ⟨rfl, hnn, hop⟩ | ⟨q', U', idt, base, o, hΘ, -, hlt, -, rfl, hsub, hh⟩
  · cases hc : w.cnt with
    | none =>
      obtain ⟨qv, hP, hPt⟩ := hval (by rw [hinit, hc]; rfl)
      cases HoldsP.unique hptr hP hP'
      rw [← hro]
      exact hPt.resolve_left hnn
    | some c =>
      obtain ⟨-, hop0⟩ := hx.2.1 c q U hc hl hinit
      obtain ⟨q', U', hΘ, hpt⟩ := hop hop0
      rw [hty] at hΘ
      cases hΘ
      exact hpt
  · rw [hty] at hΘ
    cases hΘ
    exact ⟨idt, base, o, hlt, rfl, hsub, hh⟩

/-- No computation moves the object an lvalue starts from: the objects
that hold pointers are as they were (`Frame.ptr`). -/
theorem RootPtr.frame {env : Env} {m m' : Mem} {x : Ident} {q0 : Pointer}
    (h : RootPtr dm tenv Θ n env m x q0) (hf : Frame dm tenv Θ n m m') :
    RootPtr dm tenv Θ n env m' x q0 := by
  obtain ⟨px, id, h1, h2, h3⟩ := h
  refine ⟨px, id, h1, h2, ?_⟩
  rcases h3 with h3 | ⟨hk, hlt, qv, hp, hq⟩
  · exact .inl h3
  · refine .inr ⟨hk, Nat.lt_of_lt_of_le hlt hf.1, qv, hp.of_eq (hf.ptr id hlt hk), ?_⟩
    rcases hq with ⟨hq, hnn, hop⟩ | ⟨q, U, idt, base, o, hΘ, hop, hlti, hprov, hq, hsub, hh⟩
    · exact .inl ⟨hq, hnn, fun e => (hop e).imp fun _ => .imp fun _ => fun ⟨hΘ, hpt⟩ =>
        ⟨hΘ, hpt.pres hf.pres⟩⟩
    · exact .inr ⟨q, U, idt, base, o, hΘ, hop, hlti, hprov, hq, hsub, hf.pres idt hlti _ _ _ hh⟩

/-- The object an lvalue starts from, where the name it starts from
denotes an out-parameter (`Var.out`): the object the call gave it, of
which the integer objects the entry has are assigned. -/
theorem Vars.root_out (hptr : 0 < dm.sizeofPointer) {m : Mem} {env : Env} {x : Ident} {w : Var}
    {q : Quals} {U : CType} {q0 px : Pointer} {id : AllocId}
    (h1 : env.lookup x = some px) (h2 : Slot dm tenv Θ n m w id px)
    (hl : w.agg = some (.pointer q U)) (hout : w.out = true)
    (hr : RootPtr dm tenv Θ n env m x q0) :
    Θ.op id = q0 ∧ ∃ idt base o0, q0 = ⟨.alloc idt, base + o0⟩ ∧ idt < n ∧
      Sub dm tenv (Θ idt) o0 U ∧
      HoldsG dm tenv m (Θ idt) (fun j => decide (o0 ≤ j) && w.has (j - o0)) false idt
        ⟨.alloc idt, base⟩ := by
  obtain ⟨⟨hs, -⟩, hx⟩ := (Slot.ptr_iffx hl).1 h2
  obtain ⟨-, hP, hq⟩ := hx.2.2.1 q U hout hl
  have hty : Θ id = .pointer q U := by rw [hs]; simp only [Var.ty, hl]
  obtain ⟨px', id', hl', hprov', hcase⟩ := hr
  rw [h1] at hl'
  cases hl'
  have e : id' = id := by
    have := h2.prov
    rw [hprov'] at this
    cases this
    rfl
  subst e
  rcases hcase with ⟨hk, -⟩ | ⟨-, -, qv, hP', hq'⟩
  · rw [hty, okType_pointer] at hk
    cases hk
  have e := HoldsP.unique hptr hP hP'
  subst e
  rcases hq' with ⟨rfl, hnn, -⟩ | ⟨q', U', idt, base, o, -, hop, -, hprov, -⟩
  · obtain ⟨idt, base, o0, hlt, e, hsub, hh⟩ := hq.resolve_left hnn
    exact ⟨rfl, idt, base, o0, e, hlt, hsub, hh⟩
  · rw [hop] at hprov
    cases hprov

/-- The entry of an out-parameter with other integer objects of the object
it points to assigned. -/
theorem Slot.out_done {m : Mem} {w : Var} {id : AllocId} {p : Pointer} {q : Quals} {U : CType}
    {d : List Nat} (h : Slot dm tenv Θ n m w id p) (hl : w.agg = some (.pointer q U))
    (hi : w.init = false) (ho : OutP dm tenv Θ n m U ({ w with done := d } : Var).has id) :
    Slot dm tenv Θ n m { w with done := d } id p := by
  obtain ⟨⟨hs, h1⟩, hx⟩ := (Slot.ptr_iffx hl).1 h
  refine (Slot.ptr_iffx (v := { w with done := d }) hl).2 ⟨⟨hs, h1⟩, fun hf => ?_,
    fun c q' U' _ _ hi' => ?_, fun q' U' hout hl' => ⟨(hx.2.2.1 q' U' hout hl').1, ?_⟩,
    hx.2.2.2⟩
  · rw [Var.not_frozen_agg (v := { w with done := d }) hl] at hf
    cases hf
  · rw [hi] at hi'
    cases hi'
  · rw [hl] at hl'
    cases hl'
    exact ho

/-- An out-parameter not assigned as a whole keeps all but its marks. -/
theorem Var.mark_shape {v : Var} {q : Quals} {U : CType} (hl : v.agg = some (.pointer q U))
    (hi : v.init = false) (c : Option Nat) : ∃ d, v.mark dm tenv c = { v with done := d } := by
  cases c with
  | none => exact ⟨v.done, rfl⟩
  | some c =>
    rw [Var.mark_ptr hl, hi]
    exact ⟨_, rfl⟩

theorem Var.fill_shape {v : Var} {q : Quals} {U : CType} (hl : v.agg = some (.pointer q U))
    (hi : v.init = false) (c : Option Nat) (U' : CType) :
    ∃ d, v.fill dm tenv c U' = { v with done := d } :=
  Var.fill_ind (P := fun w => ∃ d, w = { v with done := d })
    (fun w c' ⟨d, e⟩ => by
      subst e
      exact (Var.mark_shape (v := { v with done := d }) hl hi c').imp fun d' e => by
        rw [e])
    v c U' ⟨v.done, rfl⟩

/-- The integer objects of the object an out-parameter points to that
count as assigned after a store to the one at offset `i`. -/
theorem Var.mark_has_ptr {v : Var} {c : Option Nat} {q : Quals} {U : CType} {i j : Nat}
    (hl : v.agg = some (.pointer q U)) (hc : ∀ c', c = some c' → i = c')
    (h : (v.mark dm tenv c).has j = true) : j = i ∨ v.has j = true := by
  cases c with
  | none => exact .inr h
  | some c =>
    rw [hc c rfl]
    rw [Var.mark_ptr hl] at h
    split at h
    · exact .inr h
    · simp only [Var.has, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inl h)
      · unfold Var.add at h
        split at h
        · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inr h)
        · simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with h | h
          · exact .inl h
          · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inr h)

theorem Var.fill_has_ptr {v : Var} {c : Option Nat} {q : Quals} {U U' : CType} {o j : Nat}
    (hl : v.agg = some (.pointer q U)) (hc : ∀ c', c = some c' → o = c')
    (h : (v.fill dm tenv c U').has j = true) :
    (∃ l ∈ leaves dm tenv depth U', j = o + l.1) ∨ v.has j = true := by
  cases c with
  | none => exact .inr h
  | some c =>
    rw [hc c rfl]
    simp only [Var.fill] at h
    generalize leaves dm tenv depth U' = L at h ⊢
    induction L generalizing v with
    | nil => exact .inr h
    | cons l L ih =>
      rcases ih ((Var.mark_agg v _).trans hl) h with ⟨l', hl', e⟩ | h'
      · exact .inl ⟨l', List.mem_cons_of_mem _ hl', e⟩
      · rcases Var.mark_has_ptr hl (fun _ e => Option.some.inj e) h' with e | e
        · exact .inl ⟨l, List.mem_cons_self, e⟩
        · exact .inr e

/-- The object an lvalue of the profile starts from, in the allocation it
lies in: an object of that allocation's type, at an offset of it, with
the integer objects assigned that the scope says are; and the scope and
the frame after a store into an integer object of it (`Var.mark`), in a
memory where no other allocation changed and the allocation kept what it
held. -/
theorem Vars.find_obj (hptr : 0 < dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env} {x : Ident}
    {w : Var} {T : CType} {q0 : Pointer} (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w)
    (ho : w.obj = some T) (hr : RootPtr dm tenv Θ n env m x q0) :
    ∃ id base o0 B, q0 = ⟨.alloc id, base + o0⟩ ∧ Sub dm tenv (Θ id) o0 T ∧
      HoldsG dm tenv m (Θ id) B w.ro id ⟨.alloc id, base⟩ ∧
      (∀ o, w.has o = true → B (o0 + o) = true) ∧
      ∀ (m' : Mem) (c : Option Nat) (o : Nat) (k : IntKind), Leaf dm tenv T o k →
        (∀ c', c = some c' → o = c') → Upd id m m' → Pres dm tenv (Θ id) id m m' →
        HoldsG dm tenv m' (Θ id) (fun j => decide (j = o0 + o) || B j) w.ro id
          ⟨.alloc id, base⟩ →
        Vars dm tenv Θ n m' (Scope.mark dm tenv Γ x c) env ∧ Frame dm tenv Θ n m m' := by
  obtain ⟨idx, px, h1, h2, h3, h4⟩ := h.find_mark hf (Var.obj_po ho)
  have ⟨px', idx', hl', hprov', hcase⟩ := hr
  rw [h1] at hl'
  cases hl'
  have e : idx' = idx := by
    have := h2.prov
    rw [hprov'] at this
    cases this
    rfl
  subst e
  rcases w.ptr_cases with ⟨q, U, hl⟩ | hnp
  · cases hout : w.out
    case true =>
      -- an out-parameter: the object the call gave it
      obtain ⟨-, rfl⟩ := Var.obj_ptr' hl ho
      obtain ⟨hop, idt, base, o0, rfl, hlt, hsub, hh⟩ := Vars.root_out hptr h1 h2 hl hout hr
      have hro : w.ro = false := ((Slot.ptr_iffx hl).1 h2).2.2.2.1 q _ hout hl |>.1
      have hok := hh.ok
      have hne : idx' ≠ idt := fun e => by
        obtain ⟨⟨hs, -⟩, -⟩ := (Slot.ptr_iffx hl).1 h2
        rw [← e, hs] at hok
        simp only [Var.ty, hl, okType_pointer] at hok
        cases hok
      refine ⟨idt, base, o0, fun j => decide (o0 ≤ j) && w.has (j - o0), rfl, hsub,
        hh.mono_ro fun _ => rfl, fun o ho => by simp [ho], fun m' c o k _ hc hu hpr hh' => ?_⟩
      have hpres : ∀ j, Pres dm tenv (Θ j) j m m' := fun j => by
        by_cases ej : j = idt
        · subst ej; exact hpr
        · exact Pres.of_eq (hu.2 j ej)
      have hv : Vars dm tenv Θ n m' Γ env :=
        h.pres (fun i _ => hpres i) (fun i _ hk => hu.2 i fun ei => by
          rw [ei, hok] at hk
          cases hk) (fun j _ => hpres j) (hu.cell dm)
      obtain ⟨a, S, A, ha, -, -, hka, -⟩ := hh
      have hfr : Frame dm tenv Θ n m m' := hu.frame (.inr hpr) hok ⟨a, ha, hka⟩
      cases hi : w.init
      case true =>
        rw [Scope.mark_init c hf hi]
        exact ⟨hv, hfr⟩
      obtain ⟨d, hd⟩ := Var.mark_shape hl hi c
      have hs' : Slot dm tenv Θ n m' w idx' px := h2.upd hne hu.2 (.inr hpr)
      have hP := (((Slot.ptr_iffx hl).1 hs').2.2.2.1 q _ hout hl).2.1
      have hslot : Slot dm tenv Θ n m' (w.mark dm tenv c) idx' px := by
        rw [hd]
        refine Slot.out_done hs' hl hi ⟨hP, .inr ?_⟩
        rw [hop]
        refine ⟨idt, base, o0, hlt, rfl, hsub, (hh'.mono_ro fun _ => hro).mono fun j _ _ e => ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        have e2 : (w.mark dm tenv c).has (j - o0) = true := by rw [hd]; exact e.2
        rcases Var.mark_has_ptr hl hc e2 with e3 | e3
        · simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact .inl (by omega)
        · simp [e.1, e3]
      obtain ⟨id2, px2, h1', h2', -, h4'⟩ := hv.find_mark hf (Var.obj_po ho)
      rw [h1] at h1'
      cases h1'
      have e2 : id2 = idx' := by
        have := h2'.prov
        rw [h2.prov] at this
        cases this
        rfl
      subst e2
      exact ⟨h4' m' c (fun _ _ => rfl) (.inr (Pres.refl _ _ _)) hslot, hfr⟩
    case false =>
      -- a pointer: the object it points to
      have hPt := Vars.root_pointee hptr h hf (by simp only [Var.ty, hl, isPtr]) ho hout hr
      obtain ⟨hinit, rfl⟩ := Var.obj_ptr hl ho hout
      obtain ⟨idt, base, o0, hlt, rfl, hsub, hh⟩ := hPt
      refine ⟨idt, base, o0, fun _ => true, rfl, hsub, hh, fun _ _ => rfl,
        fun m' c o k _ _ hu hpr _ => ?_⟩
      have hpres : ∀ j, Pres dm tenv (Θ j) j m m' := fun j => by
        by_cases ej : j = idt
        · subst ej; exact hpr
        · exact Pres.of_eq (hu.2 j ej)
      have hv : Vars dm tenv Θ n m' Γ env :=
        h.pres (fun i _ => hpres i) (fun i _ hk => hu.2 i fun ei => by
          rw [ei, hh.ok] at hk
          cases hk) (fun j _ => hpres j) (hu.cell dm)
      have hok := hh.ok
      obtain ⟨a, S, A, ha, -, -, hka, -⟩ := hh
      rw [Scope.mark_init c hf hinit]
      exact ⟨hv, hu.frame (.inr hpr) hok ⟨a, ha, hka⟩⟩
  · -- an integer object or an aggregate: the object itself
    have hl : w.agg = some T := by rw [← Var.obj_np hnp]; exact ho
    have hnp' : ∀ q U, T ≠ .pointer q U := fun q U e => hnp q U (by rw [hl, e])
    obtain ⟨hs, hG⟩ := h2.toG hl hnp'
    rcases hcase with ⟨-, rfl⟩ | ⟨hk, -⟩
    · have ⟨a, S, A, ha, hp, _, hka, _⟩ := hG
      subst hp
      refine ⟨idx', a.base, 0, w.has, rfl, by rw [hs]; exact Sub.root, by rw [hs]; exact hG,
        fun o ho => by rw [Nat.zero_add]; exact ho, fun m' c o k hlf hc hu hpr hh => ?_⟩
      have hpr' := hpr
      rw [hs] at hh
      have hslot : Slot dm tenv Θ n m' (w.mark dm tenv c) idx' ⟨.alloc idx', a.base⟩ := by
        refine Slot.ofHoldsG ((Var.mark_agg w c).trans hl) hnp' hs ?_
        rw [Var.mark_ro]
        refine hh.mono fun j kj hlj e => ?_
        rcases Var.mark_has hl hc (hlj.mem_leaves _ hG.ok) e with rfl | e'
        · simp
        · simp [e']
      exact ⟨h4 m' c hu.2 (.inr hpr') hslot,
        hu.frame (.inr hpr') (by rw [hs]; exact hG.ok) ⟨a, ha, hka⟩⟩
    · rw [hs, hG.ok] at hk
      cases hk


/-- The same for a subobject assigned as a whole (`Scope.fill`): the
integer objects of the subobject of type `U` at offset `o` are assigned
after the store. -/
theorem Vars.find_objs (hptr : 0 < dm.sizeofPointer) {m : Mem} {Γ : Scope} {env : Env} {x : Ident}
    {w : Var} {T : CType} {q0 : Pointer} (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find x = some w)
    (ho : w.obj = some T) (hr : RootPtr dm tenv Θ n env m x q0) :
    ∃ id base o0 B, q0 = ⟨.alloc id, base + o0⟩ ∧ Sub dm tenv (Θ id) o0 T ∧
      HoldsG dm tenv m (Θ id) B w.ro id ⟨.alloc id, base⟩ ∧
      (∀ o, w.has o = true → B (o0 + o) = true) ∧
      ∀ (m' : Mem) (c : Option Nat) (o : Nat) (U : CType),
        (∀ c', c = some c' → o = c') → Upd id m m' → Pres dm tenv (Θ id) id m m' →
        HoldsG dm tenv m' (Θ id)
          (fun j => (leaves dm tenv depth U).any (fun l => j == o0 + o + l.1) || B j) w.ro id
          ⟨.alloc id, base⟩ →
        Vars dm tenv Θ n m' (Scope.fill dm tenv Γ x c U) env ∧ Frame dm tenv Θ n m m' := by
  obtain ⟨idx, px, h1, h2, h3, h4⟩ := h.find_fill hf (Var.obj_po ho)
  have ⟨px', idx', hl', hprov', hcase⟩ := hr
  rw [h1] at hl'
  cases hl'
  have e : idx' = idx := by
    have := h2.prov
    rw [hprov'] at this
    cases this
    rfl
  subst e
  rcases w.ptr_cases with ⟨q, U, hl⟩ | hnp
  · cases hout : w.out
    case true =>
      -- an out-parameter: the object the call gave it
      obtain ⟨-, rfl⟩ := Var.obj_ptr' hl ho
      obtain ⟨hop, idt, base, o0, rfl, hlt, hsub, hh⟩ := Vars.root_out hptr h1 h2 hl hout hr
      have hro : w.ro = false := ((Slot.ptr_iffx hl).1 h2).2.2.2.1 q _ hout hl |>.1
      have hok := hh.ok
      have hne : idx' ≠ idt := fun e => by
        obtain ⟨⟨hs, -⟩, -⟩ := (Slot.ptr_iffx hl).1 h2
        rw [← e, hs] at hok
        simp only [Var.ty, hl, okType_pointer] at hok
        cases hok
      refine ⟨idt, base, o0, fun j => decide (o0 ≤ j) && w.has (j - o0), rfl, hsub,
        hh.mono_ro fun _ => rfl, fun o ho => by simp [ho], fun m' c o U' hc hu hpr hh' => ?_⟩
      have hpres : ∀ j, Pres dm tenv (Θ j) j m m' := fun j => by
        by_cases ej : j = idt
        · subst ej; exact hpr
        · exact Pres.of_eq (hu.2 j ej)
      have hv : Vars dm tenv Θ n m' Γ env :=
        h.pres (fun i _ => hpres i) (fun i _ hk => hu.2 i fun ei => by
          rw [ei, hok] at hk
          cases hk) (fun j _ => hpres j) (hu.cell dm)
      obtain ⟨a, S, A, ha, -, -, hka, -⟩ := hh
      have hfr : Frame dm tenv Θ n m m' := hu.frame (.inr hpr) hok ⟨a, ha, hka⟩
      cases hi : w.init
      case true =>
        rw [Scope.fill_init c U' hf hi]
        exact ⟨hv, hfr⟩
      obtain ⟨d, hd⟩ := Var.fill_shape (dm := dm) (tenv := tenv) hl hi c U'
      have hs' : Slot dm tenv Θ n m' w idx' px := h2.upd hne hu.2 (.inr hpr)
      have hP := (((Slot.ptr_iffx hl).1 hs').2.2.2.1 q _ hout hl).2.1
      have hslot : Slot dm tenv Θ n m' (w.fill dm tenv c U') idx' px := by
        rw [hd]
        refine Slot.out_done hs' hl hi ⟨hP, .inr ?_⟩
        rw [hop]
        refine ⟨idt, base, o0, hlt, rfl, hsub, (hh'.mono_ro fun _ => hro).mono fun j _ _ e => ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        have e2 : (w.fill dm tenv c U').has (j - o0) = true := by rw [hd]; exact e.2
        rcases Var.fill_has_ptr hl hc e2 with ⟨l, hl', e3⟩ | e3
        · simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
          exact .inl ⟨l, hl', by omega⟩
        · simp [e.1, e3]
      obtain ⟨id2, px2, h1', h2', -, h4'⟩ := hv.find_fill hf (Var.obj_po ho)
      rw [h1] at h1'
      cases h1'
      have e2 : id2 = idx' := by
        have := h2'.prov
        rw [h2.prov] at this
        cases this
        rfl
      subst e2
      exact ⟨h4' m' c U' (fun _ _ => rfl) (.inr (Pres.refl _ _ _)) hslot, hfr⟩
    case false =>
      -- a pointer: the object it points to
      have hPt := Vars.root_pointee hptr h hf (by simp only [Var.ty, hl, isPtr]) ho hout hr
      obtain ⟨hinit, rfl⟩ := Var.obj_ptr hl ho hout
      obtain ⟨idt, base, o0, hlt, rfl, hsub, hh⟩ := hPt
      refine ⟨idt, base, o0, fun _ => true, rfl, hsub, hh, fun _ _ => rfl,
        fun m' c o U _ hu hpr _ => ?_⟩
      have hpres : ∀ j, Pres dm tenv (Θ j) j m m' := fun j => by
        by_cases ej : j = idt
        · subst ej; exact hpr
        · exact Pres.of_eq (hu.2 j ej)
      have hv : Vars dm tenv Θ n m' Γ env :=
        h.pres (fun i _ => hpres i) (fun i _ hk => hu.2 i fun ei => by
          rw [ei, hh.ok] at hk
          cases hk) (fun j _ => hpres j) (hu.cell dm)
      have hok := hh.ok
      obtain ⟨a, S, A, ha, -, -, hka, -⟩ := hh
      rw [Scope.fill_init c U hf hinit]
      exact ⟨hv, hu.frame (.inr hpr) hok ⟨a, ha, hka⟩⟩
  · -- an integer object or an aggregate: the object itself
    have hl : w.agg = some T := by rw [← Var.obj_np hnp]; exact ho
    have hnp' : ∀ q U, T ≠ .pointer q U := fun q U e => hnp q U (by rw [hl, e])
    obtain ⟨hs, hG⟩ := h2.toG hl hnp'
    rcases hcase with ⟨-, rfl⟩ | ⟨hk, -⟩
    · have ⟨a, S, A, ha, hp, _, hka, _⟩ := hG
      subst hp
      refine ⟨idx', a.base, 0, w.has, rfl, by rw [hs]; exact Sub.root, by rw [hs]; exact hG,
        fun o ho => by rw [Nat.zero_add]; exact ho, fun m' c o U hc hu hpr hh => ?_⟩
      have hpr' := hpr
      rw [hs] at hh
      have hslot : Slot dm tenv Θ n m' (w.fill dm tenv c U) idx' ⟨.alloc idx', a.base⟩ := by
        refine Slot.ofHoldsG ((Var.fill_agg w c U).trans hl) hnp' hs ?_
        rw [Var.fill_ro]
        refine hh.mono fun j kj hlj e => ?_
        rcases Var.fill_has hl hc (hlj.mem_leaves _ hG.ok) e with ⟨l, hl', rfl⟩ | e'
        · simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
          exact .inl ⟨l, hl', by omega⟩
        · simp [e']
      exact ⟨h4 m' c U hu.2 (.inr hpr') hslot,
        hu.frame (.inr hpr') (by rw [hs]; exact hG.ok) ⟨a, ha, hka⟩⟩
    · rw [hs, hG.ok] at hk
      cases hk

/-! ## Objects of static storage duration

They are the tail of every environment (`lookupVar`, §6.2.1p4), and of
every scope. -/

theorem ids_append : ∀ (a b : Env), ids (a ++ b) = ids a ++ ids b
  | [], _ => rfl
  | (_, p) :: a, b => by
    simp only [List.cons_append, ids]
    split <;> simp [ids_append a b]

theorem Vars.length {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env →
    Γ.length = env.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, (_, _) :: _, h => by simp [Vars.length h.2.2]

theorem Scope.pos_find : ∀ {Γ : Scope} {x : Ident},
    (Γ.pos x).isSome = true → (Γ.find x).isSome = true := by
  intro Γ x
  induction Γ with
  | nil => simp [Scope.pos]
  | cons w Γ ih =>
    simp only [Scope.pos, Scope.find]
    cases h : w.name == x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [↓reduceIte]
      split <;> simp

/-- The entry at a position of the scope counted from its outermost entry
(`Scope.pos`) is the object the name denotes (§6.2.1p4). -/
theorem Vars.pos_lookup {m : Mem} {x : Ident} : ∀ {Γ : Scope} {env : Env} {k : Nat},
    Vars dm tenv Θ n m Γ env → Γ.pos x = some k →
    ∃ a, env.lookup x = some a ∧ env.reverse[k]? = some (x, a)
  | [], _, _, _, h => by simp [Scope.pos] at h
  | _ :: _, [], _, h, _ => h.elim
  | w :: Γ, (y, p) :: env, k, h, hp => by
    obtain ⟨hy, -, ht⟩ := h
    simp only [Scope.pos] at hp
    split at hp
    · rename_i hwx
      split at hp
      case isFalse => cases hp
      cases hp
      have e : y = x := hy.symm.trans (beq_iff_eq.1 hwx)
      subst e
      refine ⟨p, by simp [List.lookup], ?_⟩
      rw [List.reverse_cons, List.getElem?_append_right (by simp [ht.length]), ht.length]
      simp
    · rename_i hwx
      obtain ⟨a, h1, h2⟩ := Vars.pos_lookup ht hp
      have hxy : (x == y) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hwx (beq_iff_eq.2 (hy.trans e.symm))
      refine ⟨a, by simp only [List.lookup, hxy]; exact h1, ?_⟩
      rw [List.reverse_cons, List.getElem?_append_left]
      · exact h2
      · exact (List.getElem?_eq_some_iff.1 h2).1

/-- The entry a name denotes, with what it says of the objects after it
(`AtOK`). -/
theorem Vars.find_at {m : Mem} {x : Ident} : ∀ {Γ : Scope} {env : Env} {v : Var},
    Vars dm tenv Θ n m Γ env → Γ.find x = some v →
    ∃ id p tl, env.lookup x = some p ∧ Slot dm tenv Θ n m v id p ∧ AtOK dm m v id tl ∧
      ∀ (k : Nat) (z : Ident × Pointer), tl.reverse[k]? = some z → env.reverse[k]? = some z
  | [], _, _, _, hf => by simp [Scope.find] at hf
  | _ :: _, [], _, h, _ => h.elim
  | w :: Γ, (y, p) :: env, v, h, hf => by
    obtain ⟨hy, ⟨id, hh, -, hat⟩, ht⟩ := h
    have hsuf : ∀ (k : Nat) (z : Ident × Pointer), env.reverse[k]? = some z → ((y, p) :: env).reverse[k]? = some z :=
      fun k z hz => by
        rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1]
        exact hz
    cases hwx : (w.name == x)
    case true =>
      obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      exact ⟨id, p, env, by simp only [List.lookup, hxy], hh.slot hadr, hat, hsuf⟩
    case false =>
      rw [Scope.find_cons_ne hwx] at hf
      obtain ⟨id', p', tl, h1, h2, h3, h4⟩ := Vars.find_at ht hf
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        intro e
        rw [e, beq_self_eq_true] at hwx
        cases hwx
      exact ⟨id', p', tl, by simp only [List.lookup, hxy]; exact h1, h2, h3,
        fun k z hz => hsuf k z (h4 k z hz)⟩

theorem Scope.pos_lt : ∀ {Γ : Scope} {x : Ident} {i : Nat}, Γ.pos x = some i → i < Γ.length
  | [], _, _, h => by simp [Scope.pos] at h
  | w :: Γ, x, i, h => by
    simp only [Scope.pos] at h
    split at h
    · split at h
      · cases h; simp
      · cases h
    · have := Scope.pos_lt h; simp only [List.length_cons]; omega

/-- The scope once the object of pointer type `x` holds the address of
the object at position `k` (`Scope.point`), which `y` denotes there and
whose address is `a`: the allocation of `x` holds `a`, and no other
changed (§6.5.16.1p2). -/
theorem Vars.point {m : Mem} {x y : Ident} {k : Nat} {a : Pointer} :
    ∀ {Γ : Scope} {env : Env} {v : Var},
    Vars dm tenv Θ n m Γ env → Γ.find x = some v → (∃ i, Γ.pos x = some i ∧ k < i) →
    env.reverse[k]? = some (y, a) → (∃ q U, v.agg = some (.pointer q U)) →
    ∃ id p, env.lookup x = some p ∧ Slot dm tenv Θ n m v id p ∧ id ∈ ids env ∧
      ∀ m' : Mem, (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        (n ≤ id ∨ Pres dm tenv (Θ id) id m m') →
        Slot dm tenv Θ n m' { v with init := false, tgt := some (y, k) } id p →
        HoldsP dm m' id a → Vars dm tenv Θ n m' (Γ.point x (y, k)) env
  | [], _, _, _, hf, _, _, _ => by simp [Scope.find] at hf
  | _ :: _, [], _, h, _, _, _, _ => h.elim
  | w :: Γ, (z, p) :: env, v, h, hf, hk, he, hpt => by
    obtain ⟨hz, ⟨id, hh, hid, hat⟩, ht⟩ := h
    obtain ⟨i, hi, hki⟩ := hk
    by_cases hwx : (w.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hxz : (x == z) = true := by rw [← hz]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      simp only [Scope.pos, hwx, hadr, Option.isNone_none, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      have hlt : k < env.length := by rw [← ht.length]; exact hki
      have he' : env.reverse[k]? = some (y, a) := by
        rw [List.reverse_cons, List.getElem?_append_left (by simpa using hlt)] at he
        exact he
      refine ⟨id, p, by simp only [List.lookup, hxz], hh.slot hadr,
        by simp only [ids, hh.prov]; exact List.mem_cons_self, fun m' ho hp hm' hP => ?_⟩
      have ht' := Vars.upd ht hid ho hp
      simp only [Scope.point, hwx, ↓reduceIte]
      refine ⟨hz, ⟨id, .of_slot hm' hadr, hid, fun _ _ x' k' htg => ?_⟩, ht'⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at htg
      obtain ⟨rfl, rfl⟩ := htg
      exact ⟨hpt, a, he', hP⟩
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf
      simp only [Scope.pos, hwx', Bool.false_eq_true, ↓reduceIte] at hi
      have hlt : k < env.length := by
        have := Scope.pos_lt hi
        rw [ht.length] at this
        omega
      have he' : env.reverse[k]? = some (y, a) := by
        rw [List.reverse_cons, List.getElem?_append_left (by simpa using hlt)] at he
        exact he
      obtain ⟨id', p', hl, hh', hid', hm⟩ := Vars.point ht hf ⟨i, hi, hki⟩ he' hpt
      have hne : id' ≠ id := fun e => hid (e ▸ hid')
      have hxz : (x == z) = false := by
        rw [← hz, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      refine ⟨id', p', by simp only [List.lookup, hxz]; exact hl, hh',
        by simp only [ids, hh.prov]; exact List.mem_cons_of_mem _ hid', fun m' ho hp hm' hP => ?_⟩
      simp only [Scope.point, hwx', Bool.false_eq_true, ↓reduceIte]
      exact ⟨hz, ⟨id, hh.upd hne.symm ho hp, hid, hat.of_eq (ho id hne.symm)⟩,
        hm m' ho hp hm' hP⟩

/-- The object a pointer of the function points to where the scope
records which one (`Scope.target`): the pointer holds its address
(§6.5.3.2p3), and the name of the object still denotes it. -/
theorem Vars.target {m : Mem} {Γ : Scope} {env : Env} {p y : Ident}
    (h : Vars dm tenv Θ n m Γ env) (ht : Γ.target p = some y) :
    ∃ idp pp a w idy, env.lookup p = some pp ∧ CellP dm m idp pp ∧ HoldsP dm m idp a ∧
      env.lookup y = some a ∧ Γ.find y = some w ∧ Slot dm tenv Θ n m w idy a := by
  unfold Scope.target at ht
  split at ht
  · rename_i v hf
    split at ht
    · rename_i x k htg
      split at ht
      · rename_i hc
        cases ht
        obtain ⟨hi, ho, hpos⟩ := hc
        obtain ⟨idp, pp, tl, h1, h2, h3, h4⟩ := h.find_at hf
        obtain ⟨⟨q, U, hl⟩, a, h5, h6⟩ := h3 hi ho y k htg
        obtain ⟨⟨-, hcell, -⟩, -⟩ := (Slot.ptr_iffx hl).1 h2
        obtain ⟨a', h7, h8⟩ := h.pos_lookup hpos
        rw [h4 k _ h5] at h8
        cases h8
        obtain ⟨w, hw⟩ : ∃ w, Γ.find y = some w := by
          cases e : Γ.find y with
          | some w => exact ⟨w, rfl⟩
          | none =>
            exfalso
            have := Scope.pos_find (Γ := Γ) (x := y)
            rw [hpos, e] at this
            exact absurd (this rfl) (by simp)
        obtain ⟨idy, py, h9, h10, -⟩ := h.find hw
        rw [h7] at h9
        cases h9
        exact ⟨idp, pp, a, w, idy, h1, hcell, h6, h7, hw, h10⟩
      · cases ht
    · cases ht
  · cases ht

/-- Two environments with distinct objects, one after the other, where no
entry of the first points to an object of the function (`Var.tgt`), whose
positions the second would move. -/
theorem Vars.append {m : Mem} {Δ : Scope} {tl : Env} : ∀ {Γ : Scope} {env : Env},
    Vars dm tenv Θ n m Γ env → Vars dm tenv Θ n m Δ tl → (∀ i ∈ ids env, i ∉ ids tl) →
    (∀ v ∈ Γ, v.tgt = none) → Vars dm tenv Θ n m (Γ ++ Δ) (env ++ tl)
  | [], [], _, ht, _, _ => ht
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, ht, hd, hn => by
    obtain ⟨hx, ⟨id, hh, hid, -⟩, hr⟩ := h
    have hp := hh.prov
    refine ⟨hx, ⟨id, hh, ?_, AtOK.none (.inr (hn v List.mem_cons_self))⟩,
      Vars.append hr ht (fun i hi => hd i ?_) fun w hw => hn w (List.mem_cons_of_mem _ hw)⟩
    · show id ∉ ids (env ++ tl)
      rw [ids_append, List.mem_append]
      rintro (h1 | h1)
      · exact hid h1
      · exact hd id (by simp only [ids, hp]; exact List.mem_cons_self) h1
    · simp only [ids, hp]; exact List.mem_cons_of_mem _ hi

/-- The objects of an environment are not among those after it. -/
theorem Vars.disjoint {m : Mem} {tl : Env} : ∀ {Γ : Scope} {env : Env},
    Vars dm tenv Θ n m Γ (env ++ tl) → ∀ i ∈ ids env, i ∉ ids tl
  | _, [], _, _, hi => by simp [ids] at hi
  | [], _ :: _, h, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, i, hi => by
    obtain ⟨-, ⟨id, hh, hid, -⟩, hr⟩ := h
    simp only [ids, hh.prov, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact fun h1 => hid (by
        show i ∈ ids (env ++ tl)
        rw [ids_append]; exact List.mem_append_right _ h1)
    · exact Vars.disjoint hr i hi

/-- The scope without the objects of the environment is the scope of the
objects of static storage duration, where the check has seen that. -/
theorem Vars.drop_eq {m : Mem} {Γ G : Scope} {env tl : Env} (h : Vars dm tenv Θ n m Γ (env ++ tl))
    (hl : G.length = tl.length) (hg : Scope.globsOk G Γ = true) : Γ.drop env.length = G := by
  have hlen := h.length
  rw [List.length_append] at hlen
  have he : Γ.length - G.length = env.length := by omega
  unfold Scope.globsOk at hg
  rw [← he]; exact of_decide_eq_true hg

/-- The objects of static storage duration of a scope whose tail they
are. -/
theorem Vars.tail {m : Mem} {Γ G : Scope} {env tl : Env} (h : Vars dm tenv Θ n m Γ (env ++ tl))
    (hl : G.length = tl.length) (hg : Scope.globsOk G Γ = true) : Vars dm tenv Θ n m G tl := by
  have hd := Vars.drop (news := env) h
  rwa [h.drop_eq hl hg] at hd

/-- A name no entry of `A` has is found in `B`. -/
theorem Scope.find_append_none {B : Scope} {x : Ident} : ∀ {A : Scope},
    List.find? (fun v => v.name == x) A = none → Scope.find (A ++ B) x = Scope.find B x
  | [], _ => rfl
  | v :: A, h => by
    rw [List.find?_cons] at h
    cases hvx : (v.name == x) with
    | true => rw [hvx] at h; cases h
    | false =>
      rw [hvx] at h
      rw [List.cons_append, Scope.find_cons_ne hvx]
      exact Scope.find_append_none h

/-- The allocation of an entry of an environment. -/
theorem mem_ids_of_getElem {id : AllocId} {base : Nat} {x : Ident} :
    ∀ {env : Env} {i : Nat}, env[i]? = some (x, ⟨.alloc id, base⟩) → id ∈ ids env
  | [], _, h => by simp at h
  | (y, p) :: env, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    cases h
    simp [ids]
  | (y, p) :: env, i + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have := mem_ids_of_getElem h
    unfold ids
    split <;> simp [this]

/-- Where the check finds a name: the entry of the environment at the same
position, which is the one the name is looked up as. -/
theorem Vars.find_pos {m : Mem} : ∀ {Γ : Scope} {env : Env} {x : Ident} {w : Var},
    Vars dm tenv Θ n m Γ env → Γ.find x = some w →
    ∃ (i : Nat) (p : Pointer), Γ[i]? = some w ∧ env[i]? = some (x, p) ∧ env.lookup x = some p
  | [], _, _, _, _, hf => by simp [Scope.find] at hf
  | _ :: _, [], _, _, h, _ => h.elim
  | v :: Γ, (y, p) :: env, x, w, h, hf => by
    obtain ⟨hy, -, ht⟩ := h
    cases hvx : (v.name == x) with
    | true =>
      obtain ⟨-, rfl⟩ := Scope.find_cons_eq hvx hf
      have : y = x := by rw [← hy]; simpa using hvx
      subst this
      exact ⟨0, p, rfl, rfl, by simp [List.lookup]⟩
    | false =>
      rw [Scope.find_cons_ne hvx] at hf
      obtain ⟨i, p', h1, h2, h3⟩ := Vars.find_pos ht hf
      have hyx : (x == y) = false := by
        subst hy
        have : v.name ≠ x := by simpa using hvx
        exact beq_false_of_ne (fun e => this e.symm)
      refine ⟨i + 1, p', h1, h2, ?_⟩
      show (match x == y with | true => some p | false => env.lookup x) = some p'
      rw [hyx]; exact h3

/-- The object of the entry at position `i`. -/
theorem Vars.slot_at {m : Mem} : ∀ {Γ : Scope} {env : Env} {i : Nat} {w : Var} {x : Ident}
    {p : Pointer}, Vars dm tenv Θ n m Γ env → Γ[i]? = some w → env[i]? = some (x, p) →
    w.adr = none → ∃ id, Slot dm tenv Θ n m w id p
  | [], _, _, _, _, _, _, hw, _, _ => by simp at hw
  | _ :: _, [], _, _, _, _, h, _, _, _ => h.elim
  | v :: Γ, (y, q) :: env, 0, w, x, p, h, hw, he, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hw he
    cases hw; cases he
    obtain ⟨-, ⟨id, hs, -⟩, -⟩ := h
    exact ⟨id, hs.slot ha⟩
  | v :: Γ, (y, q) :: env, i + 1, w, x, p, h, hw, he, ha => by
    simp only [List.getElem?_cons_succ] at hw he
    exact Vars.slot_at h.2.2 hw he ha


/-- A name the check finds among the objects of the function (the first
entries of the scope) denotes one of them, not an object of static storage
duration. -/
theorem Vars.find_in {m : Mem} {tl : Env} : ∀ {Γ : Scope} {env : Env} {x : Ident} {v : Var},
    Vars dm tenv Θ n m Γ (env ++ tl) → Scope.find (Γ.take env.length) x = some v →
    Γ.find x = some v ∧
      ∀ id p, (env ++ tl).lookup x = some p → p.prov = .alloc id → id ∈ ids env
  | _, [], _, _, _, hf => by simp [Scope.find] at hf
  | [], _ :: _, _, _, h, _ => h.elim
  | w :: Γ, (y, p0) :: env, x, v, h, hf => by
    obtain ⟨hy, ⟨id0, hh, -⟩, ht⟩ := h
    simp only [List.length_cons, List.take_succ_cons] at hf
    by_cases hwx : (w.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hf : Scope.find (w :: Γ) x = some w := by simp [Scope.find, hwx, hadr]
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      refine ⟨hf, fun id p hl hp => ?_⟩
      simp only [List.cons_append, List.lookup, hxy] at hl
      cases hl
      simp only [ids, hp]; exact List.mem_cons_self
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf ⊢
      obtain ⟨h1, h2⟩ := Vars.find_in ht hf
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      refine ⟨h1, fun id p hl hp => ?_⟩
      simp only [List.cons_append, List.lookup, hxy] at hl
      have := h2 id p hl hp
      simp only [ids, hh.prov]; exact List.mem_cons_of_mem _ this

/-- A name that no object of the function in the scope has (the head of
`Γ`, as long as `env`) is looked up past the objects of the function:
among those of static storage duration (§6.2.1p4). -/
theorem Vars.lookup_static {m : Mem} {tl : Env} : ∀ {Γ : Scope} {env : Env} {x : Ident},
    Vars dm tenv Θ n m Γ (env ++ tl) → List.find? (fun v => v.name == x) (Γ.take env.length) = none →
    (env ++ tl).lookup x = tl.lookup x
  | _, [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => h.elim
  | w :: Γ, (y, p0) :: env, x, h, hf => by
    obtain ⟨hy, -, ht⟩ := h
    simp only [List.length_cons, List.take_succ_cons, List.find?_cons] at hf
    cases hwx : (w.name == x) with
    | true => rw [hwx] at hf; cases hf
    | false =>
      rw [hwx] at hf
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx) e.symm
      simp only [List.cons_append, List.lookup, hxy]
      exact Vars.lookup_static ht hf

/-- An object the scope says is assigned has each of its integer objects
assigned. -/
theorem Var.ini_of_init {v : Var} (h : v.init = true) (o : Nat) : v.ini o = true := by
  unfold Var.ini
  cases v.agg <;> simp [Var.has, h]

/-! ### The counter of a loop the check follows -/

/-- The typing with the allocation `id` typed `void`, the counter of a
loop in an iteration the check follows (`Var.pin`, `unroll`): as for a
count (`Var.gty`), no pointer points to it and no store changes it
(`Frame.ptr`). -/
def Typing.hide (Θ : Typing) (id : AllocId) : Typing :=
  { Θ with ty := fun j => if j = id then .void else Θ.ty j }

theorem Typing.hide_ne {Θ : Typing} {id j : AllocId} (h : j ≠ id) : Θ.hide id j = Θ j := by
  show (if j = id then CType.void else Θ.ty j) = Θ.ty j
  simp [h]

theorem Typing.hide_eq (Θ : Typing) (id : AllocId) : Θ.hide id id = .void := by
  show (if id = id then CType.void else Θ.ty id) = .void
  simp

theorem mem_ids_of_lookup {id : AllocId} {base : Nat} {x : Ident} :
    ∀ {env : Env}, env.lookup x = some ⟨.alloc id, base⟩ → id ∈ ids env
  | [], h => by cases h
  | (y, p) :: env, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      simp only [ids]; exact List.mem_cons_self
    · have := mem_ids_of_lookup (env := env) h
      cases hp : p.prov with
      | alloc i => simp only [ids, hp]; exact List.mem_cons_of_mem _ this
      | empty => simp only [ids, hp]; exact this

theorem Var.pin_frozen (v : Var) (K : Int) (hl : v.agg = none) : (v.pin K).frozen = true := by
  simp [Var.pin, Var.frozen, hl]

/-- The scope with the counter of a loop as a count of its value `K`
(`Var.pin`), under the typing that hides it (`Typing.hide`): the counter
is an object of the function, not const, which holds `K`. -/
theorem Vars.pin {m : Mem} {x : Ident} {vi : Var} {K : Int} {id : AllocId} {base : Nat}
    (hl : vi.agg = none) (hro : vi.ro = false) (hcn : vi.cnt = none) (hn : n ≤ id)
    (hK : Fixed dm m vi.kind K id) :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env → Γ.find x = some vi →
      env.lookup x = some ⟨.alloc id, base⟩ →
      Vars dm tenv (Θ.hide id) n m (Γ.put x (vi.pin K)) env
  | [], _, _, hf, _ => by simp [Scope.find] at hf
  | _ :: _, [], h, _, _ => h.elim
  | w :: Γ, (y, p) :: env, h, hf, hlk => by
    obtain ⟨hy, ⟨id', hh, hid, hat⟩, ht⟩ := h
    have hnp : ∀ q U, vi.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
    by_cases hwx : (w.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      simp only [List.lookup, hxy] at hlk
      cases hlk
      have e : id' = id := by
        have := hh.prov
        simp only at this
        cases this; rfl
      subst id'
      simp only [Scope.put, hwx, ↓reduceIte]
      have hfz : w.frozen = false := Var.not_frozen_ro hro
      have hat' : AtOK dm m (w.pin K) id env :=
        hat.vac (fun q U e => absurd e (hnp q U)) rfl rfl fun h => h
      obtain ⟨-, h1⟩ := (Slot.obj_iff hnp hfz).1 (hh.slot hadr)
      have hnp' : ∀ q U, (w.pin K).agg ≠ some (.pointer q U) := hnp
      refine ⟨hy, ⟨id, .of_slot ((Slot.obj_iffx hnp').2 ⟨⟨?_, ?_⟩, fun _ => ?_, fun c q U _ e => ?_,
        fun q U _ e => absurd e (hnp q U), fun q U e => absurd e (hnp q U),
        fun q U _ e => absurd e (hnp q U)⟩) hadr, hid, hat'⟩,
        ht.retype (fun i hi => Typing.hide_ne fun e => hid (by rw [← e]; exact hi))
          (fun i hi => Typing.hide_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hn))) (fun _ => rfl) rfl rfl rfl⟩
      · rw [Typing.hide_eq, Var.gty_frozen (Var.pin_frozen w K hl)]
      · exact h1.mono_ro fun e => by cases e
      · exact hK
      · exact absurd e (hnp q U)
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      simp only [List.lookup, hxy] at hlk
      have hin := mem_ids_of_lookup hlk
      simp only [Scope.put, hwx', Bool.false_eq_true, ↓reduceIte]
      have hne : id' ≠ id := fun e => hid (e ▸ hin)
      exact ⟨hy, ⟨id', hh.retype (Typing.hide_ne hne) (fun i hi => Typing.hide_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hn)))
        (fun _ => rfl) rfl rfl rfl, hid, hat⟩, Vars.pin hl hro hcn hn hK ht hf hlk⟩

/-- The scope with the counter of a loop again after an iteration
(`unpin`), under the typing that does not hide it: the counter is in the
allocation as it was where the iteration began. -/
theorem Vars.unpin {m m0 : Mem} {x : Ident} {vi : Var} {K : Int} {id : AllocId} {base : Nat}
    (hl : vi.agg = none) (hfz : vi.frozen = false) (hn : n ≤ id)
    (hs : Slot dm tenv Θ n m0 vi id ⟨.alloc id, base⟩) (he : m.allocs[id]? = m0.allocs[id]?) :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv (Θ.hide id) n m Γ env → Γ.find x = some (vi.pin K) →
      env.lookup x = some ⟨.alloc id, base⟩ →
      Vars dm tenv Θ n m (Γ.put x vi) env
  | [], _, _, hf, _ => by simp [Scope.find] at hf
  | _ :: _, [], h, _, _ => h.elim
  | w :: Γ, (y, p) :: env, h, hf, hlk => by
    obtain ⟨hy, ⟨id', hh, hid, hat⟩, ht⟩ := h
    have hnp : ∀ q U, vi.agg ≠ some (.pointer q U) := fun q U e => by rw [hl] at e; cases e
    by_cases hwx : (w.name == x) = true
    · obtain ⟨hadr, rfl⟩ := Scope.find_cons_eq hwx hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      simp only [List.lookup, hxy] at hlk
      cases hlk
      have e : id' = id := by
        have := hh.prov
        simp only at this
        cases this; rfl
      subst id'
      simp only [Scope.put, hwx, ↓reduceIte]
      obtain ⟨hs1, hs2⟩ := (Slot.obj_iff hnp hfz).1 hs
      have hat' : AtOK dm m vi id env := fun hi ho x k ht => by
        rw [hl] at hl
        have h0 : ∀ q U, (vi.pin K).agg ≠ some (.pointer q U) := hnp
        obtain ⟨⟨q, U, e⟩, -⟩ := hat hi ho x k ht
        exact absurd e (h0 q U)
      refine ⟨hy, ⟨id, .of_slot ((Slot.obj_iff hnp hfz).2 ⟨hs1, hs2.of_eq he⟩) hadr, hid, hat'⟩,
        ht.retype (fun i hi => (Typing.hide_ne fun e => hid (by rw [← e]; exact hi)).symm)
          (fun i hi => (Typing.hide_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hn))).symm) (fun _ => rfl) rfl rfl rfl⟩
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [Scope.find_cons_ne hwx'] at hf
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      simp only [List.lookup, hxy] at hlk
      have hin := mem_ids_of_lookup hlk
      simp only [Scope.put, hwx', Bool.false_eq_true, ↓reduceIte]
      have hne : id' ≠ id := fun e => hid (e ▸ hin)
      exact ⟨hy, ⟨id', hh.retype (Typing.hide_ne hne).symm
        (fun i hi => (Typing.hide_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hn))).symm) (fun _ => rfl) rfl rfl rfl, hid,
        hat⟩, Vars.unpin hl hfz hn hs he ht hf hlk⟩

/-- A computation under the typing that hides the counter of a loop is
one under the typing that does not: the counter is an object of the
function, and the typing hides it as one no store changes. -/
theorem Frame.unhide {m m' : Mem} {id : AllocId} (h : Frame dm tenv (Θ.hide id) n m m')
    (hn : n ≤ id) (hok : okType dm tenv depth (Θ id) = true) : Frame dm tenv Θ n m m' :=
  ⟨h.1, fun j hj => by rw [← Typing.hide_ne (id := id) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hn))]; exact h.2 j hj, h.3,
    fun j hj hk => h.ptr j hj (by
      by_cases e : j = id
      · subst e; rw [hok] at hk; cases hk
      · rw [Typing.hide_ne e]; exact hk), h.fn, h.hid, h.cell⟩

/-- `Frame.unhide` for a statement. -/
theorem FrameS.unhide {m m' : Mem} {id : AllocId} (h : FrameS dm tenv (Θ.hide id) n m m')
    (hn : n ≤ id) (hok : okType dm tenv depth (Θ id) = true) : FrameS dm tenv Θ n m m' :=
  ⟨h.1, fun j hj => by rw [← Typing.hide_ne (id := id) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hn))]; exact h.2 j hj, h.3,
    fun j hj hk hc => by
      by_cases e : j = id
      · subst e; rw [hok] at hk; cases hk
      · exact h.ptr j hj (by rw [Typing.hide_ne e]; exact hk) (by rw [Typing.hide_ne e]; exact hc),
    h.fn, h.hid, h.cell⟩

/-- `Frame.hide_same` for a statement. -/
theorem FrameS.hide_same {m m' : Mem} {id : AllocId} (h : FrameS dm tenv (Θ.hide id) n m m')
    (hid : id < m.allocs.length) : m'.allocs[id]? = m.allocs[id]? :=
  h.ptr id hid (by rw [Typing.hide_eq]; exact okType_void) (.inr (by rw [Typing.hide_eq]; rfl))

/-- The counter of a loop does not change in an iteration. -/
theorem Frame.hide_same {m m' : Mem} {id : AllocId} (h : Frame dm tenv (Θ.hide id) n m m')
    (hid : id < m.allocs.length) : m'.allocs[id]? = m.allocs[id]? :=
  h.ptr id hid (by rw [Typing.hide_eq]; exact okType_void)

/-! ### The address of an lvalue that is evaluated once -/

/-- The typing while the rest of `(P = l, e)` is evaluated: the
elaborator's object, the allocation `id`, holds the address `q` of the
subobject `r` that `l` designates. Its type is `void`, as for a count
(`Var.gty`): nothing changes it (`Frame.ptr`). -/
def Typing.hold (Θ : Typing) (id : AllocId) (r : Place) (q : Pointer) : Typing :=
  { Θ with ty := fun j => if j = id then .void else Θ.ty j, adr := some (r, q) }

theorem Typing.hold_ne {Θ : Typing} {id j : AllocId} {r : Place} {q : Pointer} (h : j ≠ id) :
    Θ.hold id r q j = Θ j := by
  show (if j = id then CType.void else Θ.ty j) = Θ.ty j
  simp [h]

theorem Typing.hold_eq (Θ : Typing) (id : AllocId) (r : Place) (q : Pointer) :
    Θ.hold id r q id = .void := by
  show (if id = id then CType.void else Θ.ty id) = .void
  simp

theorem okType_adrTy : okType dm tenv depth (adrTy dm) = true := by
  simp [depth, adrTy, okType, sizeAlign]

/-- Where the elaborator's object is there is no object of the type the
typing has for it: that is larger. -/
theorem CellP.no_obj (hptr : 0 < dm.sizeofPointer) {m : Mem} {id : AllocId} {p : Pointer}
    (h : CellP dm m id p) (b : Nat → Bool) (ro : Bool) (p' : Pointer) :
    ¬ HoldsG dm tenv m (adrTy dm) b ro id p' := by
  intro hh
  obtain ⟨a, S, A, h1, -, -, -, -, -, h7, h8, -⟩ := hh
  obtain ⟨a', h1', -, -, -, -, h8', -⟩ := h
  rw [h1] at h1'
  cases h1'
  simp only [adrTy, sizeAlign, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Option.some.injEq, Prod.mk.injEq] at h7
  have h : (dm.sizeofPointer + 1) * dm.sizeOf .uchar = dm.sizeofPointer := by
    rw [h7.1, ← h8, h8']
  rcases Nat.eq_zero_or_pos (dm.sizeOf .uchar) with e | e
  · rw [e] at h; omega
  · have := Nat.mul_le_mul_left (dm.sizeofPointer + 1) e
    omega

/-- The elaborator's object for an address a name denotes. -/
theorem Vars.find_adr {m : Mem} : ∀ {Γ : Scope} {env : Env} {x : Ident} {r : Adr},
    Vars dm tenv Θ n m Γ env → Γ.findAdr x = some r →
    ∃ id p, env.lookup x = some p ∧ AdrSlot dm Θ m r id p
  | [], _, _, _, _, hf => by simp [Scope.findAdr] at hf
  | _ :: _, [], _, _, h, _ => h.elim
  | w :: Γ, (y, p) :: env, x, r, h, hf => by
    obtain ⟨hy, ⟨id, hh, -⟩, ht⟩ := h
    cases hwx : (w.name == x) with
    | true =>
      simp only [Scope.findAdr, hwx, ↓reduceIte] at hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      exact ⟨id, p, by simp only [List.lookup, hxy], hh.adr hf⟩
    | false =>
      simp only [Scope.findAdr, hwx, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨id', p', h1, h2⟩ := Vars.find_adr ht hf
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx) e.symm
      exact ⟨id', p', by simp only [List.lookup, hxy]; exact h1, h2⟩

/-- An object of the program is not the elaborator's object. -/
theorem Slot.ne_adr (hptr : 0 < dm.sizeofPointer) {m : Mem} {v : Var} {id : AllocId} {p p' : Pointer}
    (h : Slot dm tenv Θ n m v id p) (hc : CellP dm m id p') : Θ id ≠ adrTy dm := by
  intro e
  rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
  · obtain ⟨⟨hs, -⟩, -⟩ := (Slot.ptr_iffx hl).1 h
    rw [e] at hs
    simp [Var.ty, hl, adrTy] at hs
  · cases hfz : v.frozen with
    | true =>
      obtain ⟨⟨hs, -⟩, -⟩ := (Slot.obj_iffx hnp).1 h
      rw [e, Var.gty_frozen hfz] at hs
      simp [adrTy] at hs
    | false =>
      obtain ⟨hs, hh⟩ := (Slot.obj_iff hnp hfz).1 h
      rw [← hs, e] at hh
      exact hc.no_obj hptr _ _ _ hh

theorem Scope.noAdr_mem {Γ : Scope} (h : Γ.noAdr = true) : ∀ v ∈ Γ, ∀ r, v.adr ≠ some (.held r) :=
  fun v hv r e => by
    have := List.all_eq_true.1 h v hv
    rw [e] at this
    cases this

/-- Where the elaborator's object holds nothing the check knows, the scope
says so already. -/
theorem Scope.setAdr_none {x : Ident} : ∀ {Γ : Scope}, Γ.findAdr x = some .free → Γ.setAdr x .free = Γ
  | [], h => by simp [Scope.findAdr] at h
  | v :: Γ, h => by
    simp only [Scope.findAdr] at h
    simp only [Scope.setAdr]
    split at h
    · rename_i hv
      simp only [hv, ↓reduceIte]
      rw [← h]
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte, Scope.setAdr_none h]

/-- Another typing that differs in the elaborator's object only, for a
scope without it. -/
theorem Vars.agree_of {m : Mem} {id : AllocId}
    (hne : ∀ j, j ≠ id → Θ' j = Θ j) (hag : Agree dm tenv Θ Θ' n m)
    (hc : ∀ c, Θ'.cnt c = Θ.cnt c) (hop : Θ'.op = Θ.op) (hfn : Θ'.fn = Θ.fn) :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env → id ∉ ids env →
      (∀ v ∈ Γ, ∀ r, v.adr ≠ some (.held r)) → Vars dm tenv Θ' n m Γ env
  | [], [], _, _, _ => trivial
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, hni, hu => by
    obtain ⟨hx, ⟨j, hj, hjd, hjt⟩, hr⟩ := h
    have hpv := hj.prov
    have hjne : j ≠ id := fun e => hni (by simp only [ids, hpv]; exact e ▸ List.mem_cons_self)
    refine ⟨hx, ⟨j, ?_, hjd, hjt⟩, Vars.agree_of hne hag hc hop hfn hr (fun hi => hni (by
      simp only [ids, hpv]; exact List.mem_cons_of_mem _ hi)) fun v hv => hu v (List.mem_cons_of_mem _ hv)⟩
    cases ha : v.adr with
    | none => exact .of_slot ((hj.slot ha).agree (hne j hjne) hag hc hop hfn) ha
    | some a =>
      cases a with
      | free => exact .of_adr (hj.adr_agg ha) ⟨(hj.adr ha).1, (hne j hjne).trans (hj.adr ha).2⟩ ha
      | held a => exact absurd ha (hu v List.mem_cons_self a)
      | lock => exact .of_adr (hj.adr_agg ha) ⟨(hj.adr ha).1, (hne j hjne).trans (hj.adr ha).2⟩ ha

/-- The scope where the elaborator's object `x` for an address holds
another thing, `r'`, under another typing that differs from the one before
in that object only. The check knows of no other address (`Scope.noAdr`). -/
theorem Vars.set_adr {m : Mem} {x : Ident} {r r' : Adr} {id : AllocId} {base : Nat}
    (hne : ∀ j, j ≠ id → Θ' j = Θ j) (hag : Agree dm tenv Θ Θ' n m)
    (hc : ∀ c, Θ'.cnt c = Θ.cnt c) (hop : Θ'.op = Θ.op) (hfn : Θ'.fn = Θ.fn)
    (hs : AdrSlot dm Θ' m r' id ⟨.alloc id, base⟩) :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env → Γ.findAdr x = some r →
      (∀ v ∈ Γ.setAdr x .free, ∀ r, v.adr ≠ some (.held r)) →
      env.lookup x = some ⟨.alloc id, base⟩ → Vars dm tenv Θ' n m (Γ.setAdr x r') env
  | [], _, _, hf, _, _ => by simp [Scope.findAdr] at hf
  | _ :: _, [], h, _, _, _ => h.elim
  | w :: Γ, (y, p) :: env, h, hf, hu, hlk => by
    obtain ⟨hy, ⟨id', hh, hid, hat⟩, ht⟩ := h
    cases hwx : (w.name == x) with
    | true =>
      simp only [Scope.findAdr, hwx, ↓reduceIte] at hf
      simp only [Scope.setAdr, hwx, ↓reduceIte, List.forall_mem_cons] at hu ⊢
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      simp only [List.lookup, hxy] at hlk
      cases hlk
      have e : id' = id := by
        have := hh.prov
        simp only at this
        cases this; rfl
      subst id'
      have hl := hh.adr_agg hf
      exact ⟨hy, ⟨id, .of_adr hl hs rfl, hid, fun hi ho z k htg => by
        obtain ⟨⟨q, U, e⟩, -⟩ := hat hi ho z k htg
        rw [hl] at e; cases e⟩, Vars.agree_of hne hag hc hop hfn ht hid hu.2⟩
    | false =>
      simp only [Scope.findAdr, hwx, Bool.false_eq_true, ↓reduceIte] at hf
      simp only [Scope.setAdr, hwx, Bool.false_eq_true, ↓reduceIte, List.forall_mem_cons] at hu ⊢
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx) e.symm
      simp only [List.lookup, hxy] at hlk
      have hne' : id' ≠ id := fun e => hid (e ▸ mem_ids_of_lookup hlk)
      refine ⟨hy, ⟨id', ?_, hid, hat⟩, Vars.set_adr hne hag hc hop hfn hs ht hf hu.2 hlk⟩
      cases ha : w.adr with
      | none => exact .of_slot ((hh.slot ha).agree (hne id' hne') hag hc hop hfn) ha
      | some a =>
        cases a with
        | free => exact .of_adr (hh.adr_agg ha) ⟨(hh.adr ha).1, (hne id' hne').trans (hh.adr ha).2⟩ ha
        | held a => exact absurd ha (hu.1 a)
        | lock => exact .of_adr (hh.adr_agg ha) ⟨(hh.adr ha).1, (hne id' hne').trans (hh.adr ha).2⟩ ha

/-- The scope as a function sees it that is called while the elaborator's
object holds an address (`Scope.hush`): the object has the type `void` in
the typing. -/
theorem Vars.hush {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env →
    Vars dm tenv Θ n m Γ.hush env
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | v :: Γ, (x, p) :: env, h => by
    obtain ⟨hx, ⟨id, hh, hid, hat⟩, ht⟩ := h
    refine ⟨hx, ⟨id, ?_, hid, hat⟩, Vars.hush ht⟩
    show Ent dm tenv Θ n m { v with adr := v.adr.map Adr.hush } id p
    cases ha : v.adr with
    | none =>
      have e : ({ v with adr := none } : Var) = v := by
        cases v
        simp only at ha
        subst ha
        rfl
      rw [Option.map_none, e]
      exact hh
    | some r =>
      cases r with
      | free => exact .of_adr (hh.adr_agg ha) (hh.adr ha) rfl
      | held r => exact .of_adr (r := .lock) (hh.adr_agg ha) ⟨(hh.adr ha).1, (hh.adr ha).2.1⟩ rfl
      | lock => exact .of_adr (hh.adr_agg ha) (hh.adr ha) rfl

/-- A computation under the typing that has the address the elaborator's
object holds is one under the typing that does not. -/
theorem Frame.unhold (hptr : 0 < dm.sizeofPointer) {m m' : Mem} {id : AllocId} {r : Place}
    {q p : Pointer} (h : Frame dm tenv (Θ.hold id r q) n m m') (hty : Θ id = adrTy dm)
    (hc : CellP dm m id p) : Frame dm tenv Θ n m m' :=
  ⟨h.1, fun j hj => by
      by_cases e : j = id
      · subst e
        intro b ro p' hh
        rw [hty] at hh
        exact absurd hh (hc.no_obj hptr _ _ _)
      · rw [← Typing.hold_ne (r := r) (q := q) e]; exact h.2 j hj, h.3,
    fun j hj hk => h.ptr j hj (by
      by_cases e : j = id
      · subst e; rw [hty, okType_adrTy] at hk; cases hk
      · rw [Typing.hold_ne e]; exact hk), h.fn, h.hid, h.cell⟩

/-- The pointers of the profile, with the elaborator's object hidden. -/
theorem Agree.hold (hptr : 0 < dm.sizeofPointer) {m : Mem} {id : AllocId} {r : Place}
    {q p : Pointer} (hty : Θ id = adrTy dm) (hc : CellP dm m id p) :
    Agree dm tenv Θ (Θ.hold id r q) n m := fun i _ => by
  by_cases e : i = id
  · subst e
    exact .inr fun b ro p' => by rw [hty]; exact hc.no_obj hptr b ro p'
  · exact .inl (Typing.hold_ne e)

theorem Agree.unhold {m : Mem} {id : AllocId} {r : Place} {q : Pointer} :
    Agree dm tenv (Θ.hold id r q) Θ n m := fun i _ => by
  by_cases e : i = id
  · subst e
    exact .inr fun b ro p' hh => by
      have := hh.ok
      rw [Typing.hold_eq, okType_void] at this
      cases this
  · exact .inl (Typing.hold_ne e).symm

/-- Where an lvalue starts from, with the elaborator's object hidden: it
is another object. -/
theorem RootPtr.hold (hptr : 0 < dm.sizeofPointer) {env : Env} {m : Mem} {x : Ident}
    {q0 : Pointer} {id : AllocId} {r : Place} {q p : Pointer} (h : RootPtr dm tenv Θ n env m x q0)
    (hty : Θ id = adrTy dm) (hc : CellP dm m id p)
    (hx : ∀ px, env.lookup x = some px → px.prov ≠ .alloc id) :
    RootPtr dm tenv (Θ.hold id r q) n env m x q0 := by
  obtain ⟨px, idx, h1, h2, h3⟩ := h
  have hne : idx ≠ id := fun e => hx px h1 (e ▸ h2)
  refine ⟨px, idx, h1, h2, ?_⟩
  rw [Typing.hold_ne hne]
  refine h3.imp_right fun ⟨hk, hlt, qv, hP, hq⟩ => ⟨hk, hlt, qv, hP, ?_⟩
  refine hq.imp (fun ⟨h4, h5, h6⟩ => ⟨h4, h5, fun e => ?_⟩)
    fun ⟨q', U, idt, base, o, h4, h5, h6, h7, h8, h9, h10⟩ => ?_
  · obtain ⟨q', U, h7, h8⟩ := h6 e
    exact ⟨q', U, h7, h8.agree (Agree.hold hptr hty hc)⟩
  · have hn' : idt ≠ id := fun e => by
      subst e
      rw [hty] at h10
      exact hc.no_obj hptr _ _ _ h10
    exact ⟨q', U, idt, base, o, h4, h5, h6, h7, h8, by rw [Typing.hold_ne hn']; exact h9,
      by rw [Typing.hold_ne hn']; exact h10⟩

/-! ## What a call fills

The objects whose addresses a call takes for out-parameters (`Fills`),
which the called function assigns as a whole (§6.5.2.2p4). -/

/-- Two sets of assigned integer objects of one object, together. -/
theorem HoldsG.or {m : Mem} {T : CType} {b b' : Nat → Bool} {ro ro' : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG dm tenv m T b ro id p) (h' : HoldsG dm tenv m T b' ro' id p) :
    HoldsG dm tenv m T (fun j => b j || b' j) ro id p := by
  obtain ⟨a, S, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  obtain ⟨a', S', A', h1', -, -, -, -, -, -, -, -, -, -, h12'⟩ := h'
  rw [h1] at h1'
  cases h1'
  refine ⟨a, S, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun o k hl e => ?_⟩
  simp only [Bool.or_eq_true] at e
  rcases e with e | e
  · exact h12 o k hl e
  · exact h12' o k hl e

/-- An object of integer type has no subobject but itself. -/
theorem Sub.int_inv {T U : CType} {o : Nat} (h : Sub dm tenv T o U) :
    ∀ {k : IntKind}, T = .int k → o = 0 ∧ U = .int k := by
  induction h with
  | root => intro k hT; exact ⟨rfl, hT⟩
  | elem _ _ _ ih => intro k hT; cases (ih hT).2
  | mem _ _ ih => intro k hT; cases (ih hT).2

theorem Scope.find_name : ∀ {Γ : Scope} {x : Ident} {w : Var}, Γ.find x = some w → w.name = x
  | [], _, _, h => by simp [Scope.find] at h
  | v :: Γ, x, w, h => by
    cases hv : (v.name == x) with
    | true =>
      obtain ⟨-, rfl⟩ := Scope.find_cons_eq hv h
      simpa using hv
    | false => exact Scope.find_name (by rwa [Scope.find_cons_ne hv] at h)

theorem Scope.find_assign_eq : ∀ (Γ : Scope) (a x : Ident),
    (Γ.assign a).find x =
      (Γ.find x).map (fun w => if w.name = a then { w with init := true } else w)
  | [], _, _ => rfl
  | v :: Γ, a, x => by
    have ih := Scope.find_assign_eq Γ a x
    by_cases hva : v.name = a
    · simp only [Scope.assign, hva, beq_self_eq_true, ↓reduceIte, Scope.find]
      split
      · split <;> simp [hva]
      · rename_i hvx
        cases hf : Scope.find Γ x with
        | none => rfl
        | some w =>
          have hw : w.name = x := Scope.find_name (Γ := Γ) hf
          have : w.name ≠ a := by
            intro e
            rw [← e, hw] at hvx
            simp at hvx
          simp [this]
    · have hva' : (v.name == a) = false := by simpa using hva
      simp only [Scope.assign, hva', Bool.false_eq_true, ↓reduceIte, Scope.find]
      split
      · split <;> simp [hva]
      · exact ih

theorem Scope.find_fill_eq : ∀ (Γ : Scope) (a : Ident) (c : Option Nat) (U : CType) (x : Ident),
    (Scope.fill dm tenv Γ a c U).find x =
      (Γ.find x).map (fun w => if w.name = a then w.fill dm tenv c U else w)
  | [], _, _, _, _ => rfl
  | v :: Γ, a, c, U, x => by
    have ih := Scope.find_fill_eq Γ a c U x
    by_cases hva : v.name = a
    · simp only [Scope.fill, hva, beq_self_eq_true, ↓reduceIte, Scope.find,
        Var.fill_name, Var.fill_adr]
      split
      · split <;> simp [hva]
      · rename_i hvx
        cases hf : Scope.find Γ x with
        | none => rfl
        | some w =>
          have hw : w.name = x := Scope.find_name (Γ := Γ) hf
          have : w.name ≠ a := by
            intro e
            rw [← e, hw] at hvx
            simp at hvx
          simp [this]
    · have hva' : (v.name == a) = false := by simpa using hva
      simp only [Scope.fill, hva', Bool.false_eq_true, ↓reduceIte, Scope.find]
      split
      · split <;> simp [hva]
      · exact ih


/-- What a call leaves at the subobject `f` (`Fills`) of an object of the
environment: every integer object of the subobject is assigned
(§6.5.2.2p4, §6.3.2.1p2). The object is one the environment names, or,
for an out-parameter of the running function (`Var.out`), the object the
pointer it holds points to (`Typing.op`), if that is not a null pointer.
The offset `o` of the subobject in it is the one `f` gives, if it gives
one. -/
def FillDone (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (m : Mem) (env : Env)
    (f : Ident × Option Nat × CType) : Prop :=
  ∃ id base, env.lookup f.1 = some ⟨.alloc id, base⟩ ∧
    ((isPtr (Θ id) = false ∧ ∃ o bt o', Sub dm tenv (Θ id) o f.2.2 ∧
      (∀ c, f.2.1 = some c → o = c) ∧ base + o = bt + o' ∧
      HoldsG dm tenv m (Θ id)
        (fun j => decide (o' ≤ j) && (leaves dm tenv depth f.2.2).any fun l => l.1 == j - o')
        false id ⟨.alloc id, bt⟩) ∨
     (isPtr (Θ id) = true ∧ (Θ.op id = Pointer.null ∨
      ∃ idt bt o o', (Θ.op id).prov = .alloc idt ∧ (Θ.op id).addr + o = bt + o' ∧
        (∀ c, f.2.1 = some c → o = c) ∧
        HoldsG dm tenv m (Θ idt)
          (fun j => decide (o' ≤ j) && (leaves dm tenv depth f.2.2).any fun l => l.1 == j - o')
          false idt ⟨.alloc idt, bt⟩)))

/-- Two objects of one allocation start at one address. -/
theorem HoldsG.base_eq {m : Mem} {T T' : CType} {b b' : Nat → Bool} {ro ro' : Bool}
    {id : AllocId} {base base' : Nat} (h : HoldsG dm tenv m T b ro id ⟨.alloc id, base⟩)
    (h' : HoldsG dm tenv m T' b' ro' id ⟨.alloc id, base'⟩) : base = base' := by
  obtain ⟨a, -, -, ha, hp, -⟩ := h
  obtain ⟨a', -, -, ha', hp', -⟩ := h'
  rw [ha] at ha'
  cases ha'
  have e1 := congrArg Pointer.addr hp
  have e2 := congrArg Pointer.addr hp'
  simp only at e1 e2
  rw [e1, e2]

/-- The object an out-parameter points to, with the subobject a call
filled (`FillDone`) assigned. -/
theorem Vars.fillOut {m : Mem} {Γ : Scope} {env : Env} {f : Ident × Option Nat × CType}
    {w : Var} {q : Quals} {U : CType}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find f.1 = some w) (hl : w.agg = some (.pointer q U))
    (hout : w.out = true) (hd : FillDone dm tenv Θ m env f) :
    Vars dm tenv Θ n m (Scope.fill dm tenv Γ f.1 f.2.1 f.2.2) env := by
  obtain ⟨id, p, h1, hs, -, h4⟩ := h.find_fill hf fun _ _ _ => .inr hout
  refine h4 m f.2.1 f.2.2 (fun _ _ => rfl) (.inr (Pres.refl _ _ _)) ?_
  cases hi : w.init
  case true =>
    rw [Var.fill_init _ _ _ hi]
    exact hs
  obtain ⟨d, hd'⟩ := Var.fill_shape hl hi f.2.1 f.2.2
  rw [hd']
  obtain ⟨⟨hΘ, -⟩, hx⟩ := (Slot.ptr_iffx hl).1 hs
  obtain ⟨-, hP, hq⟩ := hx.2.2.1 q U hout hl
  refine Slot.out_done hs hl hi ⟨hP, ?_⟩
  rcases hq with h0 | ⟨idt, base, o0, hlt, he, hsub, hh⟩
  · exact .inl h0
  refine .inr ⟨idt, base, o0, hlt, he, hsub, ?_⟩
  obtain ⟨id', base', hl', hd⟩ := hd
  rw [h1] at hl'
  cases hl'
  have e : id' = id := by
    have := hs.prov
    cases this
    rfl
  subst e
  have hpt : isPtr (Θ id') = true := by rw [hΘ]; simp [Var.ty, hl, isPtr]
  rcases hd with ⟨hpt', -⟩ | ⟨-, hd⟩
  · rw [hpt] at hpt'
    cases hpt'
  rcases hd with h0 | ⟨idt', bt, o, o', hprov, haddr, hc, hh'⟩
  · rw [h0] at he
    cases he
  rw [he] at hprov haddr
  simp only [Provenance.alloc.injEq] at hprov
  subst hprov
  have hb := hh.base_eq hh'
  subst hb
  simp only at haddr
  refine (hh.or hh').mono fun j k _ e => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  have e2 : (w.fill dm tenv f.2.1 f.2.2).has (j - o0) = true := by rw [hd']; exact e.2
  rcases Var.fill_has_ptr hl hc e2 with ⟨l, hl2, e3⟩ | e3
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq]
    exact .inr ⟨by omega, l, hl2, by omega⟩
  · simp [e.1, e3]

theorem Vars.fillOne {m : Mem} {Γ : Scope} {env : Env} {f : Ident × Option Nat × CType} {w : Var}
    (h : Vars dm tenv Θ n m Γ env) (hf : Γ.find f.1 = some w)
    (hnp' : isPtr w.ty = false ∨ w.out = true)
    (hfz : w.frozen = false) (hd : FillDone dm tenv Θ m env f) :
    Vars dm tenv Θ n m (Γ.fillOne dm tenv f) env := by
  cases hnp : isPtr w.ty
  case true =>
    have hout : w.out = true := hnp'.resolve_left (by rw [hnp]; decide)
    obtain ⟨q, U, hl⟩ := Var.isPtr_ty hnp
    unfold Scope.fillOne
    rw [hf]
    dsimp only
    split
    · rename_i hagg
      rw [hl] at hagg
      cases hagg
    · exact h.fillOut hf hl hout hd
  obtain ⟨id, base, hl, hΘ, hh⟩ := h.find_root hf hnp hfz
  obtain ⟨id', base', hl', hd⟩ := hd
  rw [hl] at hl'
  cases hl'
  rcases hd with ⟨-, o, bt, o', hsub, hc, hbt, hd⟩ | ⟨hpt, -⟩
  case inr =>
    rw [hΘ, hnp] at hpt
    cases hpt
  have hb := hh.base_eq hd
  subst hb
  have ho : o' = o := by omega
  subst ho
  unfold Scope.fillOne
  rw [hf]
  dsimp only
  split
  · rename_i hagg
    have hty : w.ty = .int w.kind := by simp [Var.ty, hagg]
    rw [hΘ, hty] at hsub hd
    obtain ⟨rfl, hU⟩ := Sub.int_inv hsub rfl
    obtain ⟨id2, p2, h1, h2, -, h4⟩ := h.find hf
    rw [hl] at h1
    cases h1
    have e : id2 = id := by
      have := h2.prov
      cases this
      rfl
    subst e
    refine (h4 m (fun _ _ => rfl) (.inr (Pres.refl _ _ _))).1 ?_
    have hnp' : ∀ q U, ({ w with init := true } : Var).agg ≠ some (.pointer q U) := by
      simp [hagg]
    have hfz' : ({ w with init := true } : Var).frozen = false := by
      simpa [Var.frozen] using hfz
    refine (Slot.obj_iff hnp' hfz').2 ⟨hΘ, ?_⟩
    show HoldsG dm tenv m w.ty _ w.ro id2 _
    rw [hty]
    refine (hd.mono fun j k hlj _ => ?_).mono_ro fun _ => rfl
    obtain ⟨rfl, rfl⟩ := Leaf.int_inv hlj
    have hmem := Leaf.mem_leaves (Leaf.int w.kind) depth hd.ok
    rw [hU]
    simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and, List.any_eq_true, beq_iff_eq]
    exact ⟨_, hmem, rfl⟩
  · rename_i hagg
    obtain ⟨T, hT⟩ : ∃ T, w.agg = some T := Option.ne_none_iff_exists'.1 hagg
    have hwT : w.ty = T := by simp [Var.ty, hT]
    have hnpT : ∀ q U, T ≠ .pointer q U := fun q U e => by
      rw [hwT, e] at hnp
      cases hnp
    obtain ⟨id2, p2, h1, h2, -, h4⟩ := h.find_fill hf fun q U e =>
      absurd (hT.symm.trans e) fun e' => by cases e'; exact hnpT q U rfl
    rw [hl] at h1
    cases h1
    have e : id2 = id := by
      have := h2.prov
      cases this
      rfl
    subst e
    refine h4 m f.2.1 f.2.2 (fun _ _ => rfl) (.inr (Pres.refl _ _ _)) ?_
    have hh' : HoldsG dm tenv m T w.has w.ro id2 ⟨.alloc id2, base⟩ := by
      rw [hwT] at hh
      simpa only [Var.ini, hT] using hh
    rw [hΘ, hwT] at hd
    refine Slot.ofHoldsG ((Var.fill_agg w _ _).trans hT) hnpT (hΘ.trans hwT) ?_
    rw [Var.fill_ro]
    refine (hh'.or hd).mono fun j k hlj e => ?_
    rcases Var.fill_has hT hc (hlj.mem_leaves _ hh'.ok) e with ⟨l, hl', rfl⟩ | e'
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        beq_iff_eq]
      exact .inr ⟨by omega, l, hl', by omega⟩
    · simp [e']

theorem Var.mark_fix (v : Var) (c : Option Nat) : (v.mark dm tenv c).fix = v.fix := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.fill_out (v : Var) (o : Option Nat) (U : CType) :
    (v.fill dm tenv o U).out = v.out :=
  Var.fill_ind (P := fun w => w.out = v.out) (fun w c e => (Var.mark_out w c).trans e) v o U rfl

theorem Var.fill_kind (v : Var) (o : Option Nat) (U : CType) :
    (v.fill dm tenv o U).kind = v.kind :=
  Var.fill_ind (P := fun w => w.kind = v.kind) (fun w c e => (Var.mark_kind w c).trans e) v o U rfl

theorem Var.fill_fix (v : Var) (o : Option Nat) (U : CType) :
    (v.fill dm tenv o U).fix = v.fix :=
  Var.fill_ind (P := fun w => w.fix = v.fix) (fun w c e => (Var.mark_fix w c).trans e) v o U rfl

/-- What `Scope.fillOne` keeps of an entry. -/
theorem Scope.find_fillOne {Γ : Scope} {f : Ident × Option Nat × CType} {x : Ident} {w : Var}
    (h : Γ.find x = some w) :
    ∃ w', (Γ.fillOne dm tenv f).find x = some w' ∧ w'.agg = w.agg ∧ w'.kind = w.kind ∧
      w'.ro = w.ro ∧ w'.fix = w.fix ∧ w'.out = w.out := by
  unfold Scope.fillOne
  split
  · split
    · rw [Scope.find_assign_eq, h]
      refine ⟨_, rfl, ?_⟩
      dsimp only
      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [Scope.find_fill_eq, h]
      refine ⟨_, rfl, ?_⟩
      dsimp only
      split
      · exact ⟨Var.fill_agg _ _ _, Var.fill_kind _ _ _, Var.fill_ro _ _ _, Var.fill_fix _ _ _,
          Var.fill_out _ _ _⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨w, h, rfl, rfl, rfl, rfl, rfl⟩

theorem Vars.fillAll {m : Mem} {env : Env} : ∀ (fs : List (Ident × Option Nat × CType)) {Γ : Scope},
    Vars dm tenv Θ n m Γ env → (∀ f ∈ fs, FillDone dm tenv Θ m env f) →
    (∀ f ∈ fs, ∃ w, Γ.find f.1 = some w ∧ (isPtr w.ty = false ∨ w.out = true) ∧
      w.frozen = false) →
    Vars dm tenv Θ n m (Γ.fillAll dm tenv fs) env
  | [], _, h, _, _ => h
  | f :: fs, Γ, h, hd, hs => by
    obtain ⟨w, hf, hnp, hfz⟩ := hs f List.mem_cons_self
    have h1 := h.fillOne hf hnp hfz (hd f List.mem_cons_self)
    refine Vars.fillAll fs h1 (fun f hf => hd f (List.mem_cons_of_mem _ hf)) fun g hg => ?_
    obtain ⟨w, hw, hnp, hfz⟩ := hs g (List.mem_cons_of_mem _ hg)
    obtain ⟨w', hw', h1, h2, h3, h4, h5⟩ := Scope.find_fillOne (dm := dm) (tenv := tenv) (f := f) hw
    refine ⟨w', hw', ?_, ?_⟩
    · simpa [Var.ty, h1, h2, h5] using hnp
    · simpa [Var.frozen, h1, h3, h4] using hfz

end

/-! ## Functions -/

section

variable (ctx : Ctx Stmt) (funs : List FunDef)

/-- The functions of the program are where the context says: the name of
each designates an allocation that is the function's (§6.3.2.1p4,
§6.5.2.2p1). And no allocation is exposed (`Hid`): the profile converts
no pointer to an integer (§6.3.2.3p6). -/
def FunMem (m : Mem) : Prop :=
  (∀ g fd, funs.find? (fun fd => fd.name == g) = some fd →
    ∃ p id a, ctx.funPtrs.lookup g = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd ∧ m.allocs[id]? = some a ∧ a.base = p.addr ∧ a.kind ≠ .object ∧
      a.base < 2 ^ (8 * ctx.dm.sizeofPointer)) ∧
    Hid m

/-- `p` is a pointer to a function of the program of the type `U`
(§6.3.2.1p4, §6.5.2.2p9) whose parameters are not declared with
`__counted_by`, so that the type says what a call asks of its arguments. -/
def FunOK (U : CType) (p : Pointer) : Prop :=
  ∃ g fd, funs.find? (fun fd => fd.name == g) = some fd ∧ ctx.funPtrs.lookup g = some p ∧
    fd.type = U ∧ fd.counts = []

variable {ctx funs}
variable {Θ : Typing} {n : Nat}

/-- Functions are not objects, so no computation on objects moves them. -/
theorem FunMem.frame {m m' : Mem} (h : FunMem ctx funs m)
    (hf : Frame ctx.dm ctx.tenv Θ n m m') : FunMem ctx funs m' := by
  refine ⟨fun g fd hg => ?_, hf.hid h.2⟩
  obtain ⟨p, id, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.1 g fd hg
  exact ⟨p, id, a, h1, h2, h3, hf.fn id a h4 h6, h5, h6, h7⟩

/-- A pointer to a function of the program can be stored: its address is
a value of a pointer (§6.2.6.1). -/
theorem FunOK.addr_lt {m : Mem} {U : CType} {p : Pointer} (h : FunOK ctx funs U p)
    (hm : FunMem ctx funs m) : p.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  obtain ⟨g, fd, hfd, hp, -, -⟩ := h
  obtain ⟨p', id, a, h1, -, -, -, h5, -, h7⟩ := hm.1 g fd hfd
  rw [hp] at h1
  cases h1
  omega

theorem FunMem.frameS {m m' : Mem} (h : FunMem ctx funs m)
    (hf : FrameS ctx.dm ctx.tenv Θ n m m') : FunMem ctx funs m' := by
  refine ⟨fun g fd hg => ?_, hf.hid h.2⟩
  obtain ⟨p, id, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.1 g fd hg
  exact ⟨p, id, a, h1, h2, h3, hf.fn id a h4 h6, h5, h6, h7⟩

/-- `q` is the address of the subobject `r`: the lvalue starts from the
object the name denotes (`RootPtr`), and the subobject is at an offset in
it, the one of `r` if the check knows it. -/
def AdrOf (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (env : Env) (m : Mem)
    (r : Place) (q : Pointer) : Prop :=
  ∃ q0 o, RootPtr dm tenv Θ n env m r.root q0 ∧ Sub dm tenv r.ty o r.sub ∧
    q = ⟨q0.prov, q0.addr + o⟩ ∧ ∀ c, r.off = some c → o = c

theorem AdrOf.frame {dm : DataModel} {tenv : TypeEnv} {env : Env} {m m' : Mem} {r : Place}
    {q : Pointer} (h : AdrOf dm tenv Θ n env m r q) (hf : Frame dm tenv Θ n m m') :
    AdrOf dm tenv Θ n env m' r q := by
  obtain ⟨q0, o, h1, h2⟩ := h
  exact ⟨q0, o, h1.frame hf, h2⟩

/-- The scope holds of the environment, whose outermost objects are those
of static storage duration (`lookupVar`, §6.2.1p4); the functions are in
place; every address below the end of the address range is the value of a
pointer (§6.2.5p28); and the objects of the function itself are the
allocations from `n` on, the others the ones before it. -/
structure Good (ctx : Ctx Stmt) (funs : List FunDef) (Θ : Typing) (n : Nat) (m : Mem)
    (Γ : Scope) (env : Env) : Prop where
  vars : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ ctx.globals)
  funMem : FunMem ctx funs m
  limit : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)
  own : ∀ i ∈ ids env, n ≤ i
  bound : n ≤ m.allocs.length
  /-- The objects of static storage duration were allocated before the
  function was called (§6.2.4p3: their lifetime is the whole execution). -/
  glob : ∀ i ∈ ids ctx.globals, i < n
  /-- The pointer to a function the call gave a parameter (`Typing.fn`,
  `Var.fn`) points to a function of the program of its type. -/
  fnp : ∀ x U p, Θ.fn x = some (U, p) → FunOK ctx funs U p
  /-- The address the elaborator's object holds (`Typing.adr`) is that of
  the subobject the typing has with it, as after an lvalue (`Place`). -/
  adr : ∀ r q, Θ.adr = some (r, q) → AdrOf ctx.dm ctx.tenv Θ n (env ++ ctx.globals) m r q

theorem Good.frame {m m' : Mem} {Γ Δ : Scope} {env : Env} (h : Good ctx funs Θ n m Γ env)
    (hf : Frame ctx.dm ctx.tenv Θ n m m')
    (hv : Vars ctx.dm ctx.tenv Θ n m' Δ (env ++ ctx.globals)) : Good ctx funs Θ n m' Δ env :=
  ⟨hv, h.2.frame hf, by rw [hf.3]; exact h.3, h.own, Nat.le_trans h.bound hf.1, h.glob, h.fnp,
    fun r q e => (h.adr r q e).frame hf⟩

/-- After a statement. No statement is evaluated while the elaborator's
object holds an address the check knows (`Typing.adr`). -/
theorem Good.frameS {m m' : Mem} {Γ Δ : Scope} {env : Env} (h : Good ctx funs Θ n m Γ env)
    (ha : Θ.adr = none)
    (hf : FrameS ctx.dm ctx.tenv Θ n m m')
    (hv : Vars ctx.dm ctx.tenv Θ n m' Δ (env ++ ctx.globals)) : Good ctx funs Θ n m' Δ env :=
  ⟨hv, h.2.frameS hf, by rw [hf.3]; exact h.3, h.own, Nat.le_trans h.bound hf.1, h.glob, h.fnp,
    fun r q e => by rw [ha] at e; cases e⟩

/-- The same memory with another trace of device accesses
(§5.1.2.3p6). -/
theorem Good.events {m : Mem} {Γ : Scope} {env : Env}
    (hg : Good ctx funs Θ n m Γ env) (evs : List Event) :
    Good ctx funs Θ n { m with events := evs } Γ env :=
  hg.frame (Frame.events Θ n m evs)
    (hg.1.pres (fun _ _ _ _ _ h => h) (fun _ _ _ => rfl) (Frame.events Θ n m evs).2 fun _ _ h => h)

theorem Good.weaken {m : Mem} {Γ Δ : Scope} {env : Env} (h : Good ctx funs Θ n m Δ env)
    (hl : Le Γ Δ) : Good ctx funs Θ n m Γ env :=
  ⟨h.1.weaken hl, h.2, h.3, h.own, h.bound, h.glob, h.fnp, h.adr⟩

end

end safecc.Safe
