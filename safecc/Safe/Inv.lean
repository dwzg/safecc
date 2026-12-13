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
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp

/-! ## Scopes -/

/-- What holds of `Γ` holds of `Δ`: the same objects, and every object
and every element of an array assigned that is assigned in `Γ`. -/
def Le : Scope → Scope → Prop
  | [], [] => True
  | v :: Γ, w :: Δ =>
    v.name = w.name ∧ v.kind = w.kind ∧ v.len = w.len ∧ v.ro = w.ro ∧
      (v.init = true → w.init = true) ∧ (∀ i, v.has i = true → w.has i = true) ∧ Le Γ Δ
  | _, _ => False

theorem Le.refl : ∀ Γ : Scope, Le Γ Γ
  | [] => trivial
  | _ :: Γ => ⟨rfl, rfl, rfl, rfl, id, fun _ => id, Le.refl Γ⟩

theorem Le.trans : ∀ {Γ Δ Θ : Scope}, Le Γ Δ → Le Δ Θ → Le Γ Θ
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, _ :: _, h1, h2 =>
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.1.trans h2.2.2.2.1,
      fun h => h2.2.2.2.2.1 (h1.2.2.2.2.1 h), fun i h => h2.2.2.2.2.2.1 i (h1.2.2.2.2.2.1 i h),
      h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2⟩

theorem le_spec : ∀ {Γ Δ : Scope}, Γ.le Δ = true → Le Γ Δ
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [Scope.le] at h
  | _ :: _, [], h => by simp [Scope.le] at h
  | v :: Γ, w :: Δ, h => by
    simp only [Scope.le, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true] at h
    have hi : v.init = true → w.init = true := fun hv => by
      rcases h.1.1.2 with h' | h'
      · rw [hv] at h'; cases h'
      · exact h'
    refine ⟨h.1.1.1.1, h.1.1.1.2.1, h.1.1.1.2.2.1, h.1.1.1.2.2.2, hi, fun i hv => ?_, le_spec h.2⟩
    simp only [Var.has, Bool.or_eq_true] at hv ⊢
    rcases hv with hv | hv
    · exact .inl (hi hv)
    · exact h.1.2 i (List.contains_iff_mem.mp hv)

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
        refine ⟨⟨rfl, rfl, rfl, rfl, fun hi => ?_, fun i hi => ?_, h1⟩,
          ⟨hvw.1, hvw.2.1, hvw.2.2.1, hvw.2.2.2, fun hi => ?_, fun i hi => ?_, h2⟩⟩
        · simp only [Bool.and_eq_true] at hi; exact hi.1
        · simp only [Var.has, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
            List.mem_filter] at hi ⊢
          rcases hi with hi | hi
          · exact .inl hi.1
          · exact .inr hi.1
        · simp only [Bool.and_eq_true] at hi; exact hi.2
        · simp only [Var.has, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
            List.mem_filter] at hi ⊢
          rcases hi with hi | hi
          · exact .inl hi.2
          · exact .inr hi.2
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
  (∀ Γ, a.cont = some Γ → ∃ M, b.cont = some M ∧ Le M Γ)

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
  exact ⟨⟨(flow_meet hn).1, (flow_meet hk).1, (flow_meet hd).1⟩,
    ⟨(flow_meet hn).2, (flow_meet hk).2, (flow_meet hd).2⟩⟩

/-- The ways of leaving a `switch` (§6.8.4.2): the meet over its labels,
from the way past the body. -/
theorem fold_join {f : Label → Except String Out} : ∀ (ls : List Label) (o0 o : Out),
    ls.foldlM (fun acc l => do let ol ← f l; acc.join ol) o0 = .ok o →
    o0.Sub o ∧ ∀ l ∈ ls, ∃ ol, f l = .ok ol ∧ ol.Sub o
  | [], o0, o, h => by
    cases h
    exact ⟨⟨fun Γ e => ⟨Γ, e, Le.refl Γ⟩, fun Γ e => ⟨Γ, e, Le.refl Γ⟩,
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
        obtain ⟨M, hM, hl⟩ := ha.2.2 Γ e
        obtain ⟨N, hN, hl'⟩ := h2.2.2 M hM
        exact ⟨N, hN, hl'.trans hl⟩⟩
    refine ⟨tr h0, fun l' hl' => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact ⟨ol, hol, tr h1⟩
    · exact h3 l' hl'

/-! ## Objects -/

section

variable (dm : DataModel)

/-- Allocation `id` of `m` is a live, writable object of the integer type
`k`, at `p`; it holds an integer if `init`. -/
def Holds (m : Mem) (k : IntKind) (init : Bool) (id : AllocId) (p : Pointer) : Prop :=
  ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    a.readOnly = false ∧ a.size = dm.sizeOf k ∧ a.bytes.length = dm.sizeOf k ∧
    a.base % dm.sizeOf k = 0 ∧ (init = true → ∃ v, Mem.decodeInt dm k a.bytes = .ok v)

/-- Allocation `id` of `m` is a live, writable array of `n` objects of the
integer type `k`, at `p`, one after the other (§6.2.5p20); element `i`
holds an integer if `init i`. -/
def HoldsA (m : Mem) (k : IntKind) (n : Nat) (init : Nat → Bool) (id : AllocId) (p : Pointer) :
    Prop :=
  ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    a.readOnly = false ∧ a.size = n * dm.sizeOf k ∧ a.bytes.length = n * dm.sizeOf k ∧
    a.base % dm.sizeOf k = 0 ∧
    (∀ i, i < n → init i = true → ∃ v, Mem.decodeInt dm k
      ((a.bytes.drop (i * dm.sizeOf k)).take (dm.sizeOf k)) = .ok v)

/-- Allocation `id` of `m` is a live object of the integer type `k`, at
`p`, which the program does not assign: it may be read-only (§6.7.3p6).
It holds an integer if `init`. -/
def HoldsR (m : Mem) (k : IntKind) (init : Bool) (id : AllocId) (p : Pointer) : Prop :=
  ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    a.size = dm.sizeOf k ∧ a.bytes.length = dm.sizeOf k ∧
    a.base % dm.sizeOf k = 0 ∧ (init = true → ∃ v, Mem.decodeInt dm k a.bytes = .ok v)

/-- Allocation `id` of `m` is a live array of `n` objects of the integer
type `k`, at `p`, which the program does not assign: it may be read-only
(§6.7.3p6). Element `i` holds an integer if `init i`. -/
def HoldsAR (m : Mem) (k : IntKind) (n : Nat) (init : Nat → Bool) (id : AllocId) (p : Pointer) :
    Prop :=
  ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
    a.size = n * dm.sizeOf k ∧ a.bytes.length = n * dm.sizeOf k ∧
    a.base % dm.sizeOf k = 0 ∧
    (∀ i, i < n → init i = true → ∃ v, Mem.decodeInt dm k
      ((a.bytes.drop (i * dm.sizeOf k)).take (dm.sizeOf k)) = .ok v)

/-- The object of an entry of a scope: an integer object, or an array of
them; writable, unless the entry is `const`. -/
def Slot (m : Mem) (v : Var) (id : AllocId) (p : Pointer) : Prop :=
  match v.ro, v.len with
  | false, none => Holds dm m v.kind v.init id p
  | false, some n => HoldsA dm m v.kind n v.has id p
  | true, none => HoldsR dm m v.kind v.init id p
  | true, some n => HoldsAR dm m v.kind n v.has id p

/-- The allocations of the objects of an environment. -/
def ids : Env → List AllocId
  | [] => []
  | (_, p) :: env =>
    match p.prov with
    | .alloc i => i :: ids env
    | .empty => ids env

/-- The environment `env` is as the scope `Γ` says: name by name, an
object of the type the scope gives, assigned where the scope says so; the
objects are distinct allocations. -/
def Vars (m : Mem) : Scope → Env → Prop
  | [], [] => True
  | v :: Γ, (x, p) :: env =>
    v.name = x ∧ (∃ id, Slot dm m v id p ∧ id ∉ ids env) ∧ Vars m Γ env
  | _, _ => False

variable {dm}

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

theorem HoldsA.mono {m : Mem} {k : IntKind} {n : Nat} {b b' : Nat → Bool} {id : AllocId}
    {p : Pointer} (h : HoldsA dm m k n b id p) (hb : ∀ i, i < n → b' i = true → b i = true) :
    HoldsA dm m k n b' id p := by
  obtain ⟨a, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h5, h6, h7, h8, fun i hi e => h9 i hi (hb i hi e)⟩

/-- A writable object may be read. -/
theorem Holds.toR {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : Holds dm m k b id p) : HoldsR dm m k b id p := by
  obtain ⟨a, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩

theorem HoldsA.toR {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId} {p : Pointer}
    (h : HoldsA dm m k n b id p) : HoldsAR dm m k n b id p := by
  obtain ⟨a, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩

theorem HoldsR.mono {m : Mem} {k : IntKind} {b b' : Bool} {id : AllocId} {p : Pointer}
    (h : HoldsR dm m k b id p) (hb : b' = true → b = true) : HoldsR dm m k b' id p := by
  obtain ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h6, h7, h8, fun e => h9 (hb e)⟩

theorem HoldsAR.mono {m : Mem} {k : IntKind} {n : Nat} {b b' : Nat → Bool} {id : AllocId}
    {p : Pointer} (h : HoldsAR dm m k n b id p) (hb : ∀ i, i < n → b' i = true → b i = true) :
    HoldsAR dm m k n b' id p := by
  obtain ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, h6, h7, h8, fun i hi e => h9 i hi (hb i hi e)⟩

/-- The allocation of an object of a scope. -/
theorem Slot.alloc {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Slot dm m v id p) :
    ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.kind = .object := by
  unfold Slot at h
  split at h
  · obtain ⟨a, h1, h2, -, h4, -⟩ := h
    exact ⟨a, h1, h2, h4⟩
  · obtain ⟨a, h1, h2, -, h4, -⟩ := h
    exact ⟨a, h1, h2, h4⟩
  · obtain ⟨a, h1, h2, -, h4, -⟩ := h
    exact ⟨a, h1, h2, h4⟩
  · obtain ⟨a, h1, h2, -, h4, -⟩ := h
    exact ⟨a, h1, h2, h4⟩

theorem Slot.of_eq {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Slot dm m v id p)
    (he : m'.allocs[id]? = m.allocs[id]?) : Slot dm m' v id p := by
  unfold Slot at h ⊢
  split at h
  · obtain ⟨a, h1, h2⟩ := h
    exact ⟨a, by rw [he]; exact h1, h2⟩
  · obtain ⟨a, h1, h2⟩ := h
    exact ⟨a, by rw [he]; exact h1, h2⟩
  · obtain ⟨a, h1, h2⟩ := h
    exact ⟨a, by rw [he]; exact h1, h2⟩
  · obtain ⟨a, h1, h2⟩ := h
    exact ⟨a, by rw [he]; exact h1, h2⟩

/-- The object of an entry of a scope may be read. -/
theorem Slot.toR {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Slot dm m v id p)
    (hl : v.len = none) : HoldsR dm m v.kind v.init id p := by
  unfold Slot at h
  rw [hl] at h
  split at h
  · exact h.toR
  · rename_i e; cases e
  · exact h
  · rename_i e; cases e

theorem Slot.toAR {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {n : Nat}
    (h : Slot dm m v id p) (hl : v.len = some n) : HoldsAR dm m v.kind n v.has id p := by
  unfold Slot at h
  rw [hl] at h
  split at h
  · rename_i e; cases e
  · rename_i e; cases e; exact h.toR
  · rename_i e; cases e
  · rename_i e; cases e; exact h

theorem Slot.prov {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (h : Slot dm m v id p) :
    p.prov = .alloc id := by
  obtain ⟨a, -, rfl, -⟩ := h.alloc; rfl

/-- A writable object is the object of an entry of its type, `const` or
not. -/
theorem Slot.ofHolds {m : Mem} {v : Var} {id : AllocId} {p : Pointer} (hl : v.len = none)
    (h : Holds dm m v.kind v.init id p) : Slot dm m v id p := by
  cases hro : v.ro
  · simpa only [Slot, hl, hro] using h
  · simpa only [Slot, hl, hro] using h.toR

theorem Slot.ofHoldsA {m : Mem} {v : Var} {id : AllocId} {p : Pointer} {n : Nat}
    (hl : v.len = some n) (h : HoldsA dm m v.kind n v.has id p) : Slot dm m v id p := by
  cases hro : v.ro
  · simpa only [Slot, hl, hro] using h
  · simpa only [Slot, hl, hro] using h.toR

/-- A readable object that is writable. -/
theorem Holds.ofR {m : Mem} {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer}
    (h : HoldsR dm m k b id p) (hro : ∀ a, m.allocs[id]? = some a → a.readOnly = false) :
    Holds dm m k b id p := by
  obtain ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, hro a h1, h6, h7, h8, h9⟩

theorem HoldsA.ofR {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId} {p : Pointer}
    (h : HoldsAR dm m k n b id p) (hro : ∀ a, m.allocs[id]? = some a → a.readOnly = false) :
    HoldsA dm m k n b id p := by
  obtain ⟨a, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
  exact ⟨a, h1, h2, h3, h4, hro a h1, h6, h7, h8, h9⟩

/-- An object the program does not assign, made read-only (§6.7.3p6): it
is the object of its entry as before. -/
theorem Slot.readOnly {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer} {a : Allocation}
    (h : Slot dm m v id p) (hro : v.ro = true) (ha : m.allocs[id]? = some a)
    (ha' : m'.allocs[id]? = some { a with readOnly := true }) : Slot dm m' v id p := by
  cases hl : v.len with
  | none =>
    have h : HoldsR dm m v.kind v.init id p := by simpa only [Slot, hl, hro] using h
    obtain ⟨a0, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
    rw [ha] at h1
    cases h1
    have hnew : HoldsR dm m' v.kind v.init id p := ⟨_, ha', h2, h3, h4, h6, h7, h8, h9⟩
    simpa only [Slot, hl, hro] using hnew
  | some n =>
    have h : HoldsAR dm m v.kind n v.has id p := by simpa only [Slot, hl, hro] using h
    obtain ⟨a0, h1, h2, h3, h4, h6, h7, h8, h9⟩ := h
    rw [ha] at h1
    cases h1
    have hnew : HoldsAR dm m' v.kind n v.has id p := ⟨_, ha', h2, h3, h4, h6, h7, h8, h9⟩
    simpa only [Slot, hl, hro] using hnew

/-- An entry with the same type that claims no more. -/
theorem Slot.weaken {m : Mem} {v w : Var} {id : AllocId} {p : Pointer} (h : Slot dm m w id p)
    (hk : v.kind = w.kind) (hl : v.len = w.len) (hr : v.ro = w.ro)
    (hi : v.init = true → w.init = true) (hd : ∀ i, v.has i = true → w.has i = true) :
    Slot dm m v id p := by
  unfold Slot at h ⊢
  rw [hl, hk, hr]
  split at h
  · exact h.mono hi
  · exact h.mono fun i _ => hd i
  · exact h.mono hi
  · exact h.mono fun i _ => hd i

theorem Vars.weaken {m : Mem} : ∀ {Γ Δ : Scope} {env : Env}, Le Γ Δ → Vars dm m Δ env →
    Vars dm m Γ env
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | v :: Γ, w :: Δ, (x, p) :: env, hl, h => by
    obtain ⟨hn, hk, hlen, hro, hi, hd, hl'⟩ := hl
    obtain ⟨hx, ⟨id, hh, hid⟩, ht⟩ := h
    exact ⟨hn.trans hx, ⟨id, hh.weaken hk hlen hro hi hd, hid⟩, Vars.weaken hl' ht⟩

/-- A memory that agrees on the objects of the environment. -/
theorem Vars.of_eq {m m' : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm m Γ env →
    (∀ i ∈ ids env, m'.allocs[i]? = m.allocs[i]?) → Vars dm m' Γ env
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | v :: Γ, (x, p) :: env, h, he => by
    obtain ⟨hx, ⟨id, hh, hid⟩, ht⟩ := h
    have hp := hh.prov
    refine ⟨hx, ⟨id, hh.of_eq (he id ?_), hid⟩, Vars.of_eq ht fun i hi => he i ?_⟩
    · simp only [ids, hp]; exact List.mem_cons_self
    · simp only [ids, hp]; exact List.mem_cons_of_mem _ hi

theorem Vars.kind {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm m Γ env →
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

theorem Vars.ids_lt {m : Mem} {Γ : Scope} {env : Env} (h : Vars dm m Γ env) (i : Nat)
    (hi : i ∈ ids env) : i < m.allocs.length := by
  obtain ⟨a, ha, -⟩ := h.kind i hi
  exact (List.getElem?_eq_some_iff.1 ha).1

/-- Leaving a block: the scope without the block's objects holds of the
environment without them. -/
theorem Vars.drop {m : Mem} : ∀ {news : Env} {Γ : Scope} {env : Env}, Vars dm m Γ (news ++ env) →
    Vars dm m (Γ.drop news.length) env
  | [], _, _, h => h
  | _ :: _, [], _, h => h.elim
  | (_, _) :: news, _ :: _, _, h => Vars.drop (news := news) h.2.2

/-- The object a name denotes, and what assigning it does to the scope's
meaning: in a memory where every other allocation is as before, the scope
with the name assigned holds if that object is assigned, and the scope
itself if the object is as the scope says. -/
theorem Vars.find {m : Mem} : ∀ {Γ : Scope} {env : Env} {x : Ident} {v : Var},
    Vars dm m Γ env → Γ.find x = some v →
    ∃ id p, env.lookup x = some p ∧ Slot dm m v id p ∧ id ∈ ids env ∧
      ∀ m' : Mem, (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        (Slot dm m' { v with init := true } id p → Vars dm m' (Γ.assign x) env) ∧
        (Slot dm m' v id p → Vars dm m' Γ env)
  | [], _, _, _, _, hf => by simp [Scope.find] at hf
  | _ :: _, [], _, _, h, _ => h.elim
  | w :: Γ, (y, p) :: env, x, v, h, hf => by
    obtain ⟨hy, ⟨id, hh, hid⟩, ht⟩ := h
    simp only [Scope.find, List.find?_cons] at hf
    by_cases hwx : (w.name == x) = true
    · rw [hwx] at hf
      cases hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      refine ⟨id, p, by simp only [List.lookup, hxy], hh, by simp only [ids, hh.prov]; exact List.mem_cons_self,
        fun m' ho => ?_⟩
      have ht' := Vars.of_eq ht fun i hi => ho i fun e => hid (e ▸ hi)
      simp only [Scope.assign, hwx, ↓reduceIte]
      exact ⟨fun hm' => ⟨hy, ⟨id, hm', hid⟩, ht'⟩, fun hm' => ⟨hy, ⟨id, hm', hid⟩, ht'⟩⟩
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [hwx'] at hf
      obtain ⟨id', p', hl, hh', hid', hm⟩ := Vars.find ht hf
      have hne : id' ≠ id := fun e => hid (e ▸ hid')
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      refine ⟨id', p', by simp only [List.lookup, hxy]; exact hl, hh',
        by simp only [ids, hh.prov]; exact List.mem_cons_of_mem _ hid', fun m' ho => ?_⟩
      simp only [Scope.assign, hwx', Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun hm' => ⟨hy, ⟨id, hh.of_eq (ho id hne.symm), hid⟩, (hm m' ho).1 hm'⟩,
        fun hm' => ⟨hy, ⟨id, hh.of_eq (ho id hne.symm), hid⟩, (hm m' ho).2 hm'⟩⟩

/-- The integer object a name denotes, if the program may assign it
(`Vars.find`). -/
theorem Vars.find_scalar {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {v : Var}
    (h : Vars dm m Γ env) (hf : Γ.scalar x = some v) (hro : v.ro = false) :
    ∃ id p, env.lookup x = some p ∧ Holds dm m v.kind v.init id p ∧ id ∈ ids env ∧
      ∀ m' : Mem, (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        (Holds dm m' v.kind true id p → Vars dm m' (Γ.assign x) env) ∧
        (Holds dm m' v.kind v.init id p → Vars dm m' Γ env) := by
  unfold Scope.scalar at hf
  split at hf
  · rename_i w hw
    split at hf
    · rename_i hlen
      cases hf
      obtain ⟨id, p, h1, h2, h3, h4⟩ := h.find hw
      have e : ∀ (m' : Mem) (b : Bool), Slot dm m' { v with init := b } id p =
          Holds dm m' v.kind b id p := fun m' b => by simp only [Slot, hlen, hro]
      refine ⟨id, p, h1, (e m v.init).mp h2, h3, fun m' ho => ⟨fun hh => ?_, fun hh => ?_⟩⟩
      · exact (h4 m' ho).1 ((e m' true).mpr hh)
      · exact (h4 m' ho).2 ((e m' v.init).mpr hh)
    · cases hf
  · cases hf

/-- The integer object a name denotes, to read. -/
theorem Vars.read_scalar {m : Mem} {Γ : Scope} {env : Env} {x : Ident} {v : Var}
    (h : Vars dm m Γ env) (hf : Γ.scalar x = some v) :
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

/-- An array every element of which is assigned. -/
abbrev allOf : Nat → Bool := fun _ => true

theorem Var.has_init {v : Var} (h : v.init = true) (i : Nat) : v.has i = true := by
  simp [Var.has, h]

theorem Var.mark_name (v : Var) (c : Option Nat) : (v.mark c).name = v.name := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_kind (v : Var) (c : Option Nat) : (v.mark c).kind = v.kind := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_len (v : Var) (c : Option Nat) : (v.mark c).len = v.len := by
  unfold Var.mark
  repeat' split
  all_goals rfl

theorem Var.mark_ro (v : Var) (c : Option Nat) : (v.mark c).ro = v.ro := by
  unfold Var.mark
  repeat' split
  all_goals rfl

/-- The elements of an array that count as assigned after a store to
element `i`, which the check knows if `c` is not `none`: `i`, and those
that were. -/
theorem Var.mark_has {v : Var} {c : Option Nat} {n i j : Nat} (hl : v.len = some n)
    (hc : ∀ c', c = some c' → i = c') (hj : j < n) (h : (v.mark c).has j = true) :
    j = i ∨ v.has j = true := by
  cases c with
  | none => exact .inr h
  | some c =>
    rw [hc c rfl]
    simp only [Var.mark, hl] at h
    have hadd : (v.add c).contains j = true → j = c ∨ v.has j = true := fun e => by
      unfold Var.add at e
      split at e
      · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inr e)
      · simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at e
        rcases e with e | e
        · exact .inl e
        · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inr e)
    split at h
    · exact .inr h
    · split at h
      · rename_i hall
        exact hadd (List.all_eq_true.mp hall.2 j (List.mem_range.mpr hj))
      · simp only [Var.has, Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inr (by simp only [Var.has, Bool.or_eq_true]; exact .inl h)
        · exact hadd h

/-- The object a name denotes, and what assigning an element of it does
to the scope's meaning (`Vars.find`). -/
theorem Vars.find_mark {m : Mem} : ∀ {Γ : Scope} {env : Env} {x : Ident} {v : Var},
    Vars dm m Γ env → Γ.find x = some v →
    ∃ id p, env.lookup x = some p ∧ Slot dm m v id p ∧ id ∈ ids env ∧
      ∀ (m' : Mem) (c : Option Nat), (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        Slot dm m' (v.mark c) id p → Vars dm m' (Γ.mark x c) env
  | [], _, _, _, _, hf => by simp [Scope.find] at hf
  | _ :: _, [], _, _, h, _ => h.elim
  | w :: Γ, (y, p) :: env, x, v, h, hf => by
    obtain ⟨hy, ⟨id, hh, hid⟩, ht⟩ := h
    simp only [Scope.find, List.find?_cons] at hf
    by_cases hwx : (w.name == x) = true
    · rw [hwx] at hf
      cases hf
      have hxy : (x == y) = true := by rw [← hy]; exact beq_iff_eq.2 (beq_iff_eq.1 hwx).symm
      refine ⟨id, p, by simp only [List.lookup, hxy], hh, by simp only [ids, hh.prov]; exact List.mem_cons_self,
        fun m' c ho hm' => ?_⟩
      have ht' := Vars.of_eq ht fun i hi => ho i fun e => hid (e ▸ hi)
      simp only [Scope.mark, hwx, ↓reduceIte]
      exact ⟨(Var.mark_name _ c).trans hy, ⟨id, hm', hid⟩, ht'⟩
    · have hwx' : (w.name == x) = false := by simpa using hwx
      rw [hwx'] at hf
      obtain ⟨id', p', hl, hh', hid', hm⟩ := Vars.find_mark ht hf
      have hne : id' ≠ id := fun e => hid (e ▸ hid')
      have hxy : (x == y) = false := by
        rw [← hy, beq_eq_false_iff_ne]
        exact fun e => (beq_eq_false_iff_ne.1 hwx') e.symm
      refine ⟨id', p', by simp only [List.lookup, hxy]; exact hl, hh',
        by simp only [ids, hh.prov]; exact List.mem_cons_of_mem _ hid', fun m' c ho hm' => ?_⟩
      simp only [Scope.mark, hwx', Bool.false_eq_true, ↓reduceIte]
      exact ⟨hy, ⟨id, hh.of_eq (ho id hne.symm), hid⟩, hm m' c ho hm'⟩

/-- The array a name denotes, if the program may assign its elements, and
the scope in a memory where the array is still one and every other
allocation is as before. -/
theorem Vars.find_arr {m : Mem} {Γ : Scope} {env : Env} {a : Ident} {k : IntKind} {n : Nat}
    (h : Vars dm m Γ env) (hf : Γ.arrW a k = some n) :
    ∃ id p, env.lookup a = some p ∧ HoldsA dm m k n allOf id p ∧ id ∈ ids env ∧
      ∀ m' : Mem, (∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?) →
        HoldsA dm m' k n allOf id p → Vars dm m' Γ env := by
  unfold Scope.arrW at hf
  split at hf
  · rename_i w hw
    split at hf
    · rename_i hc
      obtain ⟨id, p, h1, h2, h3, h4⟩ := h.find hw
      have e1 : ∀ m' : Mem, Slot dm m' w id p → HoldsA dm m' k n allOf id p := fun m' hs => by
        have : HoldsA dm m' k n w.has id p := by simpa only [Slot, hf, hc.1, hc.2.2] using hs
        exact this.mono fun i _ _ => Var.has_init hc.2.1 i
      have e2 : ∀ m' : Mem, HoldsA dm m' k n allOf id p → Slot dm m' w id p := fun m' hh => by
        have : HoldsA dm m' k n w.has id p := hh.mono fun _ _ _ => rfl
        simpa only [Slot, hf, hc.1, hc.2.2] using this
      exact ⟨id, p, h1, e1 m h2, h3, fun m' ho hh => (h4 m' ho).2 (e2 m' hh)⟩
    · cases hf
  · cases hf

/-- The array a name denotes, to read. -/
theorem Vars.read_arr {m : Mem} {Γ : Scope} {env : Env} {a : Ident} {k : IntKind} {n : Nat}
    (h : Vars dm m Γ env) (hf : Γ.arr a k = some n) :
    ∃ id p, env.lookup a = some p ∧ HoldsAR dm m k n allOf id p := by
  unfold Scope.arr at hf
  split at hf
  · rename_i w hw
    split at hf
    · rename_i hc
      obtain ⟨id, p, h1, h2, -, -⟩ := h.find hw
      have h3 := h2.toAR hf
      rw [hc.1] at h3
      exact ⟨id, p, h1, h3.mono fun i _ _ => Var.has_init hc.2 i⟩
    · cases hf
  · cases hf

/-- The array a name denotes, assigned or not. -/
theorem Vars.any_arr {m : Mem} {Γ : Scope} {env : Env} {a : Ident} {k : IntKind} {n : Nat}
    (h : Vars dm m Γ env) (hf : Γ.arrN a k = some n) :
    ∃ id p f, env.lookup a = some p ∧ HoldsAR dm m k n f id p := by
  unfold Scope.arrN at hf
  split at hf
  · rename_i w hw
    split at hf
    · rename_i hc
      obtain ⟨id, p, h1, h2, -, -⟩ := h.find hw
      have h3 := h2.toAR hf
      rw [hc] at h3
      exact ⟨id, p, _, h1, h3⟩
    · cases hf
  · cases hf

theorem arr_arrN {Γ : Scope} {a : Ident} {k : IntKind} {n : Nat} (h : Γ.arr a k = some n) :
    Γ.arrN a k = some n := by
  unfold Scope.arr at h
  unfold Scope.arrN
  split at h
  · rename_i w hw
    split at h
    · rename_i hc; simp only [hc.1, ↓reduceIte]; exact h
    · cases h
  · cases h

/-- The name of an array denotes an object. -/
theorem Vars.lookup_arr {m : Mem} {Γ : Scope} {env : Env} {a : Ident} {k : IntKind}
    (h : Vars dm m Γ env) (hf : (Γ.arrN a k).isSome = true) : ∃ p, env.lookup a = some p := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hf
  obtain ⟨id, p, f, h1, -⟩ := h.any_arr hn
  exact ⟨p, h1⟩

/-! ## What a computation leaves alone -/

/-- From `m` to `m'`, no allocation went away, and those of `m` outside
the environment are as they were. -/
def Frame (env : Env) (m m' : Mem) : Prop :=
  m.allocs.length ≤ m'.allocs.length ∧
    ∀ j, j < m.allocs.length → j ∉ ids env → m'.allocs[j]? = m.allocs[j]?

theorem Frame.refl (env : Env) (m : Mem) : Frame env m m := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Frame.trans {env : Env} {m m1 m2 : Mem} (h1 : Frame env m m1) (h2 : Frame env m1 m2) :
    Frame env m m2 :=
  ⟨Nat.le_trans h1.1 h2.1, fun j hj hn =>
    (h2.2 j (Nat.lt_of_lt_of_le hj h1.1) hn).trans (h1.2 j hj hn)⟩

theorem Frame.of_nil {env : Env} {m m' : Mem} (h : Frame [] m m') : Frame env m m' :=
  ⟨h.1, fun j hj _ => h.2 j hj (by simp [ids])⟩

/-- One allocation changed. -/
def Upd (id : AllocId) (m m' : Mem) : Prop :=
  m'.allocs.length = m.allocs.length ∧ ∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?

theorem Upd.frame {env : Env} {id : AllocId} {m m' : Mem} (h : Upd id m m') (hid : id ∈ ids env) :
    Frame env m m' :=
  ⟨Nat.le_of_eq h.1.symm, fun j _ hn => h.2 j fun e => hn (e ▸ hid)⟩

/-- What a caller's objects see of a call: nothing. -/
theorem Vars.frame_nil {m m' : Mem} {Γ : Scope} {env : Env} (h : Vars dm m Γ env)
    (hf : Frame [] m m') : Vars dm m' Γ env :=
  h.of_eq fun i hi => hf.2 i (h.ids_lt i hi) (by simp [ids])

/-! ## Objects of static storage duration

They are the tail of every environment (`lookupVar`, §6.2.1p4), and of
every scope. -/

theorem ids_append : ∀ (a b : Env), ids (a ++ b) = ids a ++ ids b
  | [], _ => rfl
  | (_, p) :: a, b => by
    simp only [List.cons_append, ids]
    split <;> simp [ids_append a b]

theorem Vars.length {m : Mem} : ∀ {Γ : Scope} {env : Env}, Vars dm m Γ env →
    Γ.length = env.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, (_, _) :: _, h => by simp [Vars.length h.2.2]

/-- Two environments with distinct objects, one after the other. -/
theorem Vars.append {m : Mem} {Δ : Scope} {tl : Env} : ∀ {Γ : Scope} {env : Env},
    Vars dm m Γ env → Vars dm m Δ tl → (∀ i ∈ ids env, i ∉ ids tl) → Vars dm m (Γ ++ Δ) (env ++ tl)
  | [], [], _, ht, _ => ht
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, ht, hd => by
    obtain ⟨hx, ⟨id, hh, hid⟩, hr⟩ := h
    have hp := hh.prov
    refine ⟨hx, ⟨id, hh, ?_⟩, Vars.append hr ht fun i hi => hd i ?_⟩
    · show id ∉ ids (env ++ tl)
      rw [ids_append, List.mem_append]
      rintro (h1 | h1)
      · exact hid h1
      · exact hd id (by simp only [ids, hp]; exact List.mem_cons_self) h1
    · simp only [ids, hp]; exact List.mem_cons_of_mem _ hi

/-- The objects of an environment are not among those after it. -/
theorem Vars.disjoint {m : Mem} {tl : Env} : ∀ {Γ : Scope} {env : Env},
    Vars dm m Γ (env ++ tl) → ∀ i ∈ ids env, i ∉ ids tl
  | _, [], _, _, hi => by simp [ids] at hi
  | [], _ :: _, h, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, i, hi => by
    obtain ⟨-, ⟨id, hh, hid⟩, hr⟩ := h
    simp only [ids, hh.prov, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact fun h1 => hid (by
        show i ∈ ids (env ++ tl)
        rw [ids_append]; exact List.mem_append_right _ h1)
    · exact Vars.disjoint hr i hi

/-- The scope without the objects of the environment is the scope of the
objects of static storage duration, where the check has seen that. -/
theorem Vars.drop_eq {m : Mem} {Γ G : Scope} {env tl : Env} (h : Vars dm m Γ (env ++ tl))
    (hl : G.length = tl.length) (hg : Scope.globsOk G Γ = true) : Γ.drop env.length = G := by
  have hlen := h.length
  rw [List.length_append] at hlen
  have he : Γ.length - G.length = env.length := by omega
  unfold Scope.globsOk at hg
  rw [← he]; exact of_decide_eq_true hg

/-- The objects of static storage duration of a scope whose tail they
are. -/
theorem Vars.tail {m : Mem} {Γ G : Scope} {env tl : Env} (h : Vars dm m Γ (env ++ tl))
    (hl : G.length = tl.length) (hg : Scope.globsOk G Γ = true) : Vars dm m G tl := by
  have hd := Vars.drop (news := env) h
  rwa [h.drop_eq hl hg] at hd

/-- After a call: the caller's own objects are as before, and the objects
of static storage duration as the callee left them. -/
theorem Vars.splice {m m' : Mem} {G : Scope} {tl : Env} : ∀ {Γ : Scope} {env : Env},
    Vars dm m Γ (env ++ tl) → (∀ i ∈ ids env, m'.allocs[i]? = m.allocs[i]?) → Vars dm m' G tl →
    Γ.drop env.length = G → Vars dm m' Γ (env ++ tl)
  | _, [], _, _, hG, hl => by subst hl; exact hG
  | [], _ :: _, h, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, he, hG, hl => by
    obtain ⟨hx, ⟨id, hh, hid⟩, hr⟩ := h
    have hp := hh.prov
    exact ⟨hx, ⟨id, hh.of_eq (he id (by simp only [ids, hp]; exact List.mem_cons_self)), hid⟩,
      Vars.splice hr (fun i hi => he i (by simp only [ids, hp]; exact List.mem_cons_of_mem _ hi))
        hG hl⟩

/-- A computation on the objects of static storage duration is one on
any environment. -/
theorem Frame.of_tail {env tl : Env} {m m' : Mem} (h : Frame tl m m') : Frame (env ++ tl) m m' :=
  ⟨h.1, fun j hj hn => h.2 j hj fun hi => hn (by rw [ids_append]; exact List.mem_append_right _ hi)⟩

end

/-! ## Functions -/

section

variable (ctx : Ctx Stmt) (funs : List FunDef)

/-- The functions of the program are where the context says: the name of
each designates an allocation that is the function's (§6.3.2.1p4,
§6.5.2.2p1). -/
def FunMem (m : Mem) : Prop :=
  ∀ g fd, funs.find? (fun fd => fd.name == g) = some fd →
    ∃ p id a, ctx.funPtrs.lookup g = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd ∧ m.allocs[id]? = some a ∧ a.base = p.addr ∧ a.kind ≠ .object

variable {ctx funs}

/-- Functions are not objects, so no computation on objects moves them. -/
theorem FunMem.frame {m m' : Mem} {Γ : Scope} {env : Env} (h : FunMem ctx funs m)
    (hv : Vars ctx.dm m Γ env) (hf : Frame env m m') : FunMem ctx funs m' := by
  intro g fd hg
  obtain ⟨p, id, a, h1, h2, h3, h4, h5, h6⟩ := h g fd hg
  refine ⟨p, id, a, h1, h2, h3, ?_, h5, h6⟩
  rw [hf.2 id (List.getElem?_eq_some_iff.1 h4).1 fun hi => ?_]
  · exact h4
  · obtain ⟨b, hb, hk⟩ := hv.kind id hi
    rw [h4] at hb
    cases hb
    exact h6 hk

/-- The scope holds of the environment, whose outermost objects are those
of static storage duration (`lookupVar`, §6.2.1p4), and the functions are
in place. -/
def Good (ctx : Ctx Stmt) (funs : List FunDef) (m : Mem) (Γ : Scope) (env : Env) : Prop :=
  Vars ctx.dm m Γ (env ++ ctx.globals) ∧ FunMem ctx funs m

theorem Good.frame {m m' : Mem} {Γ Δ : Scope} {env : Env} (h : Good ctx funs m Γ env)
    (hf : Frame (env ++ ctx.globals) m m') (hv : Vars ctx.dm m' Δ (env ++ ctx.globals)) :
    Good ctx funs m' Δ env :=
  ⟨hv, h.2.frame h.1 hf⟩

theorem Good.weaken {m : Mem} {Γ Δ : Scope} {env : Env} (h : Good ctx funs m Δ env)
    (hl : Le Γ Δ) : Good ctx funs m Γ env :=
  ⟨h.1.weaken hl, h.2⟩

end

end safecc.Safe
