-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Ptr
import safecc.Front.Sem.ElabInt
import safecc.Front.Sem.FpCall
import safecc.Front.Sem.TEnv

/-!
# The elaborator on pointers, arrays, structures and unions

The theorem (`elab_ptr`): for an expression of the fragment of
`safecc.Front.Sem.Ptr`, where the surface semantics gives a value, the
core expression the elaborator gives evaluates, in the core interpreter,
to that value; an lvalue evaluates to the pointer to its object. Where
the surface semantics gives undefined behaviour, the core program may do
anything: this is a refinement. It is not an equality because the core
program computes `p - n` as `p + (-n)` with `-n` in `ptrdiff_t`, which is
defined for some `n` where `p - n` is undefined.

The theorem holds in memories whose objects are no larger than the
largest value of `ptrdiff_t` (`Small`), an implementation limit
(§5.2.4.1) that GCC and Clang have too; and for the elaborator without
the checks of the safe profile (`St.guard`). The elaborator and the core
program have the structure and union types of the surface semantics,
with the same layout (`PAgrees`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel} {σ : PEnv}

/-! ## The data model -/

/-- What the fragment needs of the data model: what the first fragment
needs (`Sane`), and a `ptrdiff_t` that is signed and no wider than
`long`, the type the core semantics gives a difference of pointers. -/
structure PSane (dm : DataModel) : Prop where
  sane : Sane dm
  signed : dm.isSigned (pdKind dm) = true
  long : ∀ x, dm.inRange (pdKind dm) x → dm.inRange .long x
  ptr : 0 < dm.sizeofPointer
  /-- `size_t` has the size of `unsigned long`, the type through which the
  core converts an integer to a pointer (`Interp.castVal`). -/
  size : dm.sizeOf (Elab.sizeKind dm) = dm.sizeofLong
  /-- `unsigned int` and `unsigned long long` have the sizes of `float` and
  `double`, whose encodings the core has in them (`Elab.Fp.repr`). -/
  i32 : dm.sizeofInt = 4
  i64 : dm.sizeofLongLong = 8
  /-- `short` has 2 bytes, the least that its range allows (§5.2.4.2.1p1), as both targets have it (the psABI).
  It is here for the volatile bit-fields declared `short` or `unsigned short`: their unit has this size, and its
  bits are computed with in `unsigned int` (`Elab.unitWork`), which has to hold them. -/
  i16 : dm.sizeofShort = 2
  /-- No integer type is wider than `long long`. -/
  wide : ∀ i, dm.width i ≤ 64
  /-- `ptrdiff_t` has the width of a pointer. -/
  diff : dm.width (pdKind dm) = 8 * dm.sizeofPointer

/-- `ptrdiff_t` is no character type (§7.19p2). -/
theorem pdKind_notChar (dm : DataModel) : (pdKind dm).isChar = false := by
  unfold pdKind Front.ptrKind Front.kindOfSize
  simp only [List.find?]
  repeat' split
  all_goals rfl

macro_rules | `(tactic| nchar) => `(tactic| exact pdKind_notChar _)

theorem psane_lp64 : PSane DataModel.lp64 :=
  ⟨sane_lp64, by decide, fun x h => by
    have e : pdKind DataModel.lp64 = .long := by decide
    rwa [e] at h, by decide, by decide, rfl, rfl, rfl, fun i => by cases i <;> decide, by decide⟩

theorem psane_ilp32 : PSane DataModel.ilp32 :=
  ⟨sane_ilp32, by decide, fun x h => by
    have e : pdKind DataModel.ilp32 = .int := by decide
    rw [e] at h
    simpa [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
      DataModel.width, DataModel.ilp32, DataModel.sizeOf] using h, by decide, by decide, rfl, rfl, rfl, fun i => by cases i <;> decide, by decide⟩

/-- The functions of the core program are where its pointers to them say:
each is an allocation of the memory, at the address of the pointer
(§6.2.4p2: a function exists throughout the execution); and an
allocation of a function `g` is the one the pointer to `g` designates
(§6.3.2.1p4, §6.5.2.2p1). -/
def FunsAt (ctx : Ctx Stmt) (m : Mem) : Prop :=
  (∀ c p, ctx.funPtrs.lookup c = some p →
    ∃ id a, p.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base = p.addr) ∧
  ∀ id a g, m.allocs[id]? = some a → a.kind = .function g →
    ctx.funPtrs.lookup g = some ⟨.alloc id, a.base⟩

/-- A pointer represents the addresses of every object of the memory, and
of any it may still have (§6.2.4p2: an object has an address; §6.5.3.2p3):
the end of the addresses for allocations, `Mem.limit`, is one. Start-up
sets it so, as a pointer is as wide as a register (`Target.ptr_width`),
and nothing changes it. -/
def AddrsOk (dm : DataModel) (m : Mem) : Prop :=
  m.limit ≤ 2 ^ (8 * dm.sizeofPointer) ∧ ∀ a ∈ m.allocs, a.base + a.size ≤ 2 ^ (8 * dm.sizeofPointer)

/-- What the proofs know of the memories a program reaches. The objects
are no larger than the largest value of `ptrdiff_t` (§5.2.4.1), the
functions are where the core program has them (`FunsAt`), each allocation
has as many bytes as its size (`Mem.WF`: an object is a sequence of bytes,
§6.2.6.1p2), and a pointer represents the addresses (`AddrsOk`). -/
def Small (dm : DataModel) (ctx : Ctx Stmt) (m : Mem) : Prop :=
  (∀ a ∈ m.allocs, (a.size : Int) ≤ dm.maxValue (pdKind dm)) ∧ FunsAt ctx m ∧ m.WF ∧ AddrsOk dm m

/-- A memory with the same end of its addresses, whose allocations lie
where those of `m` do, has the addresses of `m`. -/
theorem AddrsOk.of {m m' : Mem} (hm : AddrsOk dm m) (hl : m'.limit = m.limit)
    (h : ∀ a ∈ m'.allocs, ∃ b ∈ m.allocs, a.base = b.base ∧ a.size = b.size) : AddrsOk dm m' := by
  refine ⟨by rw [hl]; exact hm.1, fun a ha => ?_⟩
  obtain ⟨b, hb, h1, h2⟩ := h a ha
  rw [h1, h2]; exact hm.2 b hb

/-- A new allocation lies below `Mem.limit` (`Mem.fits`). -/
theorem AddrsOk.alloc {m m' : Mem} {kind : AllocKind} {sz al : Nat} {ro : Bool} {init : List MemByte}
    {id : AllocId} (hm : AddrsOk dm m) (h : m.alloc kind sz al ro init = some (m', id)) :
    AddrsOk dm m' := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [Mem.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    have hl := hm.1
    refine ⟨hl, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hm.2 a ha
    · rw [List.mem_singleton] at ha; subst ha
      exact Nat.le_trans (by simp only; omega) hl
  · cases h

/-- The memory before anything is allocated. -/
theorem AddrsOk.nil {m : Mem} (hl : m.limit ≤ 2 ^ (8 * dm.sizeofPointer)) (h : m.allocs = []) :
    AddrsOk dm m := ⟨hl, by rw [h]; simp⟩

/-- A memory whose allocations have the sizes and the numbers of bytes of
allocations of a well-formed memory is well formed. -/
theorem WF_of {m m' : Mem} (hw : m.WF)
    (h : ∀ a ∈ m'.allocs, ∃ b ∈ m.allocs, a.bytes.length = b.bytes.length ∧ a.size = b.size) :
    m'.WF := by
  intro a ha
  obtain ⟨b, hb, h1, h2⟩ := h a ha
  rw [h1, h2]; exact hw b hb

/-- The functions stay where they are in a memory that keeps each
allocation at its index, at its base. -/
theorem FunsAt.mono {ctx : Ctx Stmt} {m m' : Mem} (hm : FunsAt ctx m)
    (h : ∀ (i : AllocId) (a : Allocation), m.allocs[i]? = some a →
      ∃ a' : Allocation, m'.allocs[i]? = some a' ∧ a'.base = a.base)
    (hk : ∀ (i : AllocId) (a' : Allocation) g, m'.allocs[i]? = some a' → a'.kind = .function g →
      ∃ a : Allocation, m.allocs[i]? = some a ∧ a.kind = .function g ∧ a'.base = a.base) :
    FunsAt ctx m' := by
  refine ⟨fun c p hp => ?_, fun i a' g ha' hg => ?_⟩
  · obtain ⟨i, a, hi, ha, hb⟩ := hm.1 c p hp
    obtain ⟨a', ha', hb'⟩ := h i a ha
    exact ⟨i, a', hi, ha', hb'.trans hb⟩
  · obtain ⟨a, ha, hk', hb⟩ := hk i a' g ha' hg
    rw [hb]; exact hm.2 i a g ha hk'

/-- A memory that keeps each allocation at its index, with its kind and
base, and appends only objects, keeps the functions where they are. -/
theorem FunsAt.keep {ctx : Ctx Stmt} {m m' : Mem} (hm : FunsAt ctx m)
    (h : ∀ (i : AllocId) (a : Allocation), m.allocs[i]? = some a →
      ∃ a' : Allocation, m'.allocs[i]? = some a' ∧ a'.base = a.base ∧ a'.kind = a.kind)
    (hn : ∀ (i : AllocId) (a' : Allocation), m'.allocs[i]? = some a' → m.allocs.length ≤ i →
      a'.kind = .object) :
    FunsAt ctx m' := by
  refine hm.mono (fun i a ha => ?_) (fun i a' g ha' hg => ?_)
  · obtain ⟨a', h1, h2, -⟩ := h i a ha
    exact ⟨a', h1, h2⟩
  · by_cases hi : i < m.allocs.length
    · obtain ⟨a, ha⟩ : ∃ a, m.allocs[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨b, hb, h2, h3⟩ := h i a ha
      rw [hb] at ha'; cases ha'
      exact ⟨a, ha, h3 ▸ hg, h2⟩
    · rw [hn i a' ha' (Nat.le_of_not_lt hi)] at hg; cases hg

/-! ## Types -/

theorem objTy_size (hs : PSane dm) (E : TypeEnv) (hpos : ∀ ci ∈ E, 0 < ci.size) :
    ∀ t, objTy E t = true → ∃ a, sizeAlign dm E t = some (szOf dm E t, a) ∧ 0 < szOf dm E t
  | .int k, _ => ⟨dm.sizeOf k, rfl, hs.sane.pos k⟩
  | .pointer q t, h => ⟨dm.sizeofPointer, rfl, hs.ptr⟩
  | .array t n, h => by
    simp only [objTy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨a, ha, hp⟩ := objTy_size hs E hpos t h.2
    have e2 : szOf dm E (.array t n) = n * szOf dm E t := by
      show ((sizeAlign dm E (.array t n)).map (·.1)).getD 0 = _
      rw [sizeAlign]; simp only [ha, h.1, ite_false]; rfl
    refine ⟨a, ?_, ?_⟩
    · rw [e2, sizeAlign]; simp only [h.1, ite_false, ha]
    · rw [e2]; exact Nat.mul_pos (Nat.pos_of_ne_zero h.1) hp
  | .composite k tag, h => by
    simp only [objTy, Option.isSome_iff_exists] at h
    obtain ⟨ci, hci⟩ := h
    have e : sizeAlign dm E (.composite k tag) = some (ci.size, ci.align) := by
      simp [sizeAlign, hci]
    refine ⟨ci.align, ?_, ?_⟩
    · rw [e]; simp [szOf, e]
    · simp only [szOf, e, Option.map_some, Option.getD_some]
      exact hpos ci (List.mem_of_find?_eq_some hci)
  | .float k, h => by
    cases k <;> exact ⟨_, rfl, by simp [szOf, sizeAlign]⟩
  | .void, h | .function .., h => by simp [objTy] at h

/-- An object type of the fragment is complete (§6.2.5p1). -/
theorem objTy_isSome {E : TypeEnv} : ∀ t, objTy E t = true → (sizeAlign dm E t).isSome = true
  | .int _, _ | .pointer .., _ => rfl
  | .array t n, h => by
    simp only [objTy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (objTy_isSome t h.2)
    simp [sizeAlign, h.1, hr]
  | .composite k tag, h => by
    simp only [objTy, Option.isSome_iff_exists] at h
    obtain ⟨ci, hci⟩ := h
    simp [sizeAlign, hci]
  | .float k, _ => by cases k <;> rfl
  | .void, h | .function .., h => by simp [objTy] at h

/-- What a pointer type of the fragment points to: `void` or an object
type of the fragment (§6.2.5p20). -/
theorem objTy_ptee {E : TypeEnv} {q : Quals} {u : CType} (h : objTy E (.pointer q u) = true)
    (hf : funTy u = false) : u = .void ∨ opTy E u = true :=
  objTy_ptr_nfun h hf

/-- `void` and the object types of the fragment of the structure and
union types `E` have the size and alignment they have in `E` in any
extension of `E` (§6.2.1p4). -/
theorem sizeAlign_objTy_ext {E E' : TypeEnv} (hx : TExt E E') {t : CType}
    (h : t = .void ∨ opTy E t = true) : sizeAlign dm E' t = sizeAlign dm E t := by
  rcases h with rfl | h
  · rfl
  simp only [opTy, Bool.or_eq_true] at h
  rcases h with h | h
  rotate_left
  · unfold flexTy at h
    split at h
    · simp [sizeAlign]
    · cases h
  · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (objTy_isSome (dm := dm) t h)
    rw [hr, sizeAlign_ext hx t hr]

/-- What a pointer type of the fragment points to is `void`, an object
type of the fragment, or a function type of the fragment with no
qualifiers (§6.2.5p20, §6.7.3p9). -/
theorem objTy_ptee' {E : TypeEnv} {q : Quals} {u : CType} (h : objTy E (.pointer q u) = true) :
    (u = .void ∨ opTy E u = true) ∨ (q = {} ∧ fnTy E u = true) := by
  rcases objTy_ptr.1 h with (rfl | h) | h
  · exact .inl (.inl rfl)
  · exact .inl (.inr h)
  · exact .inr h

/-- What a pointer type of the fragment points to has the size and the
alignment it has in `E` in any extension of `E` (§6.2.1p4); a function
type has none (§6.5.3.4p1). -/
theorem sizeAlign_ptee_ext {E E' : TypeEnv} (hx : TExt E E') {q : Quals} {t : CType}
    (h : objTy E (.pointer q t) = true) : sizeAlign dm E' t = sizeAlign dm E t := by
  rcases objTy_ptr.1 h with h | ⟨-, h⟩
  · exact sizeAlign_objTy_ext hx h
  · obtain ⟨r, ps, v, rfl, -⟩ := fnTy_fun h
    rfl

/-- A step `p + n` that stays in an object of a small memory, by elements
of at least one byte, is no longer than the largest value of
`ptrdiff_t`. -/
theorem ptrAdd_bound {ctx : Ctx Stmt} {m : Mem} {p q : Pointer} {n : Int} {sz : Nat} (hm : Small dm ctx m)
    (hsz : 0 < sz) (h : m.ptrAdd p n sz = .ok q) :
    n ≤ dm.maxValue (pdKind dm) ∧ -n ≤ dm.maxValue (pdKind dm) := by
  unfold Mem.ptrAdd Mem.objectOf at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i x hx
  split at hx
  · cases hx
  rename_i id
  split at hx
  · cases hx
  rename_i a ha
  have hmem : a ∈ m.allocs := List.mem_of_getElem? ha
  have hsm := hm.1 a hmem
  split at hx
  · cases hx
  split at hx
  · cases hx
  cases hx
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h1 h2
  have hs1 : (1 : Int) ≤ sz := by omega
  rcases Int.le_total 0 n with hn | hn
  · have : n * 1 ≤ n * sz := Int.mul_le_mul_of_nonneg_left hs1 hn
    rw [Int.mul_one] at this
    omega
  · have : n * sz ≤ n * 1 := Int.mul_le_mul_of_nonpos_left hn hs1
    rw [Int.mul_one] at this
    omega

/-- `ptrAdd_bound` for a pointer that may point to no object (`Mem.move`). -/
theorem move_bound (hs : PSane dm) {ctx : Ctx Stmt} {m : Mem} {p q : Pointer} {n : Int} {sz : Nat} (hm : Small dm ctx m)
    (hsz : 0 < sz) (h : m.move (8 * dm.sizeofPointer) p n sz = .ok q) :
    n ≤ dm.maxValue (pdKind dm) ∧ -n ≤ dm.maxValue (pdKind dm) := by
  rcases Mem.move_ok h with ⟨hb, -⟩ | h
  · obtain ⟨-, -, -, h1, h2⟩ := Mem.regionStep_ok hb
    unfold DataModel.maxValue
    simp only [hs.signed, ite_true, hs.diff]
    have hs1 : (1 : Int) ≤ sz := by omega
    rcases Int.le_total 0 n with hn | hn
    · have := Int.mul_le_mul_of_nonneg_left hs1 hn
      omega
    · have := Int.mul_le_mul_of_nonpos_left hn hs1
      omega
  · exact ptrAdd_bound hm hsz h

/-! ## The core expressions -/

/-- The core value of a value of the fragment of type `t`. -/
def toVal : CType → SV → Value
  | .int k, .byte x t => .byte k x t
  | .int k, v => .int k v.toInt
  | .composite .., .agg bs => .agg bs
  | .float k, v => fltVal k v.toBits
  | _, v => .ptr v.toPtr

/-- A value of type `t`: an integer of its kind, which may carry a byte if
that is a character type, a pointer, or an encoding of its floating type. -/
def Fits (dm : DataModel) : CType → SV → Prop
  | .int k, .int x => dm.inRange k x
  | .int k, .byte x _ => k.isChar = true ∧ dm.inRange k x
  | .pointer .., .ptr _ => True
  | .composite .., .agg _ => True
  | .float k, .flt k' b => k' = k ∧ b < 2 ^ (8 * fltSize k)
  | _, _ => False

/-- The core expression `ce` evaluates, with enough fuel, in every small
memory where `r` gives a value, to that value, which is one of type `t`. -/
def REv (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (t : CType)
    (r : Mem → Except UB SV) : Prop :=
  ∃ N, ∀ f, N ≤ f → ∀ m, Small dm ctx m → ∀ v, r m = .ok v →
    Fits dm t v ∧ evalRv ctx env f ce m = .ok (toVal t v, m)

/-- The core lvalue `ce` evaluates, with enough fuel, in every small
memory where `r` gives a pointer, to that pointer. -/
def LEv (dm : DataModel) (ctx : Ctx Stmt) (env : C.Env) (ce : Expr) (r : Mem → Except UB SV) :
    Prop :=
  ∃ N, ∀ f, N ≤ f → ∀ m, Small dm ctx m → ∀ v, r m = .ok v →
    ∃ p, v = .ptr p ∧ evalLv ctx env f ce m = .ok (p, m)

variable {ctx : Ctx Stmt} {env : C.Env}

theorem SV.toInt_int (x : Int) : (SV.int x).toInt = x := rfl
theorem SV.toPtr_ptr (p : Pointer) : (SV.ptr p).toPtr = p := rfl
theorem toVal_int (k : IntKind) (x : Int) : toVal (.int k) (.int x) = .int k x := rfl
theorem toVal_ptr (q : Quals) (t : CType) (v : SV) : toVal (.pointer q t) v = .ptr v.toPtr := rfl

/-- An operand that says what its expression is (`EV.src`): the same value. -/
theorem REv.src {v : EV} {t : CType} {r : Mem → Except UB SV} (x : Option Ast.Expr) (ht : v.t = t)
    (h : REv dm ctx env v.e t r) :
    ∃ v' : EV, v' = { v with src := x } ∧ v'.t = t ∧ REv dm ctx env v'.e t r := ⟨_, rfl, ht, h⟩

theorem REv.mono {ce : Expr} {t : CType} {r r' : Mem → Except UB SV}
    (h : REv dm ctx env ce t r) (hr : ∀ m, Small dm ctx m → ∀ v, r' m = .ok v → r m = .ok v) :
    REv dm ctx env ce t r' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf m hm v hv => hN f hf m hm v (hr m hm v hv)⟩

theorem LEv.mono {ce : Expr} {r r' : Mem → Except UB SV}
    (h : LEv dm ctx env ce r) (hr : ∀ m, Small dm ctx m → ∀ v, r' m = .ok v → r m = .ok v) :
    LEv dm ctx env ce r' := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf m hm v hv => hN f hf m hm v (hr m hm v hv)⟩

/-- A value of an integer type that is no character type is a number. -/
theorem Fits.int {k : IntKind} (hk : k.isChar = false) {v : SV} (h : Fits dm (.int k) v) :
    ∃ x, v = .int x ∧ dm.inRange k x := by
  cases v with
  | int x => exact ⟨x, rfl, h⟩
  | byte x t => rw [h.1] at hk; cases hk
  | _ => cases h

/-- An integer used as a number (`SV.num`): the core value has that number,
and is it if its type is no character type. -/
theorem Fits.num {k : IntKind} {v w : SV} (h : Fits dm (.int k) v) (hw : v.num = .ok w) :
    ∃ x, w = .int x ∧ v.toInt = x ∧ dm.inRange k x ∧ (toVal (.int k) v).num? = some x ∧
      (k.isChar = false → toVal (.int k) v = .int k x) := by
  cases v with
  | int x => cases hw; exact ⟨x, rfl, rfl, h, rfl, fun _ => rfl⟩
  | byte x t =>
    cases t with
    | prov i => cases hw; exact ⟨x, rfl, rfl, h.2, rfl, fun hk => by rw [h.1] at hk; cases hk⟩
    | indet => cases hw
  | _ => cases h

/-- Of a type that is no character type, a value is what `SV.num` gives. -/
theorem Fits.num_eq {t : CType} (ht : ∀ k, t = .int k → k.isChar = false) {v w : SV} (h : Fits dm t v)
    (hw : v.num = .ok w) : w = v := by
  cases v with
  | byte x tg =>
    cases t with
    | int k => have := ht k rfl; rw [h.1] at this; cases this
    | _ => cases h
  | _ => cases hw; rfl

theorem Fits.ptr {q : Quals} {t : CType} {v : SV} (h : Fits dm (.pointer q t) v) :
    ∃ p, v = .ptr p := by
  cases v with
  | ptr p => exact ⟨p, rfl⟩
  | _ => cases h

theorem Fits.flt {k : FloatKind} {v : SV} (h : Fits dm (.float k) v) :
    ∃ b, v = .flt k b ∧ b < 2 ^ (8 * fltSize k) := by
  cases v with
  | flt k' b => obtain ⟨rfl, h⟩ := h; exact ⟨b, rfl, h⟩
  | _ => cases h

/-- An operand that is a pointer, or a number already (`SV.num`). -/
theorem REv.num {ce : Expr} {t : CType} (ht : ∀ k, t = .int k → k.isChar = false) {r : Mem → Except UB SV}
    (h : REv dm ctx env ce t r) : REv dm ctx env ce t (numR r) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun f hf m hm v hv => ?_⟩
  obtain ⟨u, hu, hv⟩ := bind_ok.1 hv
  have := hN f hf m hm u hu
  rw [this.1.num_eq ht hv]
  exact this

theorem REv.numP {ce : Expr} {q : Quals} {t : CType} {r : Mem → Except UB SV}
    (h : REv dm ctx env ce (.pointer q t) r) : REv dm ctx env ce (.pointer q t) (numR r) :=
  h.num fun k e => by cases e

/-- What lvalue conversion of an integer gives (§6.3.2.1p2): a volatile one has
a number, and may be a register of a device. -/
theorem lconv_int {k : IntKind} {q : Qual} {m : Mem} {v w : SV}
    (h : lconv dm σ m (some (.lv (.int k) q)) v = .ok w) :
    (q.volatile = false → readSV dm m k v.toPtr = .ok w) ∧
      (q.volatile = true → readVol dm σ m k v.toPtr = .ok w ∧ ∃ n, w.num = .ok n) := by
  simp only [lconv] at h
  split at h
  · rename_i hv
    refine ⟨fun h1 => (by rw [hv] at h1; cases h1), fun _ => ?_⟩
    cases h1 : readVol dm σ m k v.toPtr with
    | error e => rw [h1] at h; cases h
    | ok u =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      cases hn : u.num with
      | error e => rw [hn] at h; cases h
      | ok n => rw [hn] at h; cases h; exact ⟨rfl, n, hn⟩
  · rename_i hv
    exact ⟨fun _ => h, fun h1 => absurd h1 hv⟩

theorem REv.const (hc : ctx.dm = dm) {k : IntKind} {x : Int} (h : dm.inRange k x) :
    REv dm ctx env (.intConst k x) (.int k) (fun _ => .ok (.int x)) := by
  refine ⟨1, fun f hf m _ v hv => ?_⟩
  cases hv
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  refine ⟨h, ?_⟩
  rw [evalRv]
  simp [act, Interp.constVal, hc, h, toVal, SV.toInt, pure, StateT.pure, Except.pure]

theorem LEv.var {c : Ident} {p : Pointer} (hl : (env.lookup c <|> ctx.globals.lookup c) = some p) :
    LEv dm ctx env (.var c) (fun _ => .ok (.ptr p)) := by
  refine ⟨1, fun f hf m _ v hv => ?_⟩
  cases hv
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  refine ⟨p, rfl, ?_⟩
  rw [evalLv]
  simp [act, Interp.lookupVar, hl, pure, StateT.pure, Except.pure]

/-- What a load of an integer type gives in the core (§6.3.2.1p2). -/
theorem loadVal_sv (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {m : Mem} {p : Pointer} {v : SV}
    (h : readSV dm m k p = .ok v) :
    Fits dm (.int k) v ∧ loadVal ctx (.int k) p m = .ok (toVal (.int k) v, m) := by
  unfold readSV at h
  obtain ⟨bs, h1, h⟩ := bind_ok.1 h
  have key : Fits dm (.int k) v ∧ decodeIntVal dm k bs = .ok (toVal (.int k) v) := by
    unfold decodeSV at h
    unfold decodeIntVal
    split at h
    · rename_i x t ht
      cases h
      rw [ht]
      split at ht
      · rename_i hk
        refine ⟨⟨hk, ?_⟩, rfl⟩
        unfold Mem.byteTag at ht
        split at ht
        · cases ht; exact dm.convert_inRange _ _ (hs.width _)
        · cases ht; exact inRange_zero hs k
        · cases ht
      · cases ht
    · rename_i ht
      rw [ht]
      cases hx : Mem.decodeInt dm k bs with
      | error u => rw [hx] at h; cases h
      | ok x =>
        rw [hx] at h; cases h
        refine ⟨readInt_inRange (m := m) (p := p) hs ?_, rfl⟩
        simp only [readInt, h1, bind, Except.bind, hx]
  refine ⟨key.1, ?_⟩
  ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, hc, h1, key.2]

/-- A byte or an integer read as a number (`readInt`): the value that lvalue
conversion gives has that number. -/
theorem readSV_num {k : IntKind} {m : Mem} {p : Pointer} {x : Int} (h : readInt dm m k p = .ok x) :
    ∃ v, readSV dm m k p = .ok v ∧ v.num = .ok (.int x) ∧ v.toInt = x := by
  unfold readInt at h
  obtain ⟨bs, h1, h⟩ := bind_ok.1 h
  unfold readSV
  simp only [h1, bind, Except.bind]
  unfold decodeSV
  split
  · rename_i y t ht
    split at ht
    · rename_i hk
      obtain ⟨-, hd⟩ | ⟨i, rfl, hd⟩ := Compiler.Kit.decodeInt_tag hk ht
      · rw [hd] at h; cases h
      · rw [hd] at h; cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases ht
  · rw [h]; exact ⟨_, rfl, rfl, rfl⟩

@[simp] theorem numR_int (x : Mem → Int) (m : Mem) : numR (fun m => .ok (.int (x m))) m = .ok (.int (x m)) := rfl
/-- An object of no character type gives a number. -/
theorem readSV_plain {k : IntKind} (hk : k.isChar = false) (m : Mem) (p : Pointer) :
    readSV dm m k p = (readInt dm m k p).map .int := by
  unfold readSV readInt decodeSV
  rw [hk]
  cases m.loadBytes p (dm.sizeOf k) (dm.sizeOf k) with
  | error u => rfl
  | ok bs => rfl

/-- What was stored as a number is read as one: of a character type too. -/
theorem readSV_stored {k k' : IntKind} {m m' : Mem} {p : Pointer} {x y : Int} (hm : m.WF)
    (h : writeInt dm m k p x = .ok m') (hr : readInt dm m' k p = .ok y) : readSV dm m' k p = .ok (.int y) := by
  have hl := Mem.load_store_same hm h
  have hn : (Mem.encodeInt (dm.sizeOf k) x).length = dm.sizeOf k := by simp [Mem.encodeInt, Mem.leBytes_length]
  rw [hn] at hl
  unfold readInt at hr
  unfold readSV decodeSV
  simp only [hl, bind, Except.bind, Mem.byteTag_encodeInt, ite_self] at hr ⊢
  rw [hr]; rfl

theorem REv.load_int (hs : Sane dm) (hc : ctx.dm = dm) {k : IntKind} {ce : Expr}
    {r : Mem → Except UB SV} (h : LEv dm ctx env ce r) :
    REv dm ctx env (.load (.int k) ce) (.int k)
      (fun m => (r m).bind fun v => readSV dm m k v.toPtr) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨p, rfl, hp⟩ := hN (f - 1) (by omega) m hm w hw
  obtain ⟨h1, h2⟩ := loadVal_sv (ctx := ctx) hs hc hv
  refine ⟨h1, ?_⟩
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalRv]
  simp only [Nat.add_sub_cancel] at hp
  simp only [bind, StateT.bind, hp, Except.bind, act]
  rw [show (SV.ptr p).toPtr = p from rfl] at h2
  rw [h2]

theorem REv.load_ptr (hc : ctx.dm = dm) {q : Quals} {t : CType} {ce : Expr}
    {r : Mem → Except UB SV} (h : LEv dm ctx env ce r) :
    REv dm ctx env (.load (.pointer q t) ce) (.pointer q t)
      (fun m => (r m).bind fun v => (readPtr dm m v.toPtr).map .ptr) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨p, rfl, hp⟩ := hN (f - 1) (by omega) m hm w hw
  cases hx : readPtr dm m p with
  | error u => simp [SV.toPtr, hx, Except.map] at hv
  | ok x =>
    simp only [SV.toPtr, hx, Except.map, Except.ok.injEq] at hv
    subst hv
    refine ⟨trivial, ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [evalRv]
    simp only [Nat.add_sub_cancel] at hp
    unfold readPtr at hx
    simp only [bind, StateT.bind, hp]
    cases h1 : m.loadBytes p dm.sizeofPointer dm.sizeofPointer with
    | error u => simp [h1, bind, Except.bind] at hx
    | ok bs =>
      simp only [h1, bind, Except.bind] at hx
      ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, hc, h1, hx, toVal, SV.toPtr]

/-- An encoding fits the integer type that holds it. -/
theorem convert_enc (hs : PSane dm) {k : FloatKind} {b : Nat} (h : b < 2 ^ (8 * fltSize k)) :
    (k = .float → dm.convert .uint b = b) ∧ (k = .double → dm.convert .ullong b = b) := by
  constructor <;> rintro rfl <;>
    simp only [DataModel.convert, DataModel.isSigned, DataModel.width, DataModel.sizeOf, hs.i32, hs.i64,
      DataModel.charBit, fltSize, reduceCtorEq, ite_false, Bool.false_eq_true] at h ⊢ <;> omega

theorem leValue_bound : ∀ vs : List UInt8, Mem.leValue vs < 256 ^ vs.length
  | [] => by simp [Mem.leValue]
  | v :: vs => by
    have := leValue_bound vs
    have hv := v.toNat_lt
    simp only [Mem.leValue, List.length_cons, Nat.pow_succ]
    omega

theorem byteValues_len : ∀ {bs : List MemByte} {vs : List UInt8},
    Mem.byteValues bs = .ok vs → vs.length = bs.length
  | [], vs, h => by cases h; rfl
  | .uninit :: _, _, h => by cases h
  | .indet :: _, _, h => by cases h
  | .byte v _ :: bs, vs, h => by
    simp only [Mem.byteValues] at h
    obtain ⟨ws, h1, h2⟩ := bind_ok.1 h
    cases h2
    simp [byteValues_len h1]

theorem loadBytes_len {m : Mem} {p : Pointer} {n al : Nat} {bs : List MemByte}
    (h : m.loadBytes p n al = .ok bs) : bs.length ≤ n := by
  unfold Mem.loadBytes at h
  obtain ⟨⟨id, off⟩, -, h⟩ := bind_ok.1 h
  dsimp only at h
  split at h
  · cases h
  · cases h
    simp only [List.length_take]
    omega

theorem decodeFlt_ok {k : FloatKind} {bs : List MemByte} {b : Nat} (h : decodeFlt k bs = .ok b) :
    ∃ vs, Mem.byteValues bs = .ok vs ∧ Mem.leValue vs = b ∧ (k = .longDouble → bs = Mem.encodeInt 16 b) := by
  unfold decodeFlt at h
  obtain ⟨vs, h1, h⟩ := bind_ok.1 h
  dsimp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hn
    cases h
    exact ⟨vs, h1, rfl, fun hk => Classical.byContradiction fun hb => hn ⟨hk, hb⟩⟩

/-- The core loads the value of a floating object (`readFlt`). -/
theorem loadVal_flt (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} (hk : fragFlt k = true) {m : Mem}
    {p : Pointer} {b : Nat} (h : readFlt m k p = .ok b) :
    loadVal ctx (.float k) p m = .ok (fltVal k b, m) ∧ b < 2 ^ (8 * fltSize k) := by
  unfold readFlt at h
  obtain ⟨bs, h1, h⟩ := bind_ok.1 h
  obtain ⟨vs, h2, rfl, hld⟩ := decodeFlt_ok h
  have hl := loadBytes_len h1
  have hb : Mem.leValue vs < 2 ^ (8 * fltSize k) := by
    have := leValue_bound vs
    rw [byteValues_len h2, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨c1, c2⟩ := convert_enc hs hb
  refine ⟨?_, hb⟩
  cases k with
  | longDouble =>
    have h1 : m.loadBytes p 16 16 = .ok bs := h1
    ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, h1, hc, fltVal, ← hld rfl]
  | float =>
    have h1 : m.loadBytes p 4 4 = .ok bs := h1
    ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, h1, Mem.decodeInt, h2, hc, c1 rfl, fltVal]
  | double =>
    have h1 : m.loadBytes p 8 8 = .ok bs := h1
    ev_simp [Interp.loadVal, Interp.sizeAlignOf, sizeAlign, h1, Mem.decodeInt, h2, hc, c2 rfl, fltVal]

/-- The core stores the value of a floating object, its encoding
(`pstore`). -/
theorem storeVal_flt (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} (hk : fragFlt k = true) {m m' : Mem}
    {p : Pointer} {b : Nat} (hb : b < 2 ^ (8 * fltSize k))
    (h : m.storeBytes p (Mem.encodeInt (fltSize k) b) (fltSize k) = .ok m') :
    storeVal ctx (.float k) p (fltVal k b) m = .ok ((), m') := by
  obtain ⟨c1, c2⟩ := convert_enc hs hb
  cases k with
  | longDouble =>
    have h : m.storeBytes p (Mem.encodeInt 16 b) 16 = .ok m' := h
    have hl : (Mem.encodeInt 16 (b : Int)).length = 16 := by simp [Mem.encodeInt, Mem.leBytes_length]
    ev_simp [Interp.storeVal, Interp.sizeAlignOf, sizeAlign, h, hc, fltVal, hl, set, StateT.set,
      MonadStateOf.set]
  | float =>
    have h : m.storeBytes p (Mem.encodeInt 4 b) 4 = .ok m' := h
    ev_simp [Interp.storeVal, Interp.sizeAlignOf, sizeAlign, h, hc, c1 rfl, fltVal, set, StateT.set,
      MonadStateOf.set]
  | double =>
    have h : m.storeBytes p (Mem.encodeInt 8 b) 8 = .ok m' := h
    ev_simp [Interp.storeVal, Interp.sizeAlignOf, sizeAlign, h, hc, c2 rfl, fltVal, set, StateT.set,
      MonadStateOf.set]

theorem REv.load_flt (hs : PSane dm) (hc : ctx.dm = dm) {k : FloatKind} (hk : fragFlt k = true) {ce : Expr}
    {r : Mem → Except UB SV} (h : LEv dm ctx env ce r) :
    REv dm ctx env (.load (.float k) ce) (.float k)
      (fun m => (r m).bind fun v => .flt k <$> readFlt m k v.toPtr) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨p, rfl, hp⟩ := hN (f - 1) (by omega) m hm w hw
  cases hx : readFlt m k p with
  | error u => simp [SV.toPtr, hx, Functor.map, Except.map] at hv
  | ok b =>
    simp only [SV.toPtr, hx, Functor.map, Except.map, Except.ok.injEq] at hv
    subst hv
    obtain ⟨h1, h2⟩ := loadVal_flt (ctx := ctx) hs hc hk hx
    refine ⟨⟨rfl, h2⟩, ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [evalRv]
    simp only [Nat.add_sub_cancel] at hp
    simp only [bind, StateT.bind, hp]
    ev_simp [h1, toVal, SV.toBits]

theorem REv.load_agg {k : CompositeKind} {tag : String} {n a : Nat} {ce : Expr}
    {r : Mem → Except UB SV} (hsz : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, a))
    (h : LEv dm ctx env ce r) :
    REv dm ctx env (.load (.composite k tag) ce) (.composite k tag)
      (fun m => (r m).bind fun v => .agg <$> m.loadBytes v.toPtr n a) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨p, rfl, hp⟩ := hN (f - 1) (by omega) m hm w hw
  cases hx : m.loadBytes p n a with
  | error u => simp [SV.toPtr, hx, Functor.map, Except.map] at hv
  | ok bs =>
    simp only [SV.toPtr, hx, Functor.map, Except.map, Except.ok.injEq] at hv
    subst hv
    refine ⟨trivial, ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [evalRv]
    simp only [Nat.add_sub_cancel] at hp
    simp only [bind, StateT.bind, hp]
    ev_simp [Interp.loadVal, Interp.sizeAlignOf, hsz, hx, toVal]

theorem REv.addrOf {q : Quals} {t : CType} {ce : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env ce r) : REv dm ctx env (.addrOf ce) (.pointer q t) r := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨p, rfl, hp⟩ := hN (f - 1) (by omega) m hm v hv
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  refine ⟨trivial, ?_⟩
  rw [evalRv]
  simp [bind, StateT.bind, hp, Except.bind, pure, StateT.pure, Except.pure, toVal, SV.toPtr]

theorem REv.decay {q : Quals} {t : CType} {ce : Expr} {r : Mem → Except UB SV}
    (h : LEv dm ctx env ce r) : REv dm ctx env (.decay ce) (.pointer q t) r := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨p, rfl, hp⟩ := hN (f - 1) (by omega) m hm v hv
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  refine ⟨trivial, ?_⟩
  rw [evalRv]
  simp [bind, StateT.bind, hp, Except.bind, pure, StateT.pure, Except.pure, toVal, SV.toPtr]

theorem LEv.deref {q : Quals} {t : CType} {ce : Expr} {r : Mem → Except UB SV}
    (h : REv dm ctx env ce (.pointer q t) r) : LEv dm ctx env (.deref ce) r := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨hf', hp⟩ := hN (f - 1) (by omega) m hm v hv
  obtain ⟨p, rfl⟩ := hf'.ptr
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  refine ⟨p, rfl, ?_⟩
  rw [evalLv]
  simp [bind, StateT.bind, hp, Except.bind, toVal, SV.toPtr, act, Interp.asPtr, pure,
    StateT.pure, Except.pure]

theorem LEv.member {ce : Expr} {r : Mem → Except UB SV} {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} (hc : ctx.dm = dm) (hm : memberOffset? ctx.tenv k tag f = some (o, t))
    (h : LEv dm ctx env ce r) :
    LEv dm ctx env (.member ce k tag f) (fun m => (r m).bind fun v =>
      .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm' v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  cases hv
  obtain ⟨p, rfl, hp⟩ := hN (f - 1) (by omega) m hm' w hw
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  refine ⟨_, rfl, ?_⟩
  rw [evalLv]
  simp [bind, StateT.bind, hp, Except.bind, SV.toPtr, act, Interp.memberPtr, hm, hc, pure,
    StateT.pure, Except.pure]

theorem SV.convTo_num {k : IntKind} (hk : k.isChar = false) (v : SV) :
    v.convTo dm k = v.num.bind fun w => .ok (.int (dm.convert k w.toInt)) := by
  unfold SV.convTo
  rw [hk]
  cases v with
  | byte x t => cases t <;> rfl
  | _ => rfl

@[simp] theorem SV.convTo_int (k : IntKind) (x : Int) :
    (SV.int x).convTo dm k = .ok (.int (dm.convert k x)) := by
  unfold SV.convTo; split <;> rfl

theorem SV.convTo_ofNum {k : IntKind} (hk : k.isChar = false) {v : SV} {x : Int} (h : v.num = .ok (.int x)) :
    v.convTo dm k = .ok (.int (dm.convert k x)) := by
  rw [SV.convTo_num hk, h]; rfl

theorem castVal_sv (hs : Sane dm) (hc : ctx.dm = dm) {ka k : IntKind} {v w : SV} (h : Fits dm (.int ka) v)
    (hw : v.convTo dm k = .ok w) (m : Mem) :
    Fits dm (.int k) w ∧ castVal ctx (.int k) (toVal (.int ka) v) m = .ok (toVal (.int k) w, m) := by
  by_cases hk : k.isChar = true
  · unfold SV.convTo at hw
    rw [ite_eq_left hk] at hw
    cases hw
    cases v with
    | int x => exact ⟨dm.convert_inRange _ _ (hs.width _), by cases k <;> first | (cases hk; done) | (cases hc; rfl)⟩
    | byte x t =>
      refine ⟨⟨hk, dm.convert_inRange _ _ (hs.width _)⟩, ?_⟩
      show castVal ctx (.int k) (.byte ka x t) m = _
      rw [Compiler.Kit.castVal_int_byte, ite_eq_left hk, hc]; rfl
    | _ => cases h
  · rw [SV.convTo_num (by simpa using hk)] at hw
    obtain ⟨w0, h1, h2⟩ := bind_ok.1 hw
    cases h2
    obtain ⟨x, rfl, -, -, h3, -⟩ := h.num h1
    exact ⟨dm.convert_inRange _ _ (hs.width _), by
      rw [Compiler.Kit.castVal_num (by simpa using hk) h3, hc]; rfl⟩

theorem REv.cast (hs : Sane dm) (hc : ctx.dm = dm) {ce : Expr} {ka k : IntKind}
    {r : Mem → Except UB SV} (h : REv dm ctx env ce (.int ka) r) (src : CType) :
    REv dm ctx env (.cast src (.int k) ce) (.int k) (fun m => (r m).bind fun v => v.convTo dm k) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨hfw, hp⟩ := hN (f - 1) (by omega) m hm w hw
  obtain ⟨h1, h2⟩ := castVal_sv (ctx := ctx) hs hc hfw hv m
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  refine ⟨h1, ?_⟩
  rw [evalRv]
  simp only [bind, StateT.bind, hp, Except.bind, act, h2]

/-- A value that has the type already is not changed by the conversion. -/
theorem Fits.convTo (hs : Sane dm) {k : IntKind} {v w : SV} (h : Fits dm (.int k) v) (hw : v.convTo dm k = .ok w) :
    w = v := by
  unfold SV.convTo at hw
  cases v with
  | int x =>
    have hx : dm.convert k x = x := dm.convert_of_inRange _ _ (hs.width _) h
    split at hw <;> cases hw <;> simp only [SV.conv, SV.toInt, hx]
  | byte x t =>
    rw [ite_eq_left h.1] at hw
    cases hw
    simp only [SV.conv, dm.convert_of_inRange _ _ (hs.width _) h.2]
  | _ => cases h

/-- An integer expression converted to kind `k` (`toKind`, §6.3.1.3). -/
theorem REv.toKindC (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except UB SV} (ht : v.t = .int ka) (h : REv dm ctx env v.e (.int ka) r) :
    REv dm ctx env (Elab.toKind k v) (.int k) (fun m => (r m).bind fun w => w.convTo dm k) := by
  unfold Elab.toKind
  split
  · rename_i he
    rw [ht] at he
    have e : ka = k := by simpa using he
    subst e
    obtain ⟨N, hN⟩ := h
    refine ⟨N, fun f hf m hm v hv => ?_⟩
    obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
    obtain ⟨hfw, hp⟩ := hN f hf m hm w hw
    rw [hfw.convTo hs hv]
    exact ⟨hfw, hp⟩
  · exact h.cast hs hc _

/-- An integer expression converted to a kind `k` that is no character type:
an operand after the usual arithmetic conversions (§6.3.1.8). -/
theorem REv.toKind (hs : Sane dm) (hc : ctx.dm = dm) {v : EV} {ka k : IntKind}
    {r : Mem → Except UB SV} (ht : v.t = .int ka) (h : REv dm ctx env v.e (.int ka) r)
    (hk : k.isChar = false := by nchar) :
    REv dm ctx env (Elab.toKind k v) (.int k)
      (fun m => (numR r m).bind fun w => .ok (.int (dm.convert k w.toInt))) :=
  (h.toKindC hs hc ht).mono fun m _ v hv => by
    obtain ⟨w, hw, h2⟩ := bind_ok.1 hv
    obtain ⟨u, hu, hw⟩ := bind_ok.1 hw
    simp only [hu, Except.bind, SV.convTo_num hk, hw, h2]

theorem REv.neg (hs : Sane dm) (hc : ctx.dm = dm) {ce : Expr} {k : IntKind}
    {r : Mem → Except UB SV} (h : REv dm ctx env ce (.int k) r) (hk : k.isChar = false := by nchar) :
    REv dm ctx env (.unop .neg k ce) (.int k)
      (fun m => (r m).bind fun w => (dm.neg k w.toInt).map .int) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨hfw, hp⟩ := hN (f - 1) (by omega) m hm w hw
  obtain ⟨x, rfl, -⟩ := hfw.int hk
  cases hy : dm.neg k x with
  | error u => simp [SV.toInt, hy, Except.map] at hv
  | ok y =>
    simp only [SV.toInt, hy, Except.map, Except.ok.injEq] at hv
    subst hv
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp
    refine ⟨dm.neg_inRange _ _ _ (hs.width _) hy, ?_⟩
    rw [evalRv]
    ev_simp [hp, toVal, SV.toInt, Interp.unopVal, Interp.asIntOf, hc, hy]

theorem REv.bnot (hs : Sane dm) (hc : ctx.dm = dm) {ce : Expr} {k : IntKind}
    {r : Mem → Except UB SV} (h : REv dm ctx env ce (.int k) r) (hk : k.isChar = false := by nchar) :
    REv dm ctx env (.unop .bnot k ce) (.int k)
      (fun m => (r m).bind fun w => .ok (.int (dm.bnot k w.toInt))) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  cases hv
  obtain ⟨hfw, hp⟩ := hN (f - 1) (by omega) m hm w hw
  obtain ⟨x, rfl, -⟩ := hfw.int hk
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  refine ⟨dm.bnot_inRange _ _ (hs.width _), ?_⟩
  rw [evalRv]
  ev_simp [hp, toVal, SV.toInt, Interp.unopVal, Interp.asIntOf, hc]

theorem REv.lnot (hs : Sane dm) {ce : Expr} {k : IntKind}
    {r : Mem → Except UB SV} (h : REv dm ctx env ce (.int k) r) :
    REv dm ctx env (.lnot ce) (.int .int)
      (fun m => (numR r m).bind fun w => .ok (.int (bit (w.toInt == 0)))) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨u, hu, hw⟩ := bind_ok.1 hw
  cases hv
  obtain ⟨hfw, hp⟩ := hN (f - 1) (by omega) m hm u hu
  obtain ⟨x, rfl, -, -, hx, -⟩ := hfw.num hw
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp
  refine ⟨inRange_bit hs _, ?_⟩
  rw [evalRv]
  by_cases h0 : x = 0 <;>
    ev_simp [hp, Interp.lnotVal, Compiler.Kit.truth_num hx, intVal, bit, h0, toVal_int, SV.toInt_int]

theorem REv.binop (hs : Sane dm) (hc : ctx.dm = dm) {op : DataModel.ArithOp} {k k2 : IntKind}
    {e1 e2 : Expr} {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 (.int k) r1) (h2 : REv dm ctx env e2 (.int k2) r2)
    (hk : op.isShift = false → k2 = k) (hk1 : k.isChar = false := by nchar) (hk2 : k2.isChar = false := by nchar) :
    REv dm ctx env (.binop op k e1 e2) (.int k)
      (fun m => (r1 m).bind fun v1 => (r2 m).bind fun v2 =>
        (dm.arith op k v1.toInt v2.toInt).map .int) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w1, hw1, hv⟩ := bind_ok.1 hv
  obtain ⟨w2, hw2, hv⟩ := bind_ok.1 hv
  obtain ⟨hf1, hp1⟩ := hN1 (f - 1) (by omega) m hm w1 hw1
  obtain ⟨hf2, hp2⟩ := hN2 (f - 1) (by omega) m hm w2 hw2
  obtain ⟨x, rfl, hx⟩ := hf1.int hk1
  obtain ⟨y, rfl, hy⟩ := hf2.int hk2
  cases hz : dm.arith op k x y with
  | error u => simp [SV.toInt, hz, Except.map] at hv
  | ok z =>
    simp only [SV.toInt, hz, Except.map, Except.ok.injEq] at hv
    subst hv
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp1 hp2
    refine ⟨dm.arith_inRange' _ _ _ _ _ (hs.width _) hx
      (fun e => by have := hk e; subst this; exact hy) hz, ?_⟩
    rw [evalRv]
    cases hsh : op.isShift
    · have := hk hsh
      subst this
      ev_simp [hp1, hp2, toVal, SV.toInt, Interp.binopVal, Interp.asIntOf, Interp.asInt, hc, hsh, hz]
    · ev_simp [hp1, hp2, toVal, SV.toInt, Interp.binopVal, Interp.asIntOf, Interp.asInt, hc, hsh, hz]

theorem REv.cmp (hs : Sane dm) {op : DataModel.CmpOp} {k : IntKind} {e1 e2 : Expr}
    {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 (.int k) r1) (h2 : REv dm ctx env e2 (.int k) r2)
    (hk : k.isChar = false := by nchar) :
    REv dm ctx env (.cmp op k e1 e2) (.int .int)
      (fun m => (r1 m).bind fun v1 => (r2 m).bind fun v2 =>
        .ok (.int (DataModel.cmp op v1.toInt v2.toInt))) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w1, hw1, hv⟩ := bind_ok.1 hv
  obtain ⟨w2, hw2, hv⟩ := bind_ok.1 hv
  cases hv
  obtain ⟨hf1, hp1⟩ := hN1 (f - 1) (by omega) m hm w1 hw1
  obtain ⟨hf2, hp2⟩ := hN2 (f - 1) (by omega) m hm w2 hw2
  obtain ⟨x, rfl, -⟩ := hf1.int hk
  obtain ⟨y, rfl, -⟩ := hf2.int hk
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp1 hp2
  refine ⟨inRange_cmp hs _ _ _, ?_⟩
  rw [evalRv]
  ev_simp [hp1, hp2, toVal, SV.toInt, Interp.cmpVal, Interp.asIntOf]

theorem REv.logAnd (hs : Sane dm) {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 (.int k1) r1) (h2 : REv dm ctx env e2 (.int k2) r2) :
    REv dm ctx env (.logAnd e1 e2) (.int .int)
      (fun m => (numR r1 m).bind fun v1 =>
        if v1.toInt == 0 then .ok (.int 0)
        else (numR r2 m).bind fun v2 => .ok (.int (bit (v2.toInt != 0)))) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w1, hw1, hv⟩ := bind_ok.1 hv
  obtain ⟨u1, hu1, hw1⟩ := bind_ok.1 hw1
  obtain ⟨hf1, hp1⟩ := hN1 (f - 1) (by omega) m hm u1 hu1
  obtain ⟨x, rfl, -, -, hx1, -⟩ := hf1.num hw1
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp1
  rw [evalRv]
  by_cases hx : x = 0
  · subst hx
    simp only [SV.toInt, beq_self_eq_true, ite_true, Except.ok.injEq] at hv
    subst hv
    refine ⟨inRange_zero hs _, ?_⟩
    ev_simp [hp1, toVal_int, SV.toInt_int, Compiler.Kit.truth_num hx1, intVal]
  · simp only [SV.toInt, hx, beq_iff_eq, ite_false] at hv
    obtain ⟨w2, hw2, hv⟩ := bind_ok.1 hv
    cases hv
    obtain ⟨u2, hu2, hw2⟩ := bind_ok.1 hw2
    obtain ⟨hf2, hp2⟩ := hN2 f (by omega) m hm u2 hu2
    obtain ⟨y, rfl, -, -, hy2, -⟩ := hf2.num hw2
    refine ⟨inRange_bit hs _, ?_⟩
    ev_simp [hp1, hp2, toVal_int, SV.toInt_int, Compiler.Kit.truth_num hx1, Compiler.Kit.truth_num hy2, Interp.truthVal, intVal, bit, hx]

theorem REv.logOr (hs : Sane dm) {k1 k2 : IntKind} {e1 e2 : Expr} {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 (.int k1) r1) (h2 : REv dm ctx env e2 (.int k2) r2) :
    REv dm ctx env (.logOr e1 e2) (.int .int)
      (fun m => (numR r1 m).bind fun v1 =>
        if v1.toInt == 0 then (numR r2 m).bind fun v2 => .ok (.int (bit (v2.toInt != 0)))
        else .ok (.int 1)) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w1, hw1, hv⟩ := bind_ok.1 hv
  obtain ⟨u1, hu1, hw1⟩ := bind_ok.1 hw1
  obtain ⟨hf1, hp1⟩ := hN1 (f - 1) (by omega) m hm u1 hu1
  obtain ⟨x, rfl, -, -, hx1, -⟩ := hf1.num hw1
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp1
  rw [evalRv]
  by_cases hx : x = 0
  · subst hx
    simp only [SV.toInt, beq_self_eq_true, ite_true] at hv
    obtain ⟨w2, hw2, hv⟩ := bind_ok.1 hv
    cases hv
    obtain ⟨u2, hu2, hw2⟩ := bind_ok.1 hw2
    obtain ⟨hf2, hp2⟩ := hN2 f (by omega) m hm u2 hu2
    obtain ⟨y, rfl, -, -, hy2, -⟩ := hf2.num hw2
    refine ⟨inRange_bit hs _, ?_⟩
    ev_simp [hp1, hp2, toVal_int, SV.toInt_int, Compiler.Kit.truth_num hx1, Compiler.Kit.truth_num hy2, Interp.truthVal, intVal, bit]
  · simp only [SV.toInt, hx, beq_iff_eq, ite_false, Except.ok.injEq] at hv
    subst hv
    refine ⟨show dm.inRange .int 1 by simpa [bit] using inRange_bit hs true, ?_⟩
    ev_simp [hp1, toVal_int, SV.toInt_int, Compiler.Kit.truth_num hx1, intVal, hx]

theorem REv.cond {kc k : IntKind} {c e1 e2 : Expr} {rc r1 r2 : Mem → Except UB SV}
    (hc : REv dm ctx env c (.int kc) rc) (h1 : REv dm ctx env e1 (.int k) r1)
    (h2 : REv dm ctx env e2 (.int k) r2) :
    REv dm ctx env (.cond c e1 e2) (.int k)
      (fun m => (numR rc m).bind fun w => if w.toInt != 0 then r1 m else r2 m) := by
  obtain ⟨Nc, hNc⟩ := hc
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max Nc (max N1 N2) + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨u, hu, hw⟩ := bind_ok.1 hw
  obtain ⟨hfc, hpc⟩ := hNc (f - 1) (by omega) m hm u hu
  obtain ⟨x, rfl, -, -, hxc, -⟩ := hfc.num hw
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hpc
  rw [evalRv]
  by_cases hx : x = 0
  · subst hx
    simp only [SV.toInt, bne_self_eq_false, Bool.false_eq_true, ite_false] at hv
    obtain ⟨hf2, hp2⟩ := hN2 f (by omega) m hm v hv
    exact ⟨hf2, by ev_simp [hpc, hp2, Compiler.Kit.truth_num hxc]⟩
  · simp only [SV.toInt, bne_iff_ne, ne_eq, hx, not_false_eq_true, ite_true] at hv
    obtain ⟨hf1, hp1⟩ := hN1 f (by omega) m hm v hv
    exact ⟨hf1, by ev_simp [hpc, hp1, Compiler.Kit.truth_num hxc, hx]⟩

theorem REv.comma {t1 t2 : CType} {e1 e2 : Expr} {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 t1 r1) (h2 : REv dm ctx env e2 t2 r2) :
    REv dm ctx env (.comma e1 e2) t2 (fun m => (r1 m).bind fun _ => r2 m) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w, hw, hv⟩ := bind_ok.1 hv
  obtain ⟨-, hp1⟩ := hN1 (f - 1) (by omega) m hm w hw
  obtain ⟨hf2, hp2⟩ := hN2 (f - 1) (by omega) m hm v hv
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp1 hp2
  refine ⟨hf2, ?_⟩
  rw [evalRv]
  ev_simp [hp1, hp2]

theorem REv.ptrAdd (hc : ctx.dm = dm) {q : Quals} {t : CType} {k : IntKind} {a : Nat}
    (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a)) {e1 e2 : Expr}
    {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 (.pointer q t) r1) (h2 : REv dm ctx env e2 (.int k) r2) :
    REv dm ctx env (.ptrAdd t e1 e2) (.pointer q t)
      (fun m => (r1 m).bind fun v1 => (numR r2 m).bind fun v2 => padd dm σ m t v1.toPtr v2.toInt) := by
  subst hc
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w1, hw1, hv⟩ := bind_ok.1 hv
  obtain ⟨w2, hw2, hv⟩ := bind_ok.1 hv
  obtain ⟨hf1, hp1⟩ := hN1 (f - 1) (by omega) m hm w1 hw1
  obtain ⟨u2, hu2, hw2⟩ := bind_ok.1 hw2
  obtain ⟨hf2, hp2⟩ := hN2 (f - 1) (by omega) m hm u2 hu2
  obtain ⟨p, rfl⟩ := hf1.ptr
  obtain ⟨x, rfl, -, -, hx2, -⟩ := hf2.num hw2
  unfold padd at hv
  cases hq : m.move (8 * ctx.dm.sizeofPointer) p x (szOf ctx.dm σ.tags t) with
  | error u => simp [SV.toInt, SV.toPtr, hq, Functor.map, Except.map] at hv
  | ok p' =>
    simp only [SV.toInt, SV.toPtr, hq, Functor.map, Except.map, Except.ok.injEq] at hv
    subst hv
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp1 hp2
    refine ⟨trivial, ?_⟩
    rw [evalRv]
    ev_simp [hp1, hp2, toVal_ptr, SV.toInt_int, SV.toPtr, Interp.ptrAddVal, Interp.asPtr, Compiler.Kit.asInt_num hx2,
      Interp.sizeAlignOf, hsz, hq]

theorem REv.ptrCmp (hs : Sane dm) {op : DataModel.CmpOp} {q q' : Quals} {t t' : CType}
    {e1 e2 : Expr} {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 (.pointer q t) r1) (h2 : REv dm ctx env e2 (.pointer q' t') r2) :
    REv dm ctx env (.ptrCmp op e1 e2) (.int .int)
      (fun m => (r1 m).bind fun v1 => (r2 m).bind fun v2 => pcmp m op v1.toPtr v2.toPtr) := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
  obtain ⟨w1, hw1, hv⟩ := bind_ok.1 hv
  obtain ⟨w2, hw2, hv⟩ := bind_ok.1 hv
  obtain ⟨hf1, hp1⟩ := hN1 (f - 1) (by omega) m hm w1 hw1
  obtain ⟨hf2, hp2⟩ := hN2 (f - 1) (by omega) m hm w2 hw2
  obtain ⟨p, rfl⟩ := hf1.ptr
  obtain ⟨p2, rfl⟩ := hf2.ptr
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp1 hp2
  rw [evalRv]
  unfold pcmp at hv
  simp only [SV.toPtr] at hv
  cases op
  case eq | ne =>
    cases he : m.ptrEq p p2 with
    | error u => simp [he, Functor.map, Except.map] at hv
    | ok b =>
      simp only [he, Functor.map, Except.map, Except.ok.injEq] at hv
      subst hv
      refine ⟨inRange_bit hs _, ?_⟩
      ev_simp [hp1, hp2, toVal, SV.toInt, SV.toPtr, Interp.ptrCmpVal, Interp.asPtr, he, intVal, bit]
  all_goals
    cases he : m.order p p2 with
    | error u => simp [he, Functor.map, Except.map] at hv
    | ok ab =>
      simp only [he, Functor.map, Except.map, Except.ok.injEq] at hv
      subst hv
      refine ⟨inRange_cmp hs _ _ _, ?_⟩
      ev_simp [hp1, hp2, toVal, SV.toInt, SV.toPtr, Interp.ptrCmpVal, Interp.asPtr, he]

/-- `pdiff` gives a value of `ptrdiff_t`. -/
theorem pdiff_ok {m : Mem} {t : CType} {p q : Pointer} {v : SV} (h : pdiff dm σ m t p q = .ok v) :
    ∃ d, v = .int d ∧ dm.inRange (pdKind dm) ((p.addr : Int) - q.addr) ∧
      dm.inRange (pdKind dm) (szOf dm σ.tags t) ∧ m.dist p q (szOf dm σ.tags t) = .ok d ∧
      dm.inRange (pdKind dm) d := by
  unfold pdiff at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  rename_i hr
  simp only [Decidable.not_not] at hr
  cases hd : m.dist p q (szOf dm σ.tags t) with
  | error u => simp [hd] at h
  | ok d =>
    simp only [hd] at h
    split at h
    · cases h; exact ⟨d, rfl, hr.1, hr.2, rfl, ‹_›⟩
    · cases h

theorem REv.ptrDiff (hs : PSane dm) (hc : ctx.dm = dm) {q q' : Quals} {t t' : CType} {a : Nat}
    (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a)) {e1 e2 : Expr}
    {r1 r2 : Mem → Except UB SV}
    (h1 : REv dm ctx env e1 (.pointer q t) r1) (h2 : REv dm ctx env e2 (.pointer q' t') r2) :
    REv dm ctx env (Elab.toKind (pdKind dm) { e := .ptrDiff t e1 e2, t := .int .long })
      (.int (pdKind dm))
      (fun m => (r1 m).bind fun v1 => (r2 m).bind fun v2 => pdiff dm σ m t v1.toPtr v2.toPtr) := by
  have hd : REv dm ctx env (.ptrDiff t e1 e2) (.int .long)
      (fun m => (r1 m).bind fun v1 => (r2 m).bind fun v2 => pdiff dm σ m t v1.toPtr v2.toPtr) := by
    obtain ⟨N1, hN1⟩ := h1
    obtain ⟨N2, hN2⟩ := h2
    refine ⟨max N1 N2 + 1, fun f hf m hm v hv => ?_⟩
    obtain ⟨w1, hw1, hv⟩ := bind_ok.1 hv
    obtain ⟨w2, hw2, hv⟩ := bind_ok.1 hv
    obtain ⟨hf1, hp1⟩ := hN1 (f - 1) (by omega) m hm w1 hw1
    obtain ⟨hf2, hp2⟩ := hN2 (f - 1) (by omega) m hm w2 hw2
    obtain ⟨p, rfl⟩ := hf1.ptr
    obtain ⟨p2, rfl⟩ := hf2.ptr
    obtain ⟨d, rfl, hb, hs', hq, hd⟩ := pdiff_ok hv
    simp only [SV.toPtr] at hb hq
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hp1 hp2
    refine ⟨hs.long _ hd, ?_⟩
    rw [evalRv]
    have hb' := hs.long _ hb
    have hs'' := hs.long _ hs'
    have hd' := hs.long _ hd
    have hsz' : sizeAlign dm ctx.tenv t = some (szOf dm σ.tags t, a) := hc ▸ hsz
    ev_simp [hp1, hp2, toVal, SV.toInt, SV.toPtr, Interp.ptrDiffVal, Interp.asPtr,
      Interp.sizeAlignOf, hsz', hq, hc, hb', hs'', hd']
  refine (REv.toKind (v := { e := .ptrDiff t e1 e2, t := .int .long }) hs.sane hc rfl hd (pdKind_notChar dm)).mono fun m _ v hv => ?_
  obtain ⟨w1, hw1, hv'⟩ := bind_ok.1 hv
  obtain ⟨w2, hw2, hv'⟩ := bind_ok.1 hv'
  obtain ⟨d, rfl, -, -, -, hd⟩ := pdiff_ok hv'
  have hn : numR (fun m => (r1 m).bind fun v1 => (r2 m).bind fun v2 => pdiff dm σ m t v1.toPtr v2.toPtr) m =
      .ok (.int d) := by
    unfold numR
    simp only [hw1, hw2, Except.bind, hv']
    rfl
  show (numR _ m).bind _ = _
  rw [hn]
  simp only [Except.bind, SV.toInt,
    dm.convert_of_inRange _ _ (hs.sane.width _) hd]

/-- `p - n` as the core program has it: `p + (-n)`, with `-n` in
`ptrdiff_t` (`ptrPlus`). Where `p - n` stays in the object of a small
memory, `n` and `-n` are values of `ptrdiff_t`, and that is `p - n`. -/
theorem REv.ptrSub (hs : PSane dm) (hc : ctx.dm = dm) {q : Quals} {t : CType} {k : IntKind}
    {a : Nat} (hsz : sizeAlign ctx.dm ctx.tenv t = some (szOf dm σ.tags t, a)) (hpos : 0 < szOf dm σ.tags t)
    {e1 : Expr} {v2 : EV} {r1 r2 : Mem → Except UB SV} (ht : v2.t = .int k)
    (h1 : REv dm ctx env e1 (.pointer q t) r1) (h2 : REv dm ctx env v2.e (.int k) r2) :
    REv dm ctx env (.ptrAdd t e1 (.unop .neg (pdKind dm) (Elab.toKind (pdKind dm) v2)))
      (.pointer q t)
      (fun m => (r1 m).bind fun v1 => (numR r2 m).bind fun w => padd dm σ m t v1.toPtr (-w.toInt)) := by
  refine (REv.ptrAdd hc hsz h1 (REv.neg hs.sane hc (REv.toKind hs.sane hc ht h2 (pdKind_notChar dm)) (pdKind_notChar dm))).mono
    fun m hm v hv => ?_
  obtain ⟨w1, hw1, hv'⟩ := bind_ok.1 hv
  obtain ⟨w2, hw2, hv'⟩ := bind_ok.1 hv'
  have hpa := hv'
  unfold padd at hpa
  cases hq : m.move (8 * dm.sizeofPointer) w1.toPtr (-w2.toInt) (szOf dm σ.tags t) with
  | error u => simp [hq, Functor.map, Except.map] at hpa
  | ok p' =>
    obtain ⟨b1, b2⟩ := move_bound hs hm hpos hq
    have hsg := hs.signed
    have hw := hs.sane.width (pdKind dm)
    have hpow : (1 : Int) ≤ 2 ^ (dm.width (pdKind dm) - 1) := Int.pow_pos (by decide)
    have hr : dm.inRange (pdKind dm) w2.toInt := by
      unfold DataModel.inRange DataModel.minValue DataModel.maxValue
      unfold DataModel.maxValue at b1 b2
      simp only [hsg, ite_true] at b1 b2 ⊢
      omega
    have hr' : dm.inRange (pdKind dm) (-w2.toInt) := by
      unfold DataModel.inRange DataModel.minValue DataModel.maxValue
      unfold DataModel.maxValue at b1 b2
      simp only [hsg, ite_true] at b1 b2 ⊢
      omega
    have hn : dm.neg (pdKind dm) w2.toInt = .ok (-w2.toInt) := by
      simp [DataModel.neg, DataModel.wrapOrOverflow, hsg, hr']
    have hx : numR (fun m => ((numR r2 m).bind fun w => (.ok (.int (dm.convert (pdKind dm) w.toInt)) : Except UB SV)).bind
        fun w => (dm.neg (pdKind dm) w.toInt).map .int) m = .ok (.int (-w2.toInt)) := by
      show (((numR r2 m).bind _).bind _).bind SV.num = _
      rw [hw2]
      simp only [Except.bind, dm.convert_of_inRange _ _ hw hr, SV.toInt_int, hn, Except.map]
      rfl
    show (r1 m).bind (fun v1 => (numR _ m).bind _) = _
    rw [hw1]
    show (numR _ m).bind _ = _
    rw [hx]
    exact hv'

/-! ## The elaborator -/

theorem mbind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- The classification of an expression of the fragment names object
types of the fragment, and no lvalue is volatile (`pty`). -/
def Cl.WF (E : TypeEnv) : Cl → Prop
  | .lv t q => objTy E t = true ∧ q.volatile = false
  | .rv t => objTy E t = true

theorem Cl.WF.vt {E : TypeEnv} {c : Cl} (h : c.WF E) : objTy E c.vt = true := by
  cases c with
  | lv t q =>
    replace h := h.1
    cases t with
    | array u n =>
      simp only [objTy, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      simp [Cl.vt, objTy, h.2]
    | _ => exact h
  | rv t => exact h

/-- `Cl.WF` for the expressions that may designate a flexible array member too, an
array of unknown size (`flexTy`, §6.7.2.1p18), and a volatile object that the fragment may
access (`volTy`, §6.7.3p7). -/
def Cl.WFx (E : TypeEnv) : Cl → Prop
  | .lv t q => (flexTy E t || objTy E t) = true ∧ volTy t q = true
  | .rv t => objTy E t = true

theorem Cl.WF.x {E : TypeEnv} : ∀ {c : Cl}, c.WF E → c.WFx E
  | .lv _ _, h => ⟨by rw [h.1, Bool.or_true], volTy_none h.2⟩
  | .rv _, h => h

/-- An lvalue whose type is not that of an array of unknown size has an object type. -/
theorem Cl.WFx.obj {E : TypeEnv} {t : CType} {q : Qual} (h : (Cl.lv t q).WFx E) (hf : flexTy E t = false) :
    objTy E t = true := by
  have := h.1
  rwa [hf, Bool.false_or] at this

/-- An lvalue of an object type that the fragment may access. -/
theorem Cl.WFx.of {E : TypeEnv} {t : CType} {q : Qual} (h : (objTy E t && volTy t q) = true) : (Cl.lv t q).WFx E := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨by rw [h1, Bool.or_true], h2⟩

theorem Cl.WFx.vt {E : TypeEnv} {c : Cl} (h : c.WFx E) : objTy E c.vt = true := by
  cases c with
  | lv t q =>
    replace h := h.1
    cases t with
    | array u n =>
      have hu : objTy E u = true := by
        cases n with
        | zero => simpa [flexTy, objTy] using h
        | succ n => simpa [flexTy, objTy] using h
      simp [Cl.vt, objTy, hu]
    | _ => exact h
  | rv t => exact h

theorem pty_wf : ∀ (e : Ast.Expr) {c : Cl}, pty dm σ e = some c → c.WF σ.tags
  | .const (.int v k), c, h | .const (.char v k), c, h => by
    simp only [pty] at h
    split at h
    · cases h; rfl
    · cases h
  | .ident x, c, h => by
    simp only [pty] at h
    split at h
    · cases h
    split at h
    · split at h
      · rename_i ho
        cases h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
        exact ⟨ho.1, ho.2⟩
      · cases h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  | .paren e, c, h => pty_wf e h
  | .unary op e, c, h => by
    simp only [pty] at h
    split at h
    · rename_i ce he
      split at h
      · split at h
        · rename_i t q
          cases h
          have := pty_wf e he
          simp only [Cl.WF] at this
          simp [Cl.WF, objTy, this.1]
        · cases h
      · split at h
        · split at h
          · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
            obtain ⟨ho, rfl⟩ := h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
            exact ⟨ho.1, ho.2⟩
          · cases h
        · split at h
          · split at h
            · cases h; rfl
            · split at h
              · cases h; rfl
              · cases h
          · cases h
    · cases h
  | .index a i, c, h => by
    simp only [pty] at h
    split at h
    · split at h
      · split at h
        · rename_i ho
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
          exact ⟨ho.1, ho.2⟩
        · cases h
      · split at h
        · rename_i ho
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
          exact ⟨ho.1, ho.2⟩
        · cases h
      · cases h
    · cases h
  | .binary op a b, c, h => by
    simp only [pty] at h
    split at h
    · rename_i ca cb ha hb
      have wa := (pty_wf a ha).vt
      have wb := (pty_wf b hb).vt
      split at h
      · split at h <;> cases h <;> rfl
      · rename_i q t h1 h2
        split at h
        · split at h
          · cases h; rw [h1] at wa; exact wa
          · cases h
        · cases h
      · rename_i q t h1 h2
        split at h
        · split at h
          · cases h; rw [h2] at wb; exact wb
          · cases h
        · cases h
      · split at h
        · cases h
        · split at h
          · split at h
            · cases h; rfl
            · cases h
          · split at h
            · cases h; rfl
            · cases h
      · cases h
    · cases h
  | .cond c a b, c', h => by
    simp only [pty] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  | .comma a b, c, h => by
    simp only [pty] at h
    split at h
    · rename_i ca cb ha hb
      cases h
      exact (pty_wf b hb).vt
    · cases h
  | .member e arrow f, c, h => by
    simp only [pty] at h
    split at h
    · split at h
      · split at h
        · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
          obtain ⟨ho, rfl⟩ := h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho
          exact ⟨ho.1, ho.2⟩
        · cases h
      · cases h
    · cases h
  | .string _, _, h | .generic .., _, h | .call .., _, h
  | .postfix .., _, h | .trailing .., _, h | .compound .., _, h | .prefix .., _, h | .sizeofE _, _, h
  | .sizeofT _, _, h | .alignofT _, _, h | .cast .., _, h | .assign .., _, h
  | .const (.kw _), _, h | .const (.ident _), _, h | .const (.float _), _, h
  | .const (.str ..), _, h | .const (.punct _), _, h => by simp [pty] at h

/-- An lvalue of the fragment without side effects is not volatile
(§5.1.2.3p2). -/
theorem pty_vol : ∀ (e : Ast.Expr) {t : CType} {q : Qual}, pty dm σ e = some (.lv t q) → q.volatile = false
  | .const (.int v k), _, _, h | .const (.char v k), _, _, h => by
    simp only [pty] at h; split at h <;> cases h
  | .ident x, t, q, h => by
    simp only [pty] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (rename_i ho; cases h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho; exact ho.2)
  | .paren e, t, q, h => pty_vol e h
  | .unary op e, t, q, h => by
    simp only [pty] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (rename_i ho; cases h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho; exact ho.2)
  | .index a i, t, q, h => by
    simp only [pty] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (rename_i ho; cases h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho; exact ho.2)
  | .binary op a b, t, q, h => by
    simp only [pty] at h
    repeat' split at h
    all_goals cases h
  | .cond c a b, t, q, h => by
    simp only [pty] at h
    repeat' split at h
    all_goals cases h
  | .comma a b, t, q, h => by
    simp only [pty] at h
    repeat' split at h
    all_goals cases h
  | .member e arrow f, t, q, h => by
    simp only [pty] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (rename_i ho; cases h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at ho; exact ho.2)
  | .string _, _, _, h | .generic .., _, _, h | .call .., _, _, h
  | .postfix .., _, _, h | .trailing .., _, _, h | .compound .., _, _, h | .prefix .., _, _, h | .sizeofE _, _, _, h
  | .sizeofT _, _, _, h | .alignofT _, _, _, h | .cast .., _, _, h | .assign .., _, _, h
  | .const (.kw _), _, _, h | .const (.ident _), _, _, h | .const (.float _), _, _, h
  | .const (.str ..), _, _, h | .const (.punct _), _, _, h => by simp [pty] at h

/-- What the elaborator has of the program (translation phase 8,
§5.1.1.2): the objects and functions declared and defined, the
identifiers with linkage (§6.2.2), the structure and union types, the
translation unit, and the core tags the structure and union types take
(§6.7.2.3p5). -/
def progOf (s : Elab.St) :
    Array GlobalObj × Array FunSig × Array FunDef × Array Nat × List (String × Ident × Bool) ×
      Array CompositeDef × Nat × Bool × (List String × List (String × Nat)) × Nat ×
      List ((CompositeKind × String) × List BitField) :=
  (s.objs, s.funSigs, s.funs, s.funUnits, s.links, s.composites, s.unit, s.multi,
    (s.coreTags, s.tagNext), s.tagCount, s.bitFields)

theorem PEnv.tds_of_ids {σ σ' : PEnv} (h : σ'.ids = σ.ids) : σ'.tds = σ.tds := by
  funext x; simp only [PEnv.tds, h]

/-- The types the declarators of the fragment give: integer, structure,
union and pointer types, and the floating types `fragFlt`. -/
def baseTy : CType → Bool
  | .int _ | .composite .. | .pointer .. => true
  | .float k => fragFlt k
  | _ => false

/-- The shapes of the types of the specifiers and declarators of the
fragment: those of `baseTy`, an array type, or a function type, which is not qualified (§6.7.3p9). -/
def DeclShape (t : CType) (c : Qual) : Prop :=
  baseTy t = true ∨ (∃ e n, t = .array e n) ∨ (∃ r ps v, t = .function r ps v) ∧ c = {}

/-- The typedef names `td` name the same types in the elaborator's
scopes `ids` (§6.7.8p3), each an arithmetic type, a structure or union, a pointer or an array type (an
object type of the fragment, §6.2.5p1), or a function type without
qualifiers (`DeclShape`). -/
def TdOk (td : String → Option (CType × Qual)) (ids : List (List (String × Binding))) : Prop :=
  ∀ x t c, td x = some (t, c) →
    ids.findSome? (·.lookup x) = some (.typedef { ty := t, const := c.const, volatile := c.volatile }) ∧
      DeclShape t c

/-- Without typedef names, there is nothing to agree on. -/
theorem TdOk.none (ids : List (List (String × Binding))) : TdOk (fun _ => none) ids :=
  fun _ _ _ h => by cases h

/-- What the elaboration of an expression keeps of the elaborator's
state. -/
structure PKeeps (s s' : Elab.St) : Prop where
  ids : s'.ids = s.ids
  dm : s'.dm = s.dm
  blocks : s'.blocks = s.blocks
  guard : s'.guard = s.guard
  tenv : s'.tenv = s.tenv
  flex : s'.flex = s.flex
  memberQuals : s'.memberQuals = s.memberQuals
  /-- The promoted types of the enclosing `switch` statements. -/
  swk : s'.switches.map (·.1) = s.switches.map (·.1)
  /-- The return type of the function. -/
  ret : s'.ret = s.ret
  /-- The core names of the objects of the function, which grow. -/
  used : ∀ c, c ∈ s.used → c ∈ s'.used
  /-- The core names of the objects and functions of the program, which
  grow. -/
  glob : ∀ c, s.isGlobalName c = true → s'.isGlobalName c = true
  /-- The structure, union and enumeration tags in scope. -/
  tags : s'.tags = s.tags
  /-- What the elaborator has of the program. -/
  prog : progOf s' = progOf s

theorem PKeeps.refl (s : Elab.St) : PKeeps s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩

/-- The elaborator's state after the operand of `sizeof`, which is not
evaluated (§6.5.3.4p2): what the operand added to the objects of the
program, the references and the blocks is dropped. -/
theorem PKeeps.restore {s s1 : Elab.St} (h : PKeeps s s1) :
    PKeeps s { s1 with objs := s.objs, refs := s.refs, blocks := s.blocks } := by
  have hp := h.prog
  simp only [progOf, Prod.mk.injEq] at hp
  refine ⟨h.ids, h.dm, rfl, h.guard, h.tenv, h.flex, h.memberQuals, h.swk, h.ret, h.used,
    fun c hc => ?_, h.tags, ?_⟩
  · have := h.glob c hc
    simp only [Elab.St.isGlobalName] at this ⊢
    rw [← hp.1]; exact this
  · simp only [progOf, hp]

theorem PKeeps.trans {s1 s2 s3 : Elab.St} (h1 : PKeeps s1 s2) (h2 : PKeeps s2 s3) : PKeeps s1 s3 :=
  ⟨h2.ids.trans h1.ids, h2.dm.trans h1.dm, h2.blocks.trans h1.blocks, h2.guard.trans h1.guard,
    h2.tenv.trans h1.tenv, h2.flex.trans h1.flex,
    h2.memberQuals.trans h1.memberQuals, h2.swk.trans h1.swk, h2.ret.trans h1.ret,
    fun c h => h2.used c (h1.used c h), fun c h => h2.glob c (h1.glob c h), h2.tags.trans h1.tags,
    h2.prog.trans h1.prog⟩

/-- Values `vs` of the types `ts`, one each. -/
def FitsAll (dm : DataModel) : List CType → List SV → Prop
  | [], [] => True
  | t :: ts, v :: vs => Fits dm t v ∧ FitsAll dm ts vs
  | _, _ => False

/-- The core function at `p`, of the type `fty`, called through any type
compatible with that (`callable`, §6.5.2.2p9), does what
`call` says: on values of the types `ps` of its parameters, in a small
memory, where `call` gives a memory and a value, if any, the core call,
with enough fuel for that run, gives the same memory and a value; where
`call` gives a value, the core gives that value, of the type `r` the
function returns (§6.5.2.2p5, p10, §6.9.1p11). Where `call` gives none
(a function that returns `void` or reaches its `}`, §6.9.1p12), the
core's value is not used. -/
def CallOk (dm : DataModel) (ctx : Ctx Stmt) (fty : CType) (p : Pointer) (r : CType)
    (ps : List CType) (call : List SV → Mem → Except Err (Option SV × Mem)) : Prop :=
  ∀ m, Small dm ctx m → ∀ vs, FitsAll dm ps vs → ∀ ov m', call vs m = .ok (ov, m') →
    Small dm ctx m' ∧ ∃ w N, (∀ T, callable fty T = true → ∀ f, N ≤ f →
      callFun ctx f T (.ptr p) (List.zipWith toVal ps vs) m = .ok (w, m')) ∧
      ∀ v, ov = some v → Fits dm r v ∧ w = toVal r v

/-- The flexible array members of the structure types of `σ`
(§6.7.2.1p18) are those of types of `σ`, whose members of the core type
and bit-fields have other names. -/
def PEnv.FlexOk (σ : PEnv) : Prop :=
  ∀ k tag x r, σ.flex.lookup (k, tag) = some (x, r) → ∃ ci, σ.tags.find? k tag = some ci ∧
    (∀ m ∈ ci.decl.members, m.name ≠ x) ∧
    ∀ b ∈ (σ.bits.lookup (k, tag)).getD [], b.name ≠ x

/-- The elaborator has the flexible array members of the surface
semantics (§6.7.2.1p18), as `PEnv.FlexOk` says. -/
def FlexAg (σ : PEnv) (s : Elab.St) : Prop := s.flex = σ.flex ∧ σ.FlexOk

/-- `PEnv.FlexOk` stays where the types are extended and the bit-fields
of the types there are kept. -/
theorem PEnv.FlexOk.ext {σ σ' : PEnv} (h : σ.FlexOk) (hf : σ'.flex = σ.flex)
    (ht : TExt σ.tags σ'.tags)
    (hb : ∀ k tag, (σ.tags.find? k tag).isSome = true → σ'.bits.lookup (k, tag) = σ.bits.lookup (k, tag)) :
    σ'.FlexOk := by
  intro k tag x r hx
  rw [hf] at hx
  obtain ⟨ci, hci, h1, h2⟩ := h k tag x r hx
  exact ⟨ci, ht k tag ci hci, h1, by rw [hb k tag (by rw [hci]; rfl)]; exact h2⟩

theorem FlexAg.congr {σ σ' : PEnv} {s s' : Elab.St} (h : FlexAg σ s) (hs : s'.flex = s.flex)
    (hf : σ'.flex = σ.flex) (ht : σ'.tags = σ.tags) (hb : σ'.bits = σ.bits) : FlexAg σ' s' :=
  ⟨by rw [hs, hf]; exact h.1, h.2.ext hf (by rw [ht]; exact TExt.refl _) (fun k tag _ => by rw [hb])⟩

theorem FlexAg.nil {σ : PEnv} {s : Elab.St} (hs : s.flex = []) (hf : σ.flex = []) : FlexAg σ s :=
  ⟨by rw [hs, hf], fun k tag x r h => by rw [hf] at h; cases h⟩

theorem go_some_mem {f : String} : ∀ (ms : List Member) (os : List Nat) {o : Nat} {t : CType},
    memberOffset?.go f ms os = some (o, t) → ∃ m ∈ ms, m.name = f
  | [], _, _, _, h => by simp [memberOffset?.go] at h
  | _ :: _, [], _, _, h => by simp [memberOffset?.go] at h
  | m :: ms, o' :: os, o, t, h => by
    simp only [memberOffset?.go] at h
    split at h
    · rename_i e
      exact ⟨m, List.mem_cons_self, by simpa using e⟩
    · obtain ⟨m', h1, h2⟩ := go_some_mem ms os h
      exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩

/-- The member `g` of the core type of a structure or union type of `σ`
is not its flexible array member (§6.7.2.1p18). -/
theorem FlexAg.ne {σ : PEnv} {s : Elab.St} (h : FlexAg σ s) {k : CompositeKind} {tag g : String}
    {o : Nat} {t : CType} (hm : memberOffset? σ.tags k tag g = some (o, t)) :
    ∀ x r, s.flex.lookup (k, tag) = some (x, r) → x ≠ g := by
  intro x r hx e
  subst e
  rw [h.1] at hx
  obtain ⟨ci, hci, h1, -⟩ := h.2 k tag x r hx
  simp only [memberOffset?, hci, Option.bind_some] at hm
  obtain ⟨m, hm', rfl⟩ := go_some_mem _ _ hm
  exact h1 m hm' rfl

/-- The devices of `pf` are devices of `pf'`, which accept the same accesses and give the same answers
(§5.1.2.3p6). `pf'` may have more: at their addresses the surface semantics without them has no
behaviour. -/
def DevOk (pf pf' : Platform) : Prop :=
  ∀ a n, inDevice pf a n = true → inDevice pf' a n = true ∧ ∀ evs, deviceBits pf evs a n = deviceBits pf' evs a n

theorem DevOk.refl (pf : Platform) : DevOk pf pf := fun _ _ h => ⟨h, fun _ => rfl⟩

/-- Without devices there is nothing to agree on. -/
theorem DevOk.none (pf : Platform) : DevOk {} pf := fun _ _ h => by simp [inDevice] at h

/-- The type that the declarations of the translation unit give the object
with the core name `c` (§6.2.7p4), but for a name with a `.`, as those of the
objects with static storage duration that blocks declare have
(`Elab.statName`). -/
def fileTy (s : Elab.St) (c : Ident) : Option QType :=
  if dotted c then none else (s.objs.find? fun o => o.name == c && o.unit == s.unit).map (·.ty)

theorem fileTy_prog {s s' : Elab.St} (h : progOf s' = progOf s) : fileTy s' = fileTy s := by
  simp only [progOf, Prod.mk.injEq] at h
  funext c
  simp only [fileTy, h]

theorem fileTy_eq {s s' : Elab.St} (ho : s'.objs = s.objs) (hu : s'.unit = s.unit) :
    fileTy s' = fileTy s := by
  funext c
  simp only [fileTy, ho, hu]

/-- The object that `fileTy` gives the type of is the one that a declaration of
the core name finds (`Elab.St.objIdx`). -/
theorem fileTy_objIdx {s : Elab.St} {c : Ident} {T : QType} (hc : dotted c = false) :
    fileTy s c = some T ↔ ∃ i, s.objIdx c = some i ∧ ∃ h : i < s.objs.size, s.objs[i].ty = T := by
  simp only [fileTy, hc, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
    Array.find?_eq_some_iff_getElem, Elab.St.objIdx, Array.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨g, ⟨hp, i, hi, rfl, hj⟩, rfl⟩
    exact ⟨i, ⟨hi, hp, fun j hji => by
      have h0 := hj j hji
      revert h0
      generalize (s.objs[j].name == c && s.objs[j].unit == s.unit) = b
      cases b <;> simp⟩, hi, rfl⟩
  · rintro ⟨i, ⟨hi, hp, hj⟩, -, rfl⟩
    exact ⟨_, ⟨hp, i, hi, rfl, fun j hji => by
      have h0 := hj j hji
      revert h0
      generalize (s.objs[j].name == c && s.objs[j].unit == s.unit) = b
      cases b <;> simp⟩, rfl⟩

/-- The objects `F` of file scope (`PEnv.file`) are the elaborator's: the
identifier has linkage (§6.2.2), and its core name is its own, with the type
that its declarations give (`fileTy`), at the pointer the core program has. -/
def FileOk (F : String → Option (CType × Qual × Pointer)) (s : Elab.St) (ctx : Ctx Stmt) : Prop :=
  ∀ x t c p, F x = some (t, c, p) → (∃ b, s.links.lookup x = some (x, b)) ∧
    s.isGlobalName x = true ∧
    (dotted x = false → fileTy s x = some { ty := t, const := c.const, volatile := c.volatile }) ∧
    ctx.globals.lookup x = some p

theorem FileOk.congr {F : String → Option (CType × Qual × Pointer)} {s s' : Elab.St} {ctx : Ctx Stmt}
    (h : FileOk F s ctx) (hl : s'.links = s.links) (hg : ∀ c, s'.isGlobalName c = s.isGlobalName c)
    (ht : fileTy s' = fileTy s) : FileOk F s' ctx := fun x t c p hx => by
  rw [hl, hg, ht]; exact h x t c p hx

/-- The elaborator's scopes agree with the identifiers of the surface
semantics, and the core environment with the objects; the elaborator
and the core program have the structure and union types of the surface
semantics, with their layout, and the core program has them among its
types, which may also have the types the unit defines after the point
(`TExt`, §6.2.1p4); their flexible array members are the elaborator's
(`FlexAg`, §6.7.2.1p18); their members have the qualifiers of the
semantics (§6.7.3), and their bit-fields are the elaborator's
(§6.7.2.1p9, p11); the
checks of the safe profile are off. -/
structure PAgrees (dm : DataModel) (σ : PEnv) (s : Elab.St) (ctx : Ctx Stmt) (env : C.Env) :
    Prop where
  dm : s.dm = dm
  guard : s.guard = false
  obj : ∀ x t c p, σ.ids x = some (.obj t c p) → ∃ core q st,
    s.ids.findSome? (·.lookup x) = some (.var core q st) ∧ q.ty = t ∧ q.const = c.const ∧
      q.volatile = c.volatile ∧ (env.lookup core <|> ctx.globals.lookup core) = some p
  enum : ∀ x v, σ.ids x = some (.enumC v) → s.ids.findSome? (·.lookup x) = some (.enumConst v)
  tenv : s.tenv = σ.tags
  ctenv : TExt σ.tags ctx.tenv
  /-- The devices of the source are those of the core program (§5.1.2.3p6). -/
  dev : DevOk σ.pf ctx.platform
  pos : ∀ ci ∈ σ.tags, 0 < ci.size
  /-- The bit-fields of the structure types are the elaborator's. -/
  bits : s.bitFields = σ.bits
  /-- No bit-field has the name of a member of the core type. -/
  bitsOk : ∀ k tag ci, σ.tags.find? k tag = some ci → ∀ b ∈ (σ.bits.lookup (k, tag)).getD [],
    ∀ m ∈ ci.decl.members, m.name ≠ b.name
  /-- The types with bit-fields are types of `σ`. -/
  bitsIn : ∀ k tag, (σ.bits.lookup (k, tag)).isSome = true → (σ.tags.find? k tag).isSome = true
  flex : FlexAg σ s
  quals : ∀ k tag f, (s.memberQuals.lookup (k, tag, f)).getD (false, false) =
    ((σ.cq k tag f).const, (σ.cq k tag f).volatile)
  ret : s.ret = σ.ret
  /-- The core name of an object in scope is that of an object of the
  function or of the program, which no other object takes. -/
  taken : ∀ x t c p, σ.ids x = some (.obj t c p) → ∃ core q st,
    s.ids.findSome? (·.lookup x) = some (.var core q st) ∧
      (core ∈ s.used ∨ s.isGlobalName core = true)
  /-- The elaborator is in a function, not at file scope. -/
  scope : s.ids ≠ []
  /-- A structure or union tag in scope names the same type in the
  elaborator (§6.2.3p1, §6.7.2.3p4). -/
  stag : ∀ tg k c, σ.stags tg = some (k, c) →
    s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c }
  /-- The structure types have the layout `StructLayout` says. -/
  lay : ∀ tag ci, σ.tags.find? .struct tag = some ci → StructLayout s.dm σ.tags ci
  /-- A function in scope is the core function of its name, with a
  prototype, or without one and without parameters, that takes its arguments in registers, and does what
  `σ.call` says (§6.5.2.2p5, p6, p10, §6.7.6.3p1, p14). -/
  fn : ∀ x g r ps v, σ.ids x = some (.fn g r ps v) → ∃ p,
    s.ids.findSome? (·.lookup x) = some (.func g (.function r ps v)) ∧ (ps.length ≤ 8 ∧ (v = true → ps = [])) ∧
      ctx.funPtrs.lookup g = some p ∧
      CallOk s.dm ctx (Elab.coreFunType r ps false) p r ps (σ.call g)
  /-- The number of the structure and union types declared before in
  block scope or without a tag (`Elab.newBlockTag`). -/
  cnt : s.tagCount = σ.ntag
  /-- The core program's structure and union types are those of the
  surface semantics, in the order they were completed (§6.7.2.1p8). -/
  comps : defineAll s.dm s.composites.toList [] = some σ.tags
  impl : ∀ d ∈ s.composites.toList, implTag d.tag = false
  /-- The members of the structure and union types have complete types
  (§6.7.2.1p3). -/
  complete : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, (sizeAlign s.dm σ.tags m.ty).isSome = true
  /-- Only the members of a type that is defined are qualified (§6.7.2.1). -/
  qdef : ∀ k tg f, σ.cq k tg f ≠ {} → (σ.tags.find? k tg).isSome = true
  /-- A typedef name in scope names the same type in the elaborator
  (§6.7.8p3). -/
  tdef : TdOk σ.tds s.ids
  /-- A function of the program of the type `PEnv.sigs` gives it, of
  which a call returns, is the core function of its name, which does what
  `σ.call` says for a call of that type (§6.5.2.2p9, §6.9.1p2). -/
  sigs : ∀ g r ps, σ.sigs g = some (r, ps) → ∀ vs m ov m', σ.call g vs m = .ok (ov, m') →
    ∃ p, ctx.funPtrs.lookup g = some p ∧
      CallOk s.dm ctx (Elab.coreFunType r ps false) p r ps (σ.call g)
  /-- No object of a function has the name of an object or function of
  the program, nor one that only those have (`Elab.dotted`). -/
  envg : ∀ c, s.isGlobalName c = true → env.lookup c = none
  /-- The objects with static storage duration of the blocks of the
  function are objects of the program, at their pointers (§6.2.4p3). -/
  stat : ∀ y p, σ.stats y = some p → ctx.globals.lookup y = some p
  /-- The storage of an operation on floating types is that of the call
  that computes it (`callStore`), where the semantics has one. -/
  fst : StoreOk ctx σ.fst
  /-- The objects of file scope are the elaborator's (§6.2.2p2). -/
  file : FileOk σ.file s ctx

/-- What the elaborator has of the program tells which names are those of
its objects and functions. -/
theorem isGlobalName_prog {s s' : Elab.St} (h : progOf s' = progOf s) (c : Ident) :
    s'.isGlobalName c = s.isGlobalName c := by
  simp only [progOf, Prod.mk.injEq] at h
  simp only [Elab.St.isGlobalName, h]

theorem PAgrees.keep {s s' : Elab.St} (h : PAgrees dm σ s ctx env) (hk : PKeeps s s') :
    PAgrees dm σ s' ctx env :=
  ⟨hk.dm.trans h.dm, hk.guard.trans h.guard, fun x t c p hx => by
    rw [hk.ids]; exact h.obj x t c p hx, fun x v hx => by rw [hk.ids]; exact h.enum x v hx,
    hk.tenv.trans h.tenv, h.ctenv, h.dev, h.pos,
    (congrArg (·.2.2.2.2.2.2.2.2.2.2) hk.prog).trans h.bits, h.bitsOk, h.bitsIn,
    ⟨hk.flex.trans h.flex.1, h.flex.2⟩,
    fun k tag f => by rw [hk.memberQuals]; exact h.quals k tag f, hk.ret.trans h.ret,
    fun x t c p hx => by
      obtain ⟨core, q, st, h1, h2⟩ := h.taken x t c p hx
      exact ⟨core, q, st, by rw [hk.ids]; exact h1, h2.imp (hk.used core) (hk.glob core)⟩,
    by rw [hk.ids]; exact h.scope, fun tg k c h' => by rw [hk.tags]; exact h.stag tg k c h',
    by rw [hk.dm]; exact h.lay, fun x g r ps v hx => by rw [hk.ids, hk.dm]; exact h.fn x g r ps v hx,
    by rw [← h.cnt]; exact congrArg (·.2.2.2.2.2.2.2.2.2.1) hk.prog,
    by rw [show s'.composites = s.composites from congrArg (·.2.2.2.2.2.1) hk.prog, hk.dm]; exact h.comps,
    by rw [show s'.composites = s.composites from congrArg (·.2.2.2.2.2.1) hk.prog]; exact h.impl,
    by rw [hk.dm]; exact h.complete, h.qdef, by rw [hk.ids]; exact h.tdef,
    by rw [hk.dm]; exact h.sigs, fun c hc => h.envg c (by rwa [isGlobalName_prog hk.prog] at hc), h.stat, h.fst,
    h.file.congr (congrArg (·.2.2.2.2.1) hk.prog) (isGlobalName_prog hk.prog) (fileTy_prog hk.prog)⟩

mutual
theorem objTy_ext {E E' : TypeEnv} (hx : TExt E E') : ∀ t, objTy E t = true → objTy E' t = true
  | .int _, h => h
  | .pointer q t, h => by
    rw [objTy_ptr] at h ⊢
    rcases h with h2 | ⟨h1, h2⟩
    · refine .inl (h2.imp id fun h2 => ?_)
      simp only [opTy, Bool.or_eq_true] at h2 ⊢
      exact h2.imp (objTy_ext hx t) (flexTy_ext hx t)
    · exact .inr ⟨h1, fnTy_ext hx t h2⟩
  | .array t n, h => by
    simp only [objTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, objTy_ext hx t h.2⟩
  | .composite k tag, h => by
    simp only [objTy, Option.isSome_iff_exists] at h ⊢
    obtain ⟨ci, hci⟩ := h
    exact ⟨ci, hx k tag ci hci⟩
  | .void, h | .float _, h | .function .., h => h

theorem flexTy_ext {E E' : TypeEnv} (hx : TExt E E') : ∀ t, flexTy E t = true → flexTy E' t = true
  | .array t 0, h => by
    simp only [flexTy] at h ⊢
    exact objTy_ext hx t h
  | .array _ (_ + 1), h | .int _, h | .pointer .., h | .composite .., h | .void, h | .float _, h | .function .., h => by
    simp [flexTy] at h

theorem fnTy_ext {E E' : TypeEnv} (hx : TExt E E') : ∀ t, fnTy E t = true → fnTy E' t = true
  | .function r ps v, h => by
    simp only [fnTy, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨⟨h1, h2⟩, h3.imp id fun h => ⟨h.1, objTy_ext hx r h.2⟩⟩, parTys_ext hx ps h4⟩
  | .void, h | .int _, h | .float _, h | .pointer .., h | .array .., h | .composite .., h => h

theorem parTys_ext {E E' : TypeEnv} (hx : TExt E E') : ∀ ts, parTys E ts = true → parTys E' ts = true
  | [], h => h
  | t :: ts, h => by
    simp only [parTys, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, objTy_ext hx t h.1.2⟩, parTys_ext hx ts h.2⟩
end

theorem tdTy_ext {E E' : TypeEnv} (hx : TExt E E') {t : CType} {c : Qual} (h : tdTy E t c = true) :
    tdTy E' t c = true := by
  simp only [tdTy, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp (fun h => h.imp_left fun h => h.imp (objTy_ext hx t) fun h => ⟨fnTy_ext hx t h.1, h.2⟩) (flexTy_ext hx t)

/-- What the elaborator has of the program but for its structure and
union types, and for its objects only which names they may have
(`Elab.St.isGlobalName`) and the types of those of file scope (`fileTy`): a
statement may declare objects with static storage duration in its blocks
(§6.2.4p3), which have names that no object of a function has
(`Elab.statName`). -/
def progOf' (s : Elab.St) : (Ident → Bool) × Array FunSig × Array FunDef × Array Nat ×
    List (String × Ident × Bool) × Nat × Bool × List (String × Nat) × (Ident → Option QType) :=
  (s.isGlobalName, s.funSigs, s.funs, s.funUnits, s.links, s.unit, s.multi, s.tagNext, fileTy s)

theorem progOf'_eq {s s' : Elab.St} (h : progOf s' = progOf s) : progOf' s' = progOf' s := by
  have hg : s'.isGlobalName = s.isGlobalName := funext (isGlobalName_prog h)
  have ht := fileTy_prog h
  simp only [progOf, Prod.mk.injEq] at h
  simp only [progOf', hg, ht, h]

/-- The structure and union types of the elaborator are those of the
surface semantics `σ`, as `PAgrees` says (§6.7.2.1, §6.7.2.3). -/
structure TyAg (σ : PEnv) (s : Elab.St) : Prop where
  tenv : s.tenv = σ.tags
  pos : ∀ ci ∈ σ.tags, 0 < ci.size
  /-- The bit-fields of the structure types are the elaborator's. -/
  bits : s.bitFields = σ.bits
  /-- No bit-field has the name of a member of the core type. -/
  bitsOk : ∀ k tag ci, σ.tags.find? k tag = some ci → ∀ b ∈ (σ.bits.lookup (k, tag)).getD [],
    ∀ m ∈ ci.decl.members, m.name ≠ b.name
  /-- The types with bit-fields are types of `σ`. -/
  bitsIn : ∀ k tag, (σ.bits.lookup (k, tag)).isSome = true → (σ.tags.find? k tag).isSome = true
  flex : FlexAg σ s
  quals : ∀ k tag f, (s.memberQuals.lookup (k, tag, f)).getD (false, false) =
    ((σ.cq k tag f).const, (σ.cq k tag f).volatile)
  lay : ∀ tag ci, σ.tags.find? .struct tag = some ci → StructLayout s.dm σ.tags ci
  cnt : s.tagCount = σ.ntag
  comps : defineAll s.dm s.composites.toList [] = some σ.tags
  impl : ∀ d ∈ s.composites.toList, implTag d.tag = false
  complete : ∀ ci ∈ σ.tags, ∀ m ∈ ci.decl.members, (sizeAlign s.dm σ.tags m.ty).isSome = true
  qdef : ∀ k tg f, σ.cq k tg f ≠ {} → (σ.tags.find? k tg).isSome = true

/-- The elaborator's state after a statement, in which the surface
semantics continues with `σ'`: as `PKeeps`, but the statement may
declare structure and union types in its blocks (§6.2.1p4,
§6.7.2.3p5), which are those of `σ'`; their core tags have a `.`, which
no identifier has (§6.4.2.1p1), so the types with other tags are those
before it. -/
structure SKeeps (σ σ' : PEnv) (s s' : Elab.St) : Prop where
  ids : s'.ids = s.ids
  dm : s'.dm = s.dm
  blocks : s'.blocks = s.blocks
  guard : s'.guard = s.guard
  swk : s'.switches.map (·.1) = s.switches.map (·.1)
  ret : s'.ret = s.ret
  used : ∀ c, c ∈ s.used → c ∈ s'.used
  glob : ∀ c, s.isGlobalName c = true → s'.isGlobalName c = true
  tags : s'.tags = s.tags
  prog : progOf' s' = progOf' s
  ty : TyAg σ' s'
  ext : TExt σ.tags σ'.tags
  same : σ' = σ.withTy σ'
  stags : σ'.stags = σ.stags
  here : σ'.here = σ.here
  undot : ∀ y, '.' ∉ y.toList → (∀ k, σ'.tags.find? k y = σ.tags.find? k y) ∧
    (∀ k f, s'.memberQuals.lookup (k, y, f) = s.memberQuals.lookup (k, y, f)) ∧
    (∀ k f, σ'.cq k y f = σ.cq k y f) ∧ (y ∈ s'.coreTags ↔ y ∈ s.coreTags)

theorem PAgrees.tyAg {s : Elab.St} (h : PAgrees dm σ s ctx env) : TyAg σ s :=
  ⟨h.tenv, h.pos, h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.lay, h.cnt, h.comps, h.impl,
    h.complete, h.qdef⟩

theorem TyAg.keep {s s' : Elab.St} (h : TyAg σ s) (hk : PKeeps s s') : TyAg σ s' :=
  ⟨hk.tenv.trans h.tenv, h.pos,
    (congrArg (·.2.2.2.2.2.2.2.2.2.2) hk.prog).trans h.bits, h.bitsOk, h.bitsIn,
    ⟨hk.flex.trans h.flex.1, h.flex.2⟩,
    fun k tag f => by rw [hk.memberQuals]; exact h.quals k tag f, by rw [hk.dm]; exact h.lay,
    by rw [← h.cnt]; exact congrArg (·.2.2.2.2.2.2.2.2.2.1) hk.prog,
    by rw [show s'.composites = s.composites from congrArg (·.2.2.2.2.2.1) hk.prog, hk.dm]; exact h.comps,
    by rw [show s'.composites = s.composites from congrArg (·.2.2.2.2.2.1) hk.prog]; exact h.impl,
    by rw [hk.dm]; exact h.complete, h.qdef⟩

theorem PKeeps.skeeps {s s' : Elab.St} (hk : PKeeps s s') (h : TyAg σ s) : SKeeps σ σ s s' :=
  ⟨hk.ids, hk.dm, hk.blocks, hk.guard, hk.swk, hk.ret, hk.used, hk.glob, hk.tags,
    progOf'_eq hk.prog, h.keep hk, TExt.refl _, rfl, rfl, rfl, fun y _ =>
    ⟨fun _ => rfl, fun k f => by rw [hk.memberQuals], fun _ _ => rfl, by
      rw [show s'.coreTags = s.coreTags from congrArg (·.2.2.2.2.2.2.2.2.1.1) hk.prog]⟩⟩

theorem SKeeps.trans {σ1 σ2 σ3 : PEnv} {s1 s2 s3 : Elab.St} (h1 : SKeeps σ1 σ2 s1 s2)
    (h2 : SKeeps σ2 σ3 s2 s3) : SKeeps σ1 σ3 s1 s3 :=
  ⟨h2.ids.trans h1.ids, h2.dm.trans h1.dm, h2.blocks.trans h1.blocks, h2.guard.trans h1.guard,
    h2.swk.trans h1.swk, h2.ret.trans h1.ret, fun c h => h2.used c (h1.used c h),
    fun c h => h2.glob c (h1.glob c h), h2.tags.trans h1.tags, h2.prog.trans h1.prog, h2.ty,
    h1.ext.trans h2.ext, by rw [h2.same, h1.same]; rfl, h2.stags.trans h1.stags,
    h2.here.trans h1.here, fun y hy =>
    ⟨fun k => ((h2.undot y hy).1 k).trans ((h1.undot y hy).1 k),
      fun k f => ((h2.undot y hy).2.1 k f).trans ((h1.undot y hy).2.1 k f),
      fun k f => ((h2.undot y hy).2.2.1 k f).trans ((h1.undot y hy).2.2.1 k f),
      (h2.undot y hy).2.2.2.trans (h1.undot y hy).2.2.2⟩⟩

theorem SKeeps.pkeeps {σ' : PEnv} {s1 s2 s3 : Elab.St} (h1 : SKeeps σ σ' s1 s2)
    (h2 : PKeeps s2 s3) : SKeeps σ σ' s1 s3 :=
  h1.trans (h2.skeeps h1.ty)

theorem PKeeps.sthen {σ' : PEnv} {s1 s2 s3 : Elab.St} (h1 : PKeeps s1 s2) (ha : TyAg σ s1)
    (h2 : SKeeps σ σ' s2 s3) : SKeeps σ σ' s1 s3 :=
  (h1.skeeps ha).trans h2

/-- The agreement of scopes after a statement that may declare
structure and union types in its blocks: the types are those of `σ'`
(§6.2.1p4). -/
theorem PAgrees.adopt {σ' : PEnv} {s s' : Elab.St} (h : PAgrees dm σ s ctx env)
    (hk : SKeeps σ σ' s s') (hct : TExt σ'.tags ctx.tenv) : PAgrees dm σ' s' ctx env := by
  have hi : σ'.ids = σ.ids := by rw [hk.same]; rfl
  have hr : σ'.ret = σ.ret := by rw [hk.same]; rfl
  have hc : σ'.call = σ.call := by rw [hk.same]; rfl
  have hsg : σ'.sigs = σ.sigs := by rw [hk.same]; rfl
  exact ⟨hk.dm.trans h.dm, hk.guard.trans h.guard, fun x t c p hx => by
    rw [hk.ids]; rw [hi] at hx; exact h.obj x t c p hx, fun x v hx => by
    rw [hk.ids]; rw [hi] at hx; exact h.enum x v hx,
    hk.ty.tenv, hct, by rw [show σ'.pf = σ.pf by rw [hk.same]; rfl]; exact h.dev, hk.ty.pos, hk.ty.bits, hk.ty.bitsOk, hk.ty.bitsIn,
    hk.ty.flex, hk.ty.quals, by rw [hk.ret, hr]; exact h.ret,
    fun x t c p hx => by
      rw [hi] at hx
      obtain ⟨core, q, st, h1, h2⟩ := h.taken x t c p hx
      exact ⟨core, q, st, by rw [hk.ids]; exact h1, h2.imp (hk.used core) (hk.glob core)⟩,
    by rw [hk.ids]; exact h.scope, fun tg k c h' => by
      rw [hk.tags]; rw [hk.stags] at h'; exact h.stag tg k c h',
    hk.ty.lay, fun x g r ps v hx => by
      rw [hi] at hx; rw [hk.ids, hk.dm, hc]; exact h.fn x g r ps v hx,
    hk.ty.cnt, hk.ty.comps, hk.ty.impl, hk.ty.complete, hk.ty.qdef,
    by rw [hk.ids, PEnv.tds_of_ids hi]; exact h.tdef,
    by rw [hk.dm, hsg, hc]; exact h.sigs,
    fun c hc => h.envg c (by rwa [show s'.isGlobalName c = s.isGlobalName c from
      congrFun (congrArg (·.1) hk.prog) c] at hc),
    by rw [show σ'.stats = σ.stats by rw [hk.same]; rfl]; exact h.stat,
    by rw [show σ'.fst = σ.fst by rw [hk.same]; rfl]; exact h.fst,
    by
      rw [show σ'.file = σ.file by rw [hk.same]; rfl]
      exact h.file.congr (congrArg (·.2.2.2.2.1) hk.prog) (congrFun (congrArg (·.1) hk.prog))
        (congrArg (·.2.2.2.2.2.2.2.2) hk.prog)⟩

/-- What the elaborator gives for an expression of the fragment of the
classification `c`: an lvalue that evaluates to the pointer to its
object, or a value. -/
def PRes (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (e : Ast.Expr) (s : Elab.St)
    (v : EV) (s' : Elab.St) : Cl → Prop
  | .lv t q => PKeeps s s' ∧ v.fn = false ∧ v.bits = none ∧ v.lv = true ∧ v.t = t ∧
      v.const = q.const ∧ v.volatile = false ∧ LEv dm ctx env v.e (fun m => ev dm σ m e)
  | .rv t => PKeeps s s' ∧ v.fn = false ∧ v.lv = false ∧ v.nullVoid = false ∧ v.t = t ∧
      REv dm ctx env v.e t (fun m => ev dm σ m e)

/-- Lvalue conversion (§6.3.2.1p2, p3) by the elaborator (`rval`) gives
the value the surface semantics gives (`pval`). -/
theorem rval_pval (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl} {s s' : Elab.St}
    (ha : PAgrees dm σ s' ctx env)
    {v : EV} (hp : pty dm σ e = some c) (h : PRes dm σ ctx env e s v s' c) :
    ∃ v', rval v s' = .ok (v', s') ∧ v'.lv = false ∧ v'.fn = false ∧ v'.nullVoid = false ∧
      v'.t = c.vt ∧
      REv dm ctx env v'.e c.vt (fun m => pval dm σ m e) := by
  have hw := pty_wf e hp
  cases c with
  | rv t =>
    obtain ⟨-, hf, hl, hn, ht, hr⟩ := h
    refine ⟨v, rval_plain hf hl, hl, hf, hn, ht, hr.mono fun m _ w hw => ?_⟩
    simp only [pval, hp] at hw
    obtain ⟨w', hw', e'⟩ := mbind_ok.1 hw
    cases e'
    exact hw'
  | lv t q =>
    obtain ⟨-, hf, hb, hl, ht, hq, hvol, hr⟩ := h
    simp only [Cl.WF] at hw
    replace hw := hw.1
    cases t with
    | int k =>
      refine ⟨{ e := .load (.int k) v.e, t := .int k }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; simp [hf, hl, hb, ht, hvol, pure, StateT.pure, Except.pure]
      · refine (REv.load_int hs.sane hc hr).mono fun m _ w hw => ?_
        simp only [pval, hp] at hw
        obtain ⟨w', hw', e'⟩ := mbind_ok.1 hw
        simp only [hw', Except.bind]
        exact (lconv_int e').1 (pty_vol e hp)
    | pointer q' u =>
      simp only [objTy, Bool.and_eq_true, Bool.not_eq_true'] at hw
      refine ⟨{ e := .load (.pointer q' u) v.e, t := .pointer q' u }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; simp [hf, hl, hb, ht, hvol, pure, StateT.pure, Except.pure]
      · refine (REv.load_ptr hc hr).mono fun m _ w hw => ?_
        simp only [pval, hp] at hw
        obtain ⟨w', hw', e'⟩ := mbind_ok.1 hw
        simp only [lconv] at e'
        simp only [hw', Except.bind]
        exact e'
    | array u n =>
      refine ⟨{ e := .decay v.e, t := .pointer q.quals u }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; simp [hf, hl, hb, ht, hvol, hq, pty_vol e hp, pure, StateT.pure, Except.pure]
      · refine (REv.decay hr).mono fun m _ w hw => ?_
        simp only [pval, hp] at hw
        obtain ⟨w', hw', e'⟩ := mbind_ok.1 hw
        simp only [lconv] at e'
        cases e'
        exact hw'
    | composite k tag =>
      simp only [objTy, Option.isSome_iff_exists] at hw
      obtain ⟨ci, hci⟩ := hw
      have hsa : sizeAlign dm σ.tags (.composite k tag) = some (ci.size, ci.align) := by
        simp [sizeAlign, hci]
      refine ⟨{ e := .load (.composite k tag) v.e, t := .composite k tag }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval
        simp [hf, hl, hb, ht, pure, StateT.pure, Except.pure, isComplete, bind, StateT.bind,
          get, getThe, MonadStateOf.get, StateT.get, Except.bind, ha.dm, ha.tenv, hsa]
      · refine (REv.load_agg (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsa) hr).mono fun m _ w hw => ?_
        simp only [pval, hp] at hw
        obtain ⟨w', hw', e'⟩ := mbind_ok.1 hw
        simp only [lconv, hsa] at e'
        simp only [hw', Except.bind]
        exact e'
    | float k =>
      refine ⟨{ e := .load (.float k) v.e, t := .float k }, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold rval; cases k <;> simp [hf, hl, hb, ht, hvol, Elab.Fp.repr, pure, StateT.pure, Except.pure]
      · refine (REv.load_flt hs hc hw hr).mono fun m _ w hw => ?_
        simp only [pval, hp] at hw
        obtain ⟨w', hw', e'⟩ := mbind_ok.1 hw
        simp only [lconv] at e'
        simp only [hw', Except.bind]
        exact e'
    | _ => simp [objTy] at hw

theorem err_ok {α : Type} {msg : String} {s : Elab.St} {x : α × Elab.St} :
    (err msg : E α) s ≠ .ok x := by
  simp [err, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, throw, throwThe,
    MonadExceptOf.throw, StateT.lift, Except.bind, pure, Except.pure]

theorem err_bind_ok {α β : Type} {msg : String} {f : α → E β} {s : Elab.St} {x : β × Elab.St} :
    StateT.bind (err msg : E α) f s ≠ .ok x := by
  simp only [StateT.bind]
  cases h : (err msg : E α) s with
  | error _ => simp [bind, Except.bind]
  | ok y => exact absurd h err_ok

/-- A check of the elaborator that has passed. -/
theorem ite_err_ok {α β : Type} {c : Prop} [Decidable c] {msg : String} {f : α → E β} {a : E β}
    {s : Elab.St} {r : β × Elab.St} (h : (if c then (err msg >>= f) else a) s = .ok r) :
    ¬ c ∧ a s = .ok r := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact absurd h err_bind_ok
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

/-- The constant initializer the elaborator makes, when its address
constants have values (`Elab.addrUB`), is that of `Elab.staticItemsC`. -/
theorem staticItems_C {t : QType} {leaves : List Leaf} {used : Nat} {s : Elab.St}
    {r : (List InitItem × CType) × Elab.St} (h : staticItems t leaves used s = .ok r) :
    staticItemsC t leaves used s = .ok r := by
  unfold staticItems at h
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind] at h
  rcases hf : leaves.findSome? (fun l => addrUB s l.val) with _ | m <;> rw [hf] at h
  · exact h
  · exact absurd h err_ok

/-- An operand: the elaborator's value of it, converted (`rval`). -/
theorem PRes.rval (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl} {s s1 s2 : Elab.St}
    {v0 v : EV} (ha : PAgrees dm σ s ctx env) (hp : pty dm σ e = some c)
    (h : PRes dm σ ctx env e s v0 s1 c)
    (hr : rval v0 s1 = .ok (v, s2)) :
    PKeeps s s2 ∧ v.lv = false ∧ v.fn = false ∧ v.t = c.vt ∧
      REv dm ctx env v.e c.vt (fun m => pval dm σ m e) := by
  have hk : PKeeps s s1 := by cases c <;> exact h.1
  obtain ⟨v', h1, h2, h3, -, h4, h5⟩ := rval_pval hs hc (ha.keep hk) hp h
  rw [h1] at hr
  cases hr
  exact ⟨hk, h2, h3, h4, h5⟩

theorem PRes.rval_nv (hs : PSane dm) (hc : ctx.dm = dm) {e : Ast.Expr} {c : Cl}
    {s s1 s2 : Elab.St} {v0 v : EV} (ha : PAgrees dm σ s ctx env) (hp : pty dm σ e = some c)
    (h : PRes dm σ ctx env e s v0 s1 c) (hr : Elab.rval v0 s1 = .ok (v, s2)) : v.nullVoid = false := by
  have hk : PKeeps s s1 := by cases c <;> exact h.1
  obtain ⟨v', h1, -, -, h3, -, -⟩ := rval_pval hs hc (ha.keep hk) hp h
  rw [h1] at hr
  cases hr
  exact h3

theorem objTy_isComplete (hs : PSane dm) {t : CType} (h : objTy σ.tags t = true) (s : Elab.St)
    (ha : PAgrees dm σ s ctx env) : isComplete t s = .ok (true, s) := by
  obtain ⟨a, h1, -⟩ := objTy_size hs σ.tags ha.pos t h
  simp [isComplete, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind, ha.dm, ha.tenv, h1]

theorem ptrPlus_eq (hs : PSane dm) {p n : EV} {q : Quals} {t : CType} {k : IntKind}
    (hp : p.t = .pointer q t) (hn : n.t = .int k) (hot : objTy σ.tags t = true) (neg : Bool)
    (s : Elab.St) (ha : PAgrees dm σ s ctx env) :
    ptrPlus p n neg s = .ok (
      { e := .ptrAdd t p.e
          (if neg then .unop .neg (ptrdiffKind dm) (toKind (ptrdiffKind dm) n) else n.e),
        t := p.t }, s) := by
  unfold ptrPlus elemOf
  simp only [bind, StateT.bind, hp, objTy_isComplete hs hot s ha, Except.bind, Bool.not_true,
    Bool.false_eq_true, ite_false, pure, StateT.pure, Except.pure, kindOf_int hn, get, getThe,
    MonadStateOf.get, StateT.get, ha.dm]

theorem addEV_pi {a b : EV} {q : Quals} {t : CType} {k : IntKind} (ha : a.t = .pointer q t)
    (hb : b.t = .int k) : addEV a b = ptrPlus a b false := by
  unfold addEV; rw [ha, hb]

theorem addEV_ip {a b : EV} {q : Quals} {t : CType} {k : IntKind} (ha : a.t = .int k)
    (hb : b.t = .pointer q t) : addEV a b = ptrPlus b a false := by
  unfold addEV; rw [ha, hb]

/-- `*p` without the checks of the safe profile. -/
theorem derefEV_op {p : EV} {q : Quals} {t : CType} (hp : p.t = .pointer q t)
    (hot : opTy σ.tags t = true) (s : Elab.St) (hg : s.guard = false) :
    derefEV p s = .ok (
      { e := .deref p.e, t := t, lv := true, const := q.const, volatile := q.volatile }, s) := by
  have hnf : isFunc t = false := by cases t <;> first | rfl | simp [opTy, objTy, flexTy] at hot
  have hnv : (t == .void) = false := by cases t <;> first | rfl | simp [opTy, objTy, flexTy] at hot
  unfold derefEV
  simp only [hp, hnf, hnv, Bool.false_eq_true, ite_false, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, hg, Bool.false_and]

theorem derefEV_eq {p : EV} {q : Quals} {t : CType} (hp : p.t = .pointer q t)
    (hot : objTy σ.tags t = true) (s : Elab.St) (hg : s.guard = false) :
    derefEV p s = .ok (
      { e := .deref p.e, t := t, lv := true, const := q.const, volatile := q.volatile }, s) :=
  derefEV_op hp (opTy_of hot) s hg

theorem pdKind_eq : ptrdiffKind dm = pdKind dm := rfl

/-- The type a pointer of the fragment points to, an object type or
`void` (§6.2.5p19, p20), is compatible with itself (§6.2.7p1). -/
theorem compatible_ptee {t : CType} (_ : (t == .void || opTy σ.tags t) = true) :
    compatible t t = true :=
  compatible_refl t

/-- The type a pointer of the fragment points to is compatible with
itself (§6.2.7p1). -/
theorem compatible_ptr {q : Quals} {t : CType} (_ : objTy σ.tags (.pointer q t) = true) :
    compatible t t = true :=
  compatible_refl t

/-- The type a pointer of the fragment points to is not a function type. -/
theorem ptee_isFunc {t : CType} (h : (t == .void || opTy σ.tags t) = true) : isFunc t = false := by
  cases t <;> simp_all [opTy, objTy, flexTy, isFunc]

theorem cmpEV_ptr {op : DataModel.CmpOp} {a b : EV} {qa qb : Quals} {t : CType}
    (ha : a.t = .pointer qa t) (hb : b.t = .pointer qb t) (hot : (t == .void || opTy σ.tags t) = true)
    (s : Elab.St) :
    cmpEV op a b s = .ok ({ e := .ptrCmp op a.e b.e, t := tInt }, s) := by
  have hnf : isFunc t = false := ptee_isFunc hot
  unfold cmpEV
  simp [ha, hb, isFloat, isArith, isInt, compatible_ptee hot, hnf, pure,
    StateT.pure, Except.pure]

/-! ### Members of structures and unions -/

theorem go_find (f : String) : ∀ (ms : List Member) (os : List Nat) {o : Nat} {t : CType},
    memberOffset?.go f ms os = some (o, t) →
    ∃ m, (ms.zip os).find? (fun x => x.1.name == f) = some (m, o) ∧ m.ty = t
  | [], _, _, _, h => by simp [memberOffset?.go] at h
  | _ :: _, [], _, _, h => by simp [memberOffset?.go] at h
  | m :: ms, o' :: os, o, t, h => by
    simp only [memberOffset?.go] at h
    by_cases hm : m.name = f
    · simp only [hm, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨m, by simp [hm], rfl⟩
    · have hb : (m.name == f) = false := by simpa using hm
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨m', h1, h2⟩ := go_find f ms os h
      exact ⟨m', by simp [hb, h1], h2⟩

theorem find_zip_idx {α β : Type} (p : β → Bool) : ∀ (is : List α) (l : List β) {y : β},
    l.length ≤ is.length → l.find? p = some y → ∃ i, (is.zip l).find? (fun x => p x.2) = some (i, y)
  | _, [], _, _, h => by simp at h
  | [], _ :: _, _, hl, _ => by simp at hl
  | i :: is, b :: l, y, hl, h => by
    by_cases hb : p b = true
    · simp only [List.find?_cons, hb] at h
      cases h
      exact ⟨i, by simp [hb]⟩
    · simp only [List.find?_cons, hb] at h
      obtain ⟨j, hj⟩ := find_zip_idx p is l (by simp at hl; omega) h
      exact ⟨j, by simp [hb, hj]⟩

theorem find_flatMap {α β : Type} (P : β → Bool) (g : α → List β) (pl : α → β) :
    ∀ (L : List α), (∀ x ∈ L, (g x).find? P = if P (pl x) then some (pl x) else none) →
      (L.flatMap g).find? P = (L.map pl).find? P
  | [], _ => rfl
  | x :: L, h => by
    rw [List.flatMap_cons, List.find?_append, h x List.mem_cons_self, List.map_cons,
      List.find?_cons, find_flatMap P g pl L (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    split <;> simp_all

theorem fields_find {s : Elab.St} {E : TypeEnv} {k : CompositeKind} {tag f : String}
    {ci : CompositeInfo} {o : Nat} {t : CType}
    (hte : s.tenv = E) (hci : E.find? k tag = some ci)
    (hbits : ∀ b ∈ (s.bitFields.lookup (k, tag)).getD [], ∀ m ∈ ci.decl.members, m.name ≠ b.name)
    (hf : isRunMember f = false)
    (hm : memberOffset? E k tag f = some (o, t)) :
    ∃ fs i m, s.fields k tag = some fs ∧ fs.find? (·.name == f) = some (.plain i o m) ∧
      m.ty = t := by
  have hg : memberOffset?.go f ci.decl.members ci.offsets = some (o, t) := by
    simpa [memberOffset?, hci, bind, Option.bind] using hm
  obtain ⟨m, h1, h2⟩ := go_find f _ _ hg
  obtain ⟨i, h3⟩ := find_zip_idx (fun x : Member × Nat => x.1.name == f)
    (List.range ci.decl.members.length) _ (by simp; omega) h1
  have hfm : f ∈ ci.decl.members.map (·.name) := by
    have hz : (m, o) ∈ ci.decl.members.zip ci.offsets := List.mem_of_find?_eq_some h1
    have hmem : m ∈ ci.decl.members := (List.of_mem_zip hz).1
    have hname : m.name = f := by simpa using List.find?_some h1
    exact List.mem_map.2 ⟨m, hmem, hname⟩
  have hfs : s.fields k tag = some (((List.range ci.decl.members.length).zip
      (ci.decl.members.zip ci.offsets)).flatMap fun (i, m, off) =>
        if isRunMember m.name then (((s.bitFields.lookup (k, tag)).getD []).filter
          (·.run == m.name)).map (Field.bits i off ·)
        else [Field.plain i off m]) := by
    unfold St.fields; rw [hte, hci]
  refine ⟨_, i, m, hfs, ?_, h2⟩
  · rw [find_flatMap _ _ (fun (x : Nat × Member × Nat) => Field.plain x.1 x.2.2 x.2.1)]
    · rw [List.find?_map]
      have : ((fun (x : Field) => x.name == f) ∘ fun (x : Nat × Member × Nat) =>
          Field.plain x.1 x.2.2 x.2.1) = fun x => x.2.1.name == f := by
        funext x; rfl
      simp only [this]
      simp [h3]
    · rintro ⟨j, mj, oj⟩ hx
      have hmj : mj ∈ ci.decl.members := (List.of_mem_zip (List.of_mem_zip hx).2).1
      dsimp only
      split
      · rename_i hr
        have hne : (mj.name == f) = false := by
          simp only [beq_eq_false_iff_ne]
          intro e; rw [e, hf] at hr; cases hr
        simp only [Field.name, hne, Bool.false_eq_true, ↓reduceIte, List.find?_eq_none,
          List.mem_map, List.mem_filter, beq_iff_eq]
        rintro _ ⟨b, ⟨hb, -⟩, rfl⟩ e
        obtain ⟨m', hm', e'⟩ := List.mem_map.1 hfm
        exact hbits b hb m' hm' (e'.trans e.symm)
      · simp [Field.name]

/-! ### Members through anonymous structures and unions -/

/-- A member of the elaborator's as `PEnv.srcFields` has it. -/
def _root_.safecc.Front.Elab.Field.pair : Field → String × Option (Nat × CType)
  | .plain _ o m => (m.name, some (o, m.ty))
  | .bits _ _ b => (b.name, none)

theorem _root_.safecc.Front.Elab.Field.pair_fst (x : Field) : x.pair.1 = x.name := by cases x <;> rfl

theorem map_flatMap_zip {α β γ δ : Type} (F : α × β → List γ) (H : β → List δ) (p : γ → δ)
    (hF : ∀ a b, (F (a, b)).map p = H b) : ∀ (is : List α) (L : List β), L.length ≤ is.length →
    ((is.zip L).flatMap F).map p = L.flatMap H
  | _, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | i :: is, b :: L, h => by
    rw [List.zip_cons_cons, List.flatMap_cons, List.map_append, hF, List.flatMap_cons,
      map_flatMap_zip F H p hF is L (by simp at h; omega)]

theorem srcFields_eq {s : Elab.St} (hte : s.tenv = σ.tags) (hb : s.bitFields = σ.bits)
    (k : CompositeKind) (tag : String) :
    σ.srcFields k tag = (s.fields k tag).map (·.map Field.pair) := by
  unfold PEnv.srcFields St.fields
  rw [hte, hb]
  cases σ.tags.find? k tag with
  | none => rfl
  | some ci =>
    simp only [Option.map_some, Option.some.injEq]
    symm
    refine map_flatMap_zip _ _ _ (fun i x => ?_) _ _ (by simp; omega)
    dsimp only
    split <;> simp [Field.pair]

theorem go_of_mem (f : String) : ∀ (ms : List Member) (os : List Nat) {m : Member} {o : Nat},
    (m, o) ∈ ms.zip os → (ms.map (·.name)).Nodup → m.name = f →
    memberOffset?.go f ms os = some (o, m.ty)
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | m' :: ms, o' :: os, m, o, h, hnd, hf => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [memberOffset?.go]
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [hf]
    · have hne : (m'.name == f) = false := by
        simp only [beq_eq_false_iff_ne]
        intro e
        exact hnd.1 ⟨m, (List.of_mem_zip h).1, hf.trans e.symm⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact go_of_mem f ms os h hnd.2 hf

/-- An ordinary member among the elaborator's members of a type is a
member of the core type, at its offset. -/
theorem fields_plain {s : Elab.St} (hte : s.tenv = σ.tags)
    (hnd : ∀ ci ∈ σ.tags, (ci.decl.members.map (·.name)).Nodup) {k : CompositeKind} {tag : String}
    {L : List Field} {i o : Nat} {m : Member}
    (hfs : s.fields k tag = some L) (hx : Field.plain i o m ∈ L) :
    memberOffset? σ.tags k tag m.name = some (o, m.ty) ∧ isRunMember m.name = false := by
  unfold St.fields at hfs
  rw [hte] at hfs
  cases hci : σ.tags.find? k tag with
  | none => simp [hci] at hfs
  | some ci =>
    simp only [hci, Option.some.injEq] at hfs
    subst hfs
    obtain ⟨⟨j, mj, oj⟩, hz, hx⟩ := List.mem_flatMap.1 hx
    dsimp only at hx
    split at hx
    · obtain ⟨_, -, h⟩ := List.mem_map.1 hx
      cases h
    · rename_i hr
      simp only [List.mem_singleton, Field.plain.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      refine ⟨?_, by simpa using hr⟩
      have hz' := (List.of_mem_zip hz).2
      have := go_of_mem m.name _ _ hz' (hnd ci (List.mem_of_find?_eq_some hci)) rfl
      simp [memberOffset?, hci, this]

/-- A chain of members of the core program (`Expr.member`) from the
lvalue `e0` to `e`, at the offset `o` from it: the core lvalue the
elaborator gives for a member of an anonymous structure or union
(§6.7.2.1p13). -/
inductive MChain (E : TypeEnv) : Expr → Expr → Nat → Prop
  | one {e0 : Expr} {k : CompositeKind} {tag f : String} {o : Nat} {t : CType} :
      memberOffset? E k tag f = some (o, t) → MChain E e0 (.member e0 k tag f) o
  | step {e0 e : Expr} {k : CompositeKind} {tag f : String} {o o' : Nat} {t : CType} :
      memberOffset? E k tag f = some (o, t) → MChain E (.member e0 k tag f) e o' →
      MChain E e0 e (o + o')

theorem MChain.ext {E E' : TypeEnv} (hx : TExt E E') {e0 e : Expr} {o : Nat}
    (h : MChain E e0 e o) : MChain E' e0 e o := by
  induction h with
  | one hm => exact .one (memberOffset_ext hx hm)
  | step hm _ ih => exact .step (memberOffset_ext hx hm) ih

theorem MChain.simpleLv {E : TypeEnv} {e0 e : Expr} {o : Nat} (h : MChain E e0 e o) :
    simpleLv e = simpleLv e0 := by
  induction h with
  | one => rfl
  | step _ _ ih => exact ih

theorem shift_shift {M : Nat} (a o o' : Nat) : ((a + o) % M + o') % M = (a + (o + o')) % M := by
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem LEv.chain (hc : ctx.dm = dm) {e0 e : Expr} {o : Nat} (h : MChain ctx.tenv e0 e o) :
    ∀ {r : Mem → Except UB SV}, LEv dm ctx env e0 r →
    LEv dm ctx env e (fun m => (r m).bind fun v =>
      .ok (.ptr { v.toPtr with addr := (v.toPtr.addr + o) % 2 ^ (8 * dm.sizeofPointer) })) := by
  induction h with
  | one hm => exact fun hr => LEv.member hc hm hr
  | step hm _ ih =>
    intro r hr
    refine (ih (LEv.member hc hm hr)).mono fun m _ w hw => ?_
    obtain ⟨v, hv, hw⟩ := bind_ok.1 hw
    cases hw
    simp only [hv, Except.bind, SV.toPtr_ptr]
    rw [shift_shift]

/-- What a step of the loop of `selectMember` does for a member of the
core type that holds no bit-fields. -/
def SelStep (σ : PEnv) (s : Elab.St)
    (B : String → EV → StateT Elab.St (Except String) (ForInStep EV)) : Prop :=
  ∀ v k tag g o t, v.t = .composite k tag → memberOffset? σ.tags k tag g = some (o, t) →
    isRunMember g = false →
    B g v s = .ok (.yield { e := .member v.e k tag g, t := t, lv := true,
                            const := v.const || (σ.cq k tag g).const,
                            volatile := v.volatile || (σ.cq k tag g).volatile, temp := v.temp }, s)

theorem selForIn_yield {B : String → EV → StateT Elab.St (Except String) (ForInStep EV)} {g : String}
    {path : List String} {v v' : EV} {s : Elab.St} (h : B g v s = .ok (.yield v', s)) :
    forIn (g :: path) v B s = forIn path v' B s := by
  rw [List.forIn_cons]
  simp [bind, StateT.bind, h, Except.bind]

theorem selForIn_nil {B : String → EV → StateT Elab.St (Except String) (ForInStep EV)} {v : EV}
    {s : Elab.St} : forIn ([] : List String) v B s = .ok (v, s) := rfl

theorem findSome_map_rel {α β γ δ : Type} (p : α → β) (F : β → Option γ) (G : α → Option δ) :
    ∀ (L : List α), (∀ x ∈ L, F (p x) = none → G x = none) →
    ∀ {y : γ}, (∀ x ∈ L, F (p x) = some y → (G x).isSome) → (L.map p).findSome? F = some y →
      ∃ x ∈ L, F (p x) = some y ∧ L.findSome? G = G x
  | [], _, _, _, h => by simp at h
  | x :: L, h1, y, h2, h => by
    rw [List.map_cons, List.findSome?_cons] at h
    cases hx : F (p x) with
    | some y' =>
      rw [hx] at h
      cases h
      refine ⟨x, List.mem_cons_self, hx, ?_⟩
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (h2 x List.mem_cons_self hx)
      rw [List.findSome?_cons, hz]
    | none =>
      rw [hx] at h
      obtain ⟨z, hz, h3, h4⟩ := findSome_map_rel p F G L (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) h
      refine ⟨z, List.mem_cons_of_mem _ hz, h3, ?_⟩
      rw [List.findSome?_cons, h1 x List.mem_cons_self hx, h4]

/-- A step of `memberPath` on a member of the elaborator's. -/
def pathStep (s : Elab.St) (n : Nat) (f : String) : Field → Option (List String)
  | .plain _ _ m =>
    match isAnonMember m.name, m.ty with
    | true, .composite k' tag' => (memberPath s n k' tag' f).map (m.name :: ·)
    | _, _ => none
  | .bits .. => none

/-- A step of `PEnv.memberOf?` on a member of `PEnv.srcFields`. -/
def srcStep (σ : PEnv) (n : Nat) (k : CompositeKind) (tag f : String) :
    String × Option (Nat × CType) → Option (Option (Nat × CType × Qual))
  | (g, some (o, .composite k' tag')) =>
    if isAnonMember g then
      (σ.memberOf? n k' tag' f).map (·.map fun r => (o + r.1, r.2.1, (σ.cq k tag g).or r.2.2))
    else none
  | _ => none

/-- The member `f` the surface semantics finds (`PEnv.memberOf?`) is the
one the elaborator does (`memberPath`), through the same anonymous
structures and unions (§6.7.2.1p13); the loop of `selectMember` gives a
chain of core members to it, at its offset. -/
theorem memberOf_path {s : Elab.St} (hte : s.tenv = σ.tags) (hb : s.bitFields = σ.bits)
    (hflex : s.flex = σ.flex)
    (hnd : ∀ ci ∈ σ.tags, (ci.decl.members.map (·.name)).Nodup) :
    ∀ n k tag f, (σ.memberOf? n k tag f = none → memberPath s n k tag f = none) ∧
      ∀ o t c, σ.memberOf? n k tag f = some (some (o, t, c)) → ∃ path,
        memberPath s n k tag f = some path ∧ ∀ v : EV, v.t = .composite k tag → ∃ ce,
          MChain σ.tags v.e ce o ∧ ∀ B, SelStep σ s B →
            forIn path v B s = .ok ({ e := ce, t := t, lv := true, const := v.const || c.const,
                                      volatile := v.volatile || c.volatile, temp := v.temp }, s)
  | 0, k, tag, f => by simp [PEnv.memberOf?, memberPath]
  | n + 1, k, tag, f => by
    have hsf := srcFields_eq hte hb k tag
    cases hfs : s.fields k tag with
    | none =>
      rw [hfs] at hsf
      simp [PEnv.memberOf?, memberPath, hsf, hfs]
    | some L =>
      rw [hfs] at hsf
      simp only [Option.map_some] at hsf
      have hfind : (L.map Field.pair).find? (·.1 == f) = (L.find? (·.name == f)).map Field.pair := by
        rw [List.find?_map]
        have : ((fun x : String × Option (Nat × CType) => x.1 == f) ∘ Field.pair) =
            fun x => x.name == f := by funext x; simp [Field.pair_fst]
        rw [this]
      have hany : L.any (·.name == f) = (L.find? (·.name == f)).isSome := by
        cases h : L.find? (·.name == f) with
        | none => simpa [List.find?_eq_none] using h
        | some x =>
          have := List.find?_some h
          exact List.any_eq_true.2 ⟨x, List.mem_of_find?_eq_some h, this⟩
      cases hx : L.find? (·.name == f) with
      | some x =>
        rw [hx] at hany hfind
        have hp : memberPath s (n + 1) k tag f = some [f] := by
          simp [memberPath, hfs, hany]
        refine ⟨fun h => ?_, fun o t c h => ?_⟩
        · cases x <;> simp [PEnv.memberOf?, hsf, hfind, Field.pair] at h
        · cases x with
          | bits => simp [PEnv.memberOf?, hsf, hfind, Field.pair] at h
          | plain i o' m =>
            simp only [PEnv.memberOf?, hsf, hfind, Option.map_some, Field.pair,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hmn : m.name = f := by simpa [Field.name] using List.find?_some hx
            obtain ⟨hm, hr⟩ := fields_plain hte hnd hfs (List.mem_of_find?_eq_some hx)
            rw [hmn] at hm hr
            refine ⟨[f], hp, fun v hv => ⟨_, .one hm, fun B hB => ?_⟩⟩
            rw [selForIn_yield (hB v k tag f _ _ hv hm hr)]
            rfl
      | none =>
        rw [hx] at hany hfind
        by_cases hfl : ((σ.flex.lookup (k, tag)).map (·.1)) = some f
        · have hsurf : σ.memberOf? (n + 1) k tag f = some none := by
            simp only [PEnv.memberOf?, hsf, hfind, hfl, ↓reduceIte, Option.map_none]
          rw [hsurf]
          exact ⟨fun h => (by cases h), fun o t c h => (by cases h)⟩
        have hp : memberPath s (n + 1) k tag f = L.findSome? (pathStep s n f) := by
          simp [memberPath, hfs, hany, hflex, hfl]
          rfl
        have hsurf : σ.memberOf? (n + 1) k tag f = (L.map Field.pair).findSome? (srcStep σ n k tag f) := by
          simp only [PEnv.memberOf?, hsf, hfind, hfl, ↓reduceIte, Option.map_none]
          rfl
        have ih := fun k' tag' => memberOf_path hte hb hflex hnd n k' tag' f
        have hA : ∀ x ∈ L, srcStep σ n k tag f x.pair = none → pathStep s n f x = none := by
          intro x _ h
          cases x with
          | bits => rfl
          | plain i o m =>
            simp only [Field.pair] at h
            simp only [pathStep]
            cases ha : isAnonMember m.name <;> cases hty : m.ty <;>
              simp only [hty, ha, srcStep, Bool.false_eq_true, ↓reduceIte] at h ⊢
            rename_i k' tag'
            simp only [Option.map_eq_none_iff] at h
            simp [(ih k' tag').1 h]
        rw [hsurf, hp]
        refine ⟨fun h => ?_, fun o t c h => ?_⟩
        · rw [List.findSome?_eq_none_iff] at h ⊢
          exact fun x hxL => hA x hxL (h _ (List.mem_map_of_mem hxL))
        · have hB : ∀ x ∈ L, srcStep σ n k tag f x.pair = some (some (o, t, c)) →
              ∃ i o' m k' tag' o'' c' path', x = .plain i o' m ∧ isAnonMember m.name = true ∧
                m.ty = .composite k' tag' ∧ o = o' + o'' ∧ c = (σ.cq k tag m.name).or c' ∧
                σ.memberOf? n k' tag' f = some (some (o'', t, c')) ∧
                memberPath s n k' tag' f = some path' ∧
                pathStep s n f x = some (m.name :: path') := by
            intro x _ h
            cases x with
            | bits => simp [Field.pair, srcStep] at h
            | plain i o' m =>
              simp only [Field.pair] at h
              cases ha : isAnonMember m.name <;> cases hty : m.ty <;>
                simp only [hty, ha, srcStep, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
              rename_i k' tag'
              obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.1 h
              obtain ⟨⟨o'', t', c'⟩, rfl, h⟩ := Option.map_eq_some_iff.1 h
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨path', hp', -⟩ := (ih k' tag').2 _ _ _ hr
              exact ⟨i, o', m, k', tag', o'', c', path', rfl, ha, hty, rfl, rfl, hr, hp',
                by simp [pathStep, ha, hty, hp']⟩
          obtain ⟨x, hxL, h1, h2⟩ := findSome_map_rel Field.pair _ (pathStep s n f) L hA
            (fun x hx h => by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h'⟩ := hB x hx h
              simp [h']) h
          obtain ⟨i, o', m, k', tag', o'', c', path', rfl, ha, hty, rfl, rfl, hr, hp', hst⟩ :=
            hB _ hxL h1
          refine ⟨m.name :: path', h2.trans hst, fun v hv => ?_⟩
          obtain ⟨hm, hrun⟩ := fields_plain hte hnd hfs hxL
          rw [hty] at hm
          obtain ⟨_, hp'', hw⟩ := (ih k' tag').2 _ _ _ hr
          rw [hp''] at hp'
          cases hp'
          obtain ⟨ce, hch, hfor⟩ := hw
            { e := .member v.e k tag m.name, t := .composite k' tag', lv := true,
              const := v.const || (σ.cq k tag m.name).const,
              volatile := v.volatile || (σ.cq k tag m.name).volatile, temp := v.temp } rfl
          refine ⟨ce, .step hm hch, fun B hB => ?_⟩
          rw [selForIn_yield (hB v k tag m.name _ _ hv hm hrun), hfor B hB]
          simp [Bool.or_assoc]

/-- The elaborator's structure and union types are those of `σ`: what
it reads to find a member (`selectMember`, §6.5.2.3p3). -/
structure MemAgrees (σ : PEnv) (s : Elab.St) : Prop where
  comps : defineAll s.dm s.composites.toList [] = some σ.tags
  tenv : s.tenv = σ.tags
  bits : s.bitFields = σ.bits
  bitsOk : ∀ k tag ci, σ.tags.find? k tag = some ci → ∀ b ∈ (σ.bits.lookup (k, tag)).getD [],
    ∀ m ∈ ci.decl.members, m.name ≠ b.name
  flex : FlexAg σ s
  quals : ∀ k tag f, (s.memberQuals.lookup (k, tag, f)).getD (false, false) =
    ((σ.cq k tag f).const, (σ.cq k tag f).volatile)

theorem PAgrees.mem {s : Elab.St} (h : PAgrees dm σ s ctx env) : MemAgrees σ s :=
  ⟨h.comps, h.tenv, h.bits, h.bitsOk, h.flex, h.quals⟩

/-- The elaborator on `E.f` and `E->f` where the surface semantics has
the ordinary member `f` (`PEnv.member?`), maybe of an anonymous
structure or union (§6.7.2.1p13): a chain of core members to it, at its
offset, with the qualifiers the surface semantics says. -/
theorem selectMember_mem {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} {c : Qual} {x : EV × Elab.St}
    (ha : MemAgrees σ s) (hv : v.t = .composite k tag)
    (hm : σ.member? k tag f = some (o, t, c)) (h : selectMember v f s = .ok x) :
    ∃ ce, MChain σ.tags v.e ce o ∧
      x = (({ e := ce, t := t, lv := true, const := v.const || c.const,
              volatile := v.volatile || c.volatile, temp := v.temp } : EV), s) := by
  have hnd := defineAll_nodup _ _ _ ha.comps (by simp)
  have hm' : σ.memberOf? fuel k tag f = some (some (o, t, c)) := by
    unfold PEnv.member? at hm
    split at hm <;> cases hm
    assumption
  obtain ⟨path, hpath, hw⟩ := (memberOf_path ha.tenv ha.bits ha.flex.1 hnd fuel k tag f).2 _ _ _ hm'
  obtain ⟨ce, hch, hfor⟩ := hw v hv
  refine ⟨ce, hch, ?_⟩
  unfold selectMember at h
  simp only [hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, hpath,
    pure, Except.pure] at h
  rw [hfor _ ?_] at h
  · simpa [StateT.pure, pure, Except.pure] using h.symm
  · intro w k' tag' g o' t' hw' hm2 hr
    obtain ⟨ci, hci⟩ : ∃ ci, σ.tags.find? k' tag' = some ci := by
      cases h : σ.tags.find? k' tag' with
      | none => simp [memberOffset?, h] at hm2
      | some ci => exact ⟨ci, rfl⟩
    have hbits : ∀ b ∈ (s.bitFields.lookup (k', tag')).getD [], ∀ m ∈ ci.decl.members,
        m.name ≠ b.name := by rw [ha.bits]; exact ha.bitsOk k' tag' ci hci
    obtain ⟨fs, i, m, hfs, hfind, hty⟩ := fields_find ha.tenv hci hbits hr hm2
    rcases hfx : s.flex.lookup (k', tag') with _ | ⟨x, r⟩
    · simp [hw', hfx, memberQual, ha.quals k' tag' g, hfs, hfind, hty, bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
        Except.bind]
    · have hxg := ha.flex.ne hm2 x r hfx
      simp [hw', hfx, hxg, memberQual, ha.quals k' tag' g, hfs, hfind, hty, bind,
        StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
        Except.bind]

/-- A member that is no bit-field is not marked (`Elab.markSrc`). -/
theorem selectMarked_mem {e : Ast.Expr} {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} {c : Qual} {x : EV × Elab.St}
    (ha : MemAgrees σ s) (hv : v.t = .composite k tag) (hm : σ.member? k tag f = some (o, t, c))
    (h : (selectMember v f >>= fun m => markSrc e v.e m) s = .ok x) : selectMember v f s = .ok x := by
  obtain ⟨⟨m, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ce, -, hx⟩ := selectMember_mem ha hv hm h1
  rw [h1, hx]
  cases hx
  cases h
  rfl

/-- The elaborator on `E.f` and `E->f` where `f` is the flexible array member of the
structure (`PEnv.flexOf?`, §6.7.2.1p18): an array of unknown size at its offset, found
by the address of the structure as an array of `unsigned char`. -/
theorem selectMember_flex {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} {c : Qual} {x : EV × Elab.St}
    (ha : MemAgrees σ s) (hv : v.t = .composite k tag)
    (hm : σ.flexOf? k tag f = some (o, t, c)) (h : selectMember v f s = .ok x) :
    x = (({ e := .deref (.cast (.pointer {} (.int .uchar)) (.pointer {} t)
                  (.ptrAdd (.int .uchar) (.cast (.pointer {} (.composite k tag)) (.pointer {} (.int .uchar)) (.addrOf v.e))
                    (.intConst (ptrdiffKind s.dm) o))),
              t := .array t 0, lv := true, const := v.const || c.const,
              volatile := v.volatile || c.volatile, temp := v.temp } : EV), s) := by
  unfold PEnv.flexOf? at hm
  split at hm
  rotate_left
  · cases hm
  rename_i x0 t0 c0 v0 off hfx
  split at hm
  rotate_left
  · cases hm
  rename_i hxf
  subst hxf
  cases hm
  obtain ⟨ci, hci, -, -⟩ := ha.flex.2 k tag _ _ hfx
  rw [← ha.flex.1] at hfx
  have hfs : ∃ fs, s.fields k tag = some fs := by
    unfold Elab.St.fields
    rw [ha.tenv, hci]
    exact ⟨_, rfl⟩
  obtain ⟨fs, hfs⟩ := hfs
  have hpath : memberPath s fuel k tag x0 = some [x0] := by
    unfold fuel memberPath
    simp [hfs, hfx]
  unfold selectMember at h
  simp only [hv, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, hpath,
    pure, Except.pure] at h
  simpa [forIn, ForIn.forIn, hv, hfx, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, Except.bind] using h.symm

/-- `selectMember_flex` with the mark for bit-fields, which it does not get. -/
theorem selectMarked_flex {e : Ast.Expr} {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} {c : Qual} {x : EV × Elab.St}
    (ha : MemAgrees σ s) (hv : v.t = .composite k tag) (hm : σ.flexOf? k tag f = some (o, t, c))
    (h : (selectMember v f >>= fun m => markSrc e v.e m) s = .ok x) : selectMember v f s = .ok x := by
  obtain ⟨⟨m, s1⟩, h1, h⟩ := bind_ok.1 h
  have hx := selectMember_flex ha hv hm h1
  rw [h1, hx]
  cases hx
  cases h
  rfl

theorem selectMember_agree {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} {c : Qual} {x : EV × Elab.St}
    (ha : PAgrees dm σ s ctx env) (hv : v.t = .composite k tag)
    (hm : σ.member? k tag f = some (o, t, c)) (h : selectMember v f s = .ok x) :
    ∃ ce, MChain ctx.tenv v.e ce o ∧
      x = (({ e := ce, t := t, lv := true, const := v.const || c.const,
              volatile := v.volatile || c.volatile, temp := v.temp } : EV), s) := by
  obtain ⟨ce, hch, hx⟩ := selectMember_mem ha.mem hv hm h
  exact ⟨ce, hch.ext ha.ctenv, hx⟩

theorem selectMarked_agree {e : Ast.Expr} {s : Elab.St} {v : EV} {k : CompositeKind} {tag f : String}
    {o : Nat} {t : CType} {c : Qual} {x : EV × Elab.St}
    (ha : PAgrees dm σ s ctx env) (hv : v.t = .composite k tag)
    (hm : σ.member? k tag f = some (o, t, c))
    (h : (selectMember v f >>= fun m => markSrc e v.e m) s = .ok x) :
    ∃ ce, MChain ctx.tenv v.e ce o ∧
      x = (({ e := ce, t := t, lv := true, const := v.const || c.const,
              volatile := v.volatile || c.volatile, temp := v.temp } : EV), s) := by
  exact selectMember_agree ha hv hm (selectMarked_mem ha.mem hv hm h)

set_option maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
theorem elab_ptr (hs : PSane dm) (hc : ctx.dm = dm) :
    ∀ (e : Ast.Expr) (n : Nat) {s : Elab.St} {c : Cl} {v : EV} {s' : Elab.St},
      PAgrees dm σ s ctx env → pty dm σ e = some c →
      elabExpr n e s = .ok (v, s') → PRes dm σ ctx env e s v s' c
  | e, 0, s, c, v, s', ha, ht, he => by
    rw [elabExpr] at he
    simp [err, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, Except.bind] at he
    split at he <;> cases he
  | .const (.int x k'), n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      el_simp at he
      cases he
      exact ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, (REv.const hc hin).mono fun m _ w hw => by
        simpa [ev, pure, Except.pure] using hw⟩
    · cases ht
  | .const (.char x k'), n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · rename_i hin
      cases ht
      rw [elabExpr] at he
      el_simp at he
      cases he
      exact ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, (REv.const hc hin).mono fun m _ w hw => by
        simpa [ev, pure, Except.pure] using hw⟩
    · cases ht
  | .paren e, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    rw [elabExpr] at he
    el_simp at he
    have h := elab_ptr hs hc e n ha ht he
    cases c with
    | lv t q =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.mono fun m _ w hw => by simpa [ev] using hw⟩
    | rv t =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨h1, h2, h3, h4, h5, h6.mono fun m _ w hw => by simpa [ev] using hw⟩
  | .ident x, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · cases ht
    rename_i hres
    rw [elabExpr] at he
    split at he <;> try contradiction
    · rename_i hx; cases hx; simp [reserved] at hres
    rename_i hx
    cases hx
    simp only [lookupId] at he
    el_simp at he
    cases hσ : σ.ids x with
    | none => simp [hσ] at ht
    | some d =>
      cases d with
      | obj t q p =>
        simp only [hσ] at ht
        split at ht
        · rename_i hot
          cases ht
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hot
          obtain ⟨core, qt, st, hf, hq, hcq, hv, hl⟩ := ha.obj x t q p hσ
          rw [hot.2] at hv
          rw [hf] at he
          have hv0 : (v.e = .var core ∧ v.t = t ∧ v.lv = true ∧ v.volatile = false ∧
              v.fn = false ∧ v.bits = none ∧ v.const = q.const) ∧ PKeeps s s' := by
            cases st
            · simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure, pure, Except.pure] at he
              cases he
              exact ⟨⟨rfl, hq, rfl, hv, rfl, rfl, hcq⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩⟩
            · simp only [↓reduceIte, noteRef, StateT.bind, modify, modifyGet,
                MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure, pure, Except.pure, bind,
                Except.bind] at he
              cases he
              exact ⟨⟨rfl, hq, rfl, hv, rfl, rfl, hcq⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl⟩⟩
          obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hk⟩ := hv0
          refine ⟨hk, h5, h6, h3, h2, h7, h4, ?_⟩
          rw [h1]
          exact (LEv.var hl).mono fun m _ w hw => by simpa [ev, hσ, pure, Except.pure] using hw
        · cases ht
      | enumC w =>
        simp only [hσ] at ht
        split at ht
        · rename_i hin
          cases ht
          rw [ha.enum x w hσ] at he
          simp only [StateT.pure, pure, Except.pure] at he
          cases he
          exact ⟨PKeeps.refl _, rfl, rfl, rfl, rfl, (REv.const hc hin).mono fun m _ u hu => by
            simpa [ev, hσ, pure, Except.pure] using hu⟩
        · cases ht
      | fn _ _ _ | tdef _ _ => simp [hσ] at ht
  | .unary op e, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    cases hpe : pty dm σ e with
    | none => simp [hpe] at ht
    | some ce =>
    simp only [hpe] at ht
    rw [elabExpr] at he
    split at he <;> try contradiction
    all_goals (rename_i hx; cases hx)
    · -- `&e`
      simp only [ite_true] at ht
      cases ce with
      | rv _ => cases ht
      | lv t q =>
      cases ht
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩ := elab_ptr hs hc e n ha hpe h1
      simp only [f1, b1, l1, Bool.false_eq_true, ite_false, Option.isSome_none] at he
      split at he
      · exact absurd he err_bind_ok
      simp only [StateT.get, StateT.bind, bind, pure, Except.bind, Except.pure] at he
      split at he
      · exact absurd he err_bind_ok
      simp only [StateT.get, StateT.bind, bind, StateT.pure, pure, Except.bind, Except.pure,
        (ha.keep k1).guard, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨k1, rfl, rfl, rfl, by simp [t1, q1, vol1, pty_vol e hpe], (REv.addrOf ev1).mono fun m _ w hw => ?_⟩
      simpa [ev] using hw
    · -- `*e`
      simp only [show ("*" : String) ≠ "&" by decide, ite_false, ite_true] at ht
      el_simp at he
      obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_ptr hs hc e n ha hpe h1).rval hs hc ha hpe h2
      have hw := (pty_wf e hpe).vt
      have hg : s1.guard = false := k1.guard.trans ha.guard
      split at ht
      · rename_i q t hvt
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
          Bool.not_eq_true'] at ht
        obtain ⟨⟨hot, hqv⟩, rfl⟩ := ht
        rw [hvt] at t1 ev1 hw
        have hnf : isFunc t = false := by cases t <;> simp_all [objTy, isFunc, funTy]
        have hnv : (t == .void) = false := by cases t <;> first | rfl | simp [objTy] at hot
        unfold derefEV at he
        simp only [t1, hnf, hnv, Bool.false_eq_true, ite_false, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, hg, Bool.false_and] at he
        cases he
        have hl : LEv dm ctx env (.deref v1.e) (fun m => ev dm σ m (.unary "*" e)) :=
          (LEv.deref ev1.numP).mono fun m _ w hw' => by
            simpa only [ev, String.reduceEq, ite_false, ite_true, pvalN_def, bind_pure] using hw'
        exact ⟨k1, rfl, rfl, rfl, rfl, rfl, hqv, hl⟩
      · cases ht
    · -- `!e`
      simp only [show ("!" : String) ≠ "&" by decide, show ("!" : String) ≠ "*" by decide,
        ite_false] at ht
      split at ht
      · rename_i k hvt
        simp only [show ("!" : String) ≠ "+" by decide, show ("!" : String) ≠ "-" by decide,
          show ("!" : String) ≠ "~" by decide, or_self, ite_false, ite_true,
          Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_ptr hs hc e n ha hpe h1).rval hs hc ha hpe h2
        rw [hvt] at t1 ev1
        simp only [requireScalar_int t1, truth_int t1] at he
        cases he
        refine ⟨k1, rfl, rfl, rfl, rfl, (REv.lnot hs.sane ev1).mono fun m _ w hw => ?_⟩
        simp only [ev, show ("!" : String) ≠ "&" by decide, show ("!" : String) ≠ "*" by decide,
          show ("!" : String) ≠ "-" by decide, show ("!" : String) ≠ "~" by decide, ite_false,
          ite_true, pval_def, pvalN_def] at hw
        obtain ⟨a, ha', hb⟩ := mbind_ok.1 hw
        simp only [ha', Except.bind]
        exact hb
      · cases ht
    · -- `+e`, `-e`, `~e`
      rename_i hn1 hn2 hn3
      have e1 : (op = "&") = False := eq_false hn1
      have e2 : (op = "*") = False := eq_false hn2
      simp only [e1, e2, ↓reduceIte] at ht
      split at ht
      · rename_i k hvt
        have hop : op = "+" ∨ op = "-" ∨ op = "~" := by
          by_cases hc' : op = "+" ∨ op = "-" ∨ op = "~"
          · exact hc'
          · simp only [hc', ↓reduceIte] at ht
            split at ht
            · exact absurd ‹_› hn3
            · cases ht
        simp only [hop, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        el_simp at he
        obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨v1, s1⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨k1, l1, f1, t1, ev1⟩ := (elab_ptr hs hc e n ha hpe h1).rval hs hc ha hpe h2
        rw [hvt] at t1 ev1
        have hf : isFloat v1.t = false := by rw [t1]; rfl
        simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, kindOf_int t1,
          StateT.bind] at he
        have hd : s.dm = dm := ha.dm
        have evk := REv.toKind hs.sane hc t1 ev1 (hk := promote_notChar dm k) (k := dm.promote k)
        rcases hop with rfl | rfl | rfl
        · simp only [↓reduceIte, beq_self_eq_true, hd] at he
          cases he
          refine ⟨k1, rfl, rfl, rfl, rfl, evk.mono fun m _ w hw => ?_⟩
          simp only [ev, show ("+" : String) ≠ "&" by decide, show ("+" : String) ≠ "*" by decide,
            show ("+" : String) ≠ "-" by decide, show ("+" : String) ≠ "~" by decide,
            show ("+" : String) ≠ "!" by decide, ite_false, pval_def, pvalN_def] at hw
          simp only [hpe, Option.map_some, hvt] at hw
          obtain ⟨a, ha', hb⟩ := mbind_ok.1 hw
          simp only [ha', Except.bind]
          exact hb
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("-" == "+") = false by decide,
            Bool.false_eq_true] at he
          cases he
          refine ⟨k1, rfl, rfl, rfl, rfl, (REv.neg hs.sane hc evk (promote_notChar dm k)).mono fun m _ w hw => ?_⟩
          simp only [ev, show ("-" : String) ≠ "&" by decide, show ("-" : String) ≠ "*" by decide,
            ite_false, ite_true, pval_def, pvalN_def] at hw
          simp only [hpe, Option.map_some, hvt] at hw
          obtain ⟨a, ha', hb⟩ := mbind_ok.1 hw
          simp only [ha', Except.bind]
          exact hb
        · simp only [↓reduceIte, beq_self_eq_true, hd, show ("~" == "+") = false by decide,
            show ("~" == "-") = false by decide, Bool.false_eq_true] at he
          cases he
          refine ⟨k1, rfl, rfl, rfl, rfl, (REv.bnot hs.sane hc evk (promote_notChar dm k)).mono fun m _ w hw => ?_⟩
          simp only [ev, show ("~" : String) ≠ "&" by decide, show ("~" : String) ≠ "*" by decide,
            show ("~" : String) ≠ "-" by decide, ite_false, ite_true, pval_def, pvalN_def] at hw
          simp only [hpe, Option.map_some, hvt] at hw
          obtain ⟨a, ha', hb⟩ := mbind_ok.1 hw
          simp only [ha', Except.bind]
          exact hb
      · cases ht
  | .comma a b, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · rename_i ca cb hpa hpb
      cases ht
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨ka, -, -, -, eva⟩ := (elab_ptr hs hc a n ha hpa h1).rval hs hc ha hpa h2
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨kb, -, -, tb, evb⟩ := (elab_ptr hs hc b n (ha.keep ka) hpb h3).rval hs hc (ha.keep ka) hpb h4
      cases he
      refine ⟨ka.trans kb, rfl, rfl, rfl, tb, (REv.comma eva evb).mono fun m _ w hw => ?_⟩
      simp only [ev, pval_def, pvalN_def] at hw
      obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
      simp only [hx, Except.bind]
      exact hw
    · cases ht
  | .cond c0 a b, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · rename_i cc ca cb hpc hpa hpb
      split at ht
      · rename_i kc ka kb hvc hva hvb
        cases ht
        rw [elabExpr] at he
        el_simp at he
        obtain ⟨⟨c1, sc1⟩, h1, he⟩ := bind_ok.1 he
        obtain ⟨⟨c2, sc2⟩, h2, he⟩ := bind_ok.1 he
        obtain ⟨kc', -, -, tc, evc⟩ := (elab_ptr hs hc c0 n ha hpc h1).rval hs hc ha hpc h2
        rw [hvc] at tc evc
        simp only [requireScalar_int tc, truth_int tc] at he
        obtain ⟨⟨a0, sa0⟩, h3, he⟩ := bind_ok.1 he
        obtain ⟨⟨a1, sa1⟩, h4, he⟩ := bind_ok.1 he
        have ha1 := ha.keep kc'
        obtain ⟨ka', -, -, tA, evA⟩ := (elab_ptr hs hc a n ha1 hpa h3).rval hs hc ha1 hpa h4
        obtain ⟨⟨b0, sb0⟩, h5, he⟩ := bind_ok.1 he
        obtain ⟨⟨b1, sb1⟩, h6, he⟩ := bind_ok.1 he
        obtain ⟨kb', -, -, tB, evB⟩ :=
          (elab_ptr hs hc b n (ha1.keep ka') hpb h5).rval hs hc (ha1.keep ka') hpb h6
        rw [hva] at tA evA
        rw [hvb] at tB evB
        have hk := kc'.trans (ka'.trans kb')
        simp only [tA, tB, isFloat, isArith, Bool.or_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, ha.dm, StateT.pure, pure, Except.pure] at he
        cases he
        refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
        refine (REv.cond evc (REv.toKind hs.sane hc tA evA (hk := commonKind_notChar ..))
          (REv.toKind hs.sane hc tB evB (hk := commonKind_notChar ..))).mono
          fun m _ w hw => ?_
        simp only [ev, pval_def, pvalN_def] at hw
        simp only [hpa, hpb, Option.map_some, hva, hvb] at hw
        obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
        simp only [hx, Except.bind]
        split at hw
        · rename_i hx0
          simp only [hx0, ite_true]
          obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
          simp only [hy]
          exact hw
        · rename_i hx0
          simp only [hx0, ite_false, Bool.false_eq_true]
          obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
          simp only [hy]
          exact hw
      · cases ht
    · cases ht
  | .member e arrow f, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · rename_i ce hpe
      split at ht
      · rename_i k tag q hb
        split at ht
        · rename_i o t c' hm
          simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
            Bool.not_eq_true', Qual.or_volatile, Bool.or_eq_false_iff] at ht
          obtain ⟨⟨hot, hqv⟩, rfl⟩ := ht
          cases arrow with
          | false =>
            cases ce with
            | rv _ => simp [Cl.base] at hb
            | lv t0 q0 =>
              simp only [Cl.base, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              rw [elabExpr] at he
              el_simp at he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
              obtain ⟨k1, f1, b1, l1, t1, q1, vol1, ev1⟩ := elab_ptr hs hc e n ha hpe h1
              have ha1 := ha.keep k1
              dsimp only at he
              simp only [l1, t1, StateT.pure, pure, Except.pure] at he
              obtain ⟨ce1, hch, hx⟩ := selectMarked_agree ha1 t1 hm he
              cases hx
              refine ⟨k1, rfl, rfl, rfl, rfl, by simp [q1], by simp [vol1, hqv.2], ?_⟩
              refine (LEv.chain hc hch ev1).mono fun m _ w hw => ?_
              simp only [ev] at hw
              simp only [hpe, Option.bind_some, Cl.base, Bool.false_eq_true, ↓reduceIte, hm] at hw
              exact hw
          | true =>
            simp only [Cl.base, ↓reduceIte] at hb
            split at hb
            · rename_i q' t' hvt
              simp only [Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              have hw := (pty_wf e hpe).vt
              rw [hvt] at hw
              replace hw := objTy_ptr_comp hw
              rw [elabExpr] at he
              el_simp at he
              obtain ⟨⟨v0, s0⟩, h1, he⟩ := bind_ok.1 he
              simp only [↓reduceIte] at h1
              obtain ⟨⟨va, sa⟩, h2, h1⟩ := bind_ok.1 h1
              obtain ⟨⟨vb, sb⟩, h3, h1⟩ := bind_ok.1 h1
              obtain ⟨kb, lb, fb, tb, evb⟩ := (elab_ptr hs hc e n ha hpe h2).rval hs hc ha hpe h3
              have hab := ha.keep kb
              rw [hvt] at tb evb
              dsimp only at h1
              rw [derefEV_eq tb (σ := σ) (by simpa using hw) sb hab.guard] at h1
              cases h1
              dsimp only at he
              obtain ⟨ce1, hch, hx⟩ := selectMarked_agree hab rfl hm he
              cases hx
              refine ⟨kb, rfl, rfl, rfl, rfl, rfl, by simpa using hqv, ?_⟩
              refine (LEv.chain hc hch (LEv.deref evb)).mono
                fun m _ w hw => ?_
              simp only [ev] at hw
              simp only [hpe, Option.bind_some, Cl.base, ↓reduceIte, hvt, hm] at hw
              simp only [pval, hpe]
              exact hw
            · cases hb
        · cases ht
      · cases ht
    · cases ht
  | .string _, _ + 1, _, _, _, _, _, ht, _
  | .generic .., _ + 1, _, _, _, _, _, ht, _
  | .call .., _ + 1, _, _, _, _, _, ht, _
  | .postfix .., _ + 1, _, _, _, _, _, ht, _
  | .trailing .., _ + 1, _, _, _, _, _, ht, _ | .compound .., _ + 1, _, _, _, _, _, ht, _
  | .prefix .., _ + 1, _, _, _, _, _, ht, _
  | .sizeofE _, _ + 1, _, _, _, _, _, ht, _
  | .sizeofT _, _ + 1, _, _, _, _, _, ht, _
  | .alignofT _, _ + 1, _, _, _, _, _, ht, _
  | .cast .., _ + 1, _, _, _, _, _, ht, _
  | .assign .., _ + 1, _, _, _, _, _, ht, _
  | .const (.kw _), _ + 1, _, _, _, _, _, ht, _
  | .const (.ident _), _ + 1, _, _, _, _, _, ht, _
  | .const (.float _), _ + 1, _, _, _, _, _, ht, _
  | .const (.str ..), _ + 1, _, _, _, _, _, ht, _
  | .const (.punct _), _ + 1, _, _, _, _, _, ht, _ => by simp [pty] at ht
  | .index a i, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · rename_i ca ci hpa hpi
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      have Ra := elab_ptr hs hc a n ha hpa h1
      obtain ⟨ka, -, -, tA, evA⟩ := Ra.rval hs hc ha hpa h2
      obtain ⟨⟨i0, si0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨i1, si1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨ki, -, -, tI, evI⟩ := (elab_ptr hs hc i n (ha.keep ka) hpi h3).rval hs hc (ha.keep ka) hpi h4
      have hk := ka.trans ki
      have hg : si1.guard = false := hk.guard.trans ha.guard
      have hd : si1.dm = dm := hk.dm.trans ha.dm
      obtain ⟨⟨i2, si2⟩, h5, he5⟩ := bind_ok.1 he
      clear he
      have hi : i2 = i1 ∧ si2 = si1 := by
        revert h5
        dsimp only
        generalize a0.t = T
        generalize a1.e = E
        intro h5
        split at h5
        · simp [StateT.get, bind, StateT.bind, hg, pure,
            StateT.pure, Except.pure, Except.bind] at h5
          exact ⟨h5.1.symm, h5.2.symm⟩
        · rename_i p
          simp only [StateT.get, bind, StateT.bind, pure,
            Except.pure, Except.bind] at h5
          cases hL : List.lookup p si1.counts with
          | none =>
            simp only [hL, StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
            exact ⟨h5.1.symm, h5.2.symm⟩
          | some ck =>
            simp only [hL, hg, Bool.false_eq_true, ite_false, StateT.pure, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at h5
            exact ⟨h5.1.symm, h5.2.symm⟩
        · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
          exact ⟨h5.1.symm, h5.2.symm⟩
      obtain ⟨hi1, hi2⟩ := hi
      subst i2 si2
      obtain ⟨⟨p1, sp1⟩, h6, he⟩ := bind_ok.1 he5
      have hwa := (pty_wf a hpa).vt
      have hwi := (pty_wf i hpi).vt
      split at ht
      · rename_i q t ki' hva hvi
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
          Bool.not_eq_true'] at ht
        obtain ⟨⟨hot, hqv⟩, rfl⟩ := ht
        rw [hva] at tA evA
        rw [hvi] at tI evI
        rw [addEV_pi tA tI, ptrPlus_eq hs tA tI hot false si1 (ha.keep hk)] at h6
        cases h6
        simp only [Bool.false_eq_true, ite_false] at he
        rw [derefEV_eq (p := { e := .ptrAdd t a1.e i1.e, t := a1.t }) tA hot si1 hg] at he
        cases he
        obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos t hot
        refine ⟨hk, rfl, rfl, rfl, rfl, rfl, hqv, ?_⟩
        refine (LEv.deref (REv.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evA.numP evI)).mono fun m _ w hw => ?_
        simp only [ev, pval_def, pvalN_def] at hw
        simp only [hpa, Option.map_some, hva] at hw
        exact hw
      · rename_i ki' q t hva hvi
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
          Bool.not_eq_true'] at ht
        obtain ⟨⟨hot, hqv⟩, rfl⟩ := ht
        rw [hva] at tA evA
        rw [hvi] at tI evI
        rw [addEV_ip tA tI, ptrPlus_eq hs tI tA hot false si1 (ha.keep hk)] at h6
        cases h6
        simp only [Bool.false_eq_true, ite_false] at he
        rw [derefEV_eq (p := { e := .ptrAdd t i1.e a1.e, t := i1.t }) tI hot si1 hg] at he
        cases he
        obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos t hot
        refine ⟨hk, rfl, rfl, rfl, rfl, rfl, hqv, ?_⟩
        refine (LEv.deref (REv.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evI.numP evA)).mono fun m _ w hw => ?_
        simp only [ev, pval_def, pvalN_def] at hw
        simp only [hpa, hpi, Option.map_some, hva, hvi] at hw
        obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
        obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
        simp only [hx, hy, Except.bind]
        exact hw
      · cases ht
    · cases ht
  | .binary op a b, n + 1, s, c, v, s', ha, ht, he => by
    simp only [pty] at ht
    split at ht
    · rename_i ca cb hpa hpb
      rw [elabExpr] at he
      el_simp at he
      obtain ⟨⟨a0, sa0⟩, h1, he⟩ := bind_ok.1 he
      obtain ⟨⟨a1, sa1⟩, h2, he⟩ := bind_ok.1 he
      obtain ⟨kpa, -, -, tA, evA⟩ := (elab_ptr hs hc a n ha hpa h1).rval hs hc ha hpa h2
      obtain ⟨⟨b0, sb0⟩, h3, he⟩ := bind_ok.1 he
      obtain ⟨⟨b1, sb1⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨kpb, -, -, tB, evB⟩ := (elab_ptr hs hc b n (ha.keep kpa) hpb h3).rval hs hc (ha.keep kpa) hpb h4
      have hk := kpa.trans kpb
      have hg : sb1.guard = false := hk.guard.trans ha.guard
      have hd : sb1.dm = dm := hk.dm.trans ha.dm
      have hwa := (pty_wf a hpa).vt
      have hwb := (pty_wf b hpb).vt
      clear h1 h2 h3 h4
      have hfo : fltOps op a1 b1 = false := by
        rcases hva : ca.vt <;> rcases hvb : cb.vt <;>
          simp_all [fltOps, isFloat, isArith, isInt]
      simp only [hfo, Bool.false_eq_true, ↓reduceIte] at he
      -- `+`: whatever the operands, without the checks of the safe profile, `addEV`
      have hadd : op = .add → addEV a1 b1 sb1 = .ok (v, s') := by
        rintro rfl
        dsimp only at he
        simp only [StateT.get, bind, StateT.bind, pure,
          Except.pure, Except.bind] at he
        revert he
        generalize a1.t = TA
        generalize a1.e = EA
        generalize b1.e = EB
        intro he
        split at he
        · rename_i q pt t p k x
          cases hL : List.lookup p sb1.counts with
          | none => simpa [hL] using he
          | some ck => simpa [hL, hg] using he
        · exact he
      split at ht
      · -- two integers
        rename_i _ _ ka kb hva hvb
        rw [hva] at tA evA
        rw [hvb] at tB evB
        cases op
        all_goals simp only [Option.some.injEq] at ht
        all_goals subst ht
        all_goals try (have he := hadd rfl; simp only [addEV] at he)
        all_goals try dsimp only at he
        all_goals simp only [arithOp, cmpOp, tA, tB, isArith, isInt, isFloat, Bool.true_and,
          Bool.or_false, ↓reduceIte, arithBinop_int tA tB, intBinop_eq tA tB, cmpEV_int tA tB,
          requireScalar_int tA, requireScalar_int tB, truth_int tA, truth_int tB, hd,
          DataModel.ArithOp.isShift, Bool.false_eq_true, StateT.bind, StateT.pure, pure,
          Except.pure, bind, Except.bind, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at he
        all_goals (cases he)
        all_goals refine ⟨hk, rfl, rfl, rfl, rfl, ?_⟩
        all_goals first
          | refine (REv.binop hs.sane hc (hk1 := commonKind_notChar ..) (hk2 := commonKind_notChar ..)
              (REv.toKind hs.sane hc tA evA (hk := commonKind_notChar ..))
              (REv.toKind hs.sane hc tB evB (hk := commonKind_notChar ..)) (fun _ => rfl)).mono fun m _ w hw => ?_
          | refine (REv.binop hs.sane hc (hk1 := promote_notChar ..) (hk2 := promote_notChar ..)
              (REv.toKind hs.sane hc tA evA (hk := promote_notChar ..))
              (REv.toKind hs.sane hc tB evB (hk := promote_notChar ..))
              (fun h => by simp [DataModel.ArithOp.isShift] at h)).mono fun m _ w hw => ?_
          | refine (REv.cmp hs.sane (hk := commonKind_notChar ..) (REv.toKind hs.sane hc tA evA (hk := commonKind_notChar ..))
              (REv.toKind hs.sane hc tB evB (hk := commonKind_notChar ..))).mono fun m _ w hw => ?_
          | refine (REv.logAnd hs.sane evA evB).mono fun m _ w hw => ?_
          | refine (REv.logOr hs.sane evA evB).mono fun m _ w hw => ?_
        all_goals simp only [ev, pval_def, pvalN_def] at hw
        all_goals simp only [hpa, hpb, Option.map_some, Option.getD_some, hva, hvb, arithOf, cmpOf,
          DataModel.ArithOp.isShift, Bool.false_eq_true, ite_false, ite_true] at hw
        all_goals obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
        all_goals simp only [hx, Except.bind]
        all_goals first
          | (obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
             simp only [hy, SV.toInt_int]
             simpa [arithOf, cmpOf, DataModel.ArithOp.isShift, Functor.map, pure, Except.pure,
               SV.toInt_int] using hw)
          | (split at hw
             · rename_i h0
               simp only [h0, ite_true]
               first
                 | exact hw
                 | (obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw; simp only [hy]; exact hw)
             · rename_i h0
               simp only [h0, ite_false, Bool.false_eq_true]
               first
                 | exact hw
                 | (obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw; simp only [hy]; exact hw))
      · -- a pointer and an integer
        rename_i _ _ q t kb' hva hvb
        rw [hva] at tA evA hwa
        rw [hvb] at tB evB
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨hop, hot, rfl⟩ := ht
        obtain ⟨sz, hsz, hpos⟩ := objTy_size hs σ.tags ha.pos t hot
        rcases hop with rfl | rfl
        · have he := hadd rfl
          rw [addEV_pi tA tB, ptrPlus_eq hs tA tB hot false sb1 (ha.keep hk)] at he
          simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, tA,
            (REv.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evA.numP evB).mono fun m _ w hw => ?_⟩
          simp only [ev, pval_def, pvalN_def] at hw
          simp only [hpa, hpb, Option.map_some, Option.getD_some, hva, hvb, ite_true] at hw
          obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
          obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
          simp only [hx, hy, Except.bind]
          exact hw
        · dsimp only at he
          simp only [tA, tB, ptrPlus_eq hs tA tB hot true sb1 (ha.keep hk), ite_true,
            Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, rfl,
            (REv.ptrSub hs hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) hpos tB evA.numP evB).mono fun m _ w hw => ?_⟩
          simp only [ev, pval_def, pvalN_def] at hw
          simp only [hpa, hpb, Option.map_some, Option.getD_some, hva, hvb, reduceCtorEq,
            ite_false] at hw
          obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
          obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
          simp only [hx, hy, Except.bind]
          exact hw
      · -- an integer and a pointer
        rename_i _ _ ka' q t hva hvb
        rw [hva] at tA evA
        rw [hvb] at tB evB hwb
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
        obtain ⟨rfl, hot, rfl⟩ := ht
        obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos t hot
        have he := hadd rfl
        rw [addEV_ip tA tB, ptrPlus_eq hs tB tA hot false sb1 (ha.keep hk)] at he
        simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨hk, rfl, rfl, rfl, tB,
          (REv.ptrAdd hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evB.numP evA).mono fun m _ w hw => ?_⟩
        simp only [ev, pval_def, pvalN_def] at hw
        simp only [hpa, hpb, Option.map_some, Option.getD_some, hva, hvb] at hw
        obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
        obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
        simp only [hx, hy, Except.bind]
        exact hw
      · -- two pointers
        rename_i _ _ qa ta qb tb hva hvb
        rw [hva] at tA evA hwa
        rw [hvb] at tB evB
        split at ht
        · cases ht
        rename_i hne
        have hte : ta = tb := Decidable.not_not.1 hne
        subst hte
        split at ht
        · rename_i hop
          subst hop
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at ht
          obtain ⟨hot, rfl⟩ := ht
          obtain ⟨sz, hsz, -⟩ := objTy_size hs σ.tags ha.pos ta hot
          dsimp only at he
          simp only [tA, tB, compatible_refl ta, Bool.not_true, Bool.false_eq_true, ite_false,
            elemOf, objTy_isComplete hs hot sb1 (ha.keep hk), bind, StateT.bind, Except.bind, pure,
            StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, ha.dm, pdKind_eq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨hk, rfl, rfl, rfl, rfl,
            (REv.ptrDiff hs hc (by rw [hc]; exact sizeAlign_ext ha.ctenv _ hsz) evA.numP evB.numP).mono fun m _ w hw => ?_⟩
          simp only [ev, pval_def, pvalN_def] at hw
          simp only [hpa, hpb, Option.map_some, Option.getD_some, hva, hvb, cmpOf] at hw
          obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
          obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
          simp only [hx, hy, Except.bind]
          exact hw
        · split at ht
          · rename_i hop' hop
            cases ht
            have hf : funTy ta = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hop; exact hop.2
            have hwa2 := objTy_ptr_old hwa hf
            cases op <;> simp [cmpOf] at hop
            all_goals dsimp only at he
            all_goals simp only [arithOp, cmpOp, cmpEV_ptr tA tB hwa2, Except.ok.injEq,
              Prod.mk.injEq] at he
            all_goals obtain ⟨rfl, rfl⟩ := he
            all_goals refine ⟨hk, rfl, rfl, rfl, rfl,
              (REv.ptrCmp hs.sane evA.numP evB.numP).mono fun m _ w hw => ?_⟩
            all_goals simp only [ev, pval_def, pvalN_def] at hw
            all_goals simp only [hpa, hpb, Option.map_some, Option.getD_some, hva, hvb,
              cmpOf] at hw
            all_goals obtain ⟨x, hx, hw⟩ := mbind_ok.1 hw
            all_goals obtain ⟨y, hy, hw⟩ := mbind_ok.1 hw
            all_goals simp only [hx, hy, Except.bind]
            all_goals exact hw
          · cases ht
      · cases ht
    · cases ht

end safecc.Front.Sem
