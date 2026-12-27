-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Act

/-!
# The safe profile: the integer objects of aggregates

An aggregate is reached only through the subobjects of it that member
accesses (§6.5.2.3p3) and subscripts designate, and an array only by
subscripting it with a *checked index* (`guardBound`): an expression the
checked semantics ends the program at unless its value is an index of the
array (§6.5.2.1p2, §6.5.6p8). This module shows what the semantics does
with such a subobject: the pointer to it is formed, and an integer object
of the aggregate is read and stored like an integer object of its own.
The last sections are about the objects that hold pointers, the
parameters of pointer type (§6.9.1p10), and about structures read and
stored as a whole (§6.3.2.1p2, §6.5.16.1p2): the value read from a
structure whose integer objects are all assigned is a value of its type
(`loadVal_agg`), and a store of such a value leaves the integer objects
outside the structure as they were (`storeVal_agg`, `Sub.leaf_cases`).
The last section is about counted pointers: an index checked against a
count has a value only from 0 to below the count (`cguard_inv`), the
count is read as the value the call gave it (`count_load`), an argument
for a count is within the bound the check found for it (`cbound_le`,
`Bound.le`), and the pointer to an element of a counted pointer is formed
(`ptrAddVal_elem`, §6.5.6p8).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

/-! ## Bytes -/

/-- A write leaves the bytes of a range it does not overlap. -/
theorem readAt_writeAt_other (l bs : List MemByte) (off off' n : Nat)
    (h : off' + n ≤ off ∨ off + bs.length ≤ off') (hlen : off + bs.length ≤ l.length) :
    ((Mem.writeAt l off bs).drop off').take n = (l.drop off').take n := by
  apply List.ext_getElem?
  intro t
  simp only [List.getElem?_take, List.getElem?_drop, Mem.writeAt]
  split
  · rename_i ht
    rcases h with h | h
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take]
      simp only [show off' + t < off by omega, ↓reduceIte]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp
      omega
  · rfl

section

variable [PtrInv] {ctx : Ctx Stmt}

/-! ## Integer objects of aggregates -/

/-- An integer object of an aggregate lies inside it and is aligned as
its type requires (§6.2.8p1), and it holds an integer where the aggregate
is assigned. -/
theorem HoldsG.leaf {dm : DataModel} {tenv : TypeEnv} {m : Mem} {T : CType} {b : Nat → Bool}
    {ro : Bool} {id : AllocId} {p : Pointer} (h : HoldsG dm tenv m T b ro id p) {o : Nat}
    {k : IntKind} (hl : Leaf dm tenv T o k) :
    ∃ a, m.allocs[id]? = some a ∧ p = ⟨.alloc id, a.base⟩ ∧ a.live = true ∧ a.kind = .object ∧
      (ro = false → a.readOnly = false) ∧ o + dm.sizeOf k ≤ a.size ∧ a.bytes.length = a.size ∧
      (a.base + o) % dm.sizeOf k = 0 ∧
      (b o = true → ∃ v, Reads dm k ((a.bytes.drop o).take (dm.sizeOf k)) v) := by
  have hw := h.wf
  obtain ⟨a, S, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  obtain ⟨b1, b2, b3⟩ := hl.bounds hw h7
  exact ⟨a, h1, h2, h3, h4, h5, by omega, by omega, mod_add (mod_trans h10 b3) b2, h12.1 o k hl⟩

/-- The access to an integer object of an aggregate is within it and
aligned (§6.5.6p8, §6.2.8). -/
theorem holdsG_check {dm : DataModel} {tenv : TypeEnv} {m : Mem} {T : CType} {b : Nat → Bool}
    {ro : Bool} {id : AllocId} {p : Pointer} (h : HoldsG dm tenv m T b ro id p) {o : Nat}
    {k : IntKind} (hl : Leaf dm tenv T o k) :
    m.check ⟨p.prov, p.addr + o⟩ (dm.sizeOf k) (dm.sizeOf k) = .ok (id, o) := by
  obtain ⟨a, ha, rfl, hlv, hk, -, hle, -, hal, -⟩ := h.leaf hl
  have h1 : ¬ (a.base + a.size < a.base + o + dm.sizeOf k) := by omega
  simp [Mem.check, ha, hlv, hk, h1, hal]

/-- The same access at start-up (`startup`, §6.7.9p11), which asks for no
alignment. -/
theorem holdsG_check1 {dm : DataModel} {tenv : TypeEnv} {m : Mem} {T : CType} {b : Nat → Bool}
    {ro : Bool} {id : AllocId} {p : Pointer} (h : HoldsG dm tenv m T b ro id p) {o : Nat}
    {k : IntKind} (hl : Leaf dm tenv T o k) :
    m.check ⟨p.prov, p.addr + o⟩ (dm.sizeOf k) 1 = .ok (id, o) := by
  obtain ⟨a, ha, rfl, hlv, hk, -, hle, -, hal, -⟩ := h.leaf hl
  have h1 : ¬ (a.base + a.size < a.base + o + dm.sizeOf k) := by omega
  simp [Mem.check, ha, hlv, hk, h1, Nat.mod_one]

/-- The pointer to an element of an array that is a subobject of an aggregate,
or one past its last element (§6.5.6p8): it is the value of a pointer, since
the aggregate ends below the end of the address range. -/
theorem ptrAddVal_past {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b ro id p) {o n s al : Nat} {te : CType}
    (hs : Sub ctx.dm ctx.tenv T o (.array te n))
    (hsz : sizeAlign ctx.dm ctx.tenv te = some (s, al)) {i : Nat} (hi : i ≤ n) (k' : IntKind) :
    ptrAddVal ctx te ⟨p.prov, p.addr + o⟩ (.int k' (i : Int)) m =
      .ok (.ptr ⟨p.prov, p.addr + (o + i * s)⟩, m) := by
  have hw := h.wf
  obtain ⟨a, S, A, ha, rfl, hl, hk, -, -, hS, hsize, -, -, -, -⟩ := h
  obtain ⟨-, s', a', hs', hle, -, -⟩ := hs.bounds hw hS
  have hle' : o + i * s ≤ S := by
    simp only [sizeAlign, hsz] at hs'
    split at hs'
    · cases hs'
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs'
      have := Nat.mul_le_mul_right s hi
      omega
  have ho : m.objectOf ⟨.alloc id, a.base + o⟩ = .ok (id, a) := by
    simp [Mem.objectOf, ha, hl, hk]
  have e : (((a.base + o : Nat) : Int) + (i : Int) * (s : Int)).toNat = a.base + (o + i * s) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast, Nat.add_assoc]
  have h0 : ¬ (a.base + o < a.base ∨ a.base + a.size < a.base + o) := by omega
  have h1 : ¬ (((a.base + o : Nat) : Int) + (i : Int) * (s : Int) < a.base ∨
      (a.base : Int) + a.size < ((a.base + o : Nat) : Int) + (i : Int) * (s : Int)) := by
    rw [← Int.natCast_mul]
    omega
  have hp : m.ptrAdd ⟨.alloc id, a.base + o⟩ (i : Int) s = .ok ⟨.alloc id, a.base + (o + i * s)⟩ := by
    simp only [Mem.ptrAdd, ho, bind, Except.bind, h0, h1, ↓reduceIte, e, pure, Except.pure]
  have hp := Mem.move_of (w := 8 * ctx.dm.sizeofPointer) hp
  simp [ptrAddVal, asInt, sizeAlignOf, hsz, hp, liftUB, bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- The pointer to element `i` of an array that is a subobject of an
aggregate (§6.5.6p8, §6.5.2.1p2). -/
theorem ptrAddVal_sub {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b ro id p) {o n s al : Nat} {te : CType}
    (hs : Sub ctx.dm ctx.tenv T o (.array te n))
    (hsz : sizeAlign ctx.dm ctx.tenv te = some (s, al)) {i : Nat} (hi : i < n) (k' : IntKind) :
    ptrAddVal ctx te ⟨p.prov, p.addr + o⟩ (.int k' (i : Int)) m =
      .ok (.ptr ⟨p.prov, p.addr + (o + i * s)⟩, m) :=
  ptrAddVal_past h hs hsz (Nat.le_of_lt hi) k'

/-- The pointer to a member of a structure or a union that is a subobject of an
aggregate (§6.5.2.3p3): it is the value of a pointer, since the aggregate
ends below the end of the address range. -/
theorem memberPtr_sub {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b ro id p) {o mo : Nat} {ck : CompositeKind}
    {tag f : String} {tm : CType} (hs : Sub ctx.dm ctx.tenv T o (.composite ck tag))
    (hm : memberOffset? ctx.tenv ck tag f = some (mo, tm)) :
    memberPtr ctx ⟨p.prov, p.addr + o⟩ ck tag f m = .ok (⟨p.prov, p.addr + (o + mo)⟩, m) := by
  have hw := h.wf
  obtain ⟨a, S, A, ha, rfl, hl, hk, -, -, hS, hsize, -, -, hlim, -⟩ := h
  obtain ⟨-, s', a', hs', hle, -, -⟩ := (Sub.mem hs hm).bounds hw hS
  have hlt : a.base + (o + mo) < 2 ^ (8 * ctx.dm.sizeofPointer) := by omega
  simp only [memberPtr, hm, Nat.add_assoc, Nat.mod_eq_of_lt hlt]
  rfl

/-- Reading an assigned integer object of an aggregate gives an integer
(§6.3.2.1p2). -/
theorem loadVal_leaf {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b ro id p) {o : Nat} {k : IntKind}
    (hl : Leaf ctx.dm ctx.tenv T o k) (hb : b o = true) :
    ∃ x, loadVal ctx (.int k) ⟨p.prov, p.addr + o⟩ m = .ok (.int k x, m) := by
  have hc := holdsG_check h hl
  obtain ⟨a, ha, rfl, -, -, -, -, -, -, hd⟩ := h.leaf hl
  obtain ⟨x, hx⟩ := hd hb
  have hlb : m.loadBytes ⟨.alloc id, a.base + o⟩ (ctx.dm.sizeOf k) (ctx.dm.sizeOf k) =
      .ok ((a.bytes.drop o).take (ctx.dm.sizeOf k)) := by
    simp only [Mem.loadBytes, hc, bind, Except.bind, ha]
  refine ⟨x, ?_⟩
  simp [loadVal, sizeAlignOf, sizeAlign, hlb, hx.read, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

theorem loadInt_leaf {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b ro id p) {o : Nat} {k : IntKind}
    (hl : Leaf ctx.dm ctx.tenv T o k) (hb : b o = true) :
    ∃ x, loadInt ctx k ⟨p.prov, p.addr + o⟩ m = .ok (x, m) := by
  obtain ⟨x, hx⟩ := loadVal_leaf h hl hb
  exact ⟨x, by unfold loadInt; rw [Act_bind_apply, hx]; rfl⟩

omit [PtrInv] in
/-- Bytes that decode as one integer type decode as any other that one
object of the profile may be read as (`KSame`): every byte pattern of
the size is a value of a type other than `_Bool` (§6.2.6.2,
§6.5.2.3p3 footnote 95). -/
theorem decodeInt_ksame {dm : DataModel} {k k' : IntKind} {bs : List MemByte}
    (hks : KSame dm k k') (h : ∃ v, Reads dm k bs v) :
    ∃ v, Reads dm k' bs v := by
  rcases hks.2 with rfl | ⟨-, h2⟩
  · exact h
  · obtain ⟨v, hv, ht⟩ := h
    suffices h : ∃ v, Mem.decodeInt dm k' bs = .ok v from h.imp fun _ h => ⟨h, ht⟩
    unfold Mem.decodeInt at hv ⊢
    cases hb : Mem.byteValues bs with
    | error e => rw [hb] at hv; cases hv
    | ok vs => simp [h2, bind, Except.bind, pure, Except.pure]

/-- What the bytes `bs` have to represent so that they may be stored to an object of the scalar type `u`: an
integer, or a pointer as `PtrInv` says, whose bytes are those of an integer too. -/
def Fits (dm : DataModel) (u : CType) (bs : List MemByte) : Prop :=
  bs.length = dm.sizeOf (scalarKind u) ∧ (∃ v, Reads dm (scalarKind u) bs v) ∧
    ∀ q U, u = .pointer q U → PtrIs dm U q.const bs

theorem Fits.int {dm : DataModel} {k : IntKind} {bs : List MemByte} (h1 : bs.length = dm.sizeOf k)
    (h2 : ∃ v, Reads dm k bs v) : Fits dm (.int k) bs := ⟨h1, h2, fun _ _ e => by cases e⟩

/-- An aggregate with the bytes of an integer or a pointer written to an object of that scalar type
in it: it is the aggregate as before, with that object
assigned, and no other allocation has changed. -/
theorem holdsG_setLeaf {dm : DataModel} {tenv : TypeEnv} (hpos : ∀ k, 0 < dm.sizeOf k) {m : Mem}
    {T u : CType} {b b' : Nat → Bool} {ro : Bool} {id : AllocId} {p : Pointer} {a : Allocation} (h : HoldsG dm tenv m T b ro id p)
    (ha : m.allocs[id]? = some a) {o : Nat} (hl0 : Scalar dm tenv T o u)
    {bs : List MemByte} (hfit : Fits dm u bs)
    (hb' : ∀ j kj, Leaf dm tenv T j kj → b' j = true → j = o ∨ b j = true) :
    HoldsG dm tenv
        { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } }
        T b' ro id p ∧
      Upd id m
        { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } } := by
  have hw := h.wf
  obtain ⟨hbs, hdec, hptr⟩ := hfit
  have hl := hl0.leaf hw
  obtain ⟨a0, S, A, ha0, rfl, hlv, hk, hro, hok, hS, hsize, hbl, hal, hlim, hd, hdp⟩ := h
  rw [ha] at ha0
  cases ha0
  obtain ⟨b1, -, -⟩ := hl.bounds hw hS
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨?_, Upd.set ha _ (Mem.writeAt_length _ _ _ (by omega))⟩
  refine ⟨{ a with bytes := Mem.writeAt a.bytes o bs }, S, A, by simp [hid], rfl, hlv, hk, hro, hok,
    hS, hsize, ?_, hal, hlim, fun j kj hlj hb => ?_, fun j qj Uj hlj hb => ?_⟩
  · show (Mem.writeAt a.bytes o bs).length = _
    rw [Mem.writeAt_length _ _ _ (by omega)]; exact hbl
  · show ∃ v, Reads dm kj (((Mem.writeAt a.bytes o bs).drop j).take (dm.sizeOf kj)) v
    obtain ⟨b2, -, -⟩ := hlj.bounds hw hS
    rcases hlj.apart hw hl with ⟨rfl, hks⟩ | hlt | hgt
    · have := Mem.readAt_writeAt a.bytes bs j (by omega)
      rw [hbs] at this
      rw [hks.1, this]
      exact decodeInt_ksame hks.symm hdec
    · rw [readAt_writeAt_other _ _ _ _ _ (.inl hlt) (by omega)]
      refine hd j kj hlj ((hb' j kj hlj hb).resolve_left fun e => ?_)
      subst e
      have := hpos kj
      omega
    · rw [readAt_writeAt_other _ _ _ _ _ (.inr (by omega)) (by omega)]
      refine hd j kj hlj ((hb' j kj hlj hb).resolve_left fun e => ?_)
      subst e
      have := hpos (scalarKind u)
      omega
  · show PtrIs dm Uj qj.const (((Mem.writeAt a.bytes o bs).drop j).take dm.sizeofPointer)
    have hlj' := hlj.leaf hw
    have hps := hlj.psize hw
    obtain ⟨b2, -, -⟩ := hlj'.bounds hw hS
    rcases hlj.apart hw hl0 ⟨qj, Uj, rfl⟩ with ⟨rfl, rfl⟩ | hlt | hgt
    · have := Mem.readAt_writeAt a.bytes bs j (by omega)
      rw [hbs, show scalarKind (.pointer qj Uj) = .ulong from rfl, hps] at this
      rw [this]
      exact hptr _ _ rfl
    · simp only [scalarKind] at hlt b2
      rw [hps] at hlt b2
      rw [readAt_writeAt_other _ _ _ _ _ (.inl hlt) (by omega)]
      refine hdp j qj Uj hlj ((hb' j _ hlj' hb).resolve_left fun e => ?_)
      subst e
      have := hpos .ulong
      omega
    · simp only [scalarKind] at b2
      rw [hps] at b2
      rw [readAt_writeAt_other _ _ _ _ _ (.inr (by omega)) (by omega)]
      refine hdp j qj Uj hlj ((hb' j _ hlj' hb).resolve_left fun e => ?_)
      subst e
      have := hpos (scalarKind u)
      omega

/-- An aggregate keeps what it holds (`Pres`) when the bytes of an integer
are written to an integer object of it. -/
theorem pres_setLeaf {dm : DataModel} {tenv : TypeEnv} (hpos : ∀ k, 0 < dm.sizeOf k) {m : Mem}
    {T u : CType} {id : AllocId} {a : Allocation} (ha : m.allocs[id]? = some a) {o : Nat}
    (hl : Scalar dm tenv T o u) {bs : List MemByte} (hfit : Fits dm u bs) :
    Pres dm tenv T id m
      { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } } :=
  fun b _ _ h => (holdsG_setLeaf hpos (b' := b) h ha hl hfit (fun _ _ _ e => .inr e)).1

/-- A store of the bytes of an integer to an integer object of an
aggregate leaves it the aggregate, with that integer object assigned and
the others as they were, and changes no other allocation. -/
theorem storeBytes_leaf {dm : DataModel} {tenv : TypeEnv} (hpos : ∀ k, 0 < dm.sizeOf k) {m : Mem}
    {T u : CType} {b : Nat → Bool} {id : AllocId} {p : Pointer} (h : HoldsG dm tenv m T b false id p) {o : Nat}
    (hl : Scalar dm tenv T o u) {al : Nat}
    (hc : m.check ⟨p.prov, p.addr + o⟩ (dm.sizeOf (scalarKind u)) al = .ok (id, o))
    {bs : List MemByte} (hfit : Fits dm u bs) :
    ∃ m', m.storeBytes ⟨p.prov, p.addr + o⟩ bs al = .ok m' ∧
      HoldsG dm tenv m' T (fun j => decide (j = o) || b j) false id p ∧ Upd id m m' ∧
      Pres dm tenv T id m m' := by
  obtain ⟨a, ha, hro⟩ : ∃ a, m.allocs[id]? = some a ∧ a.readOnly = false := by
    obtain ⟨a, S, A, ha, -, -, -, hro, -⟩ := h
    exact ⟨a, ha, hro rfl⟩
  obtain ⟨h1, h2⟩ := holdsG_setLeaf hpos (b' := fun j => decide (j = o) || b j) h ha hl hfit
    (fun j _ _ hj => by simpa using hj)
  refine ⟨_, ?_, h1, h2, pres_setLeaf hpos ha hl hfit⟩
  simp only [Mem.storeBytes, hfit.1, hc, bind, Except.bind, ha]
  split
  · rename_i e; rw [hro] at e; cases e
  · rfl

/-- A store of the bytes of an integer to an integer object of the
aggregate of an entry of a scope, if it succeeds, leaves it the aggregate
of the entry and changes no other allocation (`slot_store`). -/
theorem slot_storeG {dm : DataModel} {tenv : TypeEnv} (hpos : ∀ k, 0 < dm.sizeOf k)
    {Θ : Typing} {n : Nat} {m m' : Mem} {v : Var} {id : AllocId}
    {p : Pointer} {bs : List MemByte} {al o : Nat} {T u : CType}
    (h : Slot dm tenv Θ n m v id p) (hl : v.agg = some T) (hnp : ∀ q U, T ≠ .pointer q U) (hlf : Scalar dm tenv T o u)
    (hst : m.storeBytes ⟨p.prov, p.addr + o⟩ bs al = .ok m')
    (hfit : Fits dm u bs) :
    Slot dm tenv Θ n m' v id p ∧ Upd id m m' := by
  obtain ⟨hs, hG⟩ := h.toG hl hnp
  obtain ⟨id', off, a, hc, ha, rfl⟩ := storeBytes_inv hst
  obtain ⟨a', ha', hp, -, -, -, -, -, hoff⟩ := Mem.check_some hc
  obtain ⟨a0, ha0, rfl, -⟩ := h.alloc
  cases hp
  rw [ha0] at ha ha'
  cases ha
  cases ha'
  have hoff' : off = o := by
    rw [hoff]
    exact Nat.add_sub_cancel_left _ _
  subst hoff'
  obtain ⟨h1, h2⟩ := holdsG_setLeaf hpos (b' := v.has) hG ha0 hlf hfit (fun _ _ _ e => .inr e)
  exact ⟨Slot.ofHoldsG hl hnp hs h1, h2⟩

/-- A store to an integer object of an aggregate (§6.5.16.1p2). -/
theorem storeVal_leaf (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {T : CType} {b : Nat → Bool} {id : AllocId} {p : Pointer}
    {k k' : IntKind} (x : Int) (h : HoldsG ctx.dm ctx.tenv m T b false id p) {o : Nat}
    (hl : Scalar ctx.dm ctx.tenv T o (.int k)) :
    ∃ m', storeVal ctx (.int k) ⟨p.prov, p.addr + o⟩ (.int k' x) m = .ok ((), m') ∧
      HoldsG ctx.dm ctx.tenv m' T (fun j => decide (j = o) || b j) false id p ∧ Upd id m m' ∧
      Pres ctx.dm ctx.tenv T id m m' := by
  have hbs : (Mem.encodeInt (ctx.dm.sizeOf k) (ctx.dm.convert k x)).length = ctx.dm.sizeOf k := by
    simp [Mem.encodeInt, Mem.leBytes_length]
  obtain ⟨m', hst, hh, hu⟩ := storeBytes_leaf hpos h hl (holdsG_check h (hl.leaf h.wf)) (.int hbs
    (decode_encode ctx.dm k _ x))
  simp only [scalarKind] at hst
  refine ⟨m', ?_, hh, hu⟩
  simp [storeVal, sizeAlignOf, sizeAlign, hst, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]

/-- Simple assignment to an integer object of an aggregate (§6.5.16.1):
it is assigned from then on, whatever the others are. -/
theorem assignVal_leaf (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {T : CType} {b : Nat → Bool} {id : AllocId} {p : Pointer}
    {k k' : IntKind} (x : Int) (h : HoldsG ctx.dm ctx.tenv m T b false id p) {o : Nat}
    (hl : Scalar ctx.dm ctx.tenv T o (.int k)) :
    ∃ y m', assignVal ctx (.int k) ⟨p.prov, p.addr + o⟩ (.int k' x) m = .ok (.int k y, m') ∧
      HoldsG ctx.dm ctx.tenv m' T (fun j => decide (j = o) || b j) false id p ∧ Upd id m m' ∧
      Pres ctx.dm ctx.tenv T id m m' := by
  obtain ⟨m', hs, hh, hu⟩ := storeVal_leaf hpos (k' := k') x h hl
  obtain ⟨y, hy⟩ := loadVal_leaf hh (hl.leaf h.wf) (by simp)
  exact ⟨y, m', by unfold assignVal; rw [Act_bind_apply, hs]; exact hy, hh, hu⟩

/-- The bytes of a pointer fit an object of its type. -/
theorem Fits.ptr {dm : DataModel} {q : Quals} {U : CType} {qv : Pointer} (h1 : dm.sizeOf .ulong = dm.sizeofPointer)
    (h2 : dm.sizeofPointer ≠ 1) (hlt : qv.addr < 2 ^ (8 * dm.sizeofPointer)) (hi : PtrInv.ok U q.const qv) :
    Fits dm (.pointer q U) (Mem.encodePtr dm.sizeofPointer qv) := by
  have hlen : (Mem.encodePtr dm.sizeofPointer qv).length = dm.sizeofPointer := by
    simp [Mem.encodePtr, Mem.leBytes_length]
  refine ⟨hlen.trans h1.symm, ?_, fun q' U' e => by cases e; exact ⟨qv, rfl, hlt, hi⟩⟩
  have hb : ∃ vs, Mem.byteValues (Mem.encodePtr dm.sizeofPointer qv) = .ok vs := by
    unfold Mem.encodePtr; rw [Mem.byteValues_map]; exact ⟨_, rfl⟩
  obtain ⟨vs, hb⟩ := hb
  refine ⟨dm.convert .ulong (Mem.leValue vs), ?_, fun k' => ?_⟩
  · show Mem.decodeInt dm .ulong _ = _
    unfold Mem.decodeInt
    rw [hb]; rfl
  · unfold Mem.byteTag
    split
    · rename_i v i e; rw [e] at hlen; simp at hlen; exact absurd hlen.symm h2
    · rename_i e; rw [e] at hlen; simp at hlen; exact absurd hlen.symm h2
    · rfl

/-- Reading an element or a member of pointer type that is assigned (§6.3.2.1p2) gives a pointer as
`PtrInv` says. -/
theorem loadVal_ptrLeaf (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {T U : CType} {q : Quals} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b ro id p) {o : Nat}
    (hl : Scalar ctx.dm ctx.tenv T o (.pointer q U)) (hb : b o = true) :
    ∃ qv, loadVal ctx (.pointer q U) ⟨p.prov, p.addr + o⟩ m = .ok (.ptr qv, m) ∧ PtrInv.ok U q.const qv ∧
      qv.addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  have hw := h.wf
  have hc := holdsG_check h (hl.leaf hw)
  simp only [scalarKind] at hc
  rw [hl.psize hw] at hc
  obtain ⟨a, S, A, ha, rfl, -, -, -, -, -, -, -, -, -, -, hdp⟩ := h
  obtain ⟨qv, hq, hlt, hi⟩ := hdp o q U hl hb
  have hlb : m.loadBytes ⟨.alloc id, a.base + o⟩ ctx.dm.sizeofPointer ctx.dm.sizeofPointer =
      .ok (Mem.encodePtr ctx.dm.sizeofPointer qv) := by
    simp only [Mem.loadBytes, hc, bind, Except.bind, ha, hq]
  refine ⟨qv, ?_, hi, hlt⟩
  simp [loadVal, sizeAlignOf, sizeAlign, hlb, decodePtr_encodePtr m hptr hlt, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- Simple assignment to an element or a member of pointer type (§6.5.16.1): it is assigned from then on. -/
theorem assignVal_ptrLeaf (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (h2 : ctx.dm.sizeofPointer ≠ 1) {m : Mem} {T U : CType} {q : Quals}
    {b : Nat → Bool} {id : AllocId} {p qv : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b false id p) {o : Nat}
    (hl : Scalar ctx.dm ctx.tenv T o (.pointer q U)) (hlt : qv.addr < 2 ^ (8 * ctx.dm.sizeofPointer))
    (hi : PtrInv.ok U q.const qv) :
    ∃ m', assignVal ctx (.pointer q U) ⟨p.prov, p.addr + o⟩ (.ptr qv) m = .ok (.ptr qv, m') ∧
      HoldsG ctx.dm ctx.tenv m' T (fun j => decide (j = o) || b j) false id p ∧ Upd id m m' ∧
      Pres ctx.dm ctx.tenv T id m m' := by
  have hw := h.wf
  have hps := hl.psize hw
  have hptr : 0 < ctx.dm.sizeofPointer := by rw [← hps]; exact hpos _
  obtain ⟨m', hst, hh, hu, hpr⟩ := storeBytes_leaf hpos h hl (holdsG_check h (hl.leaf hw)) (.ptr hps h2 hlt hi)
  simp only [scalarKind] at hst
  rw [hps] at hst
  have hs : storeVal ctx (.pointer q U) ⟨p.prov, p.addr + o⟩ (.ptr qv) m = .ok ((), m') := by
    simp [storeVal, sizeAlignOf, sizeAlign, hst, liftUB, bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]
  refine ⟨m', ?_, hh, hu, hpr⟩
  have hc := holdsG_check h (hl.leaf hw)
  simp only [scalarKind] at hc
  rw [hps] at hc
  -- what was stored is read
  have hr : m'.loadBytes ⟨p.prov, p.addr + o⟩ ctx.dm.sizeofPointer ctx.dm.sizeofPointer =
      .ok (Mem.encodePtr ctx.dm.sizeofPointer qv) := by
    have hc' := holdsG_check hh (hl.leaf hw)
    simp only [scalarKind] at hc'
    rw [hps] at hc'
    obtain ⟨id', off, a, h3, h4, rfl⟩ := storeBytes_inv hst
    have hlen : (Mem.encodePtr ctx.dm.sizeofPointer qv).length = ctx.dm.sizeofPointer := by
      simp [Mem.encodePtr, Mem.leBytes_length]
    rw [hlen, hc] at h3
    cases h3
    obtain ⟨a', S, A, ha', -, -, -, -, -, hS, hsz, hbl, -⟩ := h
    rw [h4] at ha'; cases ha'
    obtain ⟨b1, -, -⟩ := (hl.leaf hw).bounds hw hS
    simp only [scalarKind] at b1
    rw [hps] at b1
    have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 h4).1
    have hrd := Mem.readAt_writeAt a.bytes (Mem.encodePtr ctx.dm.sizeofPointer qv) o (by omega)
    rw [hlen] at hrd
    simp only [Mem.loadBytes, hc', bind, Except.bind, List.getElem?_set_self hid, hrd]
  unfold assignVal
  rw [Act_bind_apply, hs]
  simp [loadVal, sizeAlignOf, sizeAlign, hr, decodePtr_encodePtr m' hptr hlt, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- Compound assignment to an integer object of an aggregate
(§6.5.16.2p3). -/
theorem assignOpVal_leaf (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool}
    {T : CType} {b : Nat → Bool} {id : AllocId} {p : Pointer} {k0 : IntKind} {old : Int} {v : Value}
    (h : HoldsG ctx.dm ctx.tenv m T b false id p) {o : Nat} (hl : Scalar ctx.dm ctx.tenv T o (.int lk))
    (hk0 : k0 = lk) (hv : Operand op ck v) :
    OkA (assignOpVal ctx lk op ck post ⟨p.prov, p.addr + o⟩ (.int k0 old) v m)
      (fun r m' => (∃ y, r = .int lk y) ∧
        HoldsG ctx.dm ctx.tenv m' T (fun j => decide (j = o) || b j) false id p ∧ Upd id m m' ∧
          Pres ctx.dm ctx.tenv T id m m') := by
  obtain ⟨y, hy⟩ := operand_ok hv m
  unfold assignOpVal
  refine OkA.eq_bind (a := ctx.dm.convert ck old) (m1 := m) rfl ?_
  refine OkA.eq_bind hy ?_
  cases hn : ctx.dm.arith op ck (ctx.dm.convert ck old) y with
  | error u =>
    refine OkA.bind (P := fun _ _ => False) ?_ (fun _ _ hf => hf.elim)
    show BenignF (.ub u)
    exact arith_err hn
  | ok z =>
    refine OkA.eq_bind (a := z) (m1 := m) rfl ?_
    obtain ⟨m', hs, hh, hu⟩ := storeVal_leaf hpos (k' := lk) (ctx.dm.convert lk z) h hl
    refine OkA.eq_bind hs ⟨?_, hh, hu⟩
    subst hk0
    cases post
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-! ## Aggregates of automatic storage duration -/

/-- A new aggregate: an allocation of its own, no integer object of it
assigned (§6.2.4p6), beyond every existing one and below the end of the
address range. -/
theorem allocObject_agg {dm : DataModel} {tenv : TypeEnv} (hpos : ∀ k, 0 < dm.sizeOf k)
    {T : CType} {S A : Nat} (hok : okType dm tenv depth T = true) (hsm : smallTy dm tenv T = true)
    (hS : sizeAlign dm tenv T = some (S, A)) (init : List MemByte) (m : Mem)
    (hlim : m.limit ≤ 2 ^ (8 * dm.sizeofPointer)) :
    OkA (allocObject S A init m) (fun r m' => r.1 = m.allocs.length ∧
      HoldsG dm tenv m' T (fun _ => false) false r.1 ⟨.alloc r.1, r.2⟩ ∧
      m'.allocs.length = m.allocs.length + 1 ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (Hid m → Hid m')) := by
  rw [allocObject_eq]
  cases hal : m.alloc .object S A false init with
  | none => trivial
  | some r =>
    obtain ⟨m', id⟩ := r
    obtain ⟨rfl, a, hm', hk, hl, hro, hs, hbl, hb⟩ := alloc_object hal
    obtain ⟨hl', a', hm'', hfit⟩ := alloc_limit hal
    rw [hm'] at hm''
    cases List.append_cancel_left hm''
    obtain ⟨hSpos, hApos⟩ := (okType_wf _ _ hok).pos hpos hS
    have hmax : max S 1 = S := by omega
    have hmax' : max A 1 = A := by omega
    rw [hmax] at hs hbl
    rw [hmax'] at hb
    have hget : m'.allocs[m.allocs.length]? = some a := by simp [hm']
    have hget' : m'.allocs[m.allocs.length]! = a := by
      simp [List.getElem!_eq_getElem?_getD, hget]
    refine ⟨rfl, ⟨a, S, A, hget, by rw [hget'], hl, hk, fun _ => hro, hok, hS, hs, hbl, hb,
      ⟨by omega, hsm⟩, nofun, nofun⟩, by simp [hm'], fun j hj => by simp [hm', List.getElem?_append_left hj], hl',
      Hid.alloc hal⟩

/-- The declaration of an aggregate reached again makes its integer
objects indeterminate (§6.2.4p6); the aggregate stays one. -/
theorem uninitAt_agg {m : Mem} {T : CType} {b : Nat → Bool} {id : AllocId} {p : Pointer}
    (h : HoldsG ctx.dm ctx.tenv m T b false id p) {t : CType} (ht : sizeAlign ctx.dm ctx.tenv t = sizeAlign ctx.dm ctx.tenv T) :
    ∃ m', uninitAt ctx p t m = .ok ((), m') ∧
      HoldsG ctx.dm ctx.tenv m' T (fun _ => false) false id p ∧ Upd id m m' := by
  obtain ⟨a, S, A, ha, rfl, hl, hk, hro, hok, hS, hs, hbl, hal, hlim, hi⟩ := h
  have hro := hro rfl
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  have hc : m.check ⟨.alloc id, a.base⟩ S A = .ok (id, 0) := by
    simp [Mem.check, ha, hl, hk, hs, hal]
  have hsl : (staleBytes t S).length = S := by
    simp [staleBytes]
  have hw : Mem.writeAt a.bytes 0 (staleBytes t S) =
      staleBytes t S := by simp [Mem.writeAt, hbl, hsl]
  have hst : m.storeBytes ⟨.alloc id, a.base⟩ (staleBytes t S) A =
      .ok { m with allocs := m.allocs.set id { a with bytes := staleBytes t S } } := by
    simp only [Mem.storeBytes, hsl, hc, bind, Except.bind, ha, hro, hw]
    rfl
  have key : HoldsG ctx.dm ctx.tenv
        { m with allocs := m.allocs.set id { a with bytes := staleBytes t S } }
        T (fun _ => false) false id ⟨.alloc id, a.base⟩ ∧
      Upd id m
        { m with allocs := m.allocs.set id { a with bytes := staleBytes t S } } :=
    ⟨⟨_, S, A, List.getElem?_set_self hid, rfl, hl, hk, fun _ => hro, hok, hS, hs,
        hsl, hal, hlim, nofun, nofun⟩,
      Upd.set ha _ (hsl.trans hbl.symm)⟩
  refine ⟨_, ?_, key.1, key.2⟩
  simp [uninitAt, sizeAlignOf, ht, hS, hst, liftUB, bind, StateT.bind, Except.bind,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]

end

/-! ## What a computation that gave a value did -/

section

variable {α β : Type}

theorem M_bind_ok {c : M α} {d : α → M β} {m : Mem} {r : β × Mem} (h : (c >>= d) m = .ok r) :
    ∃ a m1, c m = .ok (a, m1) ∧ d a m1 = .ok r := by
  rw [M_bind_apply] at h
  cases hc : c m with
  | error e => rw [hc] at h; cases h
  | ok p => rw [hc] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem act_ok {x : Act α} {m : Mem} {r : α × Mem} (h : act x m = .ok r) : x m = .ok r := by
  unfold C.act at h
  cases hx : x m with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; cases h; rfl

theorem Act_bind_ok {x : Act α} {d : α → Act β} {m : Mem} {r : β × Mem} (h : (x >>= d) m = .ok r) :
    ∃ a m1, x m = .ok (a, m1) ∧ d a m1 = .ok r := by
  rw [Act_bind_apply] at h
  cases hc : x m with
  | error e => rw [hc] at h; cases h
  | ok p => rw [hc] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem OkM.and_ok {r : Except Stop (α × Mem)} {P Q : α → Mem → Prop} (h : OkM r P)
    (hq : ∀ a m, r = .ok (a, m) → Q a m) : OkM r (fun a m => P a m ∧ Q a m) := by
  cases r with
  | error e => exact h
  | ok p => exact ⟨h, hq p.1 p.2 rfl⟩

end

section

variable [PtrInv] {ctx : Ctx Stmt}

omit [PtrInv] in
theorem evalRv_const_inv {env : Env} {fuel : Nat} {k : IntKind} {c : Int} {m m' : Mem} {v : Value}
    (h : evalRv ctx env fuel (.intConst k c) m = .ok (v, m')) : v = .int k c := by
  cases fuel with
  | zero => cases h
  | succ f =>
    have h := act_ok (x := constVal ctx k c) h
    unfold constVal at h
    split at h
    · cases h; rfl
    · cases h

omit [PtrInv] in
theorem asIntOf_inv {k : IntKind} {v : Value} {m m' : Mem} {a : Int}
    (h : asIntOf k v m = .ok (a, m')) : v = .int k a ∧ m' = m := by
  unfold asIntOf at h
  split at h
  · split at h
    · rename_i hk; cases h; exact ⟨by rw [hk], rfl⟩
    · cases h
  · cases h
  · cases h
  · cases h

omit [PtrInv] in
theorem asInt_inv {v : Value} {m m' : Mem} {a : Int}
    (h : asPromInt v m = .ok (a, m')) : (∃ k, v = .int k a) ∧ m' = m := by
  unfold asPromInt at h
  split at h
  · cases h; exact ⟨⟨_, rfl⟩, rfl⟩
  · cases h
  · cases h
  · cases h

omit [PtrInv] in
theorem liftUB_inv {α : Type} {x : Except UB α} {m m' : Mem} {a : α} (h : liftUB x m = .ok (a, m')) :
    x = .ok a ∧ m' = m := by
  cases x with
  | error u => cases h
  | ok b => cases h; exact ⟨rfl, rfl⟩

omit [PtrInv] in
/-- An arithmetic operator that gave a value: the operands were integers,
the left one of the kind of the operation, and the operation was defined
for them. -/
theorem evalRv_binop_inv {env : Env} {fuel : Nat} {op : DataModel.ArithOp} {k : IntKind}
    {e1 e2 : Expr} {m m' : Mem} {v : Value}
    (h : evalRv ctx env fuel (.binop op k e1 e2) m = .ok (v, m')) :
    ∃ f a m1 kb b r, fuel = f + 1 ∧ evalRv ctx env f e1 m = .ok (.int k a, m1) ∧
      evalRv ctx env f e2 m1 = .ok (.int kb b, m') ∧ ctx.dm.arith op k a b = .ok r ∧
      v = .int k r := by
  cases fuel with
  | zero => cases h
  | succ f =>
    have h0 : (evalRv ctx env f e1 >>= fun v1 => act (asIntOf k v1) >>= fun a =>
        evalRv ctx env f e2 >>= fun v2 => act (binopVal ctx op k a v2)) m = .ok (v, m') := h
    clear h
    obtain ⟨v1, m1, h1, hA⟩ := M_bind_ok h0
    clear h0
    obtain ⟨a, m1', ha, hB⟩ := M_bind_ok hA
    clear hA
    obtain ⟨rfl, rfl⟩ := asIntOf_inv (act_ok ha)
    obtain ⟨v2, m2, h2, hC⟩ := M_bind_ok hB
    clear hB
    have hD := act_ok hC
    clear hC
    unfold binopVal at hD
    obtain ⟨b, m3, hb, hE⟩ := Act_bind_ok hD
    clear hD
    have hv2 : (∃ kb, v2 = .int kb b) ∧ m3 = m2 := by
      split at hb
      · exact asInt_inv hb
      · obtain ⟨rfl, rfl⟩ := asIntOf_inv hb; exact ⟨⟨_, rfl⟩, rfl⟩
    obtain ⟨⟨kb, rfl⟩, rfl⟩ := hv2
    obtain ⟨r, m4, hr, hF⟩ := Act_bind_ok hE
    obtain ⟨hr', rfl⟩ := liftUB_inv hr
    cases hF
    exact ⟨f, a, _, kb, b, r, rfl, h1, h2, hr', rfl⟩

omit [PtrInv] in
/-- A checked index that has a value has one from 0 to its bound: the
shift is undefined for a negative operand (§6.5.7p4), and the addition
where it exceeds the largest value of the type (§6.5p5). -/
theorem guard_bound {env : Env} {g : Expr} {ub : Int} (hb : guardBound ctx.dm g = some ub)
    {fuel : Nat} {m m' : Mem} {v : Value} (h : evalRv ctx env fuel g m = .ok (v, m')) :
    ∃ k x, v = .int k x ∧ 0 ≤ x ∧ x ≤ ub := by
  unfold guardBound at hb
  split at hb
  · rename_i k c
    split at hb
    · rename_i hc
      cases hb
      cases evalRv_const_inv h
      exact ⟨_, _, rfl, hc, Int.le_refl _⟩
    · cases hb
  · rename_i k k1 k2 e z k3 c k4 c'
    split at hb
    · rename_i hcond
      obtain ⟨rfl, rfl, rfl, rfl, hsg, rfl, rfl⟩ := hcond
      cases hb
      obtain ⟨f, a, m1, kb, b, r, rfl, h1, h2, hr, rfl⟩ := evalRv_binop_inv h
      obtain ⟨f, a1, m2, kb1, b1, r1, rfl, h3, h4, hr1, ha⟩ := evalRv_binop_inv h1
      obtain ⟨f, a2, m3, kb2, b2, r2, rfl, h5, h6, hr2, ha1⟩ := evalRv_binop_inv h3
      cases ha
      cases ha1
      cases evalRv_const_inv h2
      cases evalRv_const_inv h4
      cases evalRv_const_inv h6
      refine ⟨_, _, rfl, ?_⟩
      simp only [DataModel.arith, DataModel.wrapOrOverflow, hsg, ↓reduceIte, Int.toNat_zero,
        Int.pow_zero, Int.mul_one] at hr hr1 hr2
      split at hr2
      · cases hr2
      · split at hr2
        · rename_i hs
          cases hr2
          split at hr1
          · rename_i hin
            cases hr1
            split at hr
            · cases hr
              have hin := of_decide_eq_true hin
              unfold DataModel.inRange at hin
              omega
            · cases hr
          · cases hr1
        · cases hr2
    · cases hb
  · cases hb

end

/-! ## Objects that hold pointers -/

section

variable [PtrInv] {B : Type} {ctx : Ctx B}

omit [PtrInv] in
theorem cellP_check {dm : DataModel} {m : Mem} {id : AllocId} {p : Pointer}
    (h : CellP dm m id p) :
    m.check p dm.sizeofPointer dm.sizeofPointer = .ok (id, 0) := by
  obtain ⟨a, ha, rfl, hl, hk, -, hs, -, hal⟩ := h
  simp [Mem.check, ha, hl, hk, hs, hal]

omit [PtrInv] in
/-- Reading an object that holds a pointer gives the pointer
(§6.3.2.1p2, §6.2.6.1p4). -/
theorem loadVal_ptr (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {id : AllocId} {p q0 : Pointer}
    (q : Quals) (T : CType) (hc : CellP ctx.dm m id p) (hp : HoldsP ctx.dm m id q0) :
    loadVal ctx (.pointer q T) p m = .ok (.ptr q0, m) := by
  have hck := cellP_check hc
  obtain ⟨a, ha, rfl, -, -, -, -, hbl, -⟩ := hc
  obtain ⟨a', ha', hb, hlt⟩ := hp
  rw [ha] at ha'
  cases ha'
  have hlb : m.loadBytes ⟨.alloc id, a.base⟩ ctx.dm.sizeofPointer ctx.dm.sizeofPointer =
      .ok a.bytes := by
    simp only [Mem.loadBytes, hck, bind, Except.bind, ha, List.drop_zero]
    rw [← hbl, List.take_length]
  have hd := decodePtr_encodePtr m hptr hlt
  rw [← hb] at hd
  simp [loadVal, sizeAlignOf, sizeAlign, hlb, hd, liftUB, bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

omit [PtrInv] in
/-- A store of a pointer to an object of pointer type (§6.5.16.1p2,
§6.9.1p10): the object holds the pointer, and no other allocation has
changed. -/
theorem storeVal_ptr {m : Mem} {id : AllocId} {p qv : Pointer} (q : Quals) (U : CType)
    (hc : CellP ctx.dm m id p) (hlt : qv.addr < 2 ^ (8 * ctx.dm.sizeofPointer)) :
    ∃ m', storeVal ctx (.pointer q U) p (.ptr qv) m = .ok ((), m') ∧ CellP ctx.dm m' id p ∧
      HoldsP ctx.dm m' id qv ∧ Upd id m m' := by
  have hck := cellP_check hc
  obtain ⟨a, ha, rfl, hl, hk, hro, hs, hbl, hal⟩ := hc
  obtain ⟨bs, hbse⟩ : ∃ bs, bs = Mem.encodePtr ctx.dm.sizeofPointer qv := ⟨_, rfl⟩
  have hbs : bs.length = ctx.dm.sizeofPointer := by
    simp [hbse, Mem.encodePtr, Mem.leBytes_length]
  have hw : Mem.writeAt a.bytes 0 bs = bs := by simp [Mem.writeAt, hbs, hbl]
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  have hst : m.storeBytes ⟨.alloc id, a.base⟩ bs ctx.dm.sizeofPointer =
      .ok { m with allocs := m.allocs.set id { a with bytes := bs } } := by
    simp only [Mem.storeBytes, hbs, hck, bind, Except.bind, ha, hro, hw]
    rfl
  refine ⟨{ m with allocs := m.allocs.set id { a with bytes := bs } }, ?_,
    ⟨{ a with bytes := bs }, by simp [hid], rfl, hl, hk, hro, hs, hbs, hal⟩,
    ⟨{ a with bytes := bs }, by simp [hid], hbse, hlt⟩,
    Upd.set ha bs (hbs.trans hbl.symm)⟩
  simp [storeVal, sizeAlignOf, sizeAlign, ← hbse, hst, liftUB, bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]

omit [PtrInv] in
/-- An object of pointer type whose declaration is reached (§6.2.4p6):
its value becomes indeterminate, and it is the room for a pointer still. -/
theorem uninitAt_ptr {m : Mem} {id : AllocId} {p : Pointer} (q : Quals) (U : CType)
    (hc : CellP ctx.dm m id p) :
    ∃ m', uninitAt ctx p (.pointer q U) m = .ok ((), m') ∧ CellP ctx.dm m' id p ∧ Upd id m m' := by
  have hck := cellP_check hc
  obtain ⟨a, ha, rfl, hl, hk, hro, hs, hbl, hal⟩ := hc
  have hbs : (staleBytes (.pointer q U) ctx.dm.sizeofPointer).length = ctx.dm.sizeofPointer :=
    List.length_replicate
  have hw : Mem.writeAt a.bytes 0 (staleBytes (.pointer q U) ctx.dm.sizeofPointer) =
      staleBytes (.pointer q U) ctx.dm.sizeofPointer := by simp [Mem.writeAt, hbl, hbs]
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  have hst : m.storeBytes ⟨.alloc id, a.base⟩ (staleBytes (.pointer q U) ctx.dm.sizeofPointer)
      ctx.dm.sizeofPointer =
        .ok { m with allocs := m.allocs.set id { a with bytes := staleBytes (.pointer q U) ctx.dm.sizeofPointer } } := by
    simp only [Mem.storeBytes, hbs, hck, bind, Except.bind, ha, hro, hw]
    rfl
  refine ⟨_, ?_, ⟨{ a with bytes := staleBytes (.pointer q U) ctx.dm.sizeofPointer },
    by simp [hid], rfl, hl, hk, hro, hs, hbs, hal⟩,
    Upd.set ha _ (hbs.trans hbl.symm)⟩
  simp [uninitAt, sizeAlignOf, sizeAlign, hst, liftUB, bind, StateT.bind, Except.bind,
    get, getThe, MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]

omit [PtrInv] in
/-- Simple assignment to an object of pointer type (§6.5.16.1p2): the
object holds the pointer, the value of the assignment is the pointer,
and no other allocation has changed. -/
theorem assignVal_ptr (hptr : 0 < ctx.dm.sizeofPointer) {m : Mem} {id : AllocId} {p qv : Pointer}
    (q : Quals) (U : CType) (hc : CellP ctx.dm m id p) (hlt : qv.addr < 2 ^ (8 * ctx.dm.sizeofPointer)) :
    ∃ m', assignVal ctx (.pointer q U) p (.ptr qv) m = .ok (.ptr qv, m') ∧ CellP ctx.dm m' id p ∧
      HoldsP ctx.dm m' id qv ∧ Upd id m m' := by
  obtain ⟨m', hs, hc', hP, hu⟩ := storeVal_ptr q U hc hlt
  refine ⟨m', ?_, hc', hP, hu⟩
  unfold assignVal
  rw [Act_bind_apply, hs]
  exact loadVal_ptr hptr q U hc' hP

omit [PtrInv] in
/-- A new object of pointer type: an allocation of its own with room for a
pointer (§6.2.4p6), beyond every existing one. -/
theorem allocObject_cell {dm : DataModel} (hptr : 0 < dm.sizeofPointer) (init : List MemByte) (m : Mem)
    (hlim : m.limit ≤ 2 ^ (8 * dm.sizeofPointer)) :
    OkA (allocObject dm.sizeofPointer dm.sizeofPointer init m) (fun r m' => r.1 = m.allocs.length ∧
      CellP dm m' r.1 ⟨.alloc r.1, r.2⟩ ∧ m'.allocs.length = m.allocs.length + 1 ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (Hid m → Hid m')) := by
  rw [allocObject_eq]
  cases hal : m.alloc .object dm.sizeofPointer dm.sizeofPointer false init with
  | none => trivial
  | some r =>
    obtain ⟨m', id⟩ := r
    obtain ⟨rfl, a, hm', hk, hl, hro, hs, hbl, hb⟩ := alloc_object hal
    have hmax : max dm.sizeofPointer 1 = dm.sizeofPointer := by omega
    rw [hmax] at hs hbl hb
    have hget : m'.allocs[m.allocs.length]? = some a := by simp [hm']
    have hget' : m'.allocs[m.allocs.length]! = a := by
      simp [List.getElem!_eq_getElem?_getD, hget]
    exact ⟨rfl, ⟨a, hget, by rw [hget'], hl, hk, hro, hs, hbl, hb, by
        obtain ⟨-, a', e, h⟩ := alloc_limit hal
        rw [hm'] at e
        cases List.append_cancel_left e
        omega⟩, by simp [hm'],
      fun j hj => by simp [hm', List.getElem?_append_left hj], (alloc_limit hal).1,
      Hid.alloc hal⟩

/-- A subobject of an object of the profile is aligned for its type
(§6.2.8p1). -/
theorem holdsG_sub_aligned {dm : DataModel} {tenv : TypeEnv} {m : Mem} {T U : CType}
    {b : Nat → Bool} {ro : Bool} {id : AllocId} {base o s al : Nat}
    (h : HoldsG dm tenv m T b ro id ⟨.alloc id, base⟩) (hs : Sub dm tenv T o U)
    (hU : sizeAlign dm tenv U = some (s, al)) : (base + o) % al = 0 := by
  have hw := h.wf
  obtain ⟨a, S, A, -, hp, -, -, -, -, hS, -, -, hal, -⟩ := h
  cases hp
  obtain ⟨-, s', a', hU', -, ho, hA⟩ := hs.bounds hw hS
  rw [hU] at hU'
  cases hU'
  have h1 : al ∣ a.base :=
    Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hA) (Nat.dvd_of_mod_eq_zero hal)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h1 (Nat.dvd_of_mod_eq_zero ho))

/-- The address of a subobject of an object of the profile is a value of
a pointer (§6.2.6.1), and so is the address one past it (§6.5.6p8). -/
theorem holdsG_sub_addr_lt {dm : DataModel} {tenv : TypeEnv} {m : Mem} {T U : CType}
    {b : Nat → Bool} {ro : Bool} {id : AllocId} {base o s al : Nat}
    (h : HoldsG dm tenv m T b ro id ⟨.alloc id, base⟩) (hs : Sub dm tenv T o U)
    (hU : sizeAlign dm tenv U = some (s, al)) : base + o + s < 2 ^ (8 * dm.sizeofPointer) := by
  have hw := h.wf
  obtain ⟨a, S, A, -, hp, -, -, -, -, hS, -, -, -, hlim, -⟩ := h
  cases hp
  obtain ⟨-, s', a', hU', hle, -, -⟩ := hs.bounds hw hS
  rw [hU] at hU'
  cases hU'
  omega

/-- A subobject of an object of the profile has a type of the profile. -/
theorem holdsG_sub_wf {dm : DataModel} {tenv : TypeEnv} {m : Mem} {T U : CType}
    {b : Nat → Bool} {ro : Bool} {id : AllocId} {p : Pointer} {o : Nat}
    (h : HoldsG dm tenv m T b ro id p) (hs : Sub dm tenv T o U) : Wf dm tenv U := by
  have hw := h.wf
  obtain ⟨a, S, A, -, -, -, -, -, -, hS, -⟩ := h
  exact (hs.bounds hw hS).1

theorem Pointee.wf {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem}
    {U : CType} {c : Bool} {q : Pointer} (h : Pointee dm tenv Θ n m U c q) : Wf dm tenv U := by
  obtain ⟨idt, base, o, -, -, hs, hh⟩ := h
  exact holdsG_sub_wf hh hs

omit [PtrInv] in
/-- The element type of an array type of the profile has a size. -/
theorem Wf.elem_size {dm : DataModel} {tenv : TypeEnv} {t : CType} {n : Nat}
    (h : Wf dm tenv (.array t n)) : ∃ s a, sizeAlign dm tenv t = some (s, a) := by
  cases h with
  | arr _ hs _ _ => exact ⟨_, _, hs⟩

omit [PtrInv] in
/-- The size of a type of the profile is a multiple of its alignment, so
the objects of an array of it are all aligned (§6.2.8p1, §6.5.3.4p6). -/
theorem Wf.size_mod {dm : DataModel} {tenv : TypeEnv} {T : CType} {S A : Nat}
    (h : Wf dm tenv T) (hS : sizeAlign dm tenv T = some (S, A)) : S % A = 0 := by
  cases h with
  | int k =>
    simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at hS
    obtain ⟨rfl, rfl⟩ := hS
    exact Nat.mod_self _
  | ptr q U h =>
    simp only [sizeAlign, Option.some.injEq, Prod.mk.injEq] at hS
    obtain ⟨rfl, rfl⟩ := hS
    exact Nat.mod_self _
  | arr _ hs hn hm =>
    rw [sizeAlign_array hs hn] at hS
    cases hS
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hm) _)
  | struct hf _ _ hm _ _ _ =>
    rw [sizeAlign_struct hf] at hS
    cases hS
    exact hm
  | union hf _ _ hm _ _ _ _ _ =>
    rw [sizeAlign_comp hf] at hS
    cases hS
    exact hm

/-- A pointer to an object of the profile is aligned for the object's
type (§6.2.8p1). -/
theorem Pointee.aligned {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem}
    {U : CType} {c : Bool} {q : Pointer} {s al : Nat} (h : Pointee dm tenv Θ n m U c q)
    (hU : sizeAlign dm tenv U = some (s, al)) : q.addr % al = 0 := by
  obtain ⟨idt, base, o, -, rfl, hs, hh⟩ := h
  exact holdsG_sub_aligned hh hs hU

/-- The address one past an object of the profile is a value of a pointer
(§6.5.6p8). -/
theorem Pointee.end_lt {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem}
    {U : CType} {c : Bool} {q : Pointer} {s al : Nat} (h : Pointee dm tenv Θ n m U c q)
    (hU : sizeAlign dm tenv U = some (s, al)) : q.addr + s < 2 ^ (8 * dm.sizeofPointer) := by
  obtain ⟨idt, base, o, -, rfl, hs, hh⟩ := h
  exact holdsG_sub_addr_lt hh hs hU

omit [PtrInv] in
/-- A conversion of a pointer to a pointer type for which it is aligned
gives the pointer (§6.3.2.3p7). -/
theorem castVal_ptr {q : Quals} {U : CType} {p : Pointer} (m : Mem)
    (h : ∀ s al, sizeAlign ctx.dm ctx.tenv U = some (s, al) → p.addr % al = 0) :
    castVal ctx (.pointer q U) (.ptr p) m = .ok (.ptr p, m) := by
  unfold castVal
  cases hU : sizeAlign ctx.dm ctx.tenv U with
  | none => simp [hU]; rfl
  | some r =>
    obtain ⟨s, al⟩ := r
    simp [hU, h s al hU]
    rfl

/-! ## Structures as values -/

omit [PtrInv] in
/-- A read inside the range of a write gives the bytes written. -/
theorem readAt_writeAt_inside (l bs : List MemByte) (off j n : Nat) (h : j + n ≤ bs.length)
    (hlen : off + bs.length ≤ l.length) :
    ((Mem.writeAt l off bs).drop (off + j)).take n = (bs.drop j).take n := by
  apply List.ext_getElem?
  intro t
  simp only [List.getElem?_take, List.getElem?_drop, Mem.writeAt]
  split
  · rename_i ht
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 1
    simp
    omega
  · rfl

omit [PtrInv] in
/-- A read inside a range of bytes that were read is a read of those
bytes. -/
theorem take_drop_sub (l : List MemByte) (o s j n : Nat) (h : j + n ≤ s) :
    (((l.drop o).take s).drop j).take n = (l.drop (o + j)).take n := by
  apply List.ext_getElem?
  intro t
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rename_i ht
    simp only [show j + t < s by omega, ↓reduceIte]
    congr 1
    omega
  · rfl

/-- An aggregate with a value of the type of a subobject of it written
there: it is the aggregate as before, with the integer objects of the
subobject assigned, and no other allocation has changed. -/
theorem holdsG_setSub {dm : DataModel} {tenv : TypeEnv} (hpos : ∀ k, 0 < dm.sizeOf k) {m : Mem}
    {T U : CType} {b b' : Nat → Bool} {ro : Bool} {id : AllocId} {p : Pointer} {a : Allocation}
    (h : HoldsG dm tenv m T b ro id p) (ha : m.allocs[id]? = some a) {o : Nat}
    (hs : Sub dm tenv T o U) {bs : List MemByte} (hv : AggVal dm tenv U bs)
    (hb' : ∀ j kj, Leaf dm tenv T j kj → b' j = true →
      (∃ j' k', j = o + j' ∧ Leaf dm tenv U j' k' ∧ KSame dm k' kj) ∨ b j = true) :
    HoldsG dm tenv
        { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } }
        T b' ro id p ∧
      Upd id m
        { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } } := by
  have hw := h.wf
  obtain ⟨a0, S, A, ha0, rfl, hlv, hk, hro, hok, hS, hsize, hbl, hal, hlim, hd, hdp⟩ := h
  rw [ha] at ha0
  cases ha0
  obtain ⟨s, al, hU, hbs, hdv, hdq⟩ := hv
  obtain ⟨hwU, s', al', hU', hle, -, -⟩ := hs.bounds hw hS
  have hss : s = s' := congrArg Prod.fst (Option.some.inj (hU.symm.trans hU'))
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨?_, Upd.set ha _ (Mem.writeAt_length _ _ _ (by omega))⟩
  refine ⟨{ a with bytes := Mem.writeAt a.bytes o bs }, S, A, by simp [hid], rfl, hlv, hk, hro, hok,
    hS, hsize, ?_, hal, hlim, fun j kj hlj hb => ?_, fun j qj Uj hlj hb => ?_⟩
  · show (Mem.writeAt a.bytes o bs).length = _
    rw [Mem.writeAt_length _ _ _ (by omega)]; exact hbl
  · show ∃ v, Reads dm kj (((Mem.writeAt a.bytes o bs).drop j).take (dm.sizeOf kj)) v
    obtain ⟨b2, -, -⟩ := hlj.bounds hw hS
    rcases hs.leaf_cases hw hS hU hlj with ⟨j', k', rfl, hl', hks⟩ | hlt | hgt
    · obtain ⟨b3, -, -⟩ := hl'.bounds hwU hU
      rw [← hks.1, readAt_writeAt_inside _ _ _ _ _ (by omega) (by omega)]
      exact decodeInt_ksame hks (hdv j' k' hl')
    · rw [readAt_writeAt_other _ _ _ _ _ (.inl hlt) (by omega)]
      refine hd j kj hlj ((hb' j kj hlj hb).resolve_left fun ⟨j', k', e, hl', hks⟩ => ?_)
      have := hpos kj
      omega
    · rw [readAt_writeAt_other _ _ _ _ _ (.inr (by omega)) (by omega)]
      refine hd j kj hlj ((hb' j kj hlj hb).resolve_left fun ⟨j', k', e, hl', hks⟩ => ?_)
      obtain ⟨b3, -, -⟩ := hl'.bounds hwU hU
      have := hpos kj
      have := hks.1
      omega
  · show PtrIs dm Uj qj.const (((Mem.writeAt a.bytes o bs).drop j).take dm.sizeofPointer)
    have hlj' := hlj.leaf hw
    have hps := hlj.psize hw
    obtain ⟨b2, -, -⟩ := hlj'.bounds hw hS
    simp only [scalarKind] at b2
    have h0 := hpos .ulong
    rcases hs.leaf_cases hw hS hU hlj' with ⟨j', k', rfl, hl', hks⟩ | hlt | hgt
    · obtain ⟨u, hu, rfl⟩ := hl'.toScalar
      obtain ⟨b3, -, -⟩ := hl'.bounds hwU hU
      have h1 := hpos (scalarKind u)
      have hks1 := hks.1
      simp only [scalarKind] at hks1
      rcases hlj.apart hw (hs.scalar hu) ⟨qj, Uj, rfl⟩ with ⟨-, rfl⟩ | h2 | h2
      · rw [readAt_writeAt_inside _ _ _ _ _ (by simp only [scalarKind] at b3; omega) (by omega)]
        exact hdq j' qj Uj hu
      · simp only [scalarKind] at h2; omega
      · omega
    · simp only [scalarKind] at hlt
      rw [readAt_writeAt_other _ _ _ _ _ (.inl (by omega)) (by omega)]
      refine hdp j qj Uj hlj ((hb' j _ hlj' hb).resolve_left fun ⟨j', k', e, hl', hks⟩ => ?_)
      omega
    · rw [readAt_writeAt_other _ _ _ _ _ (.inr (by omega)) (by omega)]
      refine hdp j qj Uj hlj ((hb' j _ hlj' hb).resolve_left fun ⟨j', k', e, hl', hks⟩ => ?_)
      obtain ⟨b3, -, -⟩ := hl'.bounds hwU hU
      have := hks.1
      simp only [scalarKind] at this
      omega

/-- The access to a subobject of an aggregate is within it and aligned
(§6.5.6p8, §6.2.8p1). -/
theorem holdsG_checkSub {dm : DataModel} {tenv : TypeEnv} {m : Mem} {T U : CType}
    {b : Nat → Bool} {ro : Bool} {id : AllocId} {p : Pointer} (h : HoldsG dm tenv m T b ro id p)
    {o s al : Nat} (hs : Sub dm tenv T o U) (hU : sizeAlign dm tenv U = some (s, al)) :
    m.check ⟨p.prov, p.addr + o⟩ s al = .ok (id, o) := by
  have hw := h.wf
  obtain ⟨a, S, A, ha, rfl, hlv, hk, hro, hok, hS, hsize, hbl, hal, hlim, hd⟩ := h
  have hmod := holdsG_sub_aligned
    (⟨a, S, A, ha, rfl, hlv, hk, hro, hok, hS, hsize, hbl, hal, hlim, hd⟩ :
      HoldsG dm tenv m T b ro id ⟨.alloc id, a.base⟩) hs hU
  obtain ⟨-, s', al', hU', hle, -, -⟩ := hs.bounds hw hS
  have hss : s = s' := congrArg Prod.fst (Option.some.inj (hU.symm.trans hU'))
  have h1 : ¬ (a.base + a.size < a.base + o + s) := by omega
  simp [Mem.check, ha, hlv, hk, h1, hmod]

/-- Reading a structure that is a subobject of an aggregate, every
integer object of which is assigned, gives a value of its type
(§6.3.2.1p2). -/
theorem loadVal_agg {m : Mem} {T : CType} {b : Nat → Bool} {ro : Bool} {id : AllocId}
    {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b ro id p) {o : Nat} {tag : String}
    (hs : Sub ctx.dm ctx.tenv T o (.composite .struct tag))
    (hb : ∀ j k, Leaf ctx.dm ctx.tenv (.composite .struct tag) j k → b (o + j) = true) :
    ∃ bs, loadVal ctx (.composite .struct tag) ⟨p.prov, p.addr + o⟩ m = .ok (.agg bs, m) ∧
      AggVal ctx.dm ctx.tenv (.composite .struct tag) bs := by
  have hw := h.wf
  have ⟨a, S, A, ha, hp, hlv, hk, hro, hok, hS, hsize, hbl, hal, hlim, hd, hdp⟩ := h
  obtain ⟨hwU, s, al, hU, hle, -, -⟩ := hs.bounds hw hS
  have hc := holdsG_checkSub h hs hU
  subst hp
  have hlb : m.loadBytes ⟨.alloc id, a.base + o⟩ s al = .ok ((a.bytes.drop o).take s) := by
    simp only [Mem.loadBytes, hc, bind, Except.bind, ha]
  refine ⟨(a.bytes.drop o).take s, ?_, s, al, hU, by simp; omega, fun j k hl => ?_, fun j q U hl => ?_⟩
  · simp [loadVal, sizeAlignOf, hU, hlb, liftUB, bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]
  · obtain ⟨b3, -, -⟩ := hl.bounds hwU hU
    rw [take_drop_sub _ _ _ _ _ b3]
    exact hd (o + j) k (hs.leaf hl) (hb j k hl)
  · have hl' := hl.leaf hwU
    obtain ⟨b3, -, -⟩ := hl'.bounds hwU hU
    simp only [scalarKind] at b3
    rw [hl.psize hwU] at b3
    rw [take_drop_sub _ _ _ _ _ b3]
    exact hdp (o + j) q U (hs.scalar hl) (hb j _ hl')

/-- A store of a value of a structure type to a subobject of an aggregate
(§6.5.16.1p2, §6.9.1p10): the integer objects of the subobject are
assigned, the others are as they were, no other allocation has changed,
and the subobject holds the value. -/
theorem storeVal_agg (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {T : CType} {b : Nat → Bool}
    {id : AllocId} {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b false id p) {o : Nat}
    {tag : String} (hs : Sub ctx.dm ctx.tenv T o (.composite .struct tag)) {bs : List MemByte}
    (hv : AggVal ctx.dm ctx.tenv (.composite .struct tag) bs) :
    ∃ m', storeVal ctx (.composite .struct tag) ⟨p.prov, p.addr + o⟩ (.agg bs) m = .ok ((), m') ∧
      HoldsG ctx.dm ctx.tenv m' T
        (fun j => (leaves ctx.dm ctx.tenv depth (.composite .struct tag)).any
          (fun l => j == o + l.1) || b j) false id p ∧
      Upd id m m' ∧ Pres ctx.dm ctx.tenv T id m m' ∧
      loadVal ctx (.composite .struct tag) ⟨p.prov, p.addr + o⟩ m' = .ok (.agg bs, m') := by
  have hw := h.wf
  have ⟨a, S, A, ha, hp, hlv, hk, hro, hok, hS, hsize, hbl, hal, hlim, hd⟩ := h
  have ⟨s, al, hU, hbs, hdv⟩ := hv
  obtain ⟨hwU, s', al', hU', hle, -, -⟩ := hs.bounds hw hS
  have hss : s = s' := congrArg Prod.fst (Option.some.inj (hU.symm.trans hU'))
  have hc := holdsG_checkSub h hs hU
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨h1, h2⟩ := holdsG_setSub hpos
    (b' := fun j => (leaves ctx.dm ctx.tenv depth (.composite .struct tag)).any
      (fun l => j == o + l.1) || b j) h ha hs hv (fun j kj hlj hj => by
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hj
      rcases hj with ⟨l, hl, rfl⟩ | hj
      · have hl2 := leaves_leaf _ _ _ _ hl
        rcases hlj.apart hw (hs.leaf hl2) with ⟨-, hks⟩ | hlt | hgt
        · exact .inl ⟨l.1, l.2, rfl, hl2, hks.symm⟩
        · have := hpos kj
          omega
        · have := hpos l.2
          omega
      · exact .inr hj)
  have hc' : Mem.check
      { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } }
      ⟨p.prov, p.addr + o⟩ s al = .ok (id, o) := holdsG_checkSub h1 hs hU
  subst hp
  refine ⟨_, ?_, h1, h2, fun b0 ro0 p0 h' =>
    (holdsG_setSub hpos (b' := b0) h' ha hs hv (fun _ _ _ e => .inr e)).1, ?_⟩
  · have hst : m.storeBytes ⟨.alloc id, a.base + o⟩ bs al =
        .ok { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } } := by
      simp only [Mem.storeBytes, hbs, hc, bind, Except.bind, ha, hro rfl]
      rfl
    simp [storeVal, sizeAlignOf, hU, hbs, hst, liftUB, bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]
  · have hrd := Mem.readAt_writeAt a.bytes bs o (by omega)
    rw [hbs] at hrd
    simp [loadVal, sizeAlignOf, hU, Mem.loadBytes, hc', hid, hrd, liftUB, bind, StateT.bind,
      Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- Simple assignment to a structure that is a subobject of an aggregate
(§6.5.16.1): its value is the value stored (§6.5.16p3). -/
theorem assignVal_agg (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {T : CType} {b : Nat → Bool}
    {id : AllocId} {p : Pointer} (h : HoldsG ctx.dm ctx.tenv m T b false id p) {o : Nat}
    {tag : String} (hs : Sub ctx.dm ctx.tenv T o (.composite .struct tag)) {bs : List MemByte}
    (hv : AggVal ctx.dm ctx.tenv (.composite .struct tag) bs) :
    ∃ m', assignVal ctx (.composite .struct tag) ⟨p.prov, p.addr + o⟩ (.agg bs) m =
        .ok (.agg bs, m') ∧
      HoldsG ctx.dm ctx.tenv m' T
        (fun j => (leaves ctx.dm ctx.tenv depth (.composite .struct tag)).any
          (fun l => j == o + l.1) || b j) false id p ∧
      Upd id m m' ∧ Pres ctx.dm ctx.tenv T id m m' := by
  obtain ⟨m', hst, hh, hu, hpr, hld⟩ := storeVal_agg hpos h hs hv
  exact ⟨m', by unfold assignVal; rw [Act_bind_apply, hst]; exact hld, hh, hu, hpr⟩

end

/-! ## Counted pointers -/

/-- What the check knows of an argument for a count (`Bound`) holds of the
value `K`, under the counts of the running function (`Typing.cnt`). -/
def Bound.le (Θ : Typing) : Bound → Int → Prop
  | .any, _ => True
  | .lit n, K => K ≤ n
  | .cnt c _, K => K ≤ Θ.cnt c
  | .sub c _ d, K => K ≤ Θ.cnt c - d
  | .diff c i _ none, K => K ≤ Θ.cnt c - Θ.cnt i
  | .diff c i _ (some m), K => K ≤ (Θ.cnt c - Θ.cnt i) % (m : Int)

/-- A bound by a count holds in a scope (`Scope.boundOk`) where the name
is a count of that type. -/
theorem boundOk_cnt {Γ : Scope} {c : Ident} {k : IntKind} (h : Γ.boundOk (.cnt c k) = true) :
    ∃ w, Γ.find c = some w ∧ w.frozen = true ∧ w.val = none ∧ w.kind = k ∧ c ≠ movName := by
  simp only [Scope.boundOk] at h
  split at h
  · rename_i w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, bne_iff_ne] at h
    exact ⟨w, hw, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem boundOk_sub {Γ : Scope} {c : Ident} {k : IntKind} {d : Int}
    (h : Γ.boundOk (.sub c k d) = true) :
    ∃ w, Γ.find c = some w ∧ w.frozen = true ∧ w.val = none ∧ w.kind = k ∧ c ≠ movName :=
  boundOk_cnt (k := k) (by simpa only [Scope.boundOk] using h)

section

variable [PtrInv] {ctx : Ctx Stmt}

omit [PtrInv] in
/-- Subtraction in a signed type that has a value: the difference, which
the type represents (§6.5p5). -/
theorem arith_sub_signed {dm : DataModel} {k : IntKind} {a b r : Int}
    (hsg : dm.isSigned k = true) (h : dm.arith .sub k a b = .ok r) :
    r = a - b ∧ dm.inRange k (a - b) := by
  simp only [DataModel.arith, DataModel.wrapOrOverflow, hsg, ↓reduceIte] at h
  split at h
  · rename_i hin
    cases h
    exact ⟨rfl, of_decide_eq_true hin⟩
  · cases h

omit [PtrInv] in
/-- Addition in a signed type that has a value: the sum, which the type
represents (§6.5p5). -/
theorem arith_add_signed {dm : DataModel} {k : IntKind} {a b r : Int}
    (hsg : dm.isSigned k = true) (h : dm.arith .add k a b = .ok r) :
    r = a + b ∧ dm.inRange k (a + b) := by
  simp only [DataModel.arith, DataModel.wrapOrOverflow, hsg, ↓reduceIte] at h
  split at h
  · rename_i hin
    cases h
    exact ⟨rfl, of_decide_eq_true hin⟩
  · cases h

omit [PtrInv] in
/-- A shift to the left by no bits in a signed type that has a value: the
operand, which is not negative (§6.5.7p4). -/
theorem arith_shl0_signed {dm : DataModel} {k : IntKind} {a r : Int}
    (hsg : dm.isSigned k = true) (h : dm.arith .shl k a 0 = .ok r) : r = a ∧ 0 ≤ a := by
  simp only [DataModel.arith, hsg, ↓reduceIte, Int.toNat_zero, Int.pow_zero, Int.mul_one] at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      cases h
      exact ⟨rfl, hs.1⟩
    · cases h

omit [PtrInv] in
theorem evalRv_const_mem {env : Env} {fuel : Nat} {k : IntKind} {c : Int} {m m' : Mem} {v : Value}
    (h : evalRv ctx env fuel (.intConst k c) m = .ok (v, m')) : m' = m := by
  cases fuel with
  | zero => cases h
  | succ f =>
    have h := act_ok (x := constVal ctx k c) h
    unfold constVal at h
    split at h
    · cases h; rfl
    · cases h

omit [PtrInv] in
/-- Reading an integer object leaves the memory as it is, and an integer it
gives has the type of the object (§6.3.2.1p2). -/
theorem loadVal_int_inv {k : IntKind} {p : Pointer} {m m' : Mem} {v : Value}
    (h : loadVal ctx (.int k) p m = .ok (v, m')) : v.hasKind k ∧ m' = m := by
  unfold loadVal at h
  obtain ⟨⟨s, a⟩, m1, h1, h2⟩ := Act_bind_ok h
  have e1 : m1 = m := by
    unfold sizeAlignOf at h1
    cases hs : sizeAlign ctx.dm ctx.tenv (.int k) with
    | none => rw [hs] at h1; cases h1
    | some p => rw [hs] at h1; cases h1; rfl
  subst e1
  obtain ⟨mm, m2, hget, h3⟩ := Act_bind_ok h2
  have e2 : mm = m1 ∧ m2 = m1 := by cases hget; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨bs, m3, h4, h5⟩ := Act_bind_ok h3
  obtain ⟨-, rfl⟩ := liftUB_inv h4
  obtain ⟨h6, rfl⟩ := liftUB_inv h5
  rcases Compiler.Kit.decodeIntVal_ok h6 with ⟨y, e, -⟩ | ⟨y, t, e, -⟩
  · exact ⟨.inl ⟨y, e⟩, rfl⟩
  · exact ⟨.inr ⟨y, t, e⟩, rfl⟩

omit [PtrInv] in
/-- The value of an integer object named in the scope (§6.5.1p2,
§6.3.2.1p2): what is read from where the name is, in a memory the read
leaves as it is. -/
theorem evalRv_loadVar_inv {env : Env} {fuel : Nat} {k : IntKind} {c : Ident} {m m' : Mem}
    {v : Value} (h : evalRv ctx env fuel (.load (.int k) (.var c)) m = .ok (v, m')) :
    ∃ pc, lookupVar ctx env c m = .ok (pc, m) ∧
      loadVal ctx (.int k) pc m = .ok (v, m) ∧ v.hasKind k ∧ m' = m := by
  cases fuel with
  | zero => cases h
  | succ f =>
    have h0 : (evalLv ctx env f (.var c) >>= fun p => act (loadVal ctx (.int k) p)) m =
        .ok (v, m') := h
    obtain ⟨pc, m1, h1, h2⟩ := M_bind_ok h0
    cases f with
    | zero => cases h1
    | succ f' =>
      have h1' := act_ok (x := lookupVar ctx env c) h1
      have e : m1 = m := by
        unfold lookupVar at h1'
        cases hs : (env.lookup c <|> ctx.globals.lookup c) with
        | none => rw [hs] at h1'; cases h1'
        | some p => rw [hs] at h1'; cases h1'; rfl
      subst e
      have h2' := act_ok h2
      obtain ⟨hk, rfl⟩ := loadVal_int_inv h2'
      exact ⟨pc, h1', h2', hk, rfl⟩

omit [PtrInv] in
theorem evalRv_cast_inv {env : Env} {fuel : Nat} {t t' : CType} {e : Expr} {m m' : Mem}
    {v : Value} (h : evalRv ctx env fuel (.cast t t' e) m = .ok (v, m')) :
    ∃ f v1 m1, fuel = f + 1 ∧ evalRv ctx env f e m = .ok (v1, m1) ∧
      castVal ctx t' v1 m1 = .ok (v, m') := by
  cases fuel with
  | zero => cases h
  | succ f =>
    have h0 : (evalRv ctx env f e >>= fun v => act (castVal ctx t' v)) m = .ok (v, m') := h
    obtain ⟨v1, m1, h1, h2⟩ := M_bind_ok h0
    exact ⟨f, v1, m1, rfl, h1, act_ok h2⟩

omit [PtrInv] in
/-- A count as the check reads it (`cntRead`): the value of the parameter,
converted where the expression converts it, in a memory the read leaves
as it is. -/
theorem cntRead_inv {env : Env} {k : IntKind} {e : Expr} {c : Ident} {kc : IntKind} {cast : Bool}
    (hr : cntRead ctx.dm k e = some (c, kc, cast)) {fuel : Nat} {m m' : Mem} {k0 : IntKind} {y : Int}
    (h : evalRv ctx env fuel e m = .ok (.int k0 y, m')) :
    m' = m ∧ ∃ pc V K, lookupVar ctx env c m = .ok (pc, m) ∧
      loadVal ctx (.int kc) pc m = .ok (V, m) ∧ V.num? = some K ∧
      (cast = true → ctx.dm.minValue k ≤ ctx.dm.minValue kc) ∧
      Value.int k0 y = .int k (if cast = true then ctx.dm.convert k K else K) := by
  unfold cntRead at hr
  split at hr
  · rename_i kc' c'
    split at hr
    · rename_i hk
      cases hr
      subst hk
      obtain ⟨pc, hl, hv, hk, rfl⟩ := evalRv_loadVar_inv h
      rcases hk with ⟨x, e⟩ | ⟨x, t, e⟩ <;> cases e
      exact ⟨rfl, pc, _, _, hl, hv, rfl, fun h => (by cases h), rfl⟩
    · cases hr
  · rename_i kc0 k' kc' c'
    split at hr
    · rename_i hcond
      obtain ⟨rfl, rfl, hmin⟩ := hcond
      cases hr
      obtain ⟨f, v1, m1, rfl, h1, h2⟩ := evalRv_cast_inv h
      obtain ⟨pc, hl, hv, hk, rfl⟩ := evalRv_loadVar_inv h1
      rcases hk with ⟨K, rfl⟩ | ⟨K, t, rfl⟩
      · cases (castVal_int (ctx := ctx) _ _ _ _).symm.trans h2
        exact ⟨rfl, pc, _, K, hl, hv, rfl, fun _ => hmin, rfl⟩
      · rw [Compiler.Kit.castVal_int_byte] at h2
        split at h2
        · cases h2
        · cases t with
          | indet => cases h2
          | prov i => cases h2; exact ⟨rfl, pc, _, K, hl, hv, rfl, fun _ => hmin, rfl⟩
    · cases hr
  · cases hr

omit [PtrInv] in
/-- What a value is checked against (`cntTop`): the largest value of the
type less the count, or less one less than the count, in a memory the
evaluation leaves as it is. -/
theorem cntTop_inv {env : Env} {k : IntKind} {t : Expr} {c : Ident} {kc : IntKind}
    {cast strict : Bool} (ht : cntTop ctx.dm k t = some ((c, kc, cast), strict))
    (hsg : ctx.dm.isSigned k = true) {fuel : Nat} {m m' : Mem} {v : Value}
    (h : evalRv ctx env fuel t m = .ok (v, m')) :
    m' = m ∧ ∃ pc V K, lookupVar ctx env c m = .ok (pc, m) ∧
      loadVal ctx (.int kc) pc m = .ok (V, m) ∧ V.num? = some K ∧
      (cast = true → ctx.dm.minValue k ≤ ctx.dm.minValue kc) ∧
      v = .int k (ctx.dm.maxValue k - ((if cast = true then ctx.dm.convert k K else K) -
        (if strict = true then 1 else 0))) := by
  unfold cntTop at ht
  split at ht
  · rename_i k1 k2 mx r
    split at ht
    · rename_i hcond
      obtain ⟨rfl, rfl, rfl⟩ := hcond
      obtain ⟨f, a, m1, kb, b, r0, rfl, h1, h2, hr, rfl⟩ := evalRv_binop_inv h
      cases evalRv_const_inv h1
      cases evalRv_const_mem h1
      split at ht
      · rename_i k3 r' k4 one
        split at ht
        · rename_i hcond
          obtain ⟨rfl, rfl, rfl⟩ := hcond
          obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 ht
          cases e
          obtain ⟨f, a2, m2, kb2, b2, r2, rfl, h3, h4, hr2, e⟩ := evalRv_binop_inv h2
          cases e
          cases evalRv_const_inv h4
          cases evalRv_const_mem h4
          obtain ⟨rfl, pc, V, K, hl, hv, hn, hmin, e⟩ := cntRead_inv hp h3
          cases e
          refine ⟨rfl, pc, V, K, hl, hv, hn, hmin, ?_⟩
          obtain ⟨rfl, -⟩ := arith_sub_signed hsg hr2
          obtain ⟨rfl, -⟩ := arith_sub_signed hsg hr
          rfl
        · cases ht
      · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 ht
        cases e
        obtain ⟨rfl, pc, V, K, hl, hv, hn, hmin, e⟩ := cntRead_inv hp h2
        cases e
        refine ⟨rfl, pc, V, K, hl, hv, hn, hmin, ?_⟩
        obtain ⟨rfl, -⟩ := arith_sub_signed hsg hr
        simp
    · cases ht
  · cases ht

omit [PtrInv] in
/-- A value checked against a count that is a parameter (`cguard`): if
the expression has a value, the value is not negative, and it is less
than the count, or not greater than it. The shift is undefined for a
negative operand (§6.5.7p4), and the addition where the sum exceeds the
largest value of the type (§6.5p5). -/
theorem cguard_inv (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {g : Expr} {c : Ident}
    {kc : IntKind} {strict : Bool} (hg : cguard ctx.dm g = some (c, kc, strict)) {fuel : Nat}
    {m m' : Mem} {v : Value} (h : evalRv ctx env fuel g m = .ok (v, m')) :
    ∃ k x, v = .int k x ∧ 0 ≤ x ∧ ∀ pc K, lookupVar ctx env c m' = .ok (pc, m') →
      loadVal ctx (.int kc) pc m' = .ok (.int kc K, m') → ctx.dm.inRange kc K →
      x + (if strict = true then 1 else 0) ≤ K := by
  unfold cguard at hg
  split at hg
  · rename_i k k1 k2 ei kz z t t'
    split at hg
    · rename_i hcond
      obtain ⟨rfl, rfl, hsg, rfl⟩ := hcond
      split at hg
      · rename_i r r' ht ht'
        split at hg
        · rename_i hrr
          subst hrr
          obtain ⟨⟨c0, kc0, cast⟩, st⟩ := r
          cases hg
          obtain ⟨f, a, m1, kb, b, r, rfl, h1, h2, hr, rfl⟩ := evalRv_binop_inv h
          obtain ⟨f, a1, m2, kb1, b1, r1, rfl, h3, h4, hr1, ha⟩ := evalRv_binop_inv h1
          obtain ⟨f, a2, m3, kb2, b2, r2, rfl, h5, h6, hr2, ha1⟩ := evalRv_binop_inv h3
          cases ha
          cases ha1
          cases evalRv_const_inv h6
          obtain ⟨rfl, pc1, V1, K1, hl1, hv1, hn1, hmin1, e1⟩ := cntTop_inv ht hsg h4
          obtain ⟨rfl, pc2, V2, K2, hl2, hv2, hn2, hmin2, e2⟩ := cntTop_inv ht' hsg h2
          cases e1
          cases e2
          cases hl1.symm.trans hl2
          cases hv1.symm.trans hv2
          cases hn1.symm.trans hn2
          have hN : ctx.dm.inRange kc0 K1 →
              (if cast = true then ctx.dm.convert k2 K1 else K1) ≤ K1 := by
            intro hrange
            split
            · rename_i hc
              exact convert_le _ _ _ (width_pos (hpos k2))
                (Int.le_trans (hmin1 hc) hrange.1)
            · exact Int.le_refl _
          generalize (if cast = true then ctx.dm.convert k2 K1 else K1) = N at *
          generalize (if st = true then (1 : Int) else 0) = s at *
          obtain ⟨rfl, hs0⟩ := arith_shl0_signed hsg hr2
          obtain ⟨rfl, hin⟩ := arith_add_signed hsg hr1
          obtain ⟨rfl, -⟩ := arith_sub_signed hsg hr
          unfold DataModel.inRange at hin
          refine ⟨_, _, rfl, by omega, fun pc K hl hv hrange => ?_⟩
          cases hl1.symm.trans hl
          cases hv1.symm.trans hv
          cases hn1
          have := hN hrange
          omega
        · cases hg
      · cases hg
    · cases hg
  · cases hg

omit [PtrInv] in
/-- A value checked against a count is the value that is checked. -/
theorem cguard_inner {env : Env} {k k1 k2 kz : IntKind} {z : Int} {g t t' : Expr} {c : Ident}
    {kc : IntKind} {strict : Bool}
    (hg : cguard ctx.dm (.binop .sub k (.binop .add k1 (.binop .shl k2 g (.intConst kz z)) t) t') =
      some (c, kc, strict)) {fuel : Nat} {m m' : Mem} {v : Value}
    (h : evalRv ctx env fuel (.binop .sub k (.binop .add k1 (.binop .shl k2 g (.intConst kz z)) t) t') m =
      .ok (v, m')) :
    ∃ f y m1, evalRv ctx env f g m = .ok (.int k y, m1) ∧ v = .int k y ∧ 0 ≤ y := by
  simp only [cguard] at hg
  split at hg
  · rename_i hcond
    obtain ⟨rfl, rfl, hsg, rfl⟩ := hcond
    split at hg
    · rename_i r r' ht ht'
      split at hg
      · rename_i hrr
        subst hrr
        obtain ⟨⟨c0, kc0, cast⟩, st⟩ := r
        cases hg
        obtain ⟨f, a, m1, kb, b, r, rfl, h1, h2, hr, rfl⟩ := evalRv_binop_inv h
        obtain ⟨f, a1, m2, kb1, b1, r1, rfl, h3, h4, hr1, ha⟩ := evalRv_binop_inv h1
        obtain ⟨f, a2, m3, kb2, b2, r2, rfl, h5, h6, hr2, ha1⟩ := evalRv_binop_inv h3
        cases ha
        cases ha1
        cases evalRv_const_inv h6
        obtain ⟨rfl, pc1, V1, K1, hl1, hv1, hn1, -, e1⟩ := cntTop_inv ht hsg h4
        obtain ⟨rfl, pc2, V2, K2, hl2, hv2, hn2, -, e2⟩ := cntTop_inv ht' hsg h2
        cases e1
        cases e2
        cases hl1.symm.trans hl2
        cases hv1.symm.trans hv2
        cases hn1.symm.trans hn2
        obtain ⟨rfl, hs0⟩ := arith_shl0_signed hsg hr2
        obtain ⟨rfl, -⟩ := arith_add_signed hsg hr1
        obtain ⟨rfl, -⟩ := arith_sub_signed hsg hr
        refine ⟨_, _, _, h5, ?_, hs0⟩
        congr 1
        omega
      · cases hg
    · cases hg
  · cases hg

omit [PtrInv] in
/-- A constant checked against a count (`cguard`, `guardConst`): if the
expression has a value, it is the constant: `((K << 0) + t) - t` is `K`
where nothing in it is undefined (§6.5.7p4, §6.5p5). -/
theorem cguard_const {env : Env} {g : Expr} {c : Ident} {kc : IntKind} {strict : Bool} {K : Int}
    (hg : cguard ctx.dm g = some (c, kc, strict)) (hK : guardConst g = some K) {fuel : Nat}
    {m m' : Mem} {v : Value} (h : evalRv ctx env fuel g m = .ok (v, m')) :
    ∃ k, v = .int k K := by
  unfold guardConst at hK
  split at hK
  · rename_i k k1 k2 kk K' kz z t t'
    cases hK
    simp only [cguard] at hg
    split at hg
    · rename_i hcond
      obtain ⟨rfl, rfl, hsg, rfl⟩ := hcond
      split at hg
      · rename_i r r' ht ht'
        split at hg
        · rename_i hrr
          subst hrr
          obtain ⟨⟨c0, kc0, cast⟩, st⟩ := r
          cases hg
          obtain ⟨f, a, m1, kb, b, r, rfl, h1, h2, hr, rfl⟩ := evalRv_binop_inv h
          obtain ⟨f, a1, m2, kb1, b1, r1, rfl, h3, h4, hr1, ha⟩ := evalRv_binop_inv h1
          obtain ⟨f, a2, m3, kb2, b2, r2, rfl, h5, h6, hr2, ha1⟩ := evalRv_binop_inv h3
          cases ha
          cases ha1
          cases evalRv_const_inv h5
          cases evalRv_const_inv h6
          obtain ⟨rfl, pc1, V1, K1, hl1, hv1, hn1, hmin1, e1⟩ := cntTop_inv ht hsg h4
          obtain ⟨rfl, pc2, V2, K2, hl2, hv2, hn2, hmin2, e2⟩ := cntTop_inv ht' hsg h2
          cases e1
          cases e2
          cases hl1.symm.trans hl2
          cases hv1.symm.trans hv2
          cases hn1.symm.trans hn2
          obtain ⟨rfl, -⟩ := arith_shl0_signed hsg hr2
          obtain ⟨rfl, -⟩ := arith_add_signed hsg hr1
          obtain ⟨rfl, -⟩ := arith_sub_signed hsg hr
          exact ⟨k2, by simp⟩
        · cases hg
      · cases hg
    · cases hg
  · cases hK

end

section

variable [PtrInv] {ctx : Ctx Stmt} {Θ : Typing} {n : Nat}

/-- A count of the running function: reading it gives the value the
scope has for it (the counter of a loop the check follows, `Var.val`), or
else the value the call gave it (`Typing.cnt`), a value of its type. -/
theorem frozen_load (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {Γ : Scope} {env : Env}
    {c : Ident} {w : Var} (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ ctx.globals))
    (hf : Γ.find c = some w) (hfz : w.frozen = true) :
    ∃ pc, lookupVar ctx env c m = .ok (pc, m) ∧
      loadVal ctx (.int w.kind) pc m = .ok (.int w.kind (w.val.getD (Θ.cnt c)), m) ∧
      ctx.dm.inRange w.kind (w.val.getD (Θ.cnt c)) := by
  obtain ⟨id, p, h1, h2, -⟩ := hv.find hf
  have hagg := Var.frozen_agg hfz
  have hnp : ∀ q U, w.agg ≠ some (.pointer q U) := by
    rw [hagg]
    intro q U h
    cases h
  obtain ⟨⟨-, hh⟩, hx⟩ := (Slot.obj_iffx hnp).1 h2
  obtain ⟨a, ha, hd⟩ := hx.1 hfz
  have hname : w.name = c := Scope.find_name hf
  rw [hname] at hd
  have hty : w.ty = .int w.kind := by simp only [Var.ty, hagg]
  rw [hty] at hh
  exact ⟨p, lookupVar_ok h1 m, loadVal_dec hh.toHoldsR ha hd,
    decodeInt_inRange (width_pos (hpos w.kind)) hd.1⟩

/-- A count of the running function that is a parameter: reading it gives
the value the call gave it (`Typing.cnt`), a value of its type. -/
theorem count_load (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {Γ : Scope} {env : Env}
    {c : Ident} {w : Var} (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ ctx.globals))
    (hf : Γ.find c = some w) (hfz : w.frozen = true) (hvn : w.val = none) :
    ∃ pc, lookupVar ctx env c m = .ok (pc, m) ∧
      loadVal ctx (.int w.kind) pc m = .ok (.int w.kind (Θ.cnt c), m) ∧
      ctx.dm.inRange w.kind (Θ.cnt c) := by
  have := frozen_load hpos hv hf hfz
  rwa [hvn] at this

omit [PtrInv] in
/-- A comparison that gave a value: the operands were integers, the left
one of the kind of the comparison (§6.5.8p6, §6.5.9p3). -/
theorem evalRv_cmp_inv {env : Env} {fuel : Nat} {op : DataModel.CmpOp} {k : IntKind}
    {e1 e2 : Expr} {m m' : Mem} {v : Value}
    (h : evalRv ctx env fuel (.cmp op k e1 e2) m = .ok (v, m')) :
    ∃ f a m1 kb b, fuel = f + 1 ∧ evalRv ctx env f e1 m = .ok (.int k a, m1) ∧
      evalRv ctx env f e2 m1 = .ok (.int kb b, m') ∧ v = .int .int (DataModel.cmp op a b) := by
  cases fuel with
  | zero => cases h
  | succ f =>
    have h0 : (evalRv ctx env f e1 >>= fun v1 => act (asIntOf k v1) >>= fun a =>
        evalRv ctx env f e2 >>= fun v2 => act (cmpVal op k a v2)) m = .ok (v, m') := h
    clear h
    obtain ⟨v1, m1, h1, hA⟩ := M_bind_ok h0
    obtain ⟨a, m1', ha, hB⟩ := M_bind_ok hA
    obtain ⟨rfl, rfl⟩ := asIntOf_inv (act_ok ha)
    obtain ⟨v2, m2, h2, hC⟩ := M_bind_ok hB
    have hD := act_ok hC
    unfold cmpVal at hD
    obtain ⟨b, m3, hb, hE⟩ := Act_bind_ok hD
    obtain ⟨rfl, rfl⟩ := asIntOf_inv hb
    cases hE
    exact ⟨f, a, _, _, b, rfl, h1, h2, rfl⟩

/-- An expression whose value the check knows (`Scope.eval`) has that
value where the interpreter gives it one, and its evaluation leaves the
memory as it is: a constant (§6.4.4.1), a count of the value the scope
has for it (`frozen_load`), and conversions (§6.3.1.3), arithmetic
operators (§6.5.5 to §6.5.7) and comparisons (§6.5.8, §6.5.9) of such
values. -/
theorem eval_val (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ ctx.globals)) (e : Expr) :
    ∀ {k : IntKind} {K : Int} {fuel : Nat} {m' : Mem} {v : Value},
      Scope.eval ctx.dm Γ e = some (k, K) → evalRv ctx env fuel e m = .ok (v, m') →
      v = .int k K ∧ m' = m := by
  fun_induction Scope.eval ctx.dm Γ e with
  | case1 k c =>
    intro k' K fuel m' v he h
    cases he
    exact ⟨evalRv_const_inv h, evalRv_const_mem h⟩
  | case2 k x w hf hc =>
    intro k' K fuel m' v he h
    obtain ⟨hfz, rfl⟩ := hc
    cases hw : w.val with
    | none => rw [hw] at he; cases he
    | some K0 =>
      rw [hw] at he
      cases he
      obtain ⟨pc, hl, hld, -, rfl⟩ := evalRv_loadVar_inv h
      obtain ⟨pc', hl', hld', -⟩ := frozen_load hpos hv hf hfz
      rw [hl] at hl'
      cases hl'
      rw [hld, hw] at hld'
      cases hld'
      exact ⟨rfl, rfl⟩
  | case3 => intro _ _ _ _ _ he; cases he
  | case4 => intro _ _ _ _ _ he; cases he
  | case5 src k e ih =>
    intro k' K fuel m' v he h
    cases he' : Scope.eval ctx.dm Γ e with
    | none => rw [he'] at he; cases he
    | some r =>
      rw [he'] at he
      cases he
      obtain ⟨f, v1, m1, rfl, h1, h2⟩ := evalRv_cast_inv h
      obtain ⟨rfl, rfl⟩ := ih he' h1
      rw [castVal_int] at h2
      cases h2
      exact ⟨rfl, rfl⟩
  | case6 op k e1 e2 a b hb ha r hr ih1 ih2 =>
    intro k' K fuel m' v he h
    cases he
    obtain ⟨f, a', m1, kb, b', r', rfl, h1, h2, hr', rfl⟩ := evalRv_binop_inv h
    obtain ⟨e1v, rfl⟩ := ih1 ha h1
    obtain ⟨e2v, rfl⟩ := ih2 hb h2
    cases e1v
    cases e2v
    rw [hr] at hr'
    cases hr'
    exact ⟨rfl, rfl⟩
  | case7 => intro _ _ _ _ _ he; cases he
  | case8 => intro _ _ _ _ _ he; cases he
  | case9 op k e1 e2 a b hb ha ih1 ih2 =>
    intro k' K fuel m' v he h
    cases he
    obtain ⟨f, a', m1, kb, b', rfl, h1, h2, rfl⟩ := evalRv_cmp_inv h
    obtain ⟨e1v, rfl⟩ := ih1 ha h1
    obtain ⟨e2v, rfl⟩ := ih2 hb h2
    cases e1v
    cases e2v
    exact ⟨rfl, rfl⟩
  | case10 => intro _ _ _ _ _ he; cases he
  | case11 => intro _ _ _ _ _ he; cases he

/-- An index whose value the check knows (`Scope.index`) has that value. -/
theorem index_val (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ ctx.globals)) {g : Expr} {c : Nat}
    (hc : Γ.index ctx.dm g = some c) {fuel : Nat} {m' : Mem} {v : Value}
    (h : evalRv ctx env fuel g m = .ok (v, m')) : ∃ k, v = .int k (c : Int) := by
  unfold Scope.index at hc
  split at hc
  · rename_i k c' he
    split at hc
    · rename_i h0
      cases hc
      obtain ⟨rfl, -⟩ := eval_val hpos hv g he h
      exact ⟨k, by rw [Int.toNat_of_nonneg h0]⟩
    · cases hc
  · cases hc

/-- What a simple assignment of a value the check knows to an integer
object leaves in the object: the value, converted to its type
(§6.5.16.1p2, §6.3.1.3). -/
theorem assign_fixed (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {Γ : Scope} {env : Env}
    (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ ctx.globals)) {x : Ident} {k k0 : IntKind}
    {b : Bool} {id : AllocId} {p : Pointer} {e0 : Expr} {K0 : Int}
    (hl : (env ++ ctx.globals).lookup x = some p) (hh : Holds ctx.dm m k b id p)
    (he : Scope.eval ctx.dm Γ e0 = some (k0, K0)) {fuel : Nat} {m' : Mem} {v : Value}
    (h : evalRv ctx env fuel (.assign (.int k) (.var x) e0) m = .ok (v, m')) :
    Fixed ctx.dm m' k (ctx.dm.convert k K0) id := by
  cases fuel with
  | zero => cases h
  | succ f =>
    have h0 : (evalLv ctx env f (.var x) >>= fun p => evalRv ctx env f e0 >>= fun v =>
        act (assignVal ctx (.int k) p v)) m = .ok (v, m') := h
    obtain ⟨p1, m1, h1, hA⟩ := M_bind_ok h0
    cases f with
    | zero => cases h1
    | succ f' =>
      have h1' := act_ok (x := lookupVar ctx env x) h1
      rw [lookupVar_ok hl] at h1'
      cases h1'
      obtain ⟨v0, m2, h2, hB⟩ := M_bind_ok hA
      obtain ⟨rfl, rfl⟩ := eval_val hpos hv e0 he h2
      have hC := act_ok hB
      obtain ⟨m3, hs, -, -, hfx⟩ := storeVal_int_fixed (k' := k0)
        (width_pos (hpos k)) K0 hh
      unfold assignVal at hC
      obtain ⟨u, m4, h4, h5⟩ := Act_bind_ok hC
      rw [hs] at h4
      cases h4
      obtain ⟨-, rfl⟩ := loadVal_int_inv h5
      exact hfx

omit [PtrInv] in
/-- What the third expression of a loop the check follows leaves in its
counter (`stepVal`): `x op= d` reads the counter, applies the operator
in the type of the computation and stores the result, converted to the
type of the counter (§6.5.16.2p3, §6.3.1.3). -/
theorem step_fixed (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m : Mem} {env : Env} {x : Ident}
    {k : IntKind} {b : Bool} {id : AllocId} {p : Pointer} {K K' : Int} {st : Expr}
    (hl : (env ++ ctx.globals).lookup x = some p) (hh : Holds ctx.dm m k b id p)
    (hK : Fixed ctx.dm m k K id) (hs : stepVal ctx.dm x k K st = some K') {fuel : Nat} {m' : Mem}
    {v : Value} (h : evalRv ctx env fuel st m = .ok (v, m')) : Fixed ctx.dm m' k K' id := by
  unfold stepVal at hs
  split at hs
  · rename_i lk op ck post y c' d
    split at hs
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      split at hs
      · rename_i r hr
        cases hs
        cases fuel with
        | zero => cases h
        | succ f =>
          have h0 : (evalLv ctx env f (.var y) >>= fun p =>
              evalRv ctx env f (.intConst c' d) >>= fun v => act (loadVal ctx (.int lk) p) >>= fun old =>
              act (assignOpVal ctx lk op ck post p old v)) m = .ok (v, m') := h
          obtain ⟨p1, m1, h1, hA⟩ := M_bind_ok h0
          cases f with
          | zero => cases h1
          | succ f' =>
            have h1' := act_ok (x := lookupVar ctx env y) h1
            rw [lookupVar_ok hl] at h1'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h1')
            obtain ⟨v3, m3, h3, hA⟩ := M_bind_ok hA
            obtain ⟨rfl, rfl⟩ := And.intro (evalRv_const_inv h3) (evalRv_const_mem h3).symm
            obtain ⟨old, m2, h2, hC⟩ := M_bind_ok hA
            have h2' := act_ok h2
            obtain ⟨a, ha, hd⟩ := hK
            have hld := loadVal_dec hh.toR ha hd
            rw [hld] at h2'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h2')
            have hD := act_ok hC
            unfold assignOpVal at hD
            obtain ⟨o1, m0, h0', hD⟩ := Act_bind_ok hD
            obtain ⟨rfl, rfl⟩ : ctx.dm.convert ck K = o1 ∧ m = m0 := by cases h0'; exact ⟨rfl, rfl⟩
            obtain ⟨r1, m4, h4, hE⟩ := Act_bind_ok hD
            have hr1 : r1 = d ∧ m4 = m := by
              split at h4
              · obtain ⟨⟨_, e⟩, rfl⟩ := asInt_inv h4
                cases e; exact ⟨rfl, rfl⟩
              · obtain ⟨e, rfl⟩ := asIntOf_inv h4
                cases e; exact ⟨rfl, rfl⟩
            obtain ⟨rfl, rfl⟩ := hr1
            obtain ⟨res, m5, h5, hF⟩ := Act_bind_ok hE
            obtain ⟨hres, rfl⟩ := liftUB_inv h5
            rw [hr] at hres
            cases hres
            obtain ⟨m6, hs6, -, -, hfx⟩ := storeVal_int_fixed (k' := lk)
              (width_pos (hpos lk)) (ctx.dm.convert lk r) hh
            obtain ⟨u, m7, h7, h8⟩ := Act_bind_ok hF
            rw [hs6] at h7
            cases h7
            cases h8
            rwa [convert_idem _ _ _ (width_pos (hpos lk))] at hfx
      · cases hs
    · cases hs
  · cases hs

/-- The bound of a checked value (`gbound`) holds of the value the
expression has, which is not negative, in a scope where the bound means
something (`Scope.boundOk`). -/
theorem gbound_le (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m m' : Mem} {env : Env}
    {g : Expr} {fuel : Nat} {v : Value} (h : evalRv ctx env fuel g m = .ok (v, m')) :
    gbound ctx.dm g = .any ∨ ∃ k x, v = .int k x ∧ 0 ≤ x ∧
      ∀ {Γ : Scope}, Vars ctx.dm ctx.tenv Θ n m' Γ (env ++ ctx.globals) →
        Γ.boundOk (gbound ctx.dm g) = true → (gbound ctx.dm g).le Θ x := by
  unfold gbound
  split
  · rename_i ub hub
    obtain ⟨k, x, rfl, h0, hx⟩ := guard_bound hub h
    exact .inr ⟨k, x, rfl, h0, fun _ _ => hx⟩
  · split
    · rename_i c kc hcg
      obtain ⟨k, x, rfl, h0, hx⟩ := cguard_inv hpos hcg h
      refine .inr ⟨k, x, rfl, h0, fun {Γ} hv hok => ?_⟩
      obtain ⟨w, hw, hfz, hvn, rfl, -⟩ := boundOk_cnt hok
      obtain ⟨pc, hl, hld, hin⟩ := count_load hpos hv hw hfz hvn
      have := hx pc _ hl hld hin
      simpa [Bound.le] using this
    · exact .inl rfl

omit [PtrInv] in
theorem boundOk_diff {Γ : Scope} {c i : Ident} {k : IntKind} {m : Option Nat}
    (h : Γ.boundOk (.diff c i k m) = true) :
    ∃ w v, Γ.find c = some w ∧ w.frozen = true ∧ w.val = none ∧ w.kind = k ∧
      Γ.find i = some v ∧ v.frozen = true ∧ v.val = none ∧ v.kind = k := by
  simp only [Scope.boundOk] at h
  split at h
  · rename_i w v hw hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    exact ⟨w, v, hw, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, hv, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- The bound of an argument for a count of the type `kp` (`cbound`)
holds of the value the parameter gets: the argument converted to the
type of the parameter (§6.5.2.2p7, §6.3.1.3). -/
theorem cbound_le (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {m m' : Mem} {Γ : Scope} {env : Env}
    {e : Expr} {kp : IntKind} {fuel : Nat} {k : IntKind} {y : Int}
    (hv : Vars ctx.dm ctx.tenv Θ n m' Γ (env ++ ctx.globals))
    (hok : Γ.boundOk (cbound ctx.dm kp e) = true)
    (h : evalRv ctx env fuel e m = .ok (.int k y, m')) :
    (cbound ctx.dm kp e).le Θ (ctx.dm.convert kp y) := by
  have hg : ∀ {g : Expr} {f : Nat} {m0 m1 : Mem} {v : Value} {x : Int},
      Γ.boundOk (gbound ctx.dm g) = true → evalRv ctx env f g m0 = .ok (v, m1) →
      (∀ k x', v = .int k x' → m1 = m' ∧ ctx.dm.convert kp x' = ctx.dm.convert kp x) →
      (gbound ctx.dm g).le Θ (ctx.dm.convert kp x) := by
    intro g f m0 m1 v x hok hev hval
    rcases gbound_le (Θ := Θ) (n := n) hpos hev with ha | ⟨k', x', rfl, h0, hx⟩
    · rw [ha]
      exact True.intro
    · obtain ⟨rfl, e⟩ := hval _ _ rfl
      rw [← e]
      have hx := hx hv hok
      have hle : ctx.dm.convert kp x' ≤ x' :=
        convert_le _ _ _ (width_pos (hpos kp))
          (Int.le_trans (minValue_nonpos ctx.dm kp) h0)
      generalize gbound ctx.dm g = b at hx ⊢
      cases b with
      | any => exact True.intro
      | lit ub => exact Int.le_trans hle hx
      | cnt c kc => exact Int.le_trans hle hx
      | sub c kc d => exact Int.le_trans hle hx
      | diff c i kc m => cases m <;> exact Int.le_trans hle hx
  unfold cbound at hok ⊢
  split at hok
  · -- the difference of two integer objects
    rename_i k0 k1 c k2 i
    split at hok
    · rename_i hk
      obtain ⟨rfl, rfl, rfl, hnb⟩ := hk
      simp only [ne_eq, hnb, not_false_eq_true, and_self, ↓reduceIte] at hok ⊢
      obtain ⟨f, a, m1, kb, b, r, rfl, h1, h2, hr, e⟩ := evalRv_binop_inv h
      cases e
      obtain ⟨pc, hl, hld, -, rfl⟩ := evalRv_loadVar_inv h1
      obtain ⟨pi, hli, hldi, -, rfl⟩ := evalRv_loadVar_inv h2
      obtain ⟨w, v, hw, hfz, hvn, hwk, hv', hfz', hvn', hvk⟩ := boundOk_diff hok
      subst hwk
      obtain ⟨pc', hl', hld', hin⟩ := count_load hpos hv hw hfz hvn
      obtain ⟨pi', hli', hldi', hin'⟩ := count_load hpos hv hv' hfz' hvn'
      rw [hvk] at hldi'
      cases hl.symm.trans hl'
      cases hld.symm.trans hld'
      cases hli.symm.trans hli'
      cases hldi.symm.trans hldi'
      cases hsg : ctx.dm.isSigned w.kind
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [DataModel.arith, DataModel.wrapOrOverflow, hsg, Bool.false_eq_true, ↓reduceIte] at hr
        cases hr
        rw [convert_idem _ _ _ (width_pos (hpos w.kind))]
        show ctx.dm.convert w.kind _ ≤ (Θ.cnt c - Θ.cnt i) % ((2 ^ ctx.dm.width w.kind : Nat) : Int)
        simp only [DataModel.convert, hnb, hsg, Bool.false_eq_true, ↓reduceIte]
        rw [show ((2 ^ ctx.dm.width w.kind : Nat) : Int) = (2 : Int) ^ ctx.dm.width w.kind by simp]
        exact Int.le_refl _
      · simp only [↓reduceIte]
        obtain ⟨rfl, hin2⟩ := arith_sub_signed hsg hr
        rw [ctx.dm.convert_of_inRange _ _ (width_pos (hpos w.kind)) hin2]
        exact Int.le_refl _
    · rename_i hk
      simp only [hk, ↓reduceIte]
      exact True.intro
  · rename_i k0 c
    split at hok
    · rename_i hk
      subst hk
      simp only [↓reduceIte]
      obtain ⟨pc, hl, hld, -, rfl⟩ := evalRv_loadVar_inv h
      obtain ⟨w, hw, hfz, hvn, rfl, -⟩ := boundOk_cnt hok
      obtain ⟨pc', hl', hld', hin⟩ := count_load hpos hv hw hfz hvn
      cases hl.symm.trans hl'
      cases hld.symm.trans hld'
      show ctx.dm.convert w.kind (Θ.cnt c) ≤ Θ.cnt c
      rw [ctx.dm.convert_of_inRange _ _ (width_pos (hpos w.kind)) hin]
      exact Int.le_refl _
    · rename_i hk
      simp only [hk, ↓reduceIte]
      exact True.intro
  · -- a count less a constant
    rename_i k0 k1 c k2 d
    split at hok
    · rename_i hk
      obtain ⟨rfl, rfl, rfl, hsg⟩ := hk
      simp only [hsg, and_self, ↓reduceIte]
      obtain ⟨f, a, m1, kb, b, r, rfl, h1, h2, hr, e⟩ := evalRv_binop_inv h
      cases e
      obtain ⟨pc, hl, hld, -, rfl⟩ := evalRv_loadVar_inv h1
      cases evalRv_const_inv h2
      cases evalRv_const_mem h2
      obtain ⟨w, hw, hfz, hvn, rfl, -⟩ := boundOk_sub hok
      obtain ⟨pc', hl', hld', hin⟩ := count_load hpos hv hw hfz hvn
      cases hl.symm.trans hl'
      cases hld.symm.trans hld'
      obtain ⟨rfl, hin'⟩ := arith_sub_signed hsg hr
      show ctx.dm.convert w.kind (Θ.cnt c - d) ≤ Θ.cnt c - d
      rw [ctx.dm.convert_of_inRange _ _ (width_pos (hpos w.kind)) hin']
      exact Int.le_refl _
    · rename_i hk
      simp only [hk, ↓reduceIte]
      exact True.intro
  · rename_i t0 k2 g
    split at hok
    · rename_i hk
      subst hk
      simp only [↓reduceIte]
      obtain ⟨f, v1, m1, rfl, h1, h2⟩ := evalRv_cast_inv h
      refine hg hok h1 fun k' x' e => ?_
      subst e
      cases (castVal_int (ctx := ctx) _ _ _ _).symm.trans h2
      exact ⟨rfl, (convert_idem _ _ _ (width_pos (hpos k))).symm⟩
    · rename_i hk
      simp only [hk, ↓reduceIte]
      exact True.intro
  · exact hg hok h fun k' x' e => by cases e; exact ⟨rfl, rfl⟩

end

section

variable [PtrInv] {B : Type} {ctx : Ctx B}

/-- The pointer `i` elements on from the first of what a pointer declared
with `__counted_by` points to, where the first and element `j` are
objects of one allocation (`Pointee`) and `i` is at most one past `j`:
the sum is formed, a pointer to an element or one past the last
(§6.5.6p8). -/
theorem ptrAddVal_upto {Θ : Typing} {n : Nat} {m : Mem} {U : CType} {c : Bool} {qv : Pointer}
    {s al i j : Nat} (h0 : Pointee ctx.dm ctx.tenv Θ n m U c ⟨qv.prov, qv.addr + 0 * s⟩)
    (hj : Pointee ctx.dm ctx.tenv Θ n m U c ⟨qv.prov, qv.addr + j * s⟩) (hij : i ≤ j + 1)
    (hsz : sizeAlign ctx.dm ctx.tenv U = some (s, al)) (k' : IntKind) :
    ptrAddVal ctx U qv (.int k' (i : Int)) m = .ok (.ptr ⟨qv.prov, qv.addr + i * s⟩, m) := by
  obtain ⟨id0, base0, o0, -, e0, hs0, hh0⟩ := h0
  obtain ⟨id1, base1, o1, -, e1, hs1, hh1⟩ := hj
  obtain ⟨prov, addr⟩ := qv
  simp only [Nat.zero_mul, Nat.add_zero, Pointer.mk.injEq] at e0 e1
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨e1p, e1a⟩ := e1
  cases e1p
  have hw0 := hh0.wf
  obtain ⟨a, S, A, ha, ep, hl, hk, -, -, hS, hsize, -, -, -, -⟩ := hh0
  cases ep
  obtain ⟨a', S', A', ha', ep', -⟩ := hh1
  rw [ha] at ha'
  cases ha'
  cases ep'
  obtain ⟨-, s0, a0, -, hle0, -, -⟩ := hs0.bounds hw0 hS
  obtain ⟨-, s1, a1, hU1, hle1, -, -⟩ := hs1.bounds hw0 hS
  rw [hsz] at hU1
  cases hU1
  have hmul : i * s ≤ j * s + s := by
    have := Nat.mul_le_mul_right s hij
    rwa [Nat.succ_mul] at this
  have ho : m.objectOf ⟨.alloc id0, a.base + o0⟩ = .ok (id0, a) := by
    simp [Mem.objectOf, ha, hl, hk]
  have e : (((a.base + o0 : Nat) : Int) + (i : Int) * (s : Int)).toNat = a.base + o0 + i * s := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
  have h0' : ¬ (a.base + o0 < a.base ∨ a.base + a.size < a.base + o0) := by omega
  have h1' : ¬ (((a.base + o0 : Nat) : Int) + (i : Int) * (s : Int) < a.base ∨
      (a.base : Int) + a.size < ((a.base + o0 : Nat) : Int) + (i : Int) * (s : Int)) := by
    rw [← Int.natCast_mul]
    omega
  have hp : m.ptrAdd ⟨.alloc id0, a.base + o0⟩ (i : Int) s =
      .ok ⟨.alloc id0, a.base + o0 + i * s⟩ := by
    simp only [Mem.ptrAdd, ho, bind, Except.bind, h0', h1', ↓reduceIte, e, pure, Except.pure]
  have hp := Mem.move_of (w := 8 * ctx.dm.sizeofPointer) hp
  simp [ptrAddVal, asInt, sizeAlignOf, hsz, hp, liftUB, bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- The pointer to element `i` of what a pointer declared with
`__counted_by` points to, where that element and the first are objects
of one allocation (`Pointee`): the sum is formed (§6.5.6p8). -/
theorem ptrAddVal_elem {Θ : Typing} {n : Nat} {m : Mem} {U : CType} {c : Bool} {qv : Pointer}
    {s al i : Nat} (h0 : Pointee ctx.dm ctx.tenv Θ n m U c ⟨qv.prov, qv.addr + 0 * s⟩)
    (hi : Pointee ctx.dm ctx.tenv Θ n m U c ⟨qv.prov, qv.addr + i * s⟩)
    (hsz : sizeAlign ctx.dm ctx.tenv U = some (s, al)) (k' : IntKind) :
    ptrAddVal ctx U qv (.int k' (i : Int)) m = .ok (.ptr ⟨qv.prov, qv.addr + i * s⟩, m) := by
  obtain ⟨id0, base0, o0, -, e0, hs0, hh0⟩ := h0
  obtain ⟨id1, base1, o1, -, e1, hs1, hh1⟩ := hi
  obtain ⟨prov, addr⟩ := qv
  simp only [Nat.zero_mul, Nat.add_zero, Pointer.mk.injEq] at e0 e1
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨e1p, e1a⟩ := e1
  cases e1p
  have hw0 := hh0.wf
  obtain ⟨a, S, A, ha, ep, hl, hk, -, -, hS, hsize, -, -, -, -⟩ := hh0
  cases ep
  obtain ⟨a', S', A', ha', ep', -⟩ := hh1
  rw [ha] at ha'
  cases ha'
  cases ep'
  obtain ⟨-, s0, a0, -, hle0, -, -⟩ := hs0.bounds hw0 hS
  obtain ⟨-, s1, a1, -, hle1, -, -⟩ := hs1.bounds hw0 hS
  have ho : m.objectOf ⟨.alloc id0, a.base + o0⟩ = .ok (id0, a) := by
    simp [Mem.objectOf, ha, hl, hk]
  have e : (((a.base + o0 : Nat) : Int) + (i : Int) * (s : Int)).toNat = a.base + o0 + i * s := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
  have h0' : ¬ (a.base + o0 < a.base ∨ a.base + a.size < a.base + o0) := by omega
  have h1' : ¬ (((a.base + o0 : Nat) : Int) + (i : Int) * (s : Int) < a.base ∨
      (a.base : Int) + a.size < ((a.base + o0 : Nat) : Int) + (i : Int) * (s : Int)) := by
    rw [← Int.natCast_mul]
    omega
  have hp : m.ptrAdd ⟨.alloc id0, a.base + o0⟩ (i : Int) s =
      .ok ⟨.alloc id0, a.base + o0 + i * s⟩ := by
    simp only [Mem.ptrAdd, ho, bind, Except.bind, h0', h1', ↓reduceIte, e, pure, Except.pure]
  have hp := Mem.move_of (w := 8 * ctx.dm.sizeofPointer) hp
  simp [ptrAddVal, asInt, sizeAlignOf, hsz, hp, liftUB, bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

end

end safecc.Safe
