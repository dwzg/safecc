-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Act

/-!
# The safe profile: elements of arrays

An array of integers is reached only by subscripting it with a *checked
index* (`guardBound`): an expression the checked semantics ends the
program at unless its value is an index of the array (§6.5.2.1p2,
§6.5.6p8). This module shows what the semantics does with such an
element: the pointer to it is formed, and it is read and stored like an
integer object.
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

/-- Element `i` of `n` elements of `s` bytes ends within them. -/
theorem elem_le {i n : Nat} (s : Nat) (h : i < n) : i * s + s ≤ n * s := by
  have := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

section

variable {ctx : Ctx Stmt}

/-! ## Elements -/

/-- The access to element `i` of an array is within it and aligned
(§6.5.6p8, §6.2.8). -/
theorem holdsA_check {dm : DataModel} {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool}
    {id : AllocId} {p : Pointer} (h : HoldsAR dm m k n b id p) {i : Nat} (hi : i < n) :
    m.check ⟨p.prov, p.addr + i * dm.sizeOf k⟩ (dm.sizeOf k) (dm.sizeOf k) =
      .ok (id, i * dm.sizeOf k) := by
  obtain ⟨a, ha, rfl, hl, hk, hs, hbl, hal, hd⟩ := h
  have := elem_le (dm.sizeOf k) hi
  have h1 : ¬ (a.base + a.size < a.base + i * dm.sizeOf k + dm.sizeOf k) := by omega
  have h2 : (a.base + i * dm.sizeOf k) % dm.sizeOf k = 0 := by
    rw [Nat.add_mul_mod_self_right]; exact hal
  simp [Mem.check, ha, hl, hk, h1, h2]

/-- The pointer to element `i` of an array (§6.5.6p8). -/
theorem ptrAddVal_elem {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId}
    {p : Pointer} (h : HoldsAR ctx.dm m k n b id p) {i : Nat} (hi : i < n) (k' : IntKind) :
    ptrAddVal ctx (.int k) p (.int k' (i : Int)) m =
      .ok (.ptr ⟨p.prov, p.addr + i * ctx.dm.sizeOf k⟩, m) := by
  obtain ⟨a, ha, rfl, hl, hk, hs, hbl, hal, hd⟩ := h
  have := elem_le (ctx.dm.sizeOf k) hi
  have ho : m.objectOf ⟨.alloc id, a.base⟩ = .ok (id, a) := by
    simp [Mem.objectOf, ha, hl, hk]
  have e : ((a.base : Int) + (i : Int) * (ctx.dm.sizeOf k : Int)).toNat =
      a.base + i * ctx.dm.sizeOf k := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]
  have h1 : ¬ ((a.base : Int) + (i : Int) * (ctx.dm.sizeOf k : Int) < a.base) := by
    have : (0 : Int) ≤ (i : Int) * (ctx.dm.sizeOf k : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have h2 : ¬ ((a.base : Int) + a.size < (a.base : Int) + (i : Int) * (ctx.dm.sizeOf k : Int)) := by
    rw [hs, ← Int.natCast_mul]
    omega
  have hp : m.ptrAdd ⟨.alloc id, a.base⟩ (i : Int) (ctx.dm.sizeOf k) =
      .ok ⟨.alloc id, a.base + i * ctx.dm.sizeOf k⟩ := by
    simp [Mem.ptrAdd, ho, bind, Except.bind, h1, h2, e, pure, Except.pure]
  simp [ptrAddVal, asInt, sizeAlignOf, sizeAlign, hp, liftUB, bind, StateT.bind, Except.bind, get,
    getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

/-- Reading an element of an array of assigned integers gives an integer
(§6.3.2.1p2). -/
theorem loadVal_elem {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId}
    {p : Pointer} (h : HoldsAR ctx.dm m k n b id p) {i : Nat} (hi : i < n) (hb : b i = true) :
    ∃ x, loadVal ctx (.int k) ⟨p.prov, p.addr + i * ctx.dm.sizeOf k⟩ m = .ok (.int k x, m) := by
  have hc := holdsA_check h hi
  obtain ⟨a, ha, rfl, hl, hk, hs, hbl, hal, hd⟩ := h
  obtain ⟨x, hx⟩ := hd i hi hb
  have hlb : m.loadBytes ⟨.alloc id, a.base + i * ctx.dm.sizeOf k⟩ (ctx.dm.sizeOf k)
      (ctx.dm.sizeOf k) = .ok ((a.bytes.drop (i * ctx.dm.sizeOf k)).take (ctx.dm.sizeOf k)) := by
    simp only [Mem.loadBytes, hc, bind, Except.bind, ha]
  refine ⟨x, ?_⟩
  simp [loadVal, sizeAlignOf, sizeAlign, hlb, hx, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure]

theorem loadInt_elem {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId}
    {p : Pointer} (h : HoldsAR ctx.dm m k n b id p) {i : Nat} (hi : i < n) (hb : b i = true) :
    ∃ x, loadInt ctx k ⟨p.prov, p.addr + i * ctx.dm.sizeOf k⟩ m = .ok (x, m) := by
  obtain ⟨x, hx⟩ := loadVal_elem h hi hb
  exact ⟨x, by unfold loadInt; rw [Act_bind_apply, hx]; rfl⟩

/-- The access to element `i` of an array at start-up (`startup`,
§6.7.9p11), which asks for no alignment. -/
theorem holdsA_check1 {dm : DataModel} {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool}
    {id : AllocId} {p : Pointer} (h : HoldsAR dm m k n b id p) {i : Nat} (hi : i < n) :
    m.check ⟨p.prov, p.addr + i * dm.sizeOf k⟩ (dm.sizeOf k) 1 = .ok (id, i * dm.sizeOf k) := by
  obtain ⟨a, ha, rfl, hl, hk, hs, hbl, hal, hd⟩ := h
  have := elem_le (dm.sizeOf k) hi
  have h1 : ¬ (a.base + a.size < a.base + i * dm.sizeOf k + dm.sizeOf k) := by omega
  simp [Mem.check, ha, hl, hk, h1, Nat.mod_one]

/-- An array with the bytes of an integer written to element `i`: it is
an array of integers as before, with element `i` assigned, and no other
allocation has changed. -/
theorem holdsAR_setElem {dm : DataModel} {m : Mem} {k : IntKind} {n : Nat} {b b' : Nat → Bool}
    {id : AllocId} {p : Pointer} {a : Allocation} (h : HoldsAR dm m k n b id p)
    (ha : m.allocs[id]? = some a) {i : Nat} (hi : i < n) {bs : List MemByte}
    (hbs : bs.length = dm.sizeOf k) (hdec : ∃ v, Mem.decodeInt dm k bs = .ok v)
    (hb' : ∀ j, j < n → b' j = true → j = i ∨ b j = true) :
    HoldsAR dm
        { m with
          allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes (i * dm.sizeOf k) bs } }
        k n b' id p ∧
      Upd id m
        { m with
          allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes (i * dm.sizeOf k) bs } } := by
  obtain ⟨a0, ha0, rfl, hl, hk, hs, hbl, hal, hd⟩ := h
  rw [ha] at ha0
  cases ha0
  have hle := elem_le (dm.sizeOf k) hi
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨?_, by simp, fun j hj => by simp [List.getElem?_set_ne (Ne.symm hj)]⟩
  refine ⟨{ a with bytes := Mem.writeAt a.bytes (i * dm.sizeOf k) bs }, by simp [hid], rfl, hl,
    hk, hs, ?_, hal, fun j hj hb => ?_⟩
  · show (Mem.writeAt a.bytes (i * dm.sizeOf k) bs).length = _
    rw [Mem.writeAt_length _ _ _ (by omega)]; exact hbl
  · show ∃ v, Mem.decodeInt dm k (((Mem.writeAt a.bytes (i * dm.sizeOf k) bs).drop
      (j * dm.sizeOf k)).take (dm.sizeOf k)) = .ok v
    by_cases hji : j = i
    · subst hji
      have := Mem.readAt_writeAt a.bytes bs (j * dm.sizeOf k) (by omega)
      rw [hbs] at this
      rw [this]
      exact hdec
    · rw [readAt_writeAt_other _ _ _ _ _ ?_ (by omega)]
      · exact hd j hj ((hb' j hj hb).resolve_left hji)
      · rw [hbs]
        rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
        · exact .inl (elem_le (dm.sizeOf k) hlt)
        · exact .inr (elem_le (dm.sizeOf k) hgt)

theorem holdsA_setElem {dm : DataModel} {m : Mem} {k : IntKind} {n : Nat} {b b' : Nat → Bool}
    {id : AllocId} {p : Pointer} {a : Allocation} (h : HoldsA dm m k n b id p)
    (ha : m.allocs[id]? = some a) {i : Nat} (hi : i < n) {bs : List MemByte}
    (hbs : bs.length = dm.sizeOf k) (hdec : ∃ v, Mem.decodeInt dm k bs = .ok v)
    (hb' : ∀ j, j < n → b' j = true → j = i ∨ b j = true) :
    HoldsA dm
        { m with
          allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes (i * dm.sizeOf k) bs } }
        k n b' id p ∧
      Upd id m
        { m with
          allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes (i * dm.sizeOf k) bs } } := by
  obtain ⟨h1, h2⟩ := holdsAR_setElem h.toR ha hi hbs hdec hb'
  refine ⟨HoldsA.ofR h1 fun a' ha' => ?_, h2⟩
  obtain ⟨a0, ha0, -, -, -, hro, -⟩ := h
  rw [ha] at ha0
  cases ha0
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  simp only [List.getElem?_set_self hid, Option.some.injEq] at ha'
  rw [← ha']
  exact hro

/-- A store of the bytes of an integer to an element of an array leaves
it an array of integers, with that element assigned, and changes no other
allocation. -/
theorem storeBytes_elem {dm : DataModel} {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool}
    {id : AllocId} {p : Pointer} (h : HoldsA dm m k n b id p) {i : Nat} (hi : i < n) {al : Nat}
    (hc : m.check ⟨p.prov, p.addr + i * dm.sizeOf k⟩ (dm.sizeOf k) al =
      .ok (id, i * dm.sizeOf k))
    {bs : List MemByte} (hbs : bs.length = dm.sizeOf k)
    (hdec : ∃ v, Mem.decodeInt dm k bs = .ok v) :
    ∃ m', m.storeBytes ⟨p.prov, p.addr + i * dm.sizeOf k⟩ bs al = .ok m' ∧
      HoldsA dm m' k n (fun j => decide (j = i) || b j) id p ∧ Upd id m m' := by
  obtain ⟨a, ha, hro⟩ : ∃ a, m.allocs[id]? = some a ∧ a.readOnly = false := by
    obtain ⟨a, ha, -, -, -, hro, -⟩ := h
    exact ⟨a, ha, hro⟩
  obtain ⟨h1, h2⟩ := holdsA_setElem (b' := fun j => decide (j = i) || b j) h ha hi hbs hdec
    (fun j _ hj => by simpa using hj)
  refine ⟨_, ?_, h1, h2⟩
  simp only [Mem.storeBytes, hbs, hc, bind, Except.bind, ha]
  split
  · rename_i e; rw [hro] at e; cases e
  · rfl

/-- A store of the bytes of an integer to an element of the array of an
entry of a scope, if it succeeds, leaves it the array of the entry and
changes no other allocation (`slot_store`). -/
theorem slot_storeA {dm : DataModel} {m m' : Mem} {v : Var} {id : AllocId} {p : Pointer}
    {bs : List MemByte} {al n j : Nat} (h : Slot dm m v id p) (hl : v.len = some n) (hj : j < n)
    (hst : m.storeBytes ⟨p.prov, p.addr + j * dm.sizeOf v.kind⟩ bs al = .ok m')
    (hbs : bs.length = dm.sizeOf v.kind) (hdec : ∃ x, Mem.decodeInt dm v.kind bs = .ok x) :
    Slot dm m' v id p ∧ Upd id m m' := by
  obtain ⟨id', off, a, hc, ha, rfl⟩ := storeBytes_inv hst
  obtain ⟨a', ha', hp, -, -, -, -, -, hoff⟩ := Mem.check_some hc
  obtain ⟨a0, ha0, rfl, -⟩ := h.alloc
  cases hp
  rw [ha0] at ha ha'
  cases ha
  cases ha'
  have hoff' : off = j * dm.sizeOf v.kind := by
    rw [hoff]
    exact Nat.add_sub_cancel_left _ _
  subst hoff'
  cases hro : v.ro
  · have hh : HoldsA dm m v.kind n v.has id ⟨.alloc id, a.base⟩ := by
      simpa only [Slot, hl, hro] using h
    obtain ⟨h1, h2⟩ := holdsA_setElem (b' := v.has) hh ha0 hj hbs hdec (fun _ _ e => .inr e)
    exact ⟨by simpa only [Slot, hl, hro] using h1, h2⟩
  · have hh : HoldsAR dm m v.kind n v.has id ⟨.alloc id, a.base⟩ := by
      simpa only [Slot, hl, hro] using h
    obtain ⟨h1, h2⟩ := holdsAR_setElem (b' := v.has) hh ha0 hj hbs hdec (fun _ _ e => .inr e)
    exact ⟨by simpa only [Slot, hl, hro] using h1, h2⟩

/-- A store to an element of an array (§6.5.16.1p2). -/
theorem storeVal_elem {m : Mem} {k k' : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId}
    {p : Pointer} (x : Int) (h : HoldsA ctx.dm m k n b id p) {i : Nat} (hi : i < n) :
    ∃ m', storeVal ctx (.int k) ⟨p.prov, p.addr + i * ctx.dm.sizeOf k⟩ (.int k' x) m = .ok ((), m') ∧
      HoldsA ctx.dm m' k n (fun j => decide (j = i) || b j) id p ∧ Upd id m m' := by
  have hbs : (Mem.encodeInt (ctx.dm.sizeOf k) (ctx.dm.convert k x)).length = ctx.dm.sizeOf k := by
    simp [Mem.encodeInt, Mem.leBytes_length]
  obtain ⟨m', hst, hh, hu⟩ := storeBytes_elem h hi (holdsA_check h.toR hi) hbs
    (decode_encode ctx.dm k _ x)
  refine ⟨m', ?_, hh, hu⟩
  simp [storeVal, sizeAlignOf, sizeAlign, hst, liftUB, bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, Except.pure]

/-- Simple assignment to an element of an array (§6.5.16.1): the element
is assigned from then on, whatever the others are. -/
theorem assignVal_elem {m : Mem} {k k' : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId}
    {p : Pointer} (x : Int) (h : HoldsA ctx.dm m k n b id p) {i : Nat} (hi : i < n) :
    ∃ y m', assignVal ctx (.int k) ⟨p.prov, p.addr + i * ctx.dm.sizeOf k⟩ (.int k' x) m =
        .ok (.int k y, m') ∧ HoldsA ctx.dm m' k n (fun j => decide (j = i) || b j) id p ∧
        Upd id m m' := by
  obtain ⟨m', hs, hh, hu⟩ := storeVal_elem (k' := k') x h hi
  obtain ⟨y, hy⟩ := loadVal_elem hh.toR hi (by simp)
  exact ⟨y, m', by unfold assignVal; rw [Act_bind_apply, hs]; exact hy, hh, hu⟩

/-- Compound assignment to an element of an array (§6.5.16.2p3). -/
theorem assignOpVal_elem {m : Mem} {lk ck : IntKind} {op : DataModel.ArithOp} {post : Bool}
    {n : Nat} {id : AllocId} {p : Pointer} {old : Int} {v : Value}
    (h : HoldsA ctx.dm m lk n allOf id p) {i : Nat} (hi : i < n) (hv : Operand op ck v) :
    OkA (assignOpVal ctx lk op ck post ⟨p.prov, p.addr + i * ctx.dm.sizeOf lk⟩ old v m)
      (fun r m' => (∃ y, r = .int lk y) ∧ HoldsA ctx.dm m' lk n allOf id p ∧ Upd id m m') := by
  obtain ⟨y, hy⟩ := operand_ok hv m
  unfold assignOpVal
  refine OkA.eq_bind hy ?_
  cases hn : ctx.dm.arith op ck (ctx.dm.convert ck old) y with
  | error u =>
    refine OkA.bind (P := fun _ _ => False) ?_ (fun _ _ hf => hf.elim)
    show BenignF (.ub u)
    exact arith_err hn
  | ok z =>
    refine OkA.eq_bind (a := z) (m1 := m) rfl ?_
    obtain ⟨m', hs, hh, hu⟩ := storeVal_elem (k' := lk) (ctx.dm.convert lk z) h hi
    exact OkA.eq_bind hs ⟨⟨_, rfl⟩, hh.mono fun _ _ _ => by simp, hu⟩

/-! ## Arrays of automatic storage duration -/

/-- The size and alignment of an array of integers (§6.5.3.4p4). -/
theorem sizeAlign_arr (dm : DataModel) (tenv : TypeEnv) (k : IntKind) {n : Nat} (hn : 0 < n) :
    sizeAlign dm tenv (.array (.int k) n) = some (n * dm.sizeOf k, dm.sizeOf k) := by
  simp [sizeAlign, Nat.pos_iff_ne_zero.mp hn]

/-- A new array of integers: an allocation of its own, no element of it
assigned (§6.2.4p6), beyond every existing one. -/
theorem allocObject_arr {dm : DataModel} {k : IntKind} (hpos : 0 < dm.sizeOf k) {n : Nat}
    (hn : 0 < n) (m : Mem) :
    OkA (allocObject (n * dm.sizeOf k) (dm.sizeOf k) m) (fun r m' => r.1 = m.allocs.length ∧
      HoldsA dm m' k n (fun _ => false) r.1 ⟨.alloc r.1, r.2⟩ ∧
      m'.allocs.length = m.allocs.length + 1 ∧
      ∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) := by
  rw [allocObject_eq]
  cases hal : m.alloc .object (n * dm.sizeOf k) (dm.sizeOf k) false with
  | none => trivial
  | some r =>
    obtain ⟨m', id⟩ := r
    obtain ⟨rfl, a, hm', hk, hl, hro, hs, hbl, hb⟩ := alloc_object hal
    have hmax : max (dm.sizeOf k) 1 = dm.sizeOf k := by omega
    have hmax' : max (n * dm.sizeOf k) 1 = n * dm.sizeOf k := by
      have := Nat.mul_pos hn hpos
      omega
    rw [hmax] at hb
    rw [hmax'] at hs hbl
    have hget : m'.allocs[m.allocs.length]? = some a := by simp [hm']
    have hget' : m'.allocs[m.allocs.length]! = a := by
      simp [List.getElem!_eq_getElem?_getD, hget]
    refine ⟨rfl, ⟨a, hget, by rw [hget'], hl, hk, hro, hs, hbl, hb, nofun⟩, by simp [hm'],
      fun j hj => by simp [hm', List.getElem?_append_left hj]⟩

/-- The declaration of an array reached again makes its elements
indeterminate (§6.2.4p6); the array stays one. -/
theorem uninitAt_arr {m : Mem} {k : IntKind} {n : Nat} {b : Nat → Bool} {id : AllocId}
    {p : Pointer} (h : HoldsA ctx.dm m k n b id p) (hn : 0 < n) :
    ∃ m', uninitAt ctx p (.array (.int k) n) m = .ok ((), m') ∧
      HoldsA ctx.dm m' k n (fun _ => false) id p ∧ Upd id m m' := by
  obtain ⟨a, ha, rfl, hl, hk, hro, hs, hbl, hal, hi⟩ := h
  have hid : id < m.allocs.length := (List.getElem?_eq_some_iff.1 ha).1
  have hc : m.check ⟨.alloc id, a.base⟩ (n * ctx.dm.sizeOf k) (ctx.dm.sizeOf k) = .ok (id, 0) := by
    simp [Mem.check, ha, hl, hk, hs, hal]
  have hw : Mem.writeAt a.bytes 0 (List.replicate (n * ctx.dm.sizeOf k) MemByte.uninit) =
      List.replicate (n * ctx.dm.sizeOf k) MemByte.uninit := by simp [Mem.writeAt, hbl]
  have hst : m.storeBytes ⟨.alloc id, a.base⟩
      (List.replicate (n * ctx.dm.sizeOf k) MemByte.uninit) (ctx.dm.sizeOf k) =
      .ok { m with
            allocs := m.allocs.set id
              { a with bytes := List.replicate (n * ctx.dm.sizeOf k) MemByte.uninit } } := by
    simp only [Mem.storeBytes, List.length_replicate, hc, bind, Except.bind, ha, hro, hw]
    rfl
  have key : HoldsA ctx.dm
        { m with
          allocs := m.allocs.set id
            { a with bytes := List.replicate (n * ctx.dm.sizeOf k) MemByte.uninit } }
        k n (fun _ => false) id ⟨.alloc id, a.base⟩ ∧
      Upd id m
        { m with
          allocs := m.allocs.set id
            { a with bytes := List.replicate (n * ctx.dm.sizeOf k) MemByte.uninit } } :=
    ⟨⟨_, List.getElem?_set_self hid, rfl, hl, hk, hro, hs, List.length_replicate, hal, nofun⟩,
      List.length_set, fun j hj => List.getElem?_set_ne (Ne.symm hj)⟩
  refine ⟨_, ?_, key.1, key.2⟩
  simp [uninitAt, sizeAlignOf, sizeAlign_arr _ _ _ hn, hst, liftUB, bind, StateT.bind, Except.bind,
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

variable {ctx : Ctx Stmt}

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

theorem asIntOf_inv {k : IntKind} {v : Value} {m m' : Mem} {a : Int}
    (h : asIntOf k v m = .ok (a, m')) : v = .int k a ∧ m' = m := by
  unfold asIntOf at h
  split at h
  · split at h
    · rename_i hk; cases h; exact ⟨by rw [hk], rfl⟩
    · cases h
  · cases h
  · cases h

theorem asInt_inv {v : Value} {m m' : Mem} {a : Int}
    (h : asInt v m = .ok (a, m')) : (∃ k, v = .int k a) ∧ m' = m := by
  unfold asInt at h
  split at h
  · cases h; exact ⟨⟨_, rfl⟩, rfl⟩
  · cases h
  · cases h

theorem liftUB_inv {α : Type} {x : Except UB α} {m m' : Mem} {a : α} (h : liftUB x m = .ok (a, m')) :
    x = .ok a ∧ m' = m := by
  cases x with
  | error u => cases h
  | ok b => cases h; exact ⟨rfl, rfl⟩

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

/-- An index that is a constant has the value of the constant. -/
theorem constIndex_val {env : Env} {g : Expr} {c : Nat} (hc : constIndex g = some c)
    {fuel : Nat} {m m' : Mem} {v : Value} (h : evalRv ctx env fuel g m = .ok (v, m')) :
    ∃ k, v = .int k (c : Int) := by
  unfold constIndex at hc
  split at hc
  · rename_i k c'
    split at hc
    · rename_i h0
      cases hc
      cases evalRv_const_inv h
      exact ⟨k, by rw [Int.toNat_of_nonneg h0]⟩
    · cases hc
  · cases hc

end

end safecc.Safe
