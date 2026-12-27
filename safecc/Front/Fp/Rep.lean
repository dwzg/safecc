-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Vc

/-!
# The memory of the functions for floating arithmetic

The cells of `safecc.Front.Fp.Vc` stand for the objects of the running
functions in the memory of the interpreter: `Rep`. The other allocations
are those of the memory before the outermost call, unchanged, and objects
whose lifetime has ended (§6.2.4p2). Allocating, storing, loading and
ending a lifetime keep the relation.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp

variable {ctx : Ctx Stmt}

/-- The sizes of the types of the functions (§6.2.6.1p2), the same on both
targets. -/
structure DmOk (dm : DataModel) : Prop where
  int : dm.sizeofInt = 4
  llong : dm.sizeofLongLong = 8
  ptr : 0 < dm.sizeofPointer
  ptr16 : dm.sizeofPointer ≤ 16

theorem dmOk_lp64 : DmOk .lp64 := ⟨rfl, rfl, by decide, by decide⟩
theorem dmOk_ilp32 : DmOk .ilp32 := ⟨rfl, rfl, by decide, by decide⟩

/-- A value of its kind, and a pointer to one of the first `n` objects. -/
def V.good (n : Nat) : V → Prop
  | .i32 z => inI32 z
  | .u32 k => k < 4294967296
  | .i64 z => inI64 z
  | .u64 k => k < 18446744073709551616
  | .ptr i => i < n
  | .agg lo hi => lo < 18446744073709551616 ∧ hi < 18446744073709551616
  | .void => True

theorem V.good.mono {n k : Nat} (h : n ≤ k) {v : V} (hv : v.good n) : v.good k := by
  cases v <;> simp only [V.good] at * <;> first | exact hv | omega

theorem V.good.flat {n k : Nat} {v : V} (h : v.flat) (hv : v.good n) : v.good k := by
  cases v <;> simp_all [V.good, V.flat]

/-- The value in the core language, given where the objects are. -/
def conc (ρ : List Pointer) : V → Value
  | .i32 z => .int .int z
  | .u32 n => .int .uint n
  | .i64 z => .int .llong z
  | .u64 n => .int .ullong n
  | .ptr i => .ptr (ρ.getD i .null)
  | .agg lo hi => .agg (Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi)
  | .void => .void

theorem conc_flat {v : V} (h : v.flat) (ρ ρ' : List Pointer) : conc ρ v = conc ρ' v := by
  cases v <;> simp_all [conc, V.flat]

theorem conc_append {ρ : List Pointer} {n : Nat} (hn : n ≤ ρ.length) {v : V} (hv : v.good n)
    (ρ' : List Pointer) : conc (ρ ++ ρ') v = conc ρ v := by
  cases v <;> simp only [conc, V.good] at *
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- The bytes of the value (§6.2.6.1, §6.2.6.2). -/
def enc (dm : DataModel) (ρ : List Pointer) : V → List MemByte
  | .i32 z => Mem.encodeInt dm.sizeofInt z
  | .u32 n => Mem.encodeInt dm.sizeofInt n
  | .i64 z => Mem.encodeInt dm.sizeofLongLong z
  | .u64 n => Mem.encodeInt dm.sizeofLongLong n
  | .ptr i => Mem.encodePtr dm.sizeofPointer (ρ.getD i .null)
  | .agg lo hi => Mem.encodeInt 8 lo ++ Mem.encodeInt 8 hi
  | .void => []

theorem enc_append {dm : DataModel} {ρ : List Pointer} {n : Nat} (hn : n ≤ ρ.length) {v : V}
    (hv : v.good n) (ρ' : List Pointer) : enc dm (ρ ++ ρ') v = enc dm ρ v := by
  cases v <;> simp only [enc, V.good] at *
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- What is asked of the memory before the outermost call: its addresses
fit in a pointer, and the functions are where the program has them
(§6.2.4p2, §6.5.2.2p1). -/
structure Base (ctx : Ctx Stmt) (m : Mem) : Prop where
  limit : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)
  funs : ∀ c p, ctx.funPtrs.lookup c = some p →
    ∃ id a, p.prov = .alloc id ∧ m.allocs[id]? = some a ∧ a.base = p.addr

/-- The allocation `a` is the object of the cell `c`, whose index is `i`. -/
structure CellAt (ctx : Ctx Stmt) (ρ : List Pointer) (i : Nat) (c : Cell) (a : Allocation) : Prop where
  live : a.live = true
  kind : a.kind = .object
  rw : a.readOnly = false
  /-- No object is at the address of a null pointer (§6.3.2.3p3). -/
  pos : 0 < a.base
  size : ∃ s, sizeAlign ctx.dm ctx.tenv c.ty = some (s, s) ∧ 0 < s ∧ s ≤ 16 ∧ a.size = s ∧
    a.base % s = 0 ∧ a.bytes.length = s ∧ (c.ty = ldTy → s = 16)
  val : ∀ v, c.val = some v → v.hasTy c.ty ∧ v.good i ∧ a.bytes = enc ctx.dm ρ v

/-- The memory `m` holds the cells `H` at the pointers `ρ`; the rest of it
is the memory `m0`, and objects whose lifetime has ended. -/
structure Rep (ctx : Ctx Stmt) (m0 : Mem) (fr : Nat) (ρ : List Pointer) (H : List Cell) (m : Mem) :
    Prop where
  base : Base ctx m0
  limit : m.limit = m0.limit
  events : m.events = m0.events
  place : m.place = m0.place
  floor : m.floor = m0.floor
  devs : m.devs = m0.devs
  frames : m.frames = fr
  len : ρ.length = H.length
  old : ∀ i, i < m0.allocs.length → m.allocs[i]? = m0.allocs[i]?
  le : m0.allocs.length ≤ m.allocs.length
  cells : ∀ (i : Nat) c, H[i]? = some c → ∃ p id a, ρ[i]? = some p ∧ p.prov = .alloc id ∧
    m0.allocs.length ≤ id ∧ m.allocs[id]? = some a ∧ a.base = p.addr ∧
    p.addr < 2 ^ (8 * ctx.dm.sizeofPointer) ∧ CellAt ctx ρ i c a
  inj : ∀ (i j : Nat) (p q : Pointer), ρ[i]? = some p → ρ[j]? = some q → p.prov = q.prov → i = j
  new : ∀ (id : Nat) a, m0.allocs.length ≤ id → m.allocs[id]? = some a →
    a.kind = .object ∧ (a.size ≤ 16 ∧ a.base + a.size ≤ m0.limit) ∧ a.bytes.length = a.size ∧
    (a.live = false ∨ ∃ (i : Nat) (p : Pointer), ρ[i]? = some p ∧ p.prov = .alloc id)

/-- The memory before any call. -/
theorem Rep.start {m : Mem} (hb : Base ctx m) : Rep ctx m m.frames [] [] m where
  base := hb
  limit := rfl
  events := rfl
  place := rfl
  floor := rfl
  devs := rfl
  frames := rfl
  len := rfl
  old _ _ := rfl
  le := Nat.le_refl _
  cells i c h := by simp at h
  inj i j p q h := by simp at h
  new id a h1 h2 := by
    have := (List.getElem?_eq_some_iff.1 h2).1; omega

/-- The memory in a call satisfies what is asked of the one before it. -/
theorem Rep.toBase {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) : Base ctx m where
  limit := h.limit ▸ h.base.limit
  funs c p hp := by
    obtain ⟨id, a, h1, h2, h3⟩ := h.base.funs c p hp
    refine ⟨id, a, h1, ?_, h3⟩
    rw [h.old id (List.getElem?_eq_some_iff.1 h2).1, h2]

/-- A call that leaves nothing behind but objects whose lifetime has ended
keeps the cells of its caller. -/
theorem Rep.frame {m0 m m' : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) (h' : Rep ctx m m.frames [] [] m') : Rep ctx m0 fr ρ H m' where
  base := h.base
  limit := h'.limit.trans h.limit
  events := h'.events.trans h.events
  place := h'.place.trans h.place
  floor := h'.floor.trans h.floor
  devs := h'.devs.trans h.devs
  frames := h'.frames.trans h.frames
  len := h.len
  old i hi := (h'.old i (Nat.lt_of_lt_of_le hi h.le)).trans (h.old i hi)
  le := Nat.le_trans h.le h'.le
  cells i c hc := by
    obtain ⟨p, id, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.cells i c hc
    exact ⟨p, id, a, h1, h2, h3,
      (h'.old id (List.getElem?_eq_some_iff.1 h4).1).trans h4, h5, h6, h7⟩
  inj := h.inj
  new id a h1 h2 := by
    by_cases hi : id < m.allocs.length
    · exact h.new id a h1 ((h'.old id hi).symm.trans h2)
    · obtain ⟨g1, g2, g3, g4⟩ := h'.new id a (by omega) h2
      refine ⟨g1, h.limit ▸ g2, g3, .inl ?_⟩
      rcases g4 with g4 | ⟨i, p, hp, _⟩
      · exact g4
      · simp at hp

/-- The frame of a call is taken or given back (§5.2.4.1). -/
theorem Rep.setFrames {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) (n : Nat) : Rep ctx m0 n ρ H { m with frames := n } :=
  { h with frames := rfl }

/-! ## Storing -/

theorem encodeInt_length (n : Nat) (v : Int) : (Mem.encodeInt n v).length = n := by
  simp [Mem.encodeInt, Mem.leBytes_length]

theorem encodePtr_len (n : Nat) (p : Pointer) : (Mem.encodePtr n p).length = n := by
  simp [Mem.encodePtr, Mem.leBytes_length]

/-- A value has as many bytes as its type (§6.2.6.1p4). -/
theorem enc_length {dm : DataModel} {E : TypeEnv} (ρ : List Pointer) {v : V} {t : CType} {s : Nat}
    (hs : sizeAlign dm E t = some (s, s)) (h16 : t = ldTy → s = 16) (h : v.hasTy t) :
    (enc dm ρ v).length = s := by
  unfold V.hasTy at h
  split at h <;> first
    | exact h.elim
    | (simp [sizeAlign] at hs; done)
    | (rw [h16 rfl]; simp [enc, encodeInt_length]; done)
    | (simp only [sizeAlign, DataModel.sizeOf, Option.some.injEq, Prod.mk.injEq, and_self, reduceCtorEq] at hs
       subst hs
       simp [enc, encodeInt_length, encodePtr_len])

/-- The object of a cell may be written at its pointer (§6.5.16.1). -/
theorem Rep.storeBytes {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) {i : Nat} {c c' : Cell} (hc : H[i]? = some c) (hty : c'.ty = c.ty)
    {bs : List MemByte} {s : Nat} (hs : sizeAlign ctx.dm ctx.tenv c.ty = some (s, s))
    (hl : bs.length = s)
    (hv : ∀ v, c'.val = some v → v.hasTy c.ty ∧ v.good i ∧ bs = enc ctx.dm ρ v) :
    ∃ m', m.storeBytes (ρ.getD i .null) bs s = .ok m' ∧ Rep ctx m0 fr ρ (H.set i c') m' := by
  obtain ⟨p, id, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.cells i c hc
  obtain ⟨s', e1, e2, e2', e3, e4, e5, e6⟩ := h7.size
  rw [hs] at e1; cases e1
  have hp : ρ.getD i .null = p := by rw [List.getD_eq_getElem?_getD, h1]; rfl
  have hid := (List.getElem?_eq_some_iff.1 h4).1
  refine ⟨{ m with allocs := m.allocs.set id { a with bytes := bs } }, ?_, ?_⟩
  · rw [hp]
    have hck : m.check p bs.length s = .ok (id, 0) := by
      unfold Mem.check
      simp only [h2, h4, h7.live, h7.kind]
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega),
        ite_eq_right (by rw [← h5]; simp [e4])]
      simp [h5]
    unfold Mem.storeBytes
    simp only [bind, Except.bind, hck, h4, h7.rw, Bool.false_eq_true, ite_false]
    congr 4
    simp [Mem.writeAt, hl, e5]
  · have hget : ∀ j : Nat, j ≠ id → (m.allocs.set id { a with bytes := bs })[j]? = m.allocs[j]? :=
      fun j hj => List.getElem?_set_ne (Ne.symm hj)
    have hself : (m.allocs.set id { a with bytes := bs })[id]? = some { a with bytes := bs } := by
      simp [hid]
    refine { h with
      len := by simp [h.len]
      old := fun j hj => by
        show (m.allocs.set id _)[j]? = _
        rw [hget j (by omega)]; exact h.old j hj
      le := by simpa using h.le
      cells := fun j d hd => ?_
      new := fun j b hj hb => ?_ }
    · by_cases hj : j = i
      · subst hj
        have hjl : j < H.length := (List.getElem?_eq_some_iff.1 hc).1
        rw [List.getElem?_set_self hjl] at hd; cases hd
        refine ⟨p, id, _, h1, h2, h3, hself, h5, h6, ?_⟩
        exact { live := h7.live, kind := h7.kind, rw := h7.rw, pos := h7.pos
                size := ⟨s, by rw [hty]; exact hs, e2, e2', e3, e4, hl, by rw [hty]; exact e6⟩
                val := fun v hv' => by rw [hty]; exact hv v hv' }
      · rw [List.getElem?_set_ne (Ne.symm hj)] at hd
        obtain ⟨q, jd, b, g1, g2, g3, g4, g5, g6, g7⟩ := h.cells j d hd
        have : jd ≠ id := by
          rintro rfl
          exact hj (h.inj j i q p g1 h1 (g2.trans h2.symm))
        exact ⟨q, jd, b, g1, g2, g3, (hget jd this).trans g4, g5, g6, g7⟩
    · by_cases hj' : j = id
      · subst hj'
        have hb : (m.allocs.set j { a with bytes := bs })[j]? = some b := hb
        rw [hself] at hb; cases hb
        obtain ⟨g1, g2, g3, g4⟩ := h.new j a hj h4
        exact ⟨g1, g2, by simp [hl, e3], g4⟩
      · exact h.new j b hj ((hget j hj').symm.trans hb)

theorem convert_id (dm : DataModel) {k : IntKind} {x : Int} (h : dm.inRange k x)
    (hk : 0 < dm.width k) : dm.convert k x = x := dm.convert_of_inRange k x hk h

theorem widths {dm : DataModel} (hd : DmOk dm) :
    dm.width .int = 32 ∧ dm.width .uint = 32 ∧ dm.width .llong = 64 ∧ dm.width .ullong = 64 := by
  simp [DataModel.width, DataModel.charBit, DataModel.sizeOf, hd.int, hd.llong]

theorem inRange_int {dm : DataModel} (hd : DmOk dm) (x : Int) : dm.inRange .int x ↔ inI32 x := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    (widths hd).1, inI32, ↓reduceIte]
  omega
theorem inRange_uint {dm : DataModel} (hd : DmOk dm) (x : Int) :
    dm.inRange .uint x ↔ 0 ≤ x ∧ x < 4294967296 := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    (widths hd).2.1, Bool.false_eq_true, ↓reduceIte]
  omega
theorem inRange_llong {dm : DataModel} (hd : DmOk dm) (x : Int) :
    dm.inRange .llong x ↔ inI64 x := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    (widths hd).2.2.1, inI64, ↓reduceIte]
  omega
theorem inRange_ullong {dm : DataModel} (hd : DmOk dm) (x : Int) :
    dm.inRange .ullong x ↔ 0 ≤ x ∧ x < 18446744073709551616 := by
  simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
    (widths hd).2.2.2, Bool.false_eq_true, ↓reduceIte]
  omega

/-- A good number is in the range of its kind, so converting it to the
kind changes nothing (§6.3.1.3p1). -/
theorem conv_int {dm : DataModel} (hd : DmOk dm) {z : Int} (h : inI32 z) : dm.convert .int z = z :=
  convert_id dm ((inRange_int hd z).2 h) (by rw [(widths hd).1]; decide)
theorem conv_uint {dm : DataModel} (hd : DmOk dm) {n : Nat} (h : n < 4294967296) :
    dm.convert .uint n = n :=
  convert_id dm ((inRange_uint hd n).2 (by omega)) (by rw [(widths hd).2.1]; decide)
theorem conv_llong {dm : DataModel} (hd : DmOk dm) {z : Int} (h : inI64 z) :
    dm.convert .llong z = z :=
  convert_id dm ((inRange_llong hd z).2 h) (by rw [(widths hd).2.2.1]; decide)
theorem conv_ullong {dm : DataModel} (hd : DmOk dm) {n : Nat} (h : n < 18446744073709551616) :
    dm.convert .ullong n = n :=
  convert_id dm ((inRange_ullong hd n).2 (by omega)) (by rw [(widths hd).2.2.2]; decide)

/-- Storing a value in the object of a cell of its type (§6.5.16.1p2). -/
theorem Rep.storeVal (hd : DmOk ctx.dm) {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) {i : Nat} {c : Cell} (hc : H[i]? = some c) {v : V}
    (ht : v.hasTy c.ty) (hg : v.good i) :
    ∃ m', Interp.storeVal ctx c.ty (ρ.getD i .null) (conc ρ v) m = .ok ((), m') ∧
      Rep ctx m0 fr ρ (H.set i ⟨c.ty, some v⟩) m' := by
  obtain ⟨_, _, a, _, _, _, _, _, _, hca⟩ := h.cells i c hc
  obtain ⟨s, hs, h0, -, -, -, -, h16⟩ := hca.size
  have hl := enc_length ρ hs h16 ht
  obtain ⟨m', h1, h2⟩ := h.storeBytes (c' := ⟨c.ty, some v⟩) hc rfl hs hl
    (fun w hw => by cases hw; exact ⟨ht, hg, rfl⟩)
  refine ⟨m', ?_, h2⟩
  obtain ⟨t, cv⟩ := c
  simp only at ht hs h1 h16 ⊢
  subst hl
  generalize ρ.getD i .null = p at h1 ⊢
  unfold Interp.storeVal
  simp only [bind, StateT.bind, Except.bind, Interp.sizeAlignOf, hs, pure, StateT.pure, Except.pure]
  unfold V.hasTy at ht
  split at ht
  · simp only [enc, encodeInt_length] at h1
    simp [conc, enc, encodeInt_length, conv_int hd hg, StateT.pure, pure, Except.pure, StateT.bind, bind,
      Except.bind, get, getThe, MonadStateOf.get, StateT.get, liftUB, h1, set, StateT.set, MonadStateOf.set]
  · simp only [enc, encodeInt_length] at h1
    simp [conc, enc, encodeInt_length, conv_uint hd hg, StateT.pure, pure, Except.pure, StateT.bind, bind,
      Except.bind, get, getThe, MonadStateOf.get, StateT.get, liftUB, h1, set, StateT.set, MonadStateOf.set]
  · simp only [enc, encodeInt_length] at h1
    simp [conc, enc, encodeInt_length, conv_llong hd hg, StateT.pure, pure, Except.pure, StateT.bind, bind,
      Except.bind, get, getThe, MonadStateOf.get, StateT.get, liftUB, h1, set, StateT.set, MonadStateOf.set]
  · simp only [enc, encodeInt_length] at h1
    simp [conc, enc, encodeInt_length, conv_ullong hd hg, StateT.pure, pure, Except.pure, StateT.bind, bind,
      Except.bind, get, getThe, MonadStateOf.get, StateT.get, liftUB, h1, set, StateT.set, MonadStateOf.set]
  · simp only [enc, encodePtr_len] at h1
    simp only [conc, enc, encodePtr_len, StateT.pure, pure, Except.pure, StateT.bind, bind, Except.bind,
      get, getThe, MonadStateOf.get, StateT.get, liftUB, h1, set, StateT.set, MonadStateOf.set]
  · rename_i lo hi
    rw [show conc ρ (.agg lo hi) = .agg (enc ctx.dm ρ (.agg lo hi)) from rfl]
    generalize enc ctx.dm ρ (.agg lo hi) = bs at *
    simp only [StateT.pure, pure, Except.pure, StateT.bind, bind, Except.bind, ite_true,
      get, getThe, MonadStateOf.get, StateT.get, liftUB, h1, set, StateT.set, MonadStateOf.set]
  · simp [sizeAlign] at hs
  · cases ht

/-! ## Loading -/

theorem decodeInt_enc {dm : DataModel} {k : IntKind} {x : Int} (hk : k ≠ .bool)
    (hw : 0 < dm.width k) (h : dm.inRange k x) :
    Mem.decodeInt dm k (Mem.encodeInt (dm.sizeOf k) x) = .ok x :=
  Mem.decodeInt_encodeInt dm k x hk hw h

theorem decodeIntVal_enc {dm : DataModel} {k : IntKind} {x : Int} (hk : k ≠ .bool)
    (hw : 0 < dm.width k) (h : dm.inRange k x) :
    Interp.decodeIntVal dm k (Mem.encodeInt (dm.sizeOf k) x) = .ok (.int k x) := by
  unfold Interp.decodeIntVal
  rw [Mem.byteTag_encodeInt, ite_self, decodeInt_enc hk hw h]; rfl

/-- The bytes of a pointer are read as the pointer (§6.2.6.1p4). -/
theorem decodePtr_enc (m : Mem) {s : Nat} {q : Pointer} (hs : 0 < s) (h : q.addr < 2 ^ (8 * s)) :
    m.decodePtr (Mem.encodePtr s q) = .ok q := by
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

/-- A pointer to an object of a cell is one the machine can hold. -/
theorem Rep.addr {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) (i : Nat) : (ρ.getD i .null).addr < 2 ^ (8 * ctx.dm.sizeofPointer) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hp : ρ[i]? with _ | p
  · exact two_pow_pos' _
  · have hi : i < H.length := by rw [← h.len]; exact (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨q, _, _, h1, _, _, _, _, h6, _⟩ := h.cells i H[i] (List.getElem?_eq_getElem hi)
    rw [hp] at h1; cases h1
    exact h6
where
  two_pow_pos' (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

theorem natR {n M : Nat} (h : n < M) : (0 : Int) ≤ n ∧ (n : Int) < M := by omega

/-- Reading the object of a cell that has a value (§6.3.2.1p2). -/
theorem Rep.loadVal (hd : DmOk ctx.dm) {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) {i : Nat} {t : CType} {v : V} (hc : H[i]? = some ⟨t, some v⟩) :
    Interp.loadVal ctx t (ρ.getD i .null) m = .ok (conc ρ v, m) ∧ v.hasTy t ∧ v.good i := by
  obtain ⟨p, id, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.cells i _ hc
  obtain ⟨s, e1, e2, e2', e3, e4, e5, e6⟩ := h7.size
  obtain ⟨ht, hg, hb⟩ := h7.val v rfl
  refine ⟨?_, ht, hg⟩
  have hp : ρ.getD i .null = p := by rw [List.getD_eq_getElem?_getD, h1]; rfl
  have hck : m.check p s s = .ok (id, 0) := by
    unfold Mem.check
    simp only [h2, h4, h7.live, h7.kind]
    rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega),
      ite_eq_right (by rw [← h5]; simp [e4])]
    simp [h5]
  have hl : m.loadBytes p s s = .ok (enc ctx.dm ρ v) := by
    unfold Mem.loadBytes
    simp only [bind, Except.bind, hck, h4, List.drop_zero]
    rw [← e5, List.take_length, hb]
  unfold Interp.loadVal
  simp only at e1
  simp only [bind, StateT.bind, Except.bind, Interp.sizeAlignOf, e1, pure, StateT.pure, Except.pure,
    get, getThe, MonadStateOf.get, StateT.get, liftUB, hp, hl]
  simp only at ht
  unfold V.hasTy at ht
  have w := widths hd
  split at ht
  · have := decodeIntVal_enc (dm := ctx.dm) (k := .int) (by decide) (by rw [w.1]; decide)
      ((inRange_int hd _).2 hg)
    simp only [DataModel.sizeOf] at this
    simp only [enc, this, conc, StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
  · have := decodeIntVal_enc (dm := ctx.dm) (k := .uint) (by decide) (by rw [w.2.1]; decide)
      ((inRange_uint hd _).2 (natR hg))
    simp only [DataModel.sizeOf] at this
    simp only [enc, this, conc, StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
  · have := decodeIntVal_enc (dm := ctx.dm) (k := .llong) (by decide) (by rw [w.2.2.1]; decide)
      ((inRange_llong hd _).2 hg)
    simp only [DataModel.sizeOf] at this
    simp only [enc, this, conc, StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
  · have := decodeIntVal_enc (dm := ctx.dm) (k := .ullong) (by decide) (by rw [w.2.2.2]; decide)
      ((inRange_ullong hd _).2 (natR hg))
    simp only [DataModel.sizeOf] at this
    simp only [enc, this, conc, StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
  · simp only [enc, decodePtr_enc m hd.ptr (h.addr _), conc, StateT.bind, StateT.pure, bind,
      Except.bind, pure, Except.pure]
  · rfl
  · simp [sizeAlign] at e1
  · cases ht

/-! ## Allocating and ending lifetimes -/

/-- An object of the type `t` takes at most 16 bytes, aligned to its
size; one that holds a `long double` takes 16 (RISC-V ELF psABI). -/
def Sized (ctx : Ctx Stmt) (t : CType) : Prop :=
  ∃ s, sizeAlign ctx.dm ctx.tenv t = some (s, s) ∧ 0 < s ∧ s ≤ 16 ∧ (t = ldTy → s = 16)

/-- The program has the structure that holds a `long double`, laid out as
the psABI says (`Elab.Fp.ldDef`): its size and alignment, and its members, the two
halves of the encoding (§6.7.2.1p15). -/
def LdOk (ctx : Ctx Stmt) : Prop :=
  sizeAlign ctx.dm ctx.tenv ldTy = some (16, 16) ∧
  memberOffset? ctx.tenv .struct ".ld" "lo" = some (0, .int .ullong) ∧
  memberOffset? ctx.tenv .struct ".ld" "hi" = some (8, .int .ullong)

theorem okTy_size (hd : DmOk ctx.dm) {t : CType} (h : okTy t = true) : Sized ctx t := by
  unfold okTy at h
  split at h <;> first
    | cases h; done
    | exact ⟨_, rfl, by simp [DataModel.sizeOf, hd.int, hd.llong], by
        simp [DataModel.sizeOf, hd.int, hd.llong], by simp [ldTy]⟩
    | exact ⟨_, rfl, hd.ptr, hd.ptr16, by simp [ldTy]⟩

theorem okPar_size (hd : DmOk ctx.dm) {t : CType} (h : okPar t = true)
    (hl : okTy t = true ∨ LdOk ctx) : Sized ctx t := by
  by_cases h' : okTy t = true
  · exact okTy_size hd h'
  · simp only [okPar, h', Bool.or_eq_true, false_or] at h
    have : t = ldTy := by simpa using h
    subst this
    exact ⟨16, (hl.resolve_left h').1, by decide, by decide, fun _ => rfl⟩

/-- An object is allocated, if there is room (§6.2.4p6). -/
theorem Rep.alloc {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell}
    (h : Rep ctx m0 fr ρ H m) {t : CType} {s : Nat}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, s)) (h0 : 0 < s) (h16 : s ≤ 16)
    (hld : t = ldTy → s = 16) (init : List MemByte) :
    allocObject s s init m = .error .outOfMemory ∨ ∃ id b m', allocObject s s init m = .ok ((id, b), m') ∧
      Rep ctx m0 fr (ρ ++ [⟨.alloc id, b⟩]) (H ++ [⟨t, none⟩]) m' := by
  unfold allocObject
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure]
  rcases hm : m.alloc .object s s false init with _ | ⟨m', id⟩
  · left; rfl
  · unfold Mem.alloc at hm
    simp only [Nat.max_eq_left (show 1 ≤ s from h0)] at hm
    split at hm
    · rename_i hf
      right
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [set, MonadStateOf.set]
      generalize hb : m.place .object m.slots s s = b at *
      let a : Allocation := ⟨.object, b, s, true, false, false,
        (init ++ List.replicate s MemByte.uninit).take s⟩
      have hself : (m.allocs ++ [a])[m.allocs.length]? = some a := by simp
      refine ⟨_, _, _, rfl, ?_⟩
      have hbase : ((m.allocs ++ [a])[m.allocs.length]!).base = b := by
        rw [getElem!_def, hself]
      rw [show ((m.allocs ++ [a])[m.allocs.length]!).base = b from hbase]
      have hfit : b % s = 0 ∧ b + s + 1 ≤ m.limit ∧ 0 < b := by
        unfold Mem.fits at hf
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
        exact ⟨hf.1.1.1, hf.1.2, by have := hf.1.1.2; omega⟩
      have hlt : ∀ (j : Nat) p, ρ[j]? = some p → ∃ jd : Nat, p.prov = .alloc jd ∧ jd < m.allocs.length := by
        intro j p hp
        have hj : j < H.length := by rw [← h.len]; exact (List.getElem?_eq_some_iff.1 hp).1
        obtain ⟨q, jd, b', g1, g2, _, g4, _⟩ := h.cells j H[j] (List.getElem?_eq_getElem hj)
        rw [hp] at g1; cases g1
        exact ⟨jd, g2, (List.getElem?_eq_some_iff.1 g4).1⟩
      refine { base := h.base, limit := h.limit, events := h.events, place := h.place
               floor := h.floor, devs := h.devs, frames := h.frames, len := by simp [h.len]
               old := fun i hi => ?_, le := ?_, cells := fun i c hc => ?_
               inj := fun i j p q hp hq hpq => ?_, new := fun jd b' hj hb' => ?_ }
      · show (m.allocs ++ [a])[i]? = _
        rw [List.getElem?_append_left (by have := h.le; omega)]
        exact h.old i hi
      · have := h.le
        simp only [List.length_append]; omega
      · by_cases hi : i < H.length
        · rw [List.getElem?_append_left hi] at hc
          obtain ⟨p, id, a', g1, g2, g3, g4, g5, g6, g7⟩ := h.cells i c hc
          refine ⟨p, id, a', ?_, g2, g3, ?_, g5, g6, ?_⟩
          · rw [List.getElem?_append_left (by rw [h.len]; exact hi)]; exact g1
          · show (m.allocs ++ [a])[id]? = _
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 g4).1]; exact g4
          · refine { g7 with val := fun v hv => ?_ }
            obtain ⟨k1, k2, k3⟩ := g7.val v hv
            exact ⟨k1, k2, by rw [enc_append (by rw [h.len]; omega) k2]; exact k3⟩
        · have hi' : i = H.length := by
            have := (List.getElem?_eq_some_iff.1 hc).1
            simp only [List.length_append, List.length_singleton] at this
            omega
          subst hi'
          simp only [List.getElem?_concat_length, Option.some.injEq] at hc
          subst hc
          refine ⟨⟨.alloc m.allocs.length, b⟩, m.allocs.length, a, ?_, rfl, h.le, hself, rfl, ?_, ?_⟩
          · rw [← h.len]; simp
          · have := h.base.limit; have := h.limit
            simp only; omega
          · exact { live := rfl, kind := rfl, rw := rfl, pos := hfit.2.2
                    size := ⟨s, hs, h0, h16, rfl, hfit.1, by simp [a], hld⟩
                    val := fun v hv => by cases hv }
      · have key : ∀ (k : Nat) r, (ρ ++ [(⟨.alloc m.allocs.length, b⟩ : Pointer)])[k]? = some r →
            ρ[k]? = some r ∨ (k = ρ.length ∧ r = ⟨.alloc m.allocs.length, b⟩) := by
          intro k r hk
          by_cases hkl : k < ρ.length
          · rw [List.getElem?_append_left hkl] at hk; exact .inl hk
          · have := (List.getElem?_eq_some_iff.1 hk).1
            simp only [List.length_append, List.length_singleton] at this
            obtain rfl : k = ρ.length := by omega
            simp only [List.getElem?_concat_length, Option.some.injEq] at hk
            exact .inr ⟨rfl, hk.symm⟩
        rcases key i p hp with h1 | ⟨h1, h1'⟩ <;> rcases key j q hq with h2 | ⟨h2, h2'⟩
        · exact h.inj i j p q h1 h2 hpq
        · obtain ⟨jd, e1, e2⟩ := hlt i p h1
          rw [e1, h2'] at hpq
          have : jd = m.allocs.length := Provenance.alloc.inj hpq
          omega
        · obtain ⟨jd, e1, e2⟩ := hlt j q h2
          rw [e1, h1'] at hpq
          have : m.allocs.length = jd := Provenance.alloc.inj hpq
          omega
        · omega
      · have hb' : (m.allocs ++ [a])[jd]? = some b' := hb'
        by_cases hjl : jd < m.allocs.length
        · rw [List.getElem?_append_left hjl] at hb'
          obtain ⟨g1, g2, g3, g4⟩ := h.new jd b' hj hb'
          refine ⟨g1, g2, g3, ?_⟩
          rcases g4 with g4 | ⟨i, p, g5, g6⟩
          · exact .inl g4
          · exact .inr ⟨i, p, by
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 g5).1]; exact g5, g6⟩
        · have := (List.getElem?_eq_some_iff.1 hb').1
          simp only [List.length_append, List.length_singleton] at this
          obtain rfl : jd = m.allocs.length := by omega
          rw [hself] at hb'; cases hb'
          exact ⟨rfl, ⟨h16, by have := h.limit; show b + s ≤ _; omega⟩, by simp [a], .inr ⟨ρ.length, ⟨.alloc m.allocs.length, b⟩, by simp, rfl⟩⟩
    · cases hm

/-- The lifetime of the last object ends (§6.2.4p2). -/
theorem Rep.kill {m0 m : Mem} {fr : Nat} {ρ : List Pointer} {H : List Cell} {p : Pointer} {c : Cell}
    (h : Rep ctx m0 fr (ρ ++ [p]) (H ++ [c]) m) {id : AllocId} (hp : p.prov = .alloc id) :
    Rep ctx m0 fr ρ H (m.kill id) := by
  have hlen : ρ.length = H.length := by have := h.len; simpa using this
  obtain ⟨p', id', a, h1, h2, h3, h4, h5, h6, h7⟩ := h.cells H.length c (by simp)
  rw [← hlen] at h1
  simp only [List.getElem?_concat_length, Option.some.injEq] at h1
  subst h1
  rw [hp] at h2; cases h2
  have hidl := (List.getElem?_eq_some_iff.1 h4).1
  have hget : ∀ j : Nat, j ≠ id → (m.kill id).allocs[j]? = m.allocs[j]? := fun j hj => by
    simp only [Mem.kill, List.getElem?_modify]
    split
    · omega
    · simp
  have hself : (m.kill id).allocs[id]? = some { a with live := false } := by
    simp [Mem.kill, h4]
  have hρ : ∀ (i : Nat) q, ρ[i]? = some q → (ρ ++ [p])[i]? = some q := fun i q hq => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1]; exact hq
  refine { base := h.base, limit := h.limit, events := h.events, place := h.place
           floor := h.floor, devs := h.devs, frames := h.frames, len := hlen
           old := fun i hi => (hget i (by omega)).trans (h.old i hi)
           le := by simpa [Mem.kill] using h.le
           cells := fun i d hi => ?_
           inj := fun i j q r hq hr hqr => h.inj i j q r (hρ i q hq) (hρ j r hr) hqr
           new := fun jd b hj hb => ?_ }
  · have hil := (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨q, jd, b, g1, g2, g3, g4, g5, g6, g7⟩ := h.cells i d (by
      rw [List.getElem?_append_left hil]; exact hi)
    rw [List.getElem?_append_left (by omega)] at g1
    have hne : jd ≠ id := by
      rintro rfl
      have := h.inj i ρ.length q p (hρ i q g1) (by simp) (g2.trans hp.symm)
      omega
    refine ⟨q, jd, b, g1, g2, g3, (hget jd hne).trans g4, g5, g6, { g7 with val := fun v hv => ?_ }⟩
    obtain ⟨k1, k2, k3⟩ := g7.val v hv
    exact ⟨k1, k2, by rw [enc_append (by omega) k2] at k3; exact k3⟩
  · by_cases hjd : jd = id
    · subst hjd
      rw [hself] at hb; cases hb
      obtain ⟨g1, g2, g3, _⟩ := h.new jd a hj h4
      exact ⟨g1, g2, g3, .inl rfl⟩
    · rw [hget jd hjd] at hb
      obtain ⟨g1, g2, g3, g4⟩ := h.new jd b hj hb
      refine ⟨g1, g2, g3, ?_⟩
      rcases g4 with g4 | ⟨i, q, g5, g6⟩
      · exact .inl g4
      · by_cases hi : i < ρ.length
        · rw [List.getElem?_append_left hi] at g5
          exact .inr ⟨i, q, g5, g6⟩
        · exfalso
          have := (List.getElem?_eq_some_iff.1 g5).1
          simp only [List.length_append, List.length_singleton] at this
          obtain rfl : i = ρ.length := by omega
          simp only [List.getElem?_concat_length, Option.some.injEq] at g5
          subst g5
          rw [hp] at g6; cases g6; exact hjd rfl

/-- What a call leaves behind: the memory is as it was before, and the
objects of the call are dead. -/
theorem Rep.done {m m' : Mem} {fr : Nat} (h : Rep ctx m fr [] [] m') (hfr : m.frames = fr) :
    ∃ dead, m' = { m with allocs := m.allocs ++ dead } ∧ ∀ a ∈ dead,
      a.live = false ∧ a.kind = .object ∧ (a.size ≤ 16 ∧ a.base + a.size ≤ m.limit) ∧
        a.bytes.length = a.size := by
  refine ⟨m'.allocs.drop m.allocs.length, ?_, fun a ha => ?_⟩
  · have ha : m'.allocs = m.allocs ++ m'.allocs.drop m.allocs.length := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < m.allocs.length
      · rw [List.getElem?_append_left hi, h.old i hi]
      · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1; omega
    rw [← ha]
    obtain ⟨al, li, es, pl, fs, fl, dv⟩ := m'
    exact (Mem.mk.injEq ..).mpr ⟨rfl, h.limit, h.events, h.place, h.frames.trans hfr.symm, h.floor, h.devs⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ha
    have : m'.allocs[m.allocs.length + i]? = some a := by
      rw [← List.getElem?_drop, List.getElem?_eq_getElem hi, e]
    obtain ⟨g1, g2, g3, g4⟩ := h.new _ a (by omega) this
    refine ⟨?_, g1, g2, g3⟩
    rcases g4 with g4 | ⟨i, p, g5, _⟩
    · exact g4
    · simp at g5

end safecc.Front.Fp
