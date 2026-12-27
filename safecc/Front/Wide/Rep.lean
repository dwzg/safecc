-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Vc
import safecc.Front.Fp.Rep
import safecc.Compiler.Kit

/-!
# The memory of the functions on 64-bit integers

The objects of `safecc.Front.Wide.Vc` in the memory of the interpreter
(`Rep`). The other allocations are those of the memory before the call,
unchanged, and objects whose lifetime has ended (§6.2.4p2).
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

/-- What the proof asks of the target: the data model of RV32, and the
structure of two words with its layout. -/
structure TC {B : Type} (ctx : Ctx B) : Prop where
  dm : ctx.dm = .ilp32
  size : sizeAlign ctx.dm ctx.tenv S = some (8, 8)
  lo : memberOffset? ctx.tenv .struct tag "lo" = some (0, U)
  hi : memberOffset? ctx.tenv .struct tag "hi" = some (4, U)

/-- The value in the core language. -/
def HR : HV → Value → Prop
  | .u n, v => v = .int .uint n ∧ n < 4294967296
  | .i z, v => v = .int .int z ∧ inI32 z
  | .l a b, v => ∃ bs, v = .agg bs ∧ LL a b bs

/-- The value `v` stored in an object of the type of `h` gives `h`
(§6.5.16.1p2, §6.5.2.2p7). -/
def HA : HV → Value → Prop
  | .u n, v => ∃ k x, v = .int k x ∧ n = (x % 4294967296).toNat
  | .i z, v => ∃ k x, v = .int k x ∧ z = Int.bmod x 4294967296
  | .l a b, v => ∃ bs, v = .agg bs ∧ LL a b bs

theorem HR.toHA {h : HV} {v : Value} (hr : HR h v) : HA h v := by
  cases h with
  | u n => exact ⟨_, _, hr.1, by have := hr.2; omega⟩
  | i z =>
    refine ⟨_, _, hr.1, ?_⟩
    have := hr.2
    unfold inI32 at this
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  | l a b => exact hr

/-- The word `o`, if it is not indeterminate, in the bytes `bs`. -/
def OW (o : Option Nat) (bs : List MemByte) : Prop := bs.length = 4 ∧ ∀ n, o = some n → W n bs

/-- The bytes of an object. -/
def CellR : Cell → List MemByte → Prop
  | .u n, bs => OW n bs
  | .i z, bs => bs.length = 4 ∧ ∀ x, z = some x → inI32 x ∧ W (x % 4294967296).toNat bs
  | .l a b, bs => ∃ x y, bs = x ++ y ∧ OW a x ∧ OW b y

def Cell.size : Cell → Nat
  | .l _ _ => 8
  | _ => 4

theorem CellR.length {c : Cell} {bs : List MemByte} (h : CellR c bs) : bs.length = c.size := by
  cases c with
  | u => exact h.1
  | i => exact h.1
  | l => obtain ⟨x, y, rfl, h1, h2⟩ := h; simp [h1.1, h2.1, Cell.size]

variable {B : Type} {ctx : Ctx B}

theorem TC.cell_size (hT : TC ctx) (c : Cell) : sizeAlign ctx.dm ctx.tenv c.ty = some (c.size, c.size) := by
  cases c with
  | u => simp [Cell.ty, U, sizeAlign, hT.dm, Cell.size]; rfl
  | i => simp [Cell.ty, I, sizeAlign, hT.dm, Cell.size]; rfl
  | l => exact hT.size

/-! ## Accesses -/

/-- An access inside a live object. -/
theorem check_in {m : Mem} {id : AllocId} {a : Allocation} (h : m.allocs[id]? = some a)
    (hl : a.live = true) (hk : a.kind = .object) {o n al : Nat} (hb : o + n ≤ a.size)
    (hal : (a.base + o) % al = 0) : m.check ⟨.alloc id, a.base + o⟩ n al = .ok (id, o) := by
  unfold Mem.check
  simp only [h, hl, hk]
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

theorem load_in {m : Mem} {id : AllocId} {a : Allocation} (h : m.allocs[id]? = some a)
    (hl : a.live = true) (hk : a.kind = .object) {o n al : Nat} (hb : o + n ≤ a.size)
    (hal : (a.base + o) % al = 0) :
    m.loadBytes ⟨.alloc id, a.base + o⟩ n al = .ok ((a.bytes.drop o).take n) := by
  unfold Mem.loadBytes
  simp only [bind, Except.bind, check_in h hl hk hb hal, h]

theorem store_in {m : Mem} {id : AllocId} {a : Allocation} (h : m.allocs[id]? = some a)
    (hl : a.live = true) (hk : a.kind = .object) (hr : a.readOnly = false) {o al : Nat}
    {bs : List MemByte} (hb : o + bs.length ≤ a.size) (hal : (a.base + o) % al = 0) :
    m.storeBytes ⟨.alloc id, a.base + o⟩ bs al =
      .ok { m with allocs := m.allocs.set id { a with bytes := Mem.writeAt a.bytes o bs } } := by
  unfold Mem.storeBytes
  simp only [bind, Except.bind, check_in h hl hk hb hal, h, hr, Bool.false_eq_true, ite_false]

theorem convU (x : Int) : DataModel.ilp32.convert .uint x = x % 4294967296 := by
  have : DataModel.ilp32.width .uint = 32 := rfl
  simp [DataModel.convert, DataModel.isSigned, this]
theorem convI (x : Int) : DataModel.ilp32.convert .int x = Int.bmod x 4294967296 := by
  have : DataModel.ilp32.width .int = 32 := rfl
  simp [DataModel.convert, DataModel.isSigned, this]

theorem bmod_id {z : Int} (h : inI32 z) : Int.bmod z 4294967296 = z := by
  unfold inI32 at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The value of an integer that is one word. -/
theorem W.decode_uint {n : Nat} {bs : List MemByte} (h : W n bs) :
    Mem.decodeInt .ilp32 .uint bs = .ok (n : Int) := by
  have hl := h.lt
  obtain ⟨-, vs, h1, rfl⟩ := h
  unfold Mem.decodeInt
  simp only [bind, Except.bind, h1, reduceCtorEq, ite_false, pure, Except.pure, convU]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem W.decode_int {z : Int} {bs : List MemByte} (hz : inI32 z) (h : W (z % 4294967296).toNat bs) :
    Mem.decodeInt .ilp32 .int bs = .ok z := by
  obtain ⟨-, vs, h1, h2⟩ := h
  have e : Int.bmod (((z % 4294967296).toNat : Nat) : Int) 4294967296 = z := by
    have : (((z % 4294967296).toNat : Nat) : Int) = z % ((4294967296 : Nat) : Int) := by omega
    rw [this, Int.emod_bmod, bmod_id hz]
  unfold Mem.decodeInt
  simp only [bind, Except.bind, h1, reduceCtorEq, ite_false, pure, Except.pure, h2, convI]
  rw [e]

/-- What a load of the type `t` gives from the bytes. -/
theorem loadVal_bytes {t : CType} {p : Pointer} {m : Mem} {s al : Nat} {bs : List MemByte}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, al)) (h : m.loadBytes p s al = .ok bs) :
    loadVal ctx t p m = decodeVal ctx t bs m := by
  unfold loadVal decodeVal
  simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
    MonadStateOf.get, StateT.get, liftUB, h]

theorem decodeVal_uint (hd : ctx.dm = .ilp32) {n : Nat} {bs : List MemByte} (h : W n bs) (m : Mem) :
    decodeVal ctx U bs m = .ok (.int .uint n, m) := by
  simp only [decodeVal, U, hd, Compiler.Kit.decodeIntVal_num (k := .uint) rfl, h.decode_uint, Functor.map, Except.map, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
    get, getThe, MonadStateOf.get, StateT.get, liftUB]

theorem decodeVal_int (hd : ctx.dm = .ilp32) {z : Int} {bs : List MemByte} (hz : inI32 z)
    (h : W (z % 4294967296).toNat bs) (m : Mem) : decodeVal ctx I bs m = .ok (.int .int z, m) := by
  simp only [decodeVal, I, hd, Compiler.Kit.decodeIntVal_num (k := .int) rfl, h.decode_int hz, Functor.map, Except.map, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftUB]

theorem decodeVal_S (bs : List MemByte) (m : Mem) : decodeVal ctx S bs m = .ok (.agg bs, m) := rfl

theorem storeVal_eq (t : CType) (p : Pointer) (v : Value) : storeVal ctx t p v = (do
    let (s, a) ← sizeAlignOf ctx t
    let bs ← encodeVal ctx t s v
    let m ← get
    set (← liftUB (m.storeBytes p bs a))) := by
  unfold storeVal encodeVal
  congr 1
  funext ⟨s, a⟩
  dsimp only
  congr 1
  split <;> first | rfl | (split <;> rfl)

/-- What a store of the type `t` does with the bytes of the value. -/
theorem storeVal_bytes {t : CType} {p : Pointer} {m m' : Mem} {s al : Nat} {bs : List MemByte} {v : Value}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, al)) (he : encodeVal ctx t s v m = .ok (bs, m))
    (h : m.storeBytes p bs al = .ok m') : storeVal ctx t p v m = .ok ((), m') := by
  rw [storeVal_eq]
  simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
    MonadStateOf.get, StateT.get, liftUB, set, StateT.set, MonadStateOf.set, he, h]

/-- The bytes of a value of the functions' types. -/
theorem HA.encode (hT : TC ctx) {h : HV} {v : Value} (hr : HA h v) (m : Mem) :
    ∃ bs, encodeVal ctx h.ty h.cell.size v m = .ok (bs, m) ∧ CellR h.cell bs := by
  have hd := hT.dm
  cases h with
  | u n =>
    obtain ⟨k, x, rfl, rfl⟩ := hr
    refine ⟨Mem.encodeInt 4 (ctx.dm.convert .uint x), rfl, ?_⟩
    have := W_encodeInt (ctx.dm.convert .uint x)
    rw [hd, convU, Int.emod_emod] at this
    refine ⟨this.1, fun n hn => by cases hn; exact hd ▸ this⟩
  | i z =>
    obtain ⟨k, x, rfl, rfl⟩ := hr
    refine ⟨Mem.encodeInt 4 (ctx.dm.convert .int x), rfl, ?_⟩
    have := W_encodeInt (ctx.dm.convert .int x)
    have e := convI x
    rw [hd, e] at this
    refine ⟨this.1, fun n hn => ?_⟩
    cases hn
    refine ⟨?_, by rw [hd, e]; exact this⟩
    have h1 := Int.le_bmod (x := x) (m := 4294967296) (by decide)
    have h2 := Int.bmod_lt (x := x) (m := 4294967296) (by decide)
    unfold inI32; omega
  | l a b =>
    obtain ⟨bs, rfl, h⟩ := hr
    refine ⟨bs, ?_, ?_⟩
    · show encodeVal ctx S 8 _ _ = _
      simp only [encodeVal, S, h.length, ite_true]; rfl
    · obtain ⟨x, y, rfl, h1, h2⟩ := h
      exact ⟨x, y, rfl, ⟨h1.1, fun n hn => by cases hn; exact h1⟩, ⟨h2.1, fun n hn => by cases hn; exact h2⟩⟩

/-! ## The objects of a call -/

/-- The object `c` at `p`, allocated after the first `lo` allocations. -/
def CellAt (m : Mem) (lo : Nat) (p : Pointer) (c : Cell) : Prop :=
  ∃ id a, p = ⟨.alloc id, a.base⟩ ∧ lo ≤ id ∧ m.allocs[id]? = some a ∧ a.live = true ∧ a.kind = .object ∧
    a.readOnly = false ∧ a.size = c.size ∧ a.base % c.size = 0 ∧ a.base + a.size < 4294967296 ∧
    CellR c a.bytes

/-- The named objects, in the order in which the environment has them. -/
def Cells (m : Mem) (lo : Nat) : Env → Store → Prop
  | [], [] => True
  | (x, p) :: env, (y, c) :: σ => x = y ∧ CellAt m lo p c ∧ Cells m lo env σ
  | _, _ => False

theorem Cells.lookup {m : Mem} {lo : Nat} {x : Ident} : ∀ {env : Env} {σ : Store} {c : Cell},
    Cells m lo env σ → σ.lookup x = some c → ∃ p, env.lookup x = some p ∧ CellAt m lo p c
  | [], [], _, _, h => by simp at h
  | (y, p) :: env, (z, d) :: σ, c, h, hl => by
    obtain ⟨rfl, h1, h2⟩ := h
    by_cases hx : x = y
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      exact ⟨p, by simp, h1⟩
    · have : (x == y) = false := by simpa using hx
      simp only [List.lookup_cons, this] at hl ⊢
      exact h2.lookup hl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

theorem lookup_mem {β : Type} {x : Ident} {b : β} : ∀ {l : List (Ident × β)}, l.lookup x = some b →
    (x, b) ∈ l
  | [], h => by simp at h
  | (y, c) :: l, h => by
    by_cases hx : x = y
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h; simp
    · have : (x == y) = false := by simpa using hx
      simp only [List.lookup_cons, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem Cells.mono {m m' : Mem} {lo : Nat} : ∀ {env : Env} {σ : Store}, Cells m lo env σ →
    (∀ p ∈ env.map (·.2), ∀ c, CellAt m lo p c → CellAt m' lo p c) → Cells m' lo env σ
  | [], [], _, _ => trivial
  | (_, p) :: _, (_, _) :: _, h, hm =>
    ⟨h.1, hm p (by simp) _ h.2.1, h.2.2.mono fun q hq c => hm q (by simp at hq ⊢; exact .inr hq) c⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- One object gets another value. -/
theorem Cells.set {m m' : Mem} {lo : Nat} {x : Ident} {p : Pointer} {c' : Cell} :
    ∀ {env : Env} {σ : Store} {c : Cell}, Cells m lo env σ → σ.lookup x = some c →
    env.lookup x = some p → (env.map (·.2.prov)).Nodup →
    (∀ q, q.prov ≠ p.prov → ∀ d, CellAt m lo q d → CellAt m' lo q d) → CellAt m' lo p c' →
    Cells m' lo env (Store.set σ x c')
  | [], [], _, _, h, _, _, _, _ => by simp at h
  | (y, q) :: env, (z, d) :: σ, c, h, hl, hp, hn, hm, hc => by
    obtain ⟨rfl, h1, h2⟩ := h
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hx : x = y
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hp
      subst hp
      simp only [Store.set, beq_self_eq_true, ite_true]
      refine ⟨rfl, hc, h2.mono fun r hr d => hm r (fun e => hn.1 ?_) d⟩
      rw [← e]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
      exact List.mem_map.2 ⟨w, hw, rfl⟩
    · have hf : (x == y) = false := by simpa using hx
      simp only [List.lookup_cons, hf] at hl hp
      simp only [Store.set, hf, Bool.false_eq_true, ite_false]
      refine ⟨rfl, hm q (fun e => hn.1 ?_) d h1, h2.set hl hp hn.2 hm hc⟩
      rw [e]
      exact List.mem_map.2 ⟨(x, p), lookup_mem hp, rfl⟩
  | [], _ :: _, _, h, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _ => h.elim

/-- The memory `m` in a call: that before it, `m0`, with the named objects
`σ` and dead ones. -/
structure Rep {B : Type} (ctx : Ctx B) (m0 : Mem) (fr : Nat) (env : Env) (σ : Store) (m : Mem) : Prop where
  base : m0.limit ≤ 4294967296
  limit : m.limit = m0.limit
  events : m.events = m0.events
  place : m.place = m0.place
  floor : m.floor = m0.floor
  devs : m.devs = m0.devs
  frames : m.frames = fr
  old : ∀ i, i < m0.allocs.length → m.allocs[i]? = m0.allocs[i]?
  le : m0.allocs.length ≤ m.allocs.length
  cells : Cells m m0.allocs.length env σ
  inj : (env.map (·.2.prov)).Nodup
  new : ∀ (id : Nat) a, m0.allocs.length ≤ id → m.allocs[id]? = some a →
    a.kind = .object ∧ (a.live = false ∨ Provenance.alloc id ∈ env.map (·.2.prov))

theorem Rep.start {m : Mem} (hb : m.limit ≤ 4294967296) : Rep ctx m m.frames [] [] m where
  base := hb
  limit := rfl
  events := rfl
  place := rfl
  floor := rfl
  devs := rfl
  frames := rfl
  old _ _ := rfl
  le := Nat.le_refl _
  cells := trivial
  inj := .nil
  new id a h1 h2 := by have := (List.getElem?_eq_some_iff.1 h2).1; omega

theorem Rep.setFrames {m0 m : Mem} {fr : Nat} {env : Env} {σ : Store} (h : Rep ctx m0 fr env σ m)
    (n : Nat) : Rep ctx m0 n env σ { m with frames := n } :=
  { h with frames := rfl, cells := h.cells.mono fun _ _ _ hc => hc }

/-- What a call leaves behind: the memory is as it was before, and there
are dead objects (§6.2.4p2). -/
def Dead (m m' : Mem) : Prop :=
  ∃ dead, m' = { m with allocs := m.allocs ++ dead } ∧ ∀ a ∈ dead, a.live = false ∧ a.kind = .object

theorem Dead.refl (m : Mem) : Dead m m := ⟨[], by simp, by simp⟩

theorem Dead.trans {m m' m'' : Mem} (h : Dead m m') (h' : Dead m' m'') : Dead m m'' := by
  obtain ⟨d, rfl, h1⟩ := h
  obtain ⟨d', rfl, h2⟩ := h'
  refine ⟨d ++ d', by simp, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact h1 a ha
  · exact h2 a ha

theorem Rep.done {m m' : Mem} (h : Rep ctx m m.frames [] [] m') : Dead m m' := by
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
    exact (Mem.mk.injEq ..).mpr ⟨rfl, h.limit, h.events, h.place, h.frames, h.floor, h.devs⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ha
    have : m'.allocs[m.allocs.length + i]? = some a := by
      rw [← List.getElem?_drop, List.getElem?_eq_getElem hi, e]
    obtain ⟨g1, g2⟩ := h.new _ a (by omega) this
    exact ⟨by simpa using g2, g1⟩

/-- A call made in a call keeps the objects of its caller. -/
theorem Rep.dead {m0 m m' : Mem} {fr : Nat} {env : Env} {σ : Store} (h : Rep ctx m0 fr env σ m)
    (h' : Dead m m') : Rep ctx m0 fr env σ m' := by
  obtain ⟨dead, rfl, hd⟩ := h'
  have hget : ∀ {i : Nat} {a : Allocation}, m.allocs[i]? = some a → (m.allocs ++ dead)[i]? = some a :=
    fun h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
  refine { h with
    old := fun i hi => ?_, le := ?_, cells := h.cells.mono fun p _ c hc => ?_, new := fun id a h1 h2 => ?_ }
  · show (m.allocs ++ dead)[i]? = _
    rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi h.le)]; exact h.old i hi
  · show _ ≤ (m.allocs ++ dead).length
    have := h.le; simp only [List.length_append]; omega
  · obtain ⟨id, a, h1, h2, h3, h4⟩ := hc
    exact ⟨id, a, h1, h2, hget h3, h4⟩
  · have h2 : (m.allocs ++ dead)[id]? = some a := h2
    by_cases hi : id < m.allocs.length
    · rw [List.getElem?_append_left hi] at h2; exact h.new id a h1 h2
    · rw [List.getElem?_append_right (by omega)] at h2
      have := hd a (List.mem_of_getElem? h2)
      exact ⟨this.2, .inl this.1⟩

/-- An object gets other bytes. -/
theorem Rep.store {m0 m : Mem} {fr : Nat} {env : Env} {σ : Store} (h : Rep ctx m0 fr env σ m)
    {x : Ident} {c c' : Cell} (hx : σ.lookup x = some c) {p : Pointer} (hp : env.lookup x = some p)
    {id : AllocId} {a : Allocation} (hpid : p = ⟨.alloc id, a.base⟩) (hle : m0.allocs.length ≤ id)
    (ha : m.allocs[id]? = some a)
    {bs : List MemByte} (hc : CellAt { m with allocs := m.allocs.set id { a with bytes := bs } } m0.allocs.length p c') :
    Rep ctx m0 fr env (σ.set x c') { m with allocs := m.allocs.set id { a with bytes := bs } } := by
  have hget : ∀ j : Nat, j ≠ id → (m.allocs.set id { a with bytes := bs })[j]? = m.allocs[j]? :=
    fun j hj => List.getElem?_set_ne (Ne.symm hj)
  refine { h with
    old := fun j hj => ?_, le := by simpa using h.le, cells := ?_, new := fun j b hj hb => ?_ }
  · exact (hget j (by omega)).trans (h.old j hj)
  · refine h.cells.set hx hp h.inj (fun q hq d hd => ?_) hc
    obtain ⟨jd, b, h1, h2, h3, h4⟩ := hd
    refine ⟨jd, b, h1, h2, (hget jd ?_).trans h3, h4⟩
    rintro rfl
    exact hq (by rw [h1, hpid])
  · have hb : (m.allocs.set id { a with bytes := bs })[j]? = some b := hb
    by_cases hj' : j = id
    · subst hj'
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
      cases hb
      exact h.new j a hj ha
    · exact h.new j b hj ((hget j hj').symm.trans hb)

/-- Objects of the functions' types are allocated, if there is room
(§6.2.4p6). -/
theorem Rep.alloc {m0 m : Mem} {fr : Nat} {env : Env} {σ : Store} (h : Rep ctx m0 fr env σ m) {c : Cell}
    (hc : ∀ bs, bs.length = c.size → CellR c bs) (x : Ident) (init : List MemByte) :
    allocObject c.size c.size init m = .error .outOfMemory ∨
      ∃ id b m', allocObject c.size c.size init m = .ok ((id, b), m') ∧
      Rep ctx m0 fr ((x, ⟨.alloc id, b⟩) :: env) ((x, c) :: σ) m' := by
  have h0 : 0 < c.size := by cases c <;> simp [Cell.size]
  generalize hs : c.size = s at *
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
      have hbase : ((m.allocs ++ [a])[m.allocs.length]!).base = b := by rw [getElem!_def, hself]
      rw [show ((m.allocs ++ [a])[m.allocs.length]!).base = b from hbase]
      have hfit : b % s = 0 ∧ b + s + 1 ≤ m.limit := by
        unfold Mem.fits at hf
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
        exact ⟨hf.1.1.1, hf.1.2⟩
      have hget : ∀ {i : Nat} {a' : Allocation}, m.allocs[i]? = some a' → (m.allocs ++ [a])[i]? = some a' :=
        fun h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
      have hl := h.limit; have hbs := h.base
      refine { base := h.base, limit := h.limit, events := h.events, place := h.place
               floor := h.floor, devs := h.devs, frames := h.frames
               old := fun i hi => ?_, le := ?_, cells := ⟨rfl, ?_, h.cells.mono fun p _ c hc => ?_⟩
               inj := ?_, new := fun jd b' hj hb' => ?_ }
      · show (m.allocs ++ [a])[i]? = _
        rw [List.getElem?_append_left (by have := h.le; omega)]
        exact h.old i hi
      · have := h.le
        simp only [List.length_append]; omega
      · refine ⟨m.allocs.length, a, rfl, h.le, hself, rfl, rfl, rfl, hs.symm, by rw [hs]; exact hfit.1, ?_, hc _ ?_⟩
        · show b + s < _; omega
        · simp [a]
      · obtain ⟨id, a, h1, h2, h3, h4⟩ := hc
        exact ⟨id, a, h1, h2, hget h3, h4⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, h.inj⟩
        obtain ⟨⟨y, q⟩, hq, hqp⟩ := List.mem_map.1 hmem
        have hlt : ∀ {env : Env} {σ : Store}, Cells m m0.allocs.length env σ → (y, q) ∈ env →
            ∃ c, CellAt m m0.allocs.length q c := by
          intro env
          induction env with
          | nil => intro σ _ h; cases h
          | cons e env ih =>
            intro σ hc hq
            cases σ with
            | nil => exact hc.elim
            | cons d σ =>
              rcases List.mem_cons.1 hq with rfl | hq
              · exact ⟨_, hc.2.1⟩
              · exact ih hc.2.2 hq
        obtain ⟨c, id, a', h1, h2, h3, -⟩ := hlt h.cells hq
        have hqp : q.prov = .alloc m.allocs.length := hqp
        rw [h1] at hqp
        cases hqp
        exact absurd (List.getElem?_eq_some_iff.1 h3).1 (Nat.lt_irrefl _)
      · have hb' : (m.allocs ++ [a])[jd]? = some b' := hb'
        by_cases hjl : jd < m.allocs.length
        · rw [List.getElem?_append_left hjl] at hb'
          obtain ⟨g1, g2⟩ := h.new jd b' hj hb'
          exact ⟨g1, g2.imp id fun g => by simp only [List.map_cons]; exact List.mem_cons_of_mem _ g⟩
        · have := (List.getElem?_eq_some_iff.1 hb').1
          simp only [List.length_append, List.length_singleton] at this
          obtain rfl : jd = m.allocs.length := by omega
          rw [hself] at hb'; cases hb'
          exact ⟨rfl, .inr (by simp)⟩
    · cases hm

/-- The lifetime of the object declared last ends (§6.2.4p2). -/
theorem Rep.kill {m0 m : Mem} {fr : Nat} {env : Env} {σ : Store} {x y : Ident} {p : Pointer} {c : Cell}
    (h : Rep ctx m0 fr ((x, p) :: env) ((y, c) :: σ) m) {id : AllocId} (hp : p.prov = .alloc id) :
    Rep ctx m0 fr env σ (m.kill id) := by
  obtain ⟨-, ⟨id', a, h1, h2, h3, h4⟩, hc⟩ := h.cells
  have hi := h.inj
  simp only [List.map_cons, List.nodup_cons] at hi
  rw [h1] at hp; cases hp
  have hget : ∀ j : Nat, j ≠ id → (m.kill id).allocs[j]? = m.allocs[j]? := fun j hj => by
    simp only [Mem.kill, List.getElem?_modify]
    split
    · omega
    · simp
  have hself : (m.kill id).allocs[id]? = some { a with live := false } := by
    simp [Mem.kill, h3]
  refine { base := h.base, limit := h.limit, events := h.events, place := h.place
           floor := h.floor, devs := h.devs, frames := h.frames
           old := fun i hi => (hget i (by omega)).trans (h.old i hi)
           le := by simpa [Mem.kill] using h.le
           cells := hc.mono fun q hq d hd => ?_
           inj := hi.2
           new := fun jd b hj hb => ?_ }
  · obtain ⟨jd, b, g1, g2, g3, g4⟩ := hd
    refine ⟨jd, b, g1, g2, (hget jd ?_).trans g3, g4⟩
    rintro rfl
    refine hi.1 ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
    exact List.mem_map.2 ⟨w, hw, by rw [g1, h1]⟩
  · by_cases hjd : jd = id
    · subst hjd
      rw [hself] at hb; cases hb
      exact ⟨(h.new jd a hj h3).1, .inl rfl⟩
    · rw [hget jd hjd] at hb
      obtain ⟨g1, g2⟩ := h.new jd b hj hb
      refine ⟨g1, g2.imp_right fun g => ?_⟩
      simp only [List.map_cons, List.mem_cons] at g
      refine g.resolve_left fun e => hjd ?_
      rw [h1] at e; exact Provenance.alloc.inj e

end safecc.Front.Wide
