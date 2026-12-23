-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Expr

/-!
# The objects of a function made for the program

While a function of the lowering runs (`Gen.upd`), the lowered program has
objects and a frame that the core program does not have (`Loc`). They are
allocated, written, read and given back here.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {st : Bool}
open safecc.Compiler.Kit (bind_ok pure_ok)

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "RX" => R (st := st) (ctx := ctx) (ctx' := ctx')

/-- A new object of the lowered program. -/
theorem R.newLoc {X : Loc} {f : AllocId → AllocId} {m m' m1' : Mem} (h : RX X f m m') {s : Nat} (h0 : 0 < s)
    {id : AllocId} {b : Nat} (ha : allocObject s s m' = .ok ((id, b), m1')) :
    ∃ a : Allocation, a.base = b ∧ a.live = true ∧ a.kind = .object ∧ a.readOnly = false ∧ a.size = s ∧ b % s = 0 ∧
      a.bytes.length = s ∧ (∀ x ∈ X.objs, x.1 ≠ id) ∧ RX { X with objs := (id, a) :: X.objs } f m m1' := by
  rw [allocObject_eq] at ha
  cases hm : m'.alloc .object s s false with
  | none => rw [hm] at ha; cases ha
  | some r =>
    obtain ⟨m2, id2⟩ := r
    rw [hm] at ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
    have hsep := Mem.alloc_sep h.mr.sep hm
    unfold Mem.alloc at hm
    simp only [Nat.max_eq_left (show 1 ≤ s from h0), List.nil_append] at hm
    split at hm
    rotate_left
    · cases hm
    rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    generalize hb : m'.place m'.slots s s = b at *
    generalize haa : (⟨.object, b, s, true, false, false,
      (List.replicate s MemByte.uninit).take s⟩ : Allocation) = a at *
    have hself : (m'.allocs ++ [a])[m'.allocs.length]? = some a := by simp
    have hab : a.base = b := by rw [← haa]
    have hbase : ((m'.allocs ++ [a])[m'.allocs.length]!).base = b := by rw [getElem!_def, hself]; exact hab
    have hget : ∀ {i : Nat} {c : Allocation}, m'.allocs[i]? = some c → (m'.allocs ++ [a])[i]? = some c :=
      fun h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
    have hinv : ∀ {i : Nat} {c : Allocation}, (m'.allocs ++ [a])[i]? = some c →
        m'.allocs[i]? = some c ∨ (i = m'.allocs.length ∧ c = a) := fun {i c} hc => by
      by_cases hi : i < m'.allocs.length
      · rw [List.getElem?_append_left hi] at hc; exact .inl hc
      · have := (List.getElem?_eq_some_iff.1 hc).1
        simp only [List.length_append, List.length_singleton] at this
        obtain rfl : i = m'.allocs.length := by omega
        simp only [List.getElem?_concat_length, Option.some.injEq] at hc
        exact .inr ⟨rfl, hc.symm⟩
    have hfit : b % s = 0 ∧ max 4096 m'.floor ≤ b ∧ b + s + 1 ≤ m'.limit := by
      unfold Mem.fits at hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
      exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2⟩
    have hfresh : ∀ x ∈ X.objs, x.1 ≠ m'.allocs.length := fun x hx e => by
      obtain ⟨⟨_, h1⟩, -⟩ := h.mr.loc x hx
      have := (List.getElem?_eq_some_iff.1 h1).1
      rw [e] at this; exact absurd this (Nat.lt_irrefl _)
    have hgrow : Grow m' { m' with allocs := m'.allocs ++ [a] } := ⟨fun i c hc => ⟨c, hget hc, rfl, rfl⟩,
      fun i c d hc hd => by
        have hd : (m'.allocs ++ [a])[i]? = some d := hd
        rw [hget hc] at hd; cases hd; exact ⟨rfl, id⟩, rfl⟩
    refine ⟨a, hab.trans hbase.symm, by rw [← haa], by rw [← haa], by rw [← haa], by rw [← haa],
      by rw [show (_ : Nat) = b from hbase]; exact hfit.1, by rw [← haa]; simp, hfresh, ?_⟩
    refine { h with
      mr := { h.mr with
        get := fun i c hc => ?_
        dead := fun j c hc hl => ?_
        loc := fun x hx => ?_
        sep := hsep
        fit := fun i c hc hl => ?_ }
      base := hgrow.base h.base }
    · obtain ⟨d, h1, h2⟩ := h.mr.get i c hc
      exact ⟨d, hget h1, h2⟩
    · rcases hinv hc with hc | ⟨rfl, rfl⟩
      · exact (h.mr.dead j c hc hl).imp_right fun ⟨d, hd⟩ => ⟨d, List.mem_cons_of_mem _ hd⟩
      · exact .inr ⟨c, List.mem_cons_self⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · refine ⟨⟨a.exposed, hself⟩, fun i hi e => ?_⟩
        obtain ⟨d, h1, -⟩ := h.mr.get i _ (List.getElem?_eq_getElem hi)
        have := (List.getElem?_eq_some_iff.1 h1).1
        rw [e] at this; exact absurd this (Nat.lt_irrefl _)
      · obtain ⟨⟨e, h1⟩, h2⟩ := h.mr.loc x hx
        exact ⟨⟨e, hget h1⟩, h2⟩
    · rcases hinv hc with hc | ⟨rfl, rfl⟩
      · exact h.mr.fit i c hc hl
      · have h1 := h.mr.floor; have h2 := h.mr.limit
        have h3 : c.size = s := by rw [← haa]
        rw [hab, h3]
        exact ⟨by rw [← h1]; exact hfit.2.1, by omega⟩

/-- Changes to an object of the lowered program that keep its place. -/
theorem R.setLoc {fr : Nat} {xs : List (AllocId × Allocation)} {f : AllocId → AllocId} {m m' : Mem} {id : AllocId}
    {a a1 : Allocation} (h : RX ⟨(id, a) :: xs, fr⟩ f m m') (hn : ∀ x ∈ xs, x.1 ≠ id) (h1 : a1.base = a.base)
    (h2 : a1.size = a.size) (h3 : a1.kind = a.kind) (h4 : a1.live = true → a.live = true) {e : Bool}
    (ys : List (AllocId × Allocation)) (hys : (ys = (id, a1) :: xs) ∨ (ys = xs ∧ a1.live = false)) :
    RX ⟨ys, fr⟩ f m { m' with allocs := m'.allocs.set id { a1 with exposed := e } } := by
  obtain ⟨⟨e0, k1⟩, k2⟩ := h.mr.loc (id, a) List.mem_cons_self
  have hid := (List.getElem?_eq_some_iff.1 k1).1
  generalize hc1 : ({ a1 with exposed := e } : Allocation) = c1
  have hinv : ∀ {j : Nat} {c : Allocation}, (m'.allocs.set id c1)[j]? = some c →
      (j = id ∧ c = c1) ∨ (j ≠ id ∧ m'.allocs[j]? = some c) := fun {j c} hc => by
    by_cases hj : j = id
    · subst hj
      rw [List.getElem?_set_self hid] at hc; cases hc
      exact .inl ⟨rfl, rfl⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hc; exact .inr ⟨hj, hc⟩
  have hget : ∀ {j : Nat}, j ≠ id → (m'.allocs.set id c1)[j]? = m'.allocs[j]? :=
    fun hj => List.getElem?_set_ne (Ne.symm hj)
  have hbase : c1.base = a.base := by rw [← hc1]; exact h1
  have hsize : c1.size = a.size := by rw [← hc1]; exact h2
  have hlive : c1.live = true → a.live = true := by rw [← hc1]; exact h4
  have hmem : ∀ {j b}, (j, b) ∈ (id, a) :: xs → j ≠ id → ∃ b, (j, b) ∈ ys := fun {j b} hm hj => by
    rcases List.mem_cons.1 hm with h | h
    · cases h; exact absurd rfl hj
    · rcases hys with rfl | ⟨rfl, -⟩
      · exact ⟨b, List.mem_cons_of_mem _ h⟩
      · exact ⟨b, h⟩
  refine { h with
    mr := { h.mr with
      get := fun i c hc => ?_
      dead := fun j c hc hl => ?_
      loc := fun x hx => ?_
      sep := fun i j c d hij hc hd hlc hld => ?_
      fit := fun i c hc hl => ?_ }
    base := ?_ }
  · obtain ⟨d, h1, h2⟩ := h.mr.get i c hc
    exact ⟨d, by rw [← h1]; exact hget (k2 i (List.getElem?_eq_some_iff.1 hc).1), h2⟩
  · rcases hinv hc with ⟨rfl, rfl⟩ | ⟨hj, hc⟩
    · rcases hys with rfl | ⟨-, hd⟩
      · exact .inr ⟨a1, List.mem_cons_self⟩
      · rw [← hc1] at hl; rw [hd] at hl; cases hl
    · exact (h.mr.dead j c hc hl).imp_right fun ⟨b, hb⟩ => hmem hb hj
  · have hx' : x = (id, a1) ∨ x ∈ xs := by
      rcases hys with rfl | ⟨rfl, -⟩
      · exact List.mem_cons.1 hx
      · exact .inr hx
    rcases hx' with rfl | hx
    · exact ⟨⟨e, by rw [hc1]; exact List.getElem?_set_self hid⟩, k2⟩
    · obtain ⟨⟨e', g1⟩, g2⟩ := h.mr.loc x (List.mem_cons_of_mem _ hx)
      exact ⟨⟨e', by rw [← g1]; exact hget (hn x hx)⟩, g2⟩
  · rcases hinv hc with ⟨rfl, rfl⟩ | ⟨hi, hc'⟩ <;> rcases hinv hd with ⟨rfl, rfl⟩ | ⟨hj, hd'⟩
    · exact absurd rfl hij
    · rw [hbase, hsize]; exact h.mr.sep _ _ { a with exposed := e0 } _ hij k1 hd' (hlive hlc) hld
    · rw [hbase, hsize]; exact h.mr.sep _ _ _ { a with exposed := e0 } hij hc' k1 hlc (hlive hld)
    · exact h.mr.sep _ _ _ _ hij hc' hd' hlc hld
  · rcases hinv hc with ⟨rfl, rfl⟩ | ⟨hi, hc'⟩
    · rw [hbase, hsize]; exact h.mr.fit _ { a with exposed := e0 } k1 (hlive hl)
    · exact h.mr.fit i c hc' hl
  · refine Grow.base ?_ h.base
    refine ⟨fun j c hc => ?_, fun j c d hc hd => ?_, rfl⟩
    rotate_left
    · rcases hinv hd with ⟨rfl, rfl⟩ | ⟨-, hd⟩
      · rw [k1] at hc; cases hc; exact ⟨hsize, hlive⟩
      · rw [hc] at hd; cases hd; exact ⟨rfl, fun h => h⟩
    by_cases hj : j = id
    · subst hj
      rw [k1] at hc; cases hc
      exact ⟨c1, List.getElem?_set_self hid, hbase, by rw [← hc1]; exact h3⟩
    · exact ⟨c, by rw [← hc]; exact hget hj, rfl, rfl⟩

/-- The frame of the function. -/
theorem R.locFrames {xs : List (AllocId × Allocation)} {fr n k : Nat} {f : AllocId → AllocId} {m m' : Mem}
    (h : RX ⟨xs, fr⟩ f m m') (hk : k = m.frames + n) : RX ⟨xs, n⟩ f m { m' with frames := k } :=
  { h with mr := { h.mr with frames := hk }, base := ⟨h.base.limit, h.base.funs⟩ }

/-- The lifetime of the object made last ends. -/
theorem R.killLoc {fr : Nat} {xs : List (AllocId × Allocation)} {f : AllocId → AllocId} {m m' : Mem} {id : AllocId}
    {a : Allocation} (h : RX ⟨(id, a) :: xs, fr⟩ f m m') (hn : ∀ x ∈ xs, x.1 ≠ id) :
    RX ⟨xs, fr⟩ f m (m'.kill id) := by
  obtain ⟨⟨e0, k1⟩, -⟩ := h.mr.loc (id, a) List.mem_cons_self
  have e : m'.kill id = { m' with allocs := m'.allocs.set id { { a with live := false } with exposed := e0 } } := by
    unfold Mem.kill
    congr 1
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_modify]
    by_cases hj : id = j
    · subst hj
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 k1).1, k1]; simp
    · rw [List.getElem?_set_ne hj]; simp [hj]
  rw [e]
  exact h.setLoc (a1 := { a with live := false }) hn rfl rfl rfl (fun h => by cases h) xs (.inr ⟨rfl, rfl⟩)

/-! ## Values in these objects -/

/-- The bytes `cs` hold the value `w` of the lowered program, in an object
of size `s` that has the type `t` in the core language. -/
def Holds (ctx' : Ctx Stmt) (t : CType) (w : Value) (s : Nat) (cs : List MemByte) : Prop :=
  cs.length = s ∧ ∀ m : Mem, decodeVal ctx' (ty .ilp32 t) cs m = .ok (w, m)

/-- A value of the type itself. -/
def Exact : CType → Value → Prop
  | .int k, .int k' _ => k' = k
  | .pointer .., .ptr _ => True
  | _, _ => False

theorem roundtrip {c : Ctx Stmt} (hd : c.dm = .ilp32) {t : CType} {f : AllocId → AllocId} {n : Nat} {v w : Value}
    (hv : VR st f n v w) (he : Exact t v) :
    ∃ s bs, 0 < s ∧ sizeAlign c.dm c.tenv t = some (s, s) ∧ bs.length = s ∧
      ∀ m : Mem, encodeVal c t s v m = .ok (bs, m) ∧ decodeVal c t bs m = .ok (v, m) := by
  cases t with
  | int k =>
    cases v with
    | int k' x =>
      obtain rfl : k' = k := he
      have hr := hv.1
      refine ⟨DataModel.ilp32.sizeOf k', Mem.encodeInt (DataModel.ilp32.sizeOf k') x, sizeOf_pos k',
        by rw [hd]; rfl, by simp [Mem.encodeInt, Mem.leBytes_length], fun m => ⟨?_, ?_⟩⟩
      · show Except.ok (Mem.encodeInt _ (c.dm.convert k' x), m) = _
        rw [hd, DataModel.convert_of_inRange _ _ _ (width_pos k') hr]
      · have : Mem.decodeInt .ilp32 k' (Mem.encodeInt (DataModel.ilp32.sizeOf k') x) = .ok x := by
          by_cases hb : k' = .bool
          · subst hb
            have : x = 0 ∨ x = 1 := by
              have hr : 0 ≤ x ∧ x ≤ 1 := by
                simpa [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
                  DataModel.width] using hr
              omega
            rcases this with rfl | rfl <;> rfl
          · exact Mem.decodeInt_encodeInt _ _ _ hb (width_pos k') hr
        simp only [decodeVal, hd, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
          Except.pure, this]
        rfl
    | _ => exact he.elim
  | pointer q t =>
    cases v with
    | ptr p =>
      obtain ⟨-, -, hlt, -, -⟩ := hv
      refine ⟨4, Mem.encodePtr 4 p, by decide, by rw [hd]; rfl, by simp [Mem.encodePtr, Mem.leBytes_length],
        fun m => ⟨rfl, ?_⟩⟩
      simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, Fp.decodePtr_enc m (show 0 < 4 by decide) (q := p) (by simpa using hlt)]
      rfl
    | _ => exact he.elim
  | _ => cases v <;> exact he.elim

/-- The same for the counterpart in the lowered program. -/
theorem roundtrip' (hc : CtxR st used gs ctx ctx') {t : CType} {f : AllocId → AllocId} {n : Nat} {v w : Value}
    (hv : VR st f n v w) (he : Exact t v) {s : Nat} (hs : sizeAlign ctx.dm ctx.tenv t = some (s, s)) :
    ∃ cs, cs.length = s ∧ ∀ m : Mem, encodeVal ctx' (ty .ilp32 t) s w m = .ok (cs, m) ∧
      decodeVal ctx' (ty .ilp32 t) cs m = .ok (w, m) := by
  cases t with
  | int k =>
    cases v with
    | int k' x =>
      obtain rfl : k' = k := he
      have hsz : s = DataModel.ilp32.sizeOf k' := by
        simp only [sizeAlign, hc.dm, Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1.symm
      rw [ty_int]
      by_cases hk : wide .ilp32 k' = true
      · obtain ⟨⟨cs, rfl, hcs⟩, -⟩ := hv.wide hk
        rw [ite_eq_left hk]
        have h8 := hcs.length
        rw [width_wide hk] at hsz
        exact ⟨cs, h8.trans hsz.symm, fun m => ⟨by simp only [encodeVal, S, h8, hsz, ite_true]; rfl, rfl⟩⟩
      · obtain ⟨rfl, -⟩ := hv.slim (by simpa using hk)
        rw [ite_eq_right hk]
        obtain ⟨s', bs, -, h1, h2, h3⟩ := roundtrip (c := ctx') hc.tc.dm (t := .int k') hv rfl
        have : s' = s := by
          simp only [sizeAlign, hc.tc.dm, Option.some.injEq, Prod.mk.injEq] at h1; rw [hsz]; exact h1.1.symm
        subst this
        exact ⟨bs, h2, h3⟩
    | _ => exact he.elim
  | pointer q t =>
    cases v with
    | ptr p =>
      obtain ⟨p', rfl, hp⟩ := hv
      rw [ty_ptr]
      obtain ⟨s', bs, -, h1, h2, h3⟩ := roundtrip (st := st) (c := ctx') hc.tc.dm (t := .pointer q (ty .ilp32 t)) (f := f) (n := 0)
        (v := .ptr ⟨.empty, p'.addr⟩) (w := .ptr ⟨.empty, p'.addr⟩) ⟨_, rfl, by rw [hp.addr]; exact hp.lt, rfl, nofun⟩ trivial
      have : s' = s := by
        simp only [sizeAlign, hc.tc.dm, hc.dm, Option.some.injEq, Prod.mk.injEq] at h1 hs; exact h1.1.symm.trans hs.1
      subst this
      have hs4 : s' = 4 := by
        simp only [sizeAlign, hc.dm, Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1.symm
      subst hs4
      refine ⟨Mem.encodePtr 4 p', by simp [Mem.encodePtr, Mem.leBytes_length], fun m => ⟨rfl, ?_⟩⟩
      simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, Fp.decodePtr_enc m (show 0 < 4 by decide) (q := p') (by rw [hp.addr]; simpa using hp.lt)]
      rfl
    | _ => exact he.elim
  | _ => cases v <;> exact he.elim

/-- A value is stored in an object of the lowered program and can be read
from it. -/
theorem storeLoc (hc : CtxR st used gs ctx ctx') {fr : Nat} {xs : List (AllocId × Allocation)} {f : AllocId → AllocId}
    {m m' : Mem} {id : AllocId} {a : Allocation} (h : RX ⟨(id, a) :: xs, fr⟩ f m m') (hn : ∀ x ∈ xs, x.1 ≠ id)
    {t : CType} (ht : tyOk t = true) {f0 : AllocId → AllocId} {n0 : Nat} {v w : Value} (hv : VR st f0 n0 v w)
    (he : Exact t v) {s : Nat}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, s)) (hl : a.live = true) (hk : a.kind = .object)
    (hro : a.readOnly = false) (hsz : a.size = s) (hal : a.base % s = 0) (hlen : a.bytes.length = s) :
    ∃ cs m1', storeVal ctx' (ty .ilp32 t) ⟨.alloc id, a.base⟩ w m' = .ok ((), m1') ∧ Holds ctx' t w s cs ∧
      RX ⟨(id, { a with bytes := cs }) :: xs, fr⟩ f m m1' := by
  obtain ⟨cs, hcl, hed⟩ := roundtrip' hc hv he hs
  obtain ⟨⟨e, k1⟩, -⟩ := h.mr.loc (id, a) List.mem_cons_self
  have hst := store_in (o := 0) (al := s) (bs := cs) k1 hl hk hro (by simp only [hsz]; omega) (by simpa using hal)
  rw [writeAt_all (by simp only [hlen, hcl])] at hst
  have hs2 : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, s) := by
    rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
  exact ⟨cs, _, storeVal_bytes hs2 (hed m').1 hst, ⟨hcl, fun m2 => (hed m2).2⟩,
    h.setLoc (e := e) (a1 := { a with bytes := cs }) hn rfl rfl rfl (fun h => h) _ (.inl rfl)⟩

/-- The value is read. -/
theorem loadLoc (hc : CtxR st used gs ctx ctx') {X : Loc} {f : AllocId → AllocId} {m m' : Mem} (h : RX X f m m')
    {id : AllocId} {a : Allocation} (hx : (id, a) ∈ X.objs) {t : CType} (ht : tyOk t = true) {w : Value} {s : Nat}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, s)) (hl : a.live = true) (hk : a.kind = .object)
    (hsz : a.size = s) (hal : a.base % s = 0) (hh : Holds ctx' t w s a.bytes) :
    loadVal ctx' (ty .ilp32 t) ⟨.alloc id, a.base⟩ m' = .ok (w, m') := by
  obtain ⟨⟨e, k1⟩, -⟩ := h.mr.loc (id, a) hx
  have hld := load_in (o := 0) (n := s) (al := s) k1 hl hk (by simp only [hsz]; omega) (by simpa using hal)
  simp only [Nat.add_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hh.1)] at hld
  have hs2 : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, s) := by
    rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
  exact (loadVal_bytes hs2 hld).trans (hh.2 m')

end

end safecc.Front.Wide
