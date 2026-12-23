-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Rel
import safecc.Front.Wide.Ok
import safecc.Compiler.EraseRel

/-!
# The actions of the interpreter on related memories

Values of the core program and those of the lowered one (`VR`), the
contexts of the two (`CtxR`), and for each primitive action of the
interpreter: where it succeeds in the core program, the action on the
lowered types gives a related result, or stops at a limit.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

/-- A value of the core program and its counterpart: a 64-bit integer is a
pair of words with its representation, and a pointer has the same
address. -/
def VR : Value → Value → Prop
  | .int k x, w => DataModel.ilp32.inRange k x ∧ if wide .ilp32 k then HR (pr (rep x)) w else w = .int k x
  | .ptr p, w => p.addr < 4294967296 ∧ ∃ q, w = .ptr q ∧ q.addr = p.addr
  | .agg bs, w => ∃ cs, w = .agg cs ∧ BsR bs cs
  | .void, w => w = .void
  | .missing, w => w = .missing

/-- The kind of an expression is that of its value. -/
def KR (e : Expr) : Value → Prop
  | .int k _ => kindOf e = some k
  | .missing => True
  | _ => kindOf e = none

/-- Named objects at the same addresses. -/
def EnvR : Env → Env → Prop
  | [], [] => True
  | (x, p) :: env, (y, q) :: env' => x = y ∧ (q.addr = p.addr ∧ p.addr < 4294967296) ∧ EnvR env env'
  | _, _ => False

theorem EnvR.lookup {x : Ident} : ∀ {env env' : Env}, EnvR env env' →
    (env.lookup x = none ∧ env'.lookup x = none) ∨
      ∃ p q, env.lookup x = some p ∧ env'.lookup x = some q ∧ q.addr = p.addr ∧ p.addr < 4294967296
  | [], [], _ => .inl ⟨rfl, rfl⟩
  | (y, p) :: env, (z, q) :: env', h => by
    obtain ⟨rfl, h1, h2⟩ := h
    by_cases hx : x = y
    · subst hx
      exact .inr ⟨p, q, by simp, by simp, h1⟩
    · have : (x == y) = false := by simpa using hx
      simp only [List.lookup_cons, this]
      exact h2.lookup
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- A function of the core program that only has the place of one of the
lowering: no program calls it, since its type has the structure of the
lowering in it. -/
def Dummy (fd : FunDef) : Prop := fd.ret = S

/-- The context of the core program and that of the lowered one. `used` are
the names of the functions of `Core.funs` that the lowered program calls,
and `gs` the functions made for it. -/
structure CtxR (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt) : Prop where
  dm : ctx.dm = .ilp32
  tc : TC ctx'
  platform : ctx'.platform = ctx.platform
  mainName : ctx'.mainName = ctx.mainName
  globals : ctx'.globals = ctx.globals
  funPtrs : ctx'.funPtrs = ctx.funPtrs
  size : ∀ t, tyOk t = true → sizeAlign .ilp32 ctx'.tenv (ty .ilp32 t) = sizeAlign .ilp32 ctx.tenv t
  member : ∀ k tg f, tg ≠ tag → memberOffset? ctx'.tenv k tg f =
    (memberOffset? ctx.tenv k tg f).map fun r => (r.1, ty .ilp32 r.2)
  funcs : ∀ id fd, ctx.funcs.lookup id = some fd → Dummy fd ∨
    (okFn .ilp32 ctx.mainName fd = true ∧ ctx'.funcs.lookup id = some (fn .ilp32 fd) ∧
      (∀ g ∈ Fp.calleesS (fn .ilp32 fd).body, g ∈ used) ∧ ∀ g ∈ gensS .ilp32 fd.body, g ∈ gs)
  funcs' : ∀ id g, ctx'.funcs.lookup id = some g → ∃ fd, ctx.funcs.lookup id = some fd
  calls : ∀ g ∈ used, ∀ s, F g = some s → Calls ctx' g s
  gens : ∀ g ∈ gs, Linked ctx' (g.fn .ilp32) ∧ ∀ h ∈ Fp.calleesS (g.fn .ilp32).body, h ∈ used
  globalAddr : ∀ x p, ctx.globals.lookup x = some p → p.addr < 4294967296
  funAddr : ∀ x p, ctx.funPtrs.lookup x = some p → p.addr < 4294967296
  devices : ∀ a s, 0 < s → inDevice ctx.platform a s = true →
    a + s ≤ max 4096 ctx.platform.floor ∨ ctx.platform.limit (2 ^ 32) ≤ a

/-- The memories of the two programs between two steps. -/
structure R {ctx ctx' : Ctx Stmt} (X : Loc) (f : AllocId → AllocId) (m m' : Mem) : Prop where
  mr : MR X f m m'
  base : Fp.Base ctx' m'
  funs : ∀ id fd, ctx.funcs.lookup id = some fd → f id = id ∧ ∃ a n, m.allocs[id]? = some a ∧ a.kind = .function n
  live : ∀ (id : Nat) a n, m.allocs[id]? = some a → a.kind = .function n → a.live = true
  floor : m.floor = ctx.platform.floor
  limit : m.limit ≤ ctx.platform.limit (2 ^ 32)

/-- How the counterparts of allocations change: those there are stay. -/
structure Ext (f : AllocId → AllocId) (m : Mem) (f1 : AllocId → AllocId) (m1 : Mem) : Prop where
  grow : Grow m m1
  same : ∀ i : Nat, i < m.allocs.length → f1 i = f i

theorem Ext.refl (f : AllocId → AllocId) (m : Mem) : Ext f m f m := ⟨.refl m, fun _ _ => rfl⟩

theorem Ext.trans {f f1 f2 : AllocId → AllocId} {m m1 m2 : Mem} (h : Ext f m f1 m1) (h' : Ext f1 m1 f2 m2) :
    Ext f m f2 m2 :=
  ⟨h.grow.trans h'.grow, fun i hi => (h'.same i (Nat.lt_of_lt_of_le hi h.grow.len)).trans (h.same i hi)⟩

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') X

theorem R.dead {f : AllocId → AllocId} {m m' m'' : Mem} (h : RR f m m') (hd : Dead m' m'') : RR f m m'' :=
  { h with mr := h.mr.deadExt hd, base := hd.grow.base h.base }

/-- After an action that keeps the allocations of the core program. -/
theorem R.step {f f1 : AllocId → AllocId} {m m' m1 m1' : Mem} (h : RR f m m') (hr : MR X f1 m1 m1')
    (he : Ext f m f1 m1) (hg : Grow m' m1')
    (hl : ∀ (id : Nat) a n, m1.allocs[id]? = some a → a.kind = .function n → a.live = true)
    (hf : m1.floor = m.floor) : RR f1 m1 m1' where
  mr := hr
  base := hg.base h.base
  funs id fd hid := by
    obtain ⟨h1, a, n, h2, h3⟩ := h.funs id fd hid
    obtain ⟨b, h4, -, h5⟩ := he.grow.get id a h2
    exact ⟨(he.same id (List.getElem?_eq_some_iff.1 h2).1).trans h1, b, n, h4, h5.trans h3⟩
  live := hl
  floor := hf.trans h.floor
  limit := he.grow.limit ▸ h.limit

/-- The memory of the lowered program after steps that take the core
program from `m` to `m1`. -/
def PostM (X : Loc) (f : AllocId → AllocId) (m m1 : Mem) (m1' : Mem) : Prop := ∃ f1, R (ctx := ctx) (ctx' := ctx') X f1 m1 m1' ∧ Ext f m f1 m1

theorem PostM.refl {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') :
    PostM (ctx := ctx) (ctx' := ctx') X f m m m' := ⟨f, h, .refl f m⟩

theorem PostM.dead {f : AllocId → AllocId} {m m1 m1' m2' : Mem}
    (h : PostM (ctx := ctx) (ctx' := ctx') X f m m1 m1') (hd : Dead m1' m2') :
    PostM (ctx := ctx) (ctx' := ctx') X f m m1 m2' := by
  obtain ⟨f1, h1, h2⟩ := h
  exact ⟨f1, h1.dead hd, h2⟩

/-! ## Loads and stores -/

theorem decodePtr_addr (m : Mem) {bs : List MemByte} {vs : List UInt8} (h : Mem.byteValues bs = .ok vs) :
    ∃ p, m.decodePtr bs = .ok p ∧ p.addr = Mem.leValue vs := by
  have hi : ∀ v, (m.intToPtr v).addr = v := fun v => by
    unfold Mem.intToPtr; split
    · rename_i h; rw [h]; rfl
    · rfl
  unfold Mem.decodePtr
  simp only [bind, Except.bind, h, pure, Except.pure]
  split
  · split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, hi _⟩
  · exact ⟨_, rfl, hi _⟩

theorem decodePtr_ok {m : Mem} {bs : List MemByte} {p : Pointer} (h : m.decodePtr bs = .ok p) :
    ∃ vs, Mem.byteValues bs = .ok vs ∧ p.addr = Mem.leValue vs := by
  cases hv : Mem.byteValues bs with
  | error e => unfold Mem.decodePtr at h; simp only [bind, Except.bind, hv] at h; cases h
  | ok vs =>
    obtain ⟨q, h1, h2⟩ := decodePtr_addr m hv
    rw [h] at h1; cases h1
    exact ⟨vs, rfl, h2⟩

theorem ty_int (k : IntKind) : ty .ilp32 (.int k) = if wide .ilp32 k then S else .int k := by rw [ty]

theorem ty_comp (k : CompositeKind) (tg : String) : ty .ilp32 (.composite k tg) = .composite k tg := by
  simp [ty]

theorem width_wide {k : IntKind} (hk : wide .ilp32 k = true) : DataModel.ilp32.sizeOf k = 8 := by
  rcases wide_iff.1 hk with rfl | rfl <;> rfl

theorem decodeInt_ok {k : IntKind} {bs : List MemByte} {x : Int} (h : Mem.decodeInt DataModel.ilp32 k bs = .ok x) :
    ∃ vs, Mem.byteValues bs = .ok vs ∧ DataModel.ilp32.inRange k x ∧ (k ≠ .bool → x = DataModel.ilp32.convert k (Mem.leValue vs)) ∧
      ∀ cs, Mem.byteValues cs = .ok vs → Mem.decodeInt DataModel.ilp32 k cs = .ok x := by
  unfold Mem.decodeInt at h ⊢
  cases hv : Mem.byteValues bs with
  | error e => simp only [bind, Except.bind, hv] at h; cases h
  | ok vs =>
    simp only [bind, Except.bind, hv] at h
    refine ⟨vs, rfl, ?_, ?_, fun cs hc => by simp only [bind, Except.bind, hc]; exact h⟩
    · split at h
      · rename_i hk
        subst hk
        split at h
        · cases h
          simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
            DataModel.width, Bool.false_eq_true, ite_false]
          omega
        · cases h
      · cases h
        exact DataModel.convert_inRange _ _ _ (DataModel.ilp32_positiveWidths k (IntKind.mem_all k))
    · intro hk
      rw [ite_eq_right hk] at h
      cases h; rfl

/-- The value of an object of type `t` from related bytes. -/
theorem decode_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {s al : Nat}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, al)) {m m1 : Mem} {bs cs : List MemByte} (hb : BsR bs cs)
    (hl : bs.length = s) {v : Value} (h : decodeVal ctx t bs m = .ok (v, m1)) (m' : Mem) :
    m1 = m ∧ (∀ k, t = .int k → ∃ x, v = .int k x) ∧ ((∀ k, t ≠ .int k) → ∀ k x, v ≠ .int k x) ∧ v ≠ .missing ∧
      ∃ w, decodeVal ctx' (ty .ilp32 t) cs m' = .ok (w, m') ∧ VR v w := by
  have hd := hc.dm
  have hd' := hc.tc.dm
  cases t with
  | int k =>
    simp only [decodeVal, hd, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure] at h
    cases hx : Mem.decodeInt DataModel.ilp32 k bs with
    | error e => rw [hx] at h; cases h
    | ok x =>
      rw [hx] at h
      cases h
      obtain ⟨vs, h1, h2, h3, h4⟩ := decodeInt_ok hx
      have h1' := hb.values h1
      refine ⟨rfl, fun k' e => by cases e; exact ⟨x, rfl⟩, fun hn => absurd rfl (hn k), nofun, ?_⟩
      rw [ty_int]
      by_cases hk : wide .ilp32 k = true
      · rw [ite_eq_left hk]
        refine ⟨.agg cs, rfl, h2, ?_⟩
        rw [ite_eq_left hk]
        have hs8 : bs.length = 8 := by
          rw [hl]
          simp only [sizeAlign, hd, Option.some.injEq, Prod.mk.injEq] at hs
          exact hs.1.symm.trans (width_wide hk)
        have hlt := leValue_lt vs
        rw [byteValues_len h1, hs8] at hlt
        have hrep : rep x = Mem.leValue vs := by
          have hk' := wide_iff.1 hk
          rw [h3 (by rcases hk' with rfl | rfl <;> decide), rep_convert hk']
          exact rep_nat hlt
        show HR (pr (rep x)) _
        have hrl := rep_lt x
        refine ⟨cs, rfl, LL_iff.2 ⟨by omega, by omega, by rw [hb.length, hs8], vs, h1', ?_⟩⟩
        show Mem.leValue vs = rep x % 4294967296 + 4294967296 * (rep x / 4294967296)
        rw [hrep]; omega
      · rw [ite_eq_right hk]
        refine ⟨.int k x, ?_, h2, by rw [ite_eq_right hk]⟩
        simp only [decodeVal, hd', bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
          Except.pure, h4 cs h1']
        rfl
  | pointer q t =>
    simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure] at h
    cases hp : m.decodePtr bs with
    | error e => rw [hp] at h; cases h
    | ok p =>
      rw [hp] at h
      cases h
      obtain ⟨vs, h1, h2⟩ := decodePtr_ok hp
      obtain ⟨p', h3, h4⟩ := decodePtr_addr m' (hb.values h1)
      have hlt : p.addr < 4294967296 := by
        have := leValue_lt vs
        have hs4 : s = 4 := by
          simp only [sizeAlign, hd, Option.some.injEq, Prod.mk.injEq] at hs
          exact hs.1.symm
        rw [byteValues_len h1, hl, hs4] at this
        rw [h2]; exact this
      refine ⟨rfl, nofun, fun _ => nofun, nofun, .ptr p', ?_, hlt, p', rfl, h4.trans h2.symm⟩
      simp only [ty, decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, h3]
      rfl
  | composite k tg =>
    cases h
    exact ⟨rfl, nofun, fun _ => nofun, nofun, .agg cs, by rw [ty_comp]; rfl, cs, rfl, hb⟩
  | float k => simp [tyOk] at ht
  | void => cases h
  | array t n => cases h
  | function r ps v => cases h

/-- What a load gives: a value of the type. -/
theorem loadVal_src (hd : ctx.dm = .ilp32) {t : CType} (ht : tyOk t = true) {m m1 : Mem} (hwf : m.WF)
    {p : Pointer} {v : Value} (h : loadVal ctx t p m = .ok (v, m1)) :
    m1 = m ∧ (∀ k, t = .int k → ∃ x, v = .int k x) ∧ ((∀ k, t ≠ .int k) → ∀ k x, v ≠ .int k x) ∧ v ≠ .missing ∧
      ∃ s al bs, sizeAlign ctx.dm ctx.tenv t = some (s, al) ∧ m.loadBytes p s al = .ok bs ∧ bs.length = s ∧
        decodeVal ctx t bs m = .ok (v, m) := by
  cases hs : sizeAlign ctx.dm ctx.tenv t with
  | none =>
    unfold loadVal at h
    simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind] at h; cases h
  | some r =>
    obtain ⟨s, al⟩ := r
    cases hb : m.loadBytes p s al with
    | error e =>
      unfold loadVal at h
      simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get, liftUB, hb] at h
      cases h
    | ok bs =>
      rw [loadVal_bytes hs hb] at h
      have hl : bs.length = s := by
        have hb := hb
        unfold Mem.loadBytes at hb
        simp only [bind, Except.bind] at hb
        split at hb
        · cases hb
        rename_i x hx
        obtain ⟨a, ha, -, -, -, hb1, hb2, -, ho⟩ := Mem.check_some hx
        simp only [ha] at hb
        cases hb
        have := hwf a (List.mem_of_getElem? ha)
        simp; omega
      have key : m1 = m ∧ (∀ k, t = .int k → ∃ x, v = .int k x) ∧
          ((∀ k, t ≠ .int k) → ∀ k x, v ≠ .int k x) ∧ v ≠ .missing := by
        cases t with
        | int k =>
          simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.pure] at h
          cases hx : Mem.decodeInt ctx.dm k bs with
          | error e => rw [hx] at h; cases h
          | ok x =>
            rw [hx] at h; cases h
            exact ⟨rfl, fun k' e => by cases e; exact ⟨x, rfl⟩, fun hn => absurd rfl (hn k), nofun⟩
        | pointer q t =>
          simp only [decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.pure] at h
          cases hp : m.decodePtr bs with
          | error e => rw [hp] at h; cases h
          | ok p => rw [hp] at h; cases h; exact ⟨rfl, nofun, fun _ => nofun, nofun⟩
        | composite k tg => cases h; exact ⟨rfl, nofun, fun _ => nofun, nofun⟩
        | float k => simp [tyOk] at ht
        | void => cases h
        | array t n => cases h
        | function r ps v => cases h
      obtain ⟨rfl, k⟩ := key
      exact ⟨rfl, k.1, k.2.1, k.2.2, s, al, bs, rfl, hb, hl, h⟩

/-- A load (§6.3.2.1p2). -/
theorem loadVal_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : q.addr = p.addr) {v : Value}
    (h : loadVal ctx t p m = .ok (v, m1)) :
    m1 = m ∧ (∀ k, t = .int k → ∃ x, v = .int k x) ∧ ((∀ k, t ≠ .int k) → ∀ k x, v ≠ .int k x) ∧ v ≠ .missing ∧
      Does (loadVal ctx' (ty .ilp32 t) q) m' fun w m1' => m1' = m' ∧ VR v w := by
  cases hs : sizeAlign ctx.dm ctx.tenv t with
  | none =>
    unfold loadVal at h
    simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind] at h; cases h
  | some r =>
    obtain ⟨s, al⟩ := r
    cases hb : m.loadBytes p s al with
    | error e =>
      unfold loadVal at h
      simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get, liftUB, hb] at h
      cases h
    | ok bs =>
      rw [loadVal_bytes hs hb] at h
      obtain ⟨hl, hb'⟩ := hr.mr.loadBytes hq hb
      have hs' : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
        rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
      rcases hb' with ⟨cs, h1, h2⟩ | ⟨u, h1, h2⟩
      · obtain ⟨g1, g2, g3, g3', w, g4, g5⟩ := decode_rel hc ht hs h2 hl h m'
        exact ⟨g1, g2, g3, g3', .ok ((loadVal_bytes hs' h1).trans g4) ⟨rfl, g5⟩⟩
      · obtain ⟨g1, g2, g3, g3', -⟩ := decode_rel hc ht hs (.refl bs) hl h m'
        refine ⟨g1, g2, g3, g3', .lim (e := .ub u) ?_ h2⟩
        unfold loadVal
        simp only [sizeAlignOf, hs', bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
          MonadStateOf.get, StateT.get, liftUB, h1]
        rfl

/-- What a value needs to be stored in an object of type `t` by the
lowered program: a wide integer in a wide object, and another in another. -/
def Fit (t : CType) (v : Value) : Prop := ∀ k k' x, t = .int k → v = .int k' x → wide .ilp32 k = wide .ilp32 k'

theorem encodePtr_BsR : ∀ (s : Nat) (a : Nat) (p q : Provenance),
    BsR ((Mem.leBytes s a).map (MemByte.byte · p)) ((Mem.leBytes s a).map (MemByte.byte · q))
  | 0, _, _, _ => trivial
  | s + 1, a, p, q => ⟨⟨q, rfl⟩, encodePtr_BsR s (a / 256) p q⟩

theorem BsR_plain : ∀ {vs : List UInt8} {cs : List MemByte}, Mem.byteValues cs = .ok vs →
    BsR (vs.map (MemByte.byte · .empty)) cs
  | vs, [], h => by simp only [Mem.byteValues] at h; cases h; trivial
  | vs, .uninit :: _, h => by simp only [Mem.byteValues] at h; cases h
  | vs, .byte v p :: cs, h => by
    simp only [Mem.byteValues, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i ws hw
      cases h
      exact ⟨⟨p, rfl⟩, BsR_plain hw⟩

theorem leBytes_leValue : ∀ (vs : List UInt8), Mem.leBytes vs.length (Mem.leValue vs) = vs
  | [] => rfl
  | v :: vs => by
    have h1 := v.toNat_lt
    simp only [List.length_cons, Mem.leBytes, Mem.leValue]
    rw [show (v.toNat + 256 * Mem.leValue vs) % 256 = v.toNat by omega,
      show (v.toNat + 256 * Mem.leValue vs) / 256 = Mem.leValue vs by omega, leBytes_leValue vs]
    simp

/-- The bytes of related values are related. -/
theorem encode_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {s al : Nat}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, al)) {m m1 : Mem} {v w : Value} (hv : VR v w) (hf : Fit t v)
    {bs : List MemByte} (h : encodeVal ctx t s v m = .ok (bs, m1)) (m' : Mem) :
    m1 = m ∧ ∃ cs, encodeVal ctx' (ty .ilp32 t) s w m' = .ok (cs, m') ∧ BsR bs cs := by
  have hd := hc.dm
  have hd' := hc.tc.dm
  cases t with
  | int k =>
    cases v with
    | int k' x =>
      cases h
      refine ⟨rfl, ?_⟩
      have hkk := hf k k' x rfl rfl
      obtain ⟨hx, hw⟩ := hv
      rw [ty_int]
      by_cases hk : wide .ilp32 k = true
      · rw [ite_eq_left (hkk ▸ hk)] at hw
        obtain ⟨cs, rfl, hcs⟩ := hw
        obtain ⟨-, -, h8, vs, h1, h2⟩ := LL_iff.1 hcs
        have hs8 : s = 8 := by
          simp only [sizeAlign, hd, Option.some.injEq, Prod.mk.injEq] at hs
          exact hs.1.symm.trans (width_wide hk)
        rw [ite_eq_left hk]
        refine ⟨cs, by simp only [encodeVal, S, h8, hs8, ite_true]; rfl, ?_⟩
        rw [hs8, hd]
        have e : Mem.encodeInt 8 (DataModel.ilp32.convert k x) = vs.map (MemByte.byte · .empty) := by
          unfold Mem.encodeInt
          congr 1
          have h3 : ((DataModel.ilp32.convert k x) % (2 : Int) ^ (8 * 8)).toNat = rep x := by
            rw [← rep_convert (wide_iff.1 hk) x]; rfl
          rw [h3, show (8 : Nat) = vs.length by rw [byteValues_len h1, h8],
            show rep x = Mem.leValue vs by rw [h2]; have := rep_lt x; omega, leBytes_leValue]
        rw [e]; exact BsR_plain h1
      · rw [ite_eq_right (hkk ▸ hk)] at hw
        subst hw
        rw [ite_eq_right hk]
        refine ⟨_, rfl, ?_⟩
        rw [hd, hd']; exact .refl _
    | _ => cases h
  | pointer q t =>
    cases v with
    | ptr p =>
      cases h
      obtain ⟨-, p', rfl, hp⟩ := hv
      refine ⟨rfl, _, by rw [ty]; rfl, ?_⟩
      unfold Mem.encodePtr
      rw [hp]; exact encodePtr_BsR _ _ _ _
    | _ => cases h
  | composite k tg =>
    cases v with
    | agg as =>
      simp only [encodeVal] at h
      split at h
      · rename_i hl
        cases h
        obtain ⟨cs, rfl, hcs⟩ := hv
        refine ⟨rfl, cs, ?_, hcs⟩
        rw [ty_comp]
        simp only [encodeVal, hcs.length, hl, ite_true]; rfl
      · cases h
    | _ => cases h
  | float k => simp [tyOk] at ht
  | void => cases v <;> cases h
  | array t n => cases v <;> cases h
  | function r ps vv => cases v <;> cases h

/-- Bytes stored at the counterpart of a place. -/
theorem storeBytes_R {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer}
    (hq : q.addr = p.addr) {al : Nat} {bs cs : List MemByte} (hbs : BsR bs cs)
    (hb : m.storeBytes p bs al = .ok m1) : m1.WF ∧
    ((∃ m1', m'.storeBytes q cs al = .ok m1' ∧ PostM (ctx := ctx) (ctx' := ctx') X f m m1 m1') ∨
      ∃ u, m'.storeBytes q cs al = .error u ∧ Lim (.ub u)) := by
  obtain ⟨hg, hb'⟩ := hr.mr.storeBytes hq hbs hb
  refine ⟨safecc.Compiler.Erase.storeBytes_wf hr.mr.wf hb, ?_⟩
  have hl : m1.floor = m.floor ∧
      ∀ (id : Nat) a n, m1.allocs[id]? = some a → a.kind = .function n → a.live = true := by
    unfold Mem.storeBytes at hb
    simp only [bind, Except.bind] at hb
    split at hb
    · cases hb
    rename_i r _
    split at hb
    · cases hb
    rename_i a ha
    split at hb
    · cases hb
    cases hb
    refine ⟨rfl, fun id b n hb hk => ?_⟩
    by_cases hj : id = r.1
    · subst hj
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb; cases hb
      exact hr.live _ a n ha hk
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
      exact hr.live _ _ n hb hk
  rcases hb' with ⟨m1', h3, h4, h5⟩ | h
  · have hext : Ext f m f m1 := ⟨hg, fun _ _ => rfl⟩
    exact .inl ⟨m1', h3, f, hr.step h4 hext h5 hl.2 hl.1, hext⟩
  · exact .inr h

/-- A store (§6.5.16.1p2). -/
theorem storeVal_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : q.addr = p.addr) {v w : Value} (hv : VR v w)
    (hf : Fit t v) (h : storeVal ctx t p v m = .ok ((), m1)) :
    Does (storeVal ctx' (ty .ilp32 t) q w) m' (fun _ => PostM (ctx := ctx) (ctx' := ctx') X f m m1) ∧
      m1.WF := by
  rw [storeVal_eq] at h
  cases hs : sizeAlign ctx.dm ctx.tenv t with
  | none => simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind] at h; cases h
  | some r =>
    obtain ⟨s, al⟩ := r
    simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
    cases he : encodeVal ctx t s v m with
    | error e => rw [he] at h; cases h
    | ok r =>
      obtain ⟨bs, m2⟩ := r
      obtain ⟨rfl, cs, h1, h2⟩ := encode_rel hc ht hs hv hf he m'
      rw [he] at h
      simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h
      cases hb : m2.storeBytes p bs al with
      | error e => rw [hb] at h; cases h
      | ok m3 =>
        rw [hb] at h
        cases h
        have hs' : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
          rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
        obtain ⟨hwf, hb'⟩ := storeBytes_R hr hq h2 hb
        refine ⟨?_, hwf⟩
        rcases hb' with ⟨m1', h3, h4⟩ | ⟨u, h3, h4⟩
        · exact .ok (storeVal_bytes hs' h1 h3) h4
        · refine .lim (e := .ub u) ?_ h4
          rw [storeVal_eq]
          simp only [sizeAlignOf, hs', bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
            MonadStateOf.get, StateT.get, liftUB, h1, h3]
          rfl

/-! ## Actions that do not change the memory -/

/-- Whether a pointer may be compared (§6.2.4p2). -/
def alive (m : Mem) (r : Pointer) : Except UB Unit :=
  match r.prov with
  | .empty => .ok ()
  | .alloc id =>
    match m.allocs[id]? with
    | some a => if a.live then .ok () else .error .deadObject
    | none => .ok ()

theorem ptrEq_eq (m : Mem) (p q : Pointer) : m.ptrEq p q =
    (alive m p).bind fun _ => (alive m q).bind fun _ => .ok (p.addr == q.addr) := rfl

theorem alive_or (m : Mem) (r : Pointer) : alive m r = .ok () ∨ alive m r = .error .deadObject := by
  unfold alive
  split
  · exact .inl rfl
  · split
    · split
      · exact .inl rfl
      · exact .inr rfl
    · exact .inl rfl

theorem ptrEq_rel {m m' : Mem} {p p' q q' : Pointer} (h1 : p'.addr = p.addr) (h2 : q'.addr = q.addr) {b : Bool}
    (h : m.ptrEq p q = .ok b) : m'.ptrEq p' q' = .ok b ∨ ∃ u, m'.ptrEq p' q' = .error u ∧ Lim (.ub u) := by
  rw [ptrEq_eq] at h ⊢
  have hb : b = (p.addr == q.addr) := by
    rcases alive_or m p with e | e <;> rcases alive_or m q with e' | e' <;> rw [e] at h <;>
      simp only [Except.bind, e'] at h <;> cases h
    rfl
  rcases alive_or m' p' with e | e <;> rcases alive_or m' q' with e' | e' <;> rw [e] <;>
    simp only [Except.bind, e']
  · exact .inl (by rw [h1, h2, hb])
  · exact .inr ⟨_, rfl, trivial⟩
  · exact .inr ⟨_, rfl, trivial⟩
  · exact .inr ⟨_, rfl, trivial⟩

theorem objectOf_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {p q : Pointer} (hq : q.addr = p.addr)
    {i : AllocId} {a : Allocation} (ho : m.objectOf p = .ok (i, a)) (h1 : a.base ≤ p.addr)
    (h2 : p.addr ≤ a.base + a.size) :
    (∃ u, m'.objectOf q = .error u ∧ Lim (.ub u)) ∨ ∃ j b, m'.objectOf q = .ok (j, b) ∧
      ((b.base ≤ q.addr ∧ q.addr ≤ b.base + b.size) → j = f i ∧ AR a b) := by
  have ha : m.allocs[i]? = some a ∧ a.live = true := by
    unfold Mem.objectOf at ho
    split at ho
    · cases ho
    · split at ho
      · cases ho
      · split at ho
        · cases ho
        · split at ho
          · cases ho
          · cases ho; exact ⟨by assumption, by simp_all⟩
  unfold Mem.objectOf
  split
  · exact .inl ⟨_, rfl, trivial⟩
  · rename_i j _
    split
    · exact .inl ⟨_, rfl, trivial⟩
    · rename_i b hb
      split
      · exact .inl ⟨_, rfl, trivial⟩
      · split
        · exact .inl ⟨_, rfl, trivial⟩
        · rename_i hl _
          exact .inr ⟨j, b, rfl, fun hin =>
            h.same ha.1 ha.2 hb (by simpa using hl) (x := p.addr) h1 h2 (by omega) (by omega)⟩

theorem ptrAdd_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {p q r : Pointer} (hq : q.addr = p.addr)
    {n : Int} {s : Nat} (ho : m.ptrAdd p n s = .ok r) :
    (∃ r', m'.ptrAdd q n s = .ok r' ∧ r'.addr = r.addr) ∨ ∃ u, m'.ptrAdd q n s = .error u ∧ Lim (.ub u) := by
  unfold Mem.ptrAdd at ho ⊢
  simp only [bind, Except.bind] at ho ⊢
  cases hob : m.objectOf p with
  | error e => rw [hob] at ho; cases ho
  | ok x =>
    obtain ⟨i, a⟩ := x
    rw [hob] at ho
    simp only at ho
    split at ho
    · cases ho
    rename_i hin
    split at ho
    · cases ho
    rename_i hrin
    cases ho
    rcases objectOf_rel h hq hob (by omega) (by omega) with ⟨u, h1, h2⟩ | ⟨j, b, h1, h2⟩
    · rw [h1]; exact .inr ⟨u, rfl, h2⟩
    · rw [h1]
      simp only
      split
      · exact .inr ⟨_, rfl, trivial⟩
      · rename_i hin'
        obtain ⟨-, hab⟩ := h2 (by omega)
        rw [hq, hab.base, hab.size, ite_eq_right hrin]
        exact .inl ⟨_, rfl, rfl⟩

theorem objectOf_ok {m : Mem} {p : Pointer} {i : AllocId} {a : Allocation} (ho : m.objectOf p = .ok (i, a)) :
    p.prov = .alloc i ∧ m.allocs[i]? = some a := by
  unfold Mem.objectOf at ho
  split at ho
  · cases ho
  · split at ho
    · cases ho
    · split at ho
      · cases ho
      · split at ho
        · cases ho
        · cases ho; exact ⟨by assumption, by assumption⟩

theorem objectOf_lim (m : Mem) (q : Pointer) : (∃ r, m.objectOf q = .ok r) ∨
    ∃ u, m.objectOf q = .error u ∧ Lim (.ub u) := by
  unfold Mem.objectOf
  split
  · exact .inr ⟨_, rfl, trivial⟩
  · split
    · exact .inr ⟨_, rfl, trivial⟩
    · split
      · exact .inr ⟨_, rfl, trivial⟩
      · split
        · exact .inr ⟨_, rfl, trivial⟩
        · exact .inl ⟨_, rfl⟩

/-- `p - q` and the comparisons `<` and the like look at the addresses
only, once both pointers are into one object. -/
theorem ptrDiff_rel {m m' : Mem} {p p' q q' : Pointer} (h1 : p'.addr = p.addr) (h2 : q'.addr = q.addr) {s : Nat}
    {d : Int} (h : m.ptrDiff p q s = .ok d) :
    m'.ptrDiff p' q' s = .ok d ∨ ∃ u, m'.ptrDiff p' q' s = .error u ∧ Lim (.ub u) := by
  unfold Mem.ptrDiff at h ⊢
  simp only [bind, Except.bind] at h ⊢
  have h : (if s = 0 then (.error .subDifferentObjects : Except UB Int)
      else if ((p.addr : Int) - q.addr) % s ≠ 0 then .error .subDifferentObjects
      else .ok (((p.addr : Int) - q.addr) / s)) = .ok d := by
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    exact h
  rcases objectOf_lim m' p' with ⟨r, e⟩ | ⟨u, e, hu⟩
  · rcases objectOf_lim m' q' with ⟨r', e'⟩ | ⟨u, e', hu⟩
    · rw [e, e']
      simp only
      split
      · exact .inr ⟨_, rfl, trivial⟩
      · rw [h1, h2]; exact .inl h
    · rw [e, e']; exact .inr ⟨u, rfl, hu⟩
  · rw [e]; exact .inr ⟨u, rfl, hu⟩

theorem ptrRel_rel {m m' : Mem} {p p' q q' : Pointer} (h1 : p'.addr = p.addr) (h2 : q'.addr = q.addr)
    {r : Nat × Nat} (h : m.ptrRel p q = .ok r) :
    m'.ptrRel p' q' = .ok r ∨ ∃ u, m'.ptrRel p' q' = .error u ∧ Lim (.ub u) := by
  unfold Mem.ptrRel at h ⊢
  simp only [bind, Except.bind] at h ⊢
  have h : r = (p.addr, q.addr) := by
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases h; rfl
  rcases objectOf_lim m' p' with ⟨x, e⟩ | ⟨u, e, hu⟩
  · rcases objectOf_lim m' q' with ⟨x', e'⟩ | ⟨u, e', hu⟩
    · rw [e, e']
      simp only
      split
      · exact .inr ⟨_, rfl, trivial⟩
      · rw [h, ← h1, ← h2]; exact .inl rfl
    · rw [e, e']; exact .inr ⟨u, rfl, hu⟩
  · rw [e]; exact .inr ⟨u, rfl, hu⟩

end

end safecc.Front.Wide
