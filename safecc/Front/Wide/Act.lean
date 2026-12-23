-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Rel
import safecc.Front.Wide.Ok
import safecc.Compiler.EraseRel
import safecc.Safe.Room

/-!
# The actions of the interpreter on related memories

Values of the core program and those of the lowered one (`VR`), the
contexts of the two (`CtxR`), and for each primitive action of the
interpreter: where it succeeds in the core program, the action on the
lowered types gives a related result, or stops at a limit.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {st : Bool} {L : Prop}

/-- A value of the core program and its counterpart: a 64-bit integer is a
pair of words with its representation, a pointer has the same address and
the counterpart of its provenance (`PtrR`), and the value of a structure
or union, which consists of words, has related bytes. `f` gives the
counterparts of the `n` allocations there are. -/
def VR (st : Bool) (f : AllocId → AllocId) (n : Nat) : Value → Value → Prop
  | .int k x, w => DataModel.ilp32.inRange k x ∧ if wide .ilp32 k then HR (pr (rep x)) w else w = .int k x
  | .ptr p, w => ∃ q, w = .ptr q ∧ PtrR f n p q
  | .agg bs, w => ∃ cs, w = .agg cs ∧ BsR st f n bs cs ∧ (st = true → bs.length % 4 = 0)
  | .void, w => w = .void
  | .missing, w => w = .missing

/-- The kind of an expression is that of its value. -/
def KR (e : Expr) : Value → Prop
  | .int k _ => kindOf e = some k
  | .missing => True
  | _ => kindOf e = none

/-- More allocations, the counterparts of those there are being the same. -/
theorem VR.ext {f f1 : AllocId → AllocId} {n n1 : Nat} (hn : n ≤ n1) (hf : ∀ i, i < n → f1 i = f i) {v w : Value}
    (h : VR st f n v w) : VR st f1 n1 v w := by
  cases v with
  | int k x => exact h
  | ptr p => obtain ⟨q, rfl, h⟩ := h; exact ⟨q, rfl, h.ext hn hf⟩
  | agg bs => obtain ⟨cs, rfl, h, h4⟩ := h; exact ⟨cs, rfl, h.ext hn hf, h4⟩
  | void => exact h
  | missing => exact h

/-- Named objects and their counterparts. -/
def EnvR (f : AllocId → AllocId) (n : Nat) : Env → Env → Prop
  | [], [] => True
  | (x, p) :: env, (y, q) :: env' => x = y ∧ (p.prov ≠ .empty ∧ PtrR f n p q) ∧ EnvR f n env env'
  | _, _ => False

theorem EnvR.ext {f f1 : AllocId → AllocId} {n n1 : Nat} (hn : n ≤ n1) (hf : ∀ i, i < n → f1 i = f i) :
    ∀ {env env' : Env}, EnvR f n env env' → EnvR f1 n1 env env'
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, ⟨h.2.1.1, h.2.1.2.ext hn hf⟩, h.2.2.ext hn hf⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem EnvR.lookup {f : AllocId → AllocId} {n : Nat} {x : Ident} : ∀ {env env' : Env}, EnvR f n env env' →
    (env.lookup x = none ∧ env'.lookup x = none) ∨
      ∃ p q, env.lookup x = some p ∧ env'.lookup x = some q ∧ p.prov ≠ .empty ∧ PtrR f n p q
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
structure CtxR (st : Bool) (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt) : Prop where
  dm : ctx.dm = .ilp32
  tc : TC ctx'
  devs : ctx'.platform.devices = ctx.platform.devices
  accepts : ctx'.platform.accepts = ctx.platform.accepts
  input : ctx'.platform.input = ctx.platform.input
  frame : ctx'.platform.frame = ctx.platform.frame
  room : ctx.platform.frameRoom ≤ ctx'.platform.frameRoom
  mainName : ctx'.mainName = ctx.mainName
  globals : ctx'.globals = ctx.globals
  funPtrs : ctx'.funPtrs = ctx.funPtrs
  size : ∀ t, tyOk t = true → sizeAlign .ilp32 ctx'.tenv (ty .ilp32 t) = sizeAlign .ilp32 ctx.tenv t
  member : ∀ k tg f, tg ≠ tag → memberOffset? ctx'.tenv k tg f =
    (memberOffset? ctx.tenv k tg f).map fun r => (r.1, ty .ilp32 r.2)
  funcs : ∀ id fd, ctx.funcs.lookup id = some fd → Dummy fd ∨
    (okFn .ilp32 ctx.tenv st ctx.mainName fd = true ∧ ctx'.funcs.lookup id = some (fn .ilp32 fd) ∧
      (∀ g ∈ Fp.calleesS (fn .ilp32 fd).body, g ∈ used) ∧ ∀ g ∈ gensS .ilp32 fd.body, g ∈ gs)
  funcs' : ∀ id g, ctx'.funcs.lookup id = some g → ∃ fd, ctx.funcs.lookup id = some fd
  calls : ∀ g ∈ used, ∀ s, F g = some s → Calls ctx' g s
  gens : ∀ g ∈ gs, Linked ctx' (g.fn .ilp32) ∧ ∀ h ∈ Fp.calleesS (g.fn .ilp32).body, h ∈ used
  devices : ∀ a s, 0 < s → inDevice ctx.platform a s = true →
    a + s ≤ max 4096 ctx'.platform.floor ∨ ctx'.platform.limit (2 ^ 32) ≤ a

/-- The memories of the two programs between two steps. -/
structure R {st : Bool} {ctx ctx' : Ctx Stmt} (X : Loc) (f : AllocId → AllocId) (m m' : Mem) : Prop where
  mr : MR st X f m m'
  base : Fp.Base ctx' m'
  funs : ∀ id fd, ctx.funcs.lookup id = some fd → f id = id ∧ ∃ a n, m.allocs[id]? = some a ∧ a.kind = .function n
  live : ∀ (id : Nat) a n, m.allocs[id]? = some a → a.kind = .function n → a.live = true
  globs : ∀ x p, ctx.globals.lookup x = some p → p.prov ≠ .empty ∧ PtrR f m.allocs.length p p
  fptrs : ∀ x p, ctx.funPtrs.lookup x = some p → PtrR f m.allocs.length p p
  floor : m.floor = ctx.platform.floor
  floor' : m'.floor = ctx'.platform.floor
  limit : m.limit = ctx'.platform.limit (2 ^ 32)
  frames : m.frames ≤ ctx.platform.frameRoom
  place : m'.place = ctx'.platform.place

/-- The room that is set aside for the functions of the lowering. The
memory of the core program ends `n.1` bytes above that of the lowered one,
and it has `n.2` bytes less for frames; and with that much room, a call of
one of the functions does not run out of memory. -/
def SetAside (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt) : Prop :=
  ∃ (top : Nat) (n : Nat × Nat), (∃ code, ctx'.platform.place = .stack top code) ∧ top ≤ ctx'.platform.limit (2 ^ 32) ∧
    max 4096 ctx'.platform.floor + n.1 ≤ ctx.platform.floor ∧ ctx.platform.floor ≤ top / 16 * 16 ∧
    ctx.platform.frameRoom + n.2 ≤ ctx'.platform.frameRoom ∧
    ∀ g, ((g ∈ used ∧ (F g).isSome = true) ∨ g ∈ gs.map Gen.name) → ∀ p, ctx'.funPtrs.lookup g = some p → ∀ m,
      safecc.Safe.Room top ctx'.platform.frameRoom m n → ∀ f fty vs, callFun ctx' f fty (.ptr p) vs m ≠ .error .outOfMemory

/-- How the counterparts of allocations change: those there are stay. -/
structure Ext (f : AllocId → AllocId) (m : Mem) (f1 : AllocId → AllocId) (m1 : Mem) : Prop where
  grow : Grow m m1
  same : ∀ i : Nat, i < m.allocs.length → f1 i = f i

theorem Ext.refl (f : AllocId → AllocId) (m : Mem) : Ext f m f m := ⟨.refl m, fun _ _ => rfl⟩

theorem Ext.trans {f f1 f2 : AllocId → AllocId} {m m1 m2 : Mem} (h : Ext f m f1 m1) (h' : Ext f1 m1 f2 m2) :
    Ext f m f2 m2 :=
  ⟨h.grow.trans h'.grow, fun i hi => (h'.same i (Nat.lt_of_lt_of_le hi h.grow.len)).trans (h.same i hi)⟩

theorem VR.at {f f1 : AllocId → AllocId} {m m1 : Mem} (h : Ext f m f1 m1) {v w : Value}
    (hv : VR st f m.allocs.length v w) : VR st f1 m1.allocs.length v w := hv.ext h.grow.len h.same

theorem EnvR.at {f f1 : AllocId → AllocId} {m m1 : Mem} (h : Ext f m f1 m1) {env env' : Env}
    (hv : EnvR f m.allocs.length env env') : EnvR f1 m1.allocs.length env env' := hv.ext h.grow.len h.same

theorem PtrR.at {f f1 : AllocId → AllocId} {m m1 : Mem} (h : Ext f m f1 m1) {p q : Pointer}
    (hv : PtrR f m.allocs.length p q) : PtrR f1 m1.allocs.length p q := hv.ext h.grow.len h.same

/-- Whether a computation may run out of memory (`L`), or there is room for
the functions of the lowering: then the lowered program must have no
objects of its own yet. -/
class Spare (L : Prop) (X : Loc) (used : List Ident) (gs : List Gen) (ctx ctx' : Ctx Stmt) : Prop where
  or : L ∨ X = {} ∧ SetAside used gs ctx ctx'

instance {X : Loc} {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} : Spare True X used gs ctx ctx' :=
  ⟨.inl trivial⟩

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc}

local notation "RR" => R (st := st) (ctx := ctx) (ctx' := ctx') X

/-- With room set aside, a call of a function of the lowering does not run
out of memory. -/
theorem R.fine [hL : Spare L X used gs ctx ctx'] {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') {g : Ident}
    (hg : (g ∈ used ∧ (F g).isSome = true) ∨ g ∈ gs.map Gen.name) {p : Pointer} (hp : ctx'.funPtrs.lookup g = some p) (fty : CType)
    (vs : List Value) : L ∨ ∀ k, callFun ctx' k fty (.ptr p) vs m' ≠ .error .outOfMemory := by
  rcases hL.or with hL | ⟨rfl, top, n, h1, h2, h3, h4, h5, h6⟩
  · exact .inl hL
  refine .inr fun k => h6 g hg p hp m' ⟨by rw [h.place]; exact h1, ?_, ?_, ?_⟩ k fty vs
  · rw [h.mr.limit, h.limit]; exact h2
  · rw [h.floor', h.mr.sp rfl]
    refine Nat.le_trans h3 ?_
    unfold Placement.sp
    refine (foldl_min (fun s => s.live) _ _ _).2 ⟨h4, fun s hs hl => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ha
    have := (h.mr.fit0 (List.getElem?_eq_getElem hi) (by rw [e]; exact hl)).1
    rw [h.floor, e] at this
    exact Nat.le_trans (Nat.le_max_right _ _) this
  · have h7 := h.mr.frames
    have h8 := h.frames
    simp only [Nat.add_zero] at h7
    omega

theorem R.dead {f : AllocId → AllocId} {m m' m'' : Mem} (h : RR f m m') (hd : Dead m' m'') : RR f m m'' :=
  { h with mr := h.mr.deadExt hd, base := hd.grow.base h.base, floor' := hd.grow.floor.trans h.floor', place := hd.grow.place.trans h.place }

/-- After an action that keeps the allocations of the core program. -/
theorem R.step {f f1 : AllocId → AllocId} {m m' m1 m1' : Mem} (h : RR f m m') (hr : MR st X f1 m1 m1')
    (he : Ext f m f1 m1) (hg : Grow m' m1')
    (hl : ∀ (id : Nat) a n, m1.allocs[id]? = some a → a.kind = .function n → a.live = true)
    (hfr : m1.frames = m.frames) : RR f1 m1 m1' where
  mr := hr
  base := hg.base h.base
  funs id fd hid := by
    obtain ⟨h1, a, n, h2, h3⟩ := h.funs id fd hid
    obtain ⟨b, h4, -, h5⟩ := he.grow.get id a h2
    exact ⟨(he.same id (List.getElem?_eq_some_iff.1 h2).1).trans h1, b, n, h4, h5.trans h3⟩
  live := hl
  globs x p hx := ⟨(h.globs x p hx).1, (h.globs x p hx).2.at he⟩
  fptrs x p hx := (h.fptrs x p hx).at he
  floor := he.grow.floor.trans h.floor
  floor' := hg.floor.trans h.floor'
  limit := he.grow.limit ▸ h.limit
  frames := hfr ▸ h.frames
  place := hg.place.trans h.place

/-- The memory of the lowered program after steps that take the core
program from `m` to `m1`. -/
def PostM (X : Loc) (f : AllocId → AllocId) (m m1 : Mem) (m1' : Mem) : Prop := ∃ f1, R (st := st) (ctx := ctx) (ctx' := ctx') X f1 m1 m1' ∧ Ext f m f1 m1

theorem PostM.refl {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') :
    PostM (st := st) (ctx := ctx) (ctx' := ctx') X f m m m' := ⟨f, h, .refl f m⟩

theorem PostM.dead {f : AllocId → AllocId} {m m1 m1' m2' : Mem}
    (h : PostM (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 m1') (hd : Dead m1' m2') :
    PostM (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 m2' := by
  obtain ⟨f1, h1, h2⟩ := h
  exact ⟨f1, h1.dead hd, h2⟩

/-- The same, with what is known of the counterparts then. -/
def PostQ (X : Loc) (f : AllocId → AllocId) (m m1 : Mem) (Q : (AllocId → AllocId) → Prop) (m1' : Mem) : Prop :=
  ∃ f1, Q f1 ∧ R (st := st) (ctx := ctx) (ctx' := ctx') X f1 m1 m1' ∧ Ext f m f1 m1

/-- The same, with the value that the steps give. -/
def PostV (X : Loc) (f : AllocId → AllocId) (m m1 : Mem) (v w : Value) (m1' : Mem) : Prop :=
  PostQ (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 (fun f1 => VR st f1 m1.allocs.length v w) m1'

/-- The same, with the place that they give. -/
def PostP (X : Loc) (f : AllocId → AllocId) (m m1 : Mem) (p q : Pointer) (m1' : Mem) : Prop :=
  PostQ (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 (fun f1 => PtrR f1 m1.allocs.length p q) m1'

theorem PostQ.trans {f f1 : AllocId → AllocId} {m m1 m2 m2' : Mem} {Q : (AllocId → AllocId) → Prop}
    (h : Ext f m f1 m1) (h' : PostQ (st := st) (ctx := ctx) (ctx' := ctx') X f1 m1 m2 Q m2') :
    PostQ (st := st) (ctx := ctx) (ctx' := ctx') X f m m2 Q m2' := by
  obtain ⟨f2, hq, h1, h2⟩ := h'
  exact ⟨f2, hq, h1, h.trans h2⟩

theorem PostQ.pm {f : AllocId → AllocId} {m m1 m1' : Mem} {Q : (AllocId → AllocId) → Prop}
    (h : PostQ (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 Q m1') : PostM (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 m1' := by
  obtain ⟨f1, -, h1, h2⟩ := h
  exact ⟨f1, h1, h2⟩

/-- An integer that fits a register, as the value. -/
theorem PostM.int {f : AllocId → AllocId} {m m1 m1' : Mem} {v : Value}
    (h : PostM (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 m1') (hv : ∀ f n, VR st f n v v) :
    PostV (st := st) (ctx := ctx) (ctx' := ctx') X f m m1 v v m1' := by
  obtain ⟨f1, h1, h2⟩ := h
  exact ⟨f1, hv _ _, h1, h2⟩

/-! ## Loads and stores -/

/-- The object that an address belongs to when a pointer is made of it
(`Mem.recoverProvenance`). -/
theorem recover_some {m : Mem} {v : Nat} {i : AllocId} (h : m.recoverProvenance v = .alloc i) :
    ∃ a, m.allocs[i]? = some a ∧ a.exposed = true ∧ a.live = true ∧ a.kind = .object ∧ a.base ≤ v ∧
      v ≤ a.base + a.size := by
  unfold Mem.recoverProvenance at h
  split at h
  · rename_i a j hf
    cases h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    rw [List.mem_zipIdx_iff_getElem?] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    exact ⟨a, h1, h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
  · cases h

theorem recover_eq {m : Mem} (hs : m.Sep) {v : Nat} {i : AllocId} {a : Allocation} (ha : m.allocs[i]? = some a)
    (h1 : a.exposed = true) (h2 : a.live = true) (h3 : a.kind = .object) (h4 : a.base ≤ v)
    (h5 : v ≤ a.base + a.size) : m.recoverProvenance v = .alloc i := by
  cases hr : m.recoverProvenance v with
  | empty =>
    unfold Mem.recoverProvenance at hr
    split at hr
    · cases hr
    · rename_i hf
      have := List.find?_eq_none.1 hf (a, i) (List.mem_zipIdx_iff_getElem?.2 ha)
      simp [h1, h2, h3, h4, h5] at this
  | alloc j =>
    obtain ⟨b, hb, -, k2, -, k4, k5⟩ := recover_some hr
    by_cases hij : j = i
    · rw [hij]
    · rcases hs j i b a hij hb ha k2 h2 with h | h <;> omega

theorem intToPtr_addr (m : Mem) (v : Nat) : (m.intToPtr v).addr = v := by
  unfold Mem.intToPtr; split
  · rename_i h; rw [h]; rfl
  · rfl

/-- A pointer made of an integer (§6.3.2.3p5). -/
theorem intToPtr_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {v : Nat} (hv : v < 4294967296) :
    PtrR f m.allocs.length (m.intToPtr v) (m'.intToPtr v) := by
  refine ⟨by rw [intToPtr_addr]; exact hv, by rw [intToPtr_addr, intToPtr_addr], fun i hi => ?_⟩
  unfold Mem.intToPtr at hi ⊢
  split at hi
  · cases hi
  · rename_i h0
    rw [ite_eq_right h0]
    obtain ⟨a, ha, h1, h2, h3, h4, h5⟩ := recover_some hi
    obtain ⟨b, hb, hab⟩ := h.get i a ha
    exact ⟨(List.getElem?_eq_some_iff.1 ha).1, recover_eq h.sep hb (hab.exp h1) (hab.live.trans h2) (hab.kind.trans h3)
      (by rw [hab.base]; exact h4) (by rw [hab.base, hab.size]; exact h5)⟩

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

/-- The counterpart of a provenance. -/
def mapP (f : AllocId → AllocId) : Provenance → Provenance
  | .empty => .empty
  | .alloc i => .alloc (f i)

/-- A pointer read from memory (§6.2.6.1p4). -/
theorem decodePtr_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {bs cs : List MemByte}
    (hb : BsR st f m.allocs.length bs cs) (h4 : bs.length = 4) {p : Pointer} (hp : m.decodePtr bs = .ok p) :
    ∃ q, m'.decodePtr cs = .ok q ∧ PtrR f m.allocs.length p q := by
  obtain ⟨vs, h1, h2⟩ := decodePtr_ok hp
  obtain ⟨q, h3, h5⟩ := decodePtr_addr m' (hb.values h1)
  have hlt : p.addr < 4294967296 := by
    have := leValue_lt vs
    rw [byteValues_len h1, h4] at this
    rw [h2]; exact this
  refine ⟨q, h3, hlt, h5.trans h2.symm, fun i hi => ?_⟩
  have hv := (byteValues_iff bs vs).1 h1
  have hv' := (byteValues_iff cs vs).1 (hb.values h1)
  have hc4 : cs.length = 4 := hb.len.trans h4
  match bs, cs, h4, hc4 with
  | [b0, b1, b2, b3], [c0, c1, c2, c3], _, _ =>
    obtain ⟨v0, p0, rfl, -⟩ := hv.2 0 b0 rfl
    obtain ⟨v1, p1, rfl, -⟩ := hv.2 1 b1 rfl
    obtain ⟨v2, p2, rfl, -⟩ := hv.2 2 b2 rfl
    obtain ⟨v3, p3, rfl, -⟩ := hv.2 3 b3 rfl
    have hdec : ∀ (m : Mem) (p0 p1 p2 p3 : Provenance),
        Mem.byteValues [MemByte.byte v0 p0, .byte v1 p1, .byte v2 p2, .byte v3 p3] = .ok vs →
        m.decodePtr [.byte v0 p0, .byte v1 p1, .byte v2 p2, .byte v3 p3] =
          if p1 = p0 ∧ p2 = p0 ∧ p3 = p0 then .ok ⟨p0, Mem.leValue vs⟩ else .ok (m.intToPtr (Mem.leValue vs)) := by
      intro m p0 p1 p2 p3 h
      unfold Mem.decodePtr
      simp only [bind, Except.bind, h, pure, Except.pure, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq]
    have hmode : st = true ∨ ∃ hst : st = false, True := by cases st <;> simp
    rcases hmode with hst | ⟨hst, -⟩
    rotate_left
    · -- without exposed objects
      have hrec : ∀ v, (m.intToPtr v).prov = .empty := fun v => by
        unfold Mem.intToPtr
        split
        · rfl
        · cases hr : m.recoverProvenance v with
          | empty => rfl
          | alloc j =>
            obtain ⟨a, ha, h1, -⟩ := recover_some hr
            rw [h.unexp hst a (List.mem_of_getElem? ha)] at h1; cases h1
      rw [hdec m _ _ _ _ h1] at hp
      split at hp
      · rename_i hu
        obtain ⟨rfl, rfl, rfl⟩ := hu
        cases hp
        simp only at hi
        subst hi
        have e : ∀ {v c}, YO f m.allocs.length (some (MemByte.byte v (.alloc i))) (some c) →
          i < m.allocs.length ∧ c = .byte v (.alloc (f i)) := fun h => ⟨h.1, by cases h.2; rfl⟩
        obtain ⟨hlt, rfl⟩ := e (hb.byte 0)
        obtain ⟨-, rfl⟩ := e (hb.byte 1)
        obtain ⟨-, rfl⟩ := e (hb.byte 2)
        obtain ⟨-, rfl⟩ := e (hb.byte 3)
        rw [hdec m' _ _ _ _ (hb.values h1), ite_eq_left ⟨rfl, rfl, rfl⟩] at h3
        cases h3
        exact ⟨hlt, rfl⟩
      · cases hp; rw [hrec] at hi; cases hi
    rcases hb.word hst 0 with hw | hw
    · -- no provenance
      have e : ∀ {v p}, (∀ (w : UInt8) i, some (MemByte.byte v p) ≠ some (.byte w (.alloc i))) → p = .empty :=
        fun {v p} h => by cases p with
          | empty => rfl
          | alloc i => exact absurd rfl (h v i)
      obtain rfl := e (hw 0 rfl)
      obtain rfl := e (hw 1 rfl)
      obtain rfl := e (hw 2 rfl)
      obtain rfl := e (hw 3 rfl)
      rw [hdec m _ _ _ _ h1, ite_eq_left ⟨rfl, rfl, rfl⟩] at hp
      cases hp; cases hi
    · have e : ∀ {v p c}, XO f m.allocs.length (some (MemByte.byte v p)) (some c) →
          c = .byte v (mapP f p) ∧ ∀ i, p = .alloc i → i < m.allocs.length := fun {v p c} h => by
        cases p with
        | empty => cases h; exact ⟨rfl, nofun⟩
        | alloc i => obtain ⟨h1, h2⟩ := h; cases h2; exact ⟨rfl, fun j hj => by cases hj; exact h1⟩
      obtain ⟨rfl, k0⟩ := e (hw 0 rfl)
      obtain ⟨rfl, k1⟩ := e (hw 1 rfl)
      obtain ⟨rfl, k2⟩ := e (hw 2 rfl)
      obtain ⟨rfl, k3⟩ := e (hw 3 rfl)
      have hinj : ∀ {p q : Provenance}, (∀ i, p = .alloc i → i < m.allocs.length) →
          (∀ i, q = .alloc i → i < m.allocs.length) → (mapP f p = mapP f q ↔ p = q) := fun {p q} hp hq => by
        cases p with
        | empty => cases q with
          | empty => simp
          | alloc j => simp [mapP]
        | alloc i => cases q with
          | empty => simp [mapP]
          | alloc j =>
            simp only [mapP, Provenance.alloc.injEq]
            exact ⟨h.inj i j (hp i rfl) (hq j rfl), fun e => by rw [e]⟩
      rw [hdec m _ _ _ _ h1] at hp
      rw [hdec m' _ _ _ _ (hb.values h1)] at h3
      have hu' : (mapP f p1 = mapP f p0 ∧ mapP f p2 = mapP f p0 ∧ mapP f p3 = mapP f p0) ↔
          (p1 = p0 ∧ p2 = p0 ∧ p3 = p0) := and_congr (hinj k1 k0) (and_congr (hinj k2 k0) (hinj k3 k0))
      split at hp
      · rename_i hu
        rw [ite_eq_left (hu'.2 hu)] at h3
        cases h3; cases hp
        simp only at hi
        exact ⟨k0 i hi, by simp only [hi, mapP]⟩
      · rename_i hu
        rw [ite_eq_right (fun h => hu (hu'.1 h))] at h3
        cases h3; cases hp
        exact (intToPtr_rel h (by rw [← h2]; exact hlt)).prov i hi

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
theorem decode_rel (hc : CtxR st used gs ctx ctx') {t : CType} (ht : tyOk t = true)
    (hvo : copyOk .ilp32 ctx.tenv st t = true) {s al : Nat}
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, al)) {f : AllocId → AllocId} {m m1 m' : Mem} (hr : MR st X f m m')
    {bs cs : List MemByte} (hvs : ∀ vs, Mem.byteValues bs = .ok vs → Mem.byteValues cs = .ok vs)
    (hb : (st = true → al ≠ 0 ∧ al % 4 = 0) → BsR st f m.allocs.length bs cs) (hlc : cs.length = bs.length)
    (hl : bs.length = s) {v : Value} (h : decodeVal ctx t bs m = .ok (v, m1)) :
    ∃ w, decodeVal ctx' (ty .ilp32 t) cs m' = .ok (w, m') ∧ VR st f m.allocs.length v w := by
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
      have h1' := hvs vs h1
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
        refine ⟨cs, rfl, LL_iff.2 ⟨by omega, by omega, by rw [hlc, hs8], vs, h1', ?_⟩⟩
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
      have hs4 : s = 4 ∧ al = 4 := by
        simp only [sizeAlign, hd, Option.some.injEq, Prod.mk.injEq] at hs
        exact ⟨hs.1.symm, hs.2.symm⟩
      obtain ⟨p', h3, h4⟩ := decodePtr_rel hr (hb fun _ => by omega) (by omega) hp
      refine ⟨.ptr p', ?_, p', rfl, h4⟩
      simp only [ty, decodeVal, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, h3]
      rfl
  | composite k tg =>
    cases h
    have hvo : st = true → (s % 4 = 0 ∧ al % 4 = 0) ∧ al ≠ 0 := fun hst => by
      simpa only [copyOk, hst, Bool.not_true, Bool.false_or, valOk, ← hd, hs, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne] using hvo
    exact ⟨.agg cs, by rw [ty_comp]; rfl, cs, rfl, hb fun hst => ⟨(hvo hst).2, (hvo hst).1.2⟩,
      fun hst => by rw [hl]; exact (hvo hst).1.1⟩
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
theorem loadVal_rel (hc : CtxR st used gs ctx ctx') {t : CType} (ht : tyOk t = true)
    (hvo : copyOk .ilp32 ctx.tenv st t = true) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : PtrR f m.allocs.length p q) {v : Value}
    (h : loadVal ctx t p m = .ok (v, m1)) :
    m1 = m ∧ (∀ k, t = .int k → ∃ x, v = .int k x) ∧ ((∀ k, t ≠ .int k) → ∀ k x, v ≠ .int k x) ∧ v ≠ .missing ∧
      Does L (loadVal ctx' (ty .ilp32 t) q) m' fun w m1' => m1' = m' ∧ VR st f m.allocs.length v w := by
  obtain ⟨g1, g2, g3, g3', s, al, bs, hs, hb, -, hd⟩ := loadVal_src hc.dm ht hr.mr.wf h
  obtain ⟨hl, cs, h1, h2, h3⟩ := hr.mr.loadBytes hq hb
  have hs' : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
    rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
  have hlc : cs.length = bs.length := by
    have := h1
    unfold Mem.loadBytes at this
    simp only [bind, Except.bind] at this
    split at this
    · cases this
    rename_i x hx
    obtain ⟨a, ha, -, -, -, hb1, hb2, -, ho⟩ := Mem.check_some hx
    obtain ⟨j, o⟩ := x
    simp only [ha] at this
    cases this
    have hsl : a.bytes.length = a.size := by
      obtain ⟨i, o', a0, hc0, ha0, -⟩ : ∃ i o' a0, m.check p s al = .ok (i, o') ∧ m.allocs[i]? = some a0 ∧ True := by
        unfold Mem.loadBytes at hb
        simp only [bind, Except.bind] at hb
        split at hb
        · cases hb
        rename_i y hy
        obtain ⟨a0, ha0, -⟩ := Mem.check_some hy
        exact ⟨y.1, y.2, a0, hy, ha0, trivial⟩
      have := hr.mr.check hq hc0
      rw [hx] at this
      cases this
      obtain ⟨b, hb', hab⟩ := hr.mr.get i a0 ha0
      rw [ha] at hb'; cases hb'
      rw [hab.bytes.len, hab.size]
      exact hr.mr.wf a0 (List.mem_of_getElem? ha0)
    simp at hl ⊢; simp at ho; omega
  obtain ⟨w, g4, g5⟩ := decode_rel hc ht hvo hs hr.mr h2 h3 hlc hl hd
  exact ⟨g1, g2, g3, g3', .ok ((loadVal_bytes hs' h1).trans g4) ⟨rfl, g5⟩⟩

/-- What a value needs to be stored in an object of type `t` by the
lowered program: a wide integer in a wide object, and another in another. -/
def Fit (t : CType) (v : Value) : Prop := ∀ k k' x, t = .int k → v = .int k' x → wide .ilp32 k = wide .ilp32 k'

theorem encodePtr_BsR {f : AllocId → AllocId} {n : Nat} {p q : Pointer} (h : PtrR f n p q) (s : Nat) :
    BsR st f n (Mem.encodePtr s p) (Mem.encodePtr s q) := by
  have hg : ∀ (r : Pointer) (j : Nat), (Mem.encodePtr s r)[j]? =
      ((Mem.leBytes s r.addr)[j]?).map (MemByte.byte · r.prov) := fun r j => by simp [Mem.encodePtr]
  refine ⟨by simp [Mem.encodePtr, Mem.leBytes_length], fun j => ?_, fun _ w => ?_⟩
  · rw [hg, hg, h.addr]
    cases hj : (Mem.leBytes s p.addr)[j]? with
    | none => trivial
    | some v =>
      simp only [Option.map_some]
      cases hp : p.prov with
      | empty => exact ⟨_, rfl⟩
      | alloc i => obtain ⟨h1, h2⟩ := h.prov i hp; exact ⟨h1, by rw [h2]⟩
  · cases hp : p.prov with
    | empty =>
      refine .inl fun j _ v i => ?_
      rw [hg, hp]
      cases (Mem.leBytes s p.addr)[j]? <;> simp
    | alloc i =>
      obtain ⟨h1, h2⟩ := h.prov i hp
      refine .inr fun j _ => ?_
      rw [hg, hg, h.addr, hp, h2]
      cases (Mem.leBytes s p.addr)[j]? with
      | none => trivial
      | some v => exact ⟨h1, rfl⟩

/-- The bytes of a wide integer have no provenance in the core program. -/
theorem BsR_plain {f : AllocId → AllocId} {n : Nat} {vs : List UInt8} {cs : List MemByte}
    (h : Mem.byteValues cs = .ok vs) : BsR st f n (vs.map (MemByte.byte · .empty)) cs := by
  obtain ⟨h1, h2⟩ := (byteValues_iff cs vs).1 h
  refine ⟨by simp [h1], fun j => ?_, fun _ w => .inl fun j _ v i => ?_⟩
  · rw [List.getElem?_map]
    cases hj : cs[j]? with
    | none =>
      have : vs[j]? = none := by rw [List.getElem?_eq_none_iff] at hj ⊢; omega
      rw [this]; trivial
    | some c =>
      obtain ⟨v, p, rfl, h3⟩ := h2 j c hj
      rw [h3]; exact ⟨p, rfl⟩
  · rw [List.getElem?_map]
    cases vs[j]? <;> simp

theorem Plain.refl_int (s : Nat) (x : Int) : Plain (Mem.encodeInt s x) (Mem.encodeInt s x) := by
  refine ⟨rfl, fun j b hb => .inr ?_⟩
  have hb' := hb
  simp only [Mem.encodeInt, List.getElem?_map] at hb'
  obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hb'
  exact ⟨v, rfl, hb⟩

theorem leBytes_leValue : ∀ (vs : List UInt8), Mem.leBytes vs.length (Mem.leValue vs) = vs
  | [] => rfl
  | v :: vs => by
    have h1 := v.toNat_lt
    simp only [List.length_cons, Mem.leBytes, Mem.leValue]
    rw [show (v.toNat + 256 * Mem.leValue vs) % 256 = v.toNat by omega,
      show (v.toNat + 256 * Mem.leValue vs) / 256 = Mem.leValue vs by omega, leBytes_leValue vs]
    simp

/-- The bytes of related values are related. -/
theorem encode_rel (hc : CtxR st used gs ctx ctx') {t : CType} (ht : tyOk t = true) {s al : Nat}
    (hvo : copyOk .ilp32 ctx.tenv st t = true)
    (hs : sizeAlign ctx.dm ctx.tenv t = some (s, al)) {f : AllocId → AllocId} {n : Nat} {m m1 : Mem} {v w : Value}
    (hv : VR st f n v w) (hf : Fit t v)
    {bs : List MemByte} (h : encodeVal ctx t s v m = .ok (bs, m1)) (m' : Mem) :
    m1 = m ∧ ∃ cs, encodeVal ctx' (ty .ilp32 t) s w m' = .ok (cs, m') ∧ BsR st f n bs cs ∧
      (st = true → (al ≠ 0 ∧ al % 4 = 0 ∧ bs.length % 4 = 0) ∨ Plain bs cs) := by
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
        have hal8 : al = 8 := by
          simp only [sizeAlign, hd, Option.some.injEq, Prod.mk.injEq] at hs
          exact hs.2.symm.trans (width_wide hk)
        refine ⟨cs, by simp only [encodeVal, S, h8, hs8, ite_true]; rfl, ?_, fun _ => .inl ⟨by omega, by omega, ?_⟩⟩
        rotate_left
        · simp [Mem.encodeInt, Mem.leBytes_length, hs8]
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
        have hp := Plain.refl_int s (DataModel.ilp32.convert k x)
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [hd, hd']; exact hp.bsR
        · rw [hd, hd']; exact fun _ => .inr hp
    | _ => cases h
  | pointer q t =>
    cases v with
    | ptr p =>
      cases h
      obtain ⟨p', rfl, hp⟩ := hv
      have hs4 : s = 4 ∧ al = 4 := by
        simp only [sizeAlign, hd, Option.some.injEq, Prod.mk.injEq] at hs
        exact ⟨hs.1.symm, hs.2.symm⟩
      refine ⟨rfl, _, by rw [ty]; rfl, encodePtr_BsR hp s, fun _ => .inl ⟨by omega, by omega, ?_⟩⟩
      simp [Mem.encodePtr, Mem.leBytes_length, hs4.1]
    | _ => cases h
  | composite k tg =>
    cases v with
    | agg as =>
      simp only [encodeVal] at h
      split at h
      · rename_i hl
        cases h
        obtain ⟨cs, rfl, hcs, h4⟩ := hv
        have hvo : st = true → (s % 4 = 0 ∧ al % 4 = 0) ∧ al ≠ 0 := fun hst => by
          simpa only [copyOk, hst, Bool.not_true, Bool.false_or, valOk, ← hd, hs, Bool.and_eq_true, beq_iff_eq,
            bne_iff_ne] using hvo
        refine ⟨rfl, cs, ?_, hcs, fun hst => .inl ⟨(hvo hst).2, (hvo hst).1.2, h4 hst⟩⟩
        rw [ty_comp]
        simp only [encodeVal, hcs.len, hl, ite_true]; rfl
      · cases h
    | _ => cases h
  | float k => simp [tyOk] at ht
  | void => cases v <;> cases h
  | array t n => cases v <;> cases h
  | function r ps vv => cases v <;> cases h

/-- Bytes stored at the counterpart of a place. -/
theorem storeBytes_R {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {al : Nat} {bs cs : List MemByte} (hbs : BsR st f m.allocs.length bs cs)
    (hw : st = true → (al ≠ 0 ∧ al % 4 = 0 ∧ bs.length % 4 = 0) ∨ Plain bs cs)
    (hb : m.storeBytes p bs al = .ok m1) : m1.WF ∧
    ∃ m1', m'.storeBytes q cs al = .ok m1' ∧ RR f m1 m1' ∧ Ext f m f m1 := by
  obtain ⟨hg, m1', h3, h4, h5⟩ := hr.mr.storeBytes hq hbs hw hb
  refine ⟨safecc.Compiler.Erase.storeBytes_wf hr.mr.wf hb, ?_⟩
  have hl : m1.frames = m.frames ∧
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
  have hext : Ext f m f m1 := ⟨hg, fun _ _ => rfl⟩
  exact ⟨m1', h3, hr.step h4 hext h5 hl.2 hl.1, hext⟩

/-- A store (§6.5.16.1p2). -/
theorem storeVal_rel (hc : CtxR st used gs ctx ctx') {t : CType} (ht : tyOk t = true)
    (hvo : copyOk .ilp32 ctx.tenv st t = true) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : PtrR f m.allocs.length p q) {v w : Value}
    (hv : VR st f m.allocs.length v w) (hf : Fit t v) (h : storeVal ctx t p v m = .ok ((), m1)) :
    Does L (storeVal ctx' (ty .ilp32 t) q w) m' (fun _ m1' => RR f m1 m1' ∧ Ext f m f m1) ∧ m1.WF := by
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
      obtain ⟨rfl, cs, h1, h2, h2'⟩ := encode_rel hc ht hvo hs hv hf he m'
      rw [he] at h
      simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h
      cases hb : m2.storeBytes p bs al with
      | error e => rw [hb] at h; cases h
      | ok m3 =>
        rw [hb] at h
        cases h
        have hs' : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
          rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
        obtain ⟨hwf, m1', h3, h4⟩ := storeBytes_R hr hq h2 h2' hb
        exact ⟨.ok (storeVal_bytes hs' h1 h3) h4, hwf⟩

/-! ## Actions that do not change the memory -/

theorem objectOf_ok {m : Mem} {p : Pointer} {i : AllocId} {a : Allocation} (ho : m.objectOf p = .ok (i, a)) :
    p.prov = .alloc i ∧ m.allocs[i]? = some a ∧ a.live = true ∧ a.kind = .object := by
  unfold Mem.objectOf at ho
  split at ho
  · cases ho
  · split at ho
    · cases ho
    · split at ho
      · cases ho
      · split at ho
        · cases ho
        · cases ho; exact ⟨by assumption, by assumption, by simp_all, by simp_all⟩

theorem objectOf_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {i : AllocId} {a : Allocation} (ho : m.objectOf p = .ok (i, a)) :
    i < m.allocs.length ∧ ∃ b, m'.objectOf q = .ok (f i, b) ∧ AR st f m.allocs.length a b := by
  obtain ⟨h1, h2, h3, h4⟩ := objectOf_ok ho
  obtain ⟨b, hb, hab⟩ := h.get i a h2
  refine ⟨(hq.prov i h1).1, b, ?_, hab⟩
  unfold Mem.objectOf
  rw [(hq.prov i h1).2]
  simp only [hb]
  rw [ite_eq_right (by simp [hab.live, h3]), ite_eq_right (by simp [hab.kind, h4])]

theorem ptrAdd_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {p q r : Pointer}
    (hq : PtrR f m.allocs.length p q) {n : Int} {s : Nat} (ho : m.ptrAdd p n s = .ok r) :
    ∃ r', m'.ptrAdd q n s = .ok r' ∧ PtrR f m.allocs.length r r' := by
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
    obtain ⟨-, b, h1, hab⟩ := objectOf_rel h hq hob
    obtain ⟨-, h2, h3, -⟩ := objectOf_ok hob
    have hfit := h.fit0 h2 h3
    have := h.lim32
    rw [h1]
    simp only
    rw [hq.addr, hab.base, hab.size, ite_eq_right hin, ite_eq_right hrin]
    exact ⟨_, rfl, by show Int.toNat _ < _; omega, rfl, hq.prov⟩

/-- `p - q` and the comparisons `<` and the like look at the addresses
only, once both pointers are into one object. -/
theorem ptrDiff_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {p p' q q' : Pointer}
    (h1 : PtrR f m.allocs.length p p') (h2 : PtrR f m.allocs.length q q') {s : Nat}
    {d : Int} (hd : m.ptrDiff p q s = .ok d) : m'.ptrDiff p' q' s = .ok d := by
  unfold Mem.ptrDiff at hd ⊢
  simp only [bind, Except.bind] at hd ⊢
  cases ho : m.objectOf p with
  | error e => rw [ho] at hd; cases hd
  | ok x =>
    cases ho' : m.objectOf q with
    | error e => rw [ho, ho'] at hd; cases hd
    | ok y =>
      rw [ho, ho'] at hd
      obtain ⟨g1, b, g2, -⟩ := objectOf_rel h h1 ho
      obtain ⟨g3, c, g4, -⟩ := objectOf_rel h h2 ho'
      rw [g2, g4]
      simp only at hd ⊢
      split at hd
      · cases hd
      rename_i hij
      rw [ite_eq_right (fun hne => hij fun e => hne (by rw [e])), h1.addr, h2.addr]
      exact hd

theorem ptrRel_rel {f : AllocId → AllocId} {m m' : Mem} (h : MR st X f m m') {p p' q q' : Pointer}
    (h1 : PtrR f m.allocs.length p p') (h2 : PtrR f m.allocs.length q q')
    {r : Nat × Nat} (hd : m.ptrRel p q = .ok r) : m'.ptrRel p' q' = .ok r := by
  unfold Mem.ptrRel at hd ⊢
  simp only [bind, Except.bind] at hd ⊢
  cases ho : m.objectOf p with
  | error e => rw [ho] at hd; cases hd
  | ok x =>
    cases ho' : m.objectOf q with
    | error e => rw [ho, ho'] at hd; cases hd
    | ok y =>
      rw [ho, ho'] at hd
      obtain ⟨g1, b, g2, -⟩ := objectOf_rel h h1 ho
      obtain ⟨g3, c, g4, -⟩ := objectOf_rel h h2 ho'
      rw [g2, g4]
      simp only at hd ⊢
      split at hd
      · cases hd
      rename_i hij
      rw [ite_eq_right (fun hne => hij fun e => hne (by rw [e])), h1.addr, h2.addr]
      exact hd

/-- Pointers that compare do so by their addresses (§6.5.9p6). -/
theorem ptrEq_ok {m : Mem} {p q : Pointer} {b : Bool} (h : m.ptrEq p q = .ok b) : b = (p.addr == q.addr) := by
  unfold Mem.ptrEq at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  split at h
  · cases h
  cases h; rfl

end

end safecc.Front.Wide
