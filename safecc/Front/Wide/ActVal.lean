-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Act

/-!
# Conversions and operators on related values

The actions on values that the lowering leaves as they are: those on
integers that fit a register and on pointers.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') X
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') X

/-- A value that the lowering leaves as it is, up to the provenance of a
pointer: not a wide integer. -/
def Slim (v : Value) : Prop := ∀ k x, v = .int k x → wide .ilp32 k = false

theorem VR.slim {k : IntKind} {x : Int} {w : Value} (h : VR (.int k x) w) (hk : wide .ilp32 k = false) :
    w = .int k x ∧ DataModel.ilp32.inRange k x := by
  obtain ⟨h1, h2⟩ := h
  rw [hk] at h2
  exact ⟨h2, h1⟩

theorem VR.wide {k : IntKind} {x : Int} {w : Value} (h : VR (.int k x) w) (hk : wide .ilp32 k = true) :
    HR (pr (rep x)) w ∧ DataModel.ilp32.inRange k x := by
  obtain ⟨h1, h2⟩ := h
  rw [hk] at h2
  exact ⟨h2, h1⟩

theorem VR.int {k : IntKind} {x : Int} (hk : Wide.wide .ilp32 k = false) (h : DataModel.ilp32.inRange k x) :
    VR (.int k x) (.int k x) := ⟨h, by rw [hk]; rfl⟩

theorem VR.ofWide {k : IntKind} {x : Int} {w : Value} (hk : Wide.wide .ilp32 k = true)
    (h : DataModel.ilp32.inRange k x) (hw : HR (pr (rep x)) w) : VR (.int k x) w := ⟨h, by rw [hk]; exact hw⟩

/-! ## Exposing an object -/

theorem expose_get (m : Mem) (ids : List AllocId) (i : Nat) : ∃ e : Allocation → Bool,
    (m.expose ids).allocs[i]? = (m.allocs[i]?).map fun a => { a with exposed := e a } := by
  refine ⟨fun a => if ids.contains i then true else a.exposed, ?_⟩
  simp only [Mem.expose, List.getElem?_map, List.getElem?_zipIdx]
  cases m.allocs[i]? with
  | none => rfl
  | some a => simp only [Option.map_some, Option.some.injEq]; split <;> simp_all

theorem expose_len (m : Mem) (ids : List AllocId) : (m.expose ids).allocs.length = m.allocs.length := by
  simp [Mem.expose]

theorem expose_grow (m : Mem) (ids : List AllocId) : Grow m (m.expose ids) :=
  ⟨fun i a ha => by
    obtain ⟨e, he⟩ := expose_get m ids i
    exact ⟨{ a with exposed := e a }, by rw [he, ha]; rfl, rfl, rfl⟩, rfl⟩

theorem expose_inv {m : Mem} {ids : List AllocId} {i : Nat} {a : Allocation}
    (h : (m.expose ids).allocs[i]? = some a) : ∃ b e, m.allocs[i]? = some b ∧ a = { b with exposed := e } := by
  obtain ⟨e, he⟩ := expose_get m ids i
  rw [he] at h
  obtain ⟨b, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨b, _, h1, rfl⟩

/-- Exposing objects changes nothing that is related. -/
theorem MR.expose {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') (ids ids' : List AllocId) :
    MR X f (m.expose ids) (m'.expose ids') :=
  { h with
    get := fun i a ha => by
      obtain ⟨b, e, hb, rfl⟩ := expose_inv ha
      obtain ⟨c, hc, hr⟩ := h.get i b hb
      obtain ⟨e', he'⟩ := expose_get m' ids' (f i)
      exact ⟨{ c with exposed := e' c }, by rw [he', hc]; rfl, { hr with }⟩
    inj := by simpa only [expose_len] using h.inj
    dead := fun j b hb hl => by
      obtain ⟨c, e, hc, rfl⟩ := expose_inv hb
      rw [expose_len]
      exact h.dead j c hc hl
    wf := fun a ha => by
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ha
      obtain ⟨b, e', hb, rfl⟩ := expose_inv (show (m.expose ids).allocs[i]? = some a by
        rw [List.getElem?_eq_getElem hi, e])
      exact h.wf b (List.mem_of_getElem? hb)
    loc := fun x hx => by
      obtain ⟨⟨e, h1⟩, h2⟩ := h.loc x hx
      obtain ⟨e', he'⟩ := expose_get m' ids' x.1
      exact ⟨⟨_, by rw [he', h1]; rfl⟩, by simpa only [expose_len] using h2⟩
    sep := fun i j a b hij ha hb hla hlb => by
      obtain ⟨c, e, hc, rfl⟩ := expose_inv ha
      obtain ⟨d, e', hd, rfl⟩ := expose_inv hb
      exact h.sep i j c d hij hc hd hla hlb
    fit := fun i a ha hl => by
      obtain ⟨c, e, hc, rfl⟩ := expose_inv ha
      exact h.fit i c hc hl }

theorem exposeAddr_eq (p : Pointer) (m : Mem) : ∃ ids, exposeAddr p m = .ok (p.addr, m.expose ids) := by
  unfold exposeAddr Mem.ptrToInt
  cases hp : p.prov with
  | empty =>
    refine ⟨[], ?_⟩
    have : m.expose [] = m := by
      unfold Mem.expose
      have : (m.allocs.zipIdx.map fun (a, i) => if ([] : List AllocId).contains i then { a with exposed := true } else a) =
          m.allocs := by
        apply List.ext_getElem?
        intro i
        simp only [List.getElem?_map, List.getElem?_zipIdx]
        cases m.allocs[i]? <;> simp
      rw [this]
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, 
      set, StateT.set, MonadStateOf.set, StateT.pure, this]
  | alloc id =>
    refine ⟨[id], ?_⟩
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, 
      set, StateT.set, MonadStateOf.set, StateT.pure]

theorem exposeAddr_rel {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') {p q : Pointer} (hq : q.addr = p.addr)
    {a : Nat} {m1 : Mem} (he : exposeAddr p m = .ok (a, m1)) :
    a = p.addr ∧ ∃ m1', exposeAddr q m' = .ok (p.addr, m1') ∧ PM f m m1 m1' := by
  obtain ⟨ids, e1⟩ := exposeAddr_eq p m
  obtain ⟨ids', e2⟩ := exposeAddr_eq q m'
  rw [e1] at he; cases he
  have hext : Ext f m f (m.expose ids) := ⟨expose_grow m ids, fun _ _ => rfl⟩
  refine ⟨rfl, _, by rw [e2, hq], f, h.step (h.mr.expose ids ids') hext (expose_grow m' ids') ?_ rfl, hext⟩
  intro id a n ha hk
  obtain ⟨b, e, hb, rfl⟩ := expose_inv ha
  exact h.live id b n hb hk

/-! ## Truth and conversions -/

/-- Whether a value compares unequal to 0 (§6.8.4.1p2). -/
theorem truth_rel {v w : Value} (hv : VR v w) (hs : Slim v) {m m1 : Mem} {b : Bool}
    (h : truth v m = .ok (b, m1)) (m' : Mem) :
    m1 = m ∧ Does (truth w) m' fun b' m1' => b' = b ∧ m1' = m' := by
  cases v with
  | int k x =>
    obtain ⟨rfl, -⟩ := hv.slim (hs k x rfl)
    cases h
    exact ⟨rfl, .ok rfl ⟨rfl, rfl⟩⟩
  | ptr p =>
    obtain ⟨-, q, rfl, hq⟩ := hv
    simp only [truth, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h
    cases he : m.ptrEq p .null with
    | error e => rw [he] at h; cases h
    | ok r =>
      rw [he] at h; cases h
      refine ⟨rfl, ?_⟩
      rcases ptrEq_rel (m' := m') hq (q' := .null) rfl he with e | ⟨u, e, hu⟩
      · refine .ok (a := !r) (m' := m') ?_ ⟨rfl, rfl⟩
        simp only [truth, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, e]
        rfl
      · refine .lim (e := .ub u) ?_ hu
        simp only [truth, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, e]
        rfl
  | agg bs => cases h
  | void => cases h
  | missing => cases h

theorem intToPtr_addr (m : Mem) (v : Nat) : (m.intToPtr v).addr = v := by
  unfold Mem.intToPtr; split
  · rename_i h; rw [h]; rfl
  · rfl

theorem conv_range (k : IntKind) (x : Int) : DataModel.ilp32.inRange k (DataModel.ilp32.convert k x) :=
  DataModel.convert_inRange _ _ _ (DataModel.ilp32_positiveWidths k (IntKind.mem_all k))

theorem convUlong (x : Int) : DataModel.ilp32.convert .ulong x = x % 4294967296 := by
  have : DataModel.ilp32.width .ulong = 32 := rfl
  simp [DataModel.convert, DataModel.isSigned, this]

theorem ty_ptr (q : Quals) (t : CType) : ty .ilp32 (.pointer q t) = .pointer q (ty .ilp32 t) := by rw [ty]

/-- A conversion that the lowering leaves as it is (§6.3.1.2, §6.3.1.3,
§6.3.2.2, §6.3.2.3). -/
theorem castVal_rel (hc : CtxR used gs ctx ctx') {d : CType} (hd : tyOk d = true)
    (hdw : ∀ k, d = .int k → wide .ilp32 k = false) {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m')
    {v w : Value} (hv : VR v w) (hs : d ≠ .void → Slim v) {r : Value} (h : castVal ctx d v m = .ok (r, m1)) :
    Does (castVal ctx' (ty .ilp32 d) w) m' fun r' m1' => VR r r' ∧ PM f m m1 m1' := by
  cases d with
  | void =>
    have : castVal ctx .void v m = .ok (.void, m) := by cases v <;> rfl
    rw [this] at h; cases h
    refine .ok (a := .void) (m' := m') ?_ ⟨show VR .void .void from rfl, .refl hr⟩
    rw [show ty .ilp32 .void = .void by simp [ty]]
    cases w <;> rfl
  | int k =>
    have hk := hdw k rfl
    have hs := hs nofun
    rw [ty_int, hk]
    simp only [Bool.false_eq_true, ite_false]
    cases v with
    | int k' x =>
      obtain ⟨rfl, -⟩ := hv.slim (hs k' x rfl)
      have : castVal ctx (.int k) (.int k' x) m = .ok (.int k (ctx.dm.convert k x), m) := by cases k <;> rfl
      rw [this] at h; cases h
      refine .ok (a := .int k (ctx'.dm.convert k x)) (m' := m') (by cases k <;> rfl) ⟨?_, .refl hr⟩
      rw [hc.dm, hc.tc.dm]
      exact .int hk (conv_range k x)
    | ptr p =>
      obtain ⟨hlt, q, rfl, hq⟩ := hv
      by_cases hb : k = .bool
      · subst hb
        have e : ∀ (c : Ctx Stmt) (p : Pointer), castVal c (.int .bool) (.ptr p) =
            (truth (.ptr p) >>= fun b => pure (.int .bool (if b then 1 else 0)) : Act Value) := fun _ _ => rfl
        rw [e] at h
        simp only [bind, StateT.bind, Except.bind] at h
        cases ht : truth (.ptr p) m with
        | error e => rw [ht] at h; cases h
        | ok x =>
          obtain ⟨b, m2⟩ := x
          rw [ht] at h; cases h
          obtain ⟨rfl, h2⟩ := truth_rel (v := .ptr p) (w := .ptr q) ⟨hlt, q, rfl, hq⟩ nofun ht m'
          rw [e]
          refine h2.bind ?_
          rintro b _ ⟨rfl, rfl⟩
          refine Does.pure ⟨.int rfl ?_, .refl hr⟩
          cases b
          · exact (by decide : DataModel.ilp32.inRange .bool 0)
          · exact (by decide : DataModel.ilp32.inRange .bool 1)
      · have e : ∀ (c : Ctx Stmt) (p : Pointer) (m : Mem), castVal c (.int k) (.ptr p) m =
            (do let a ← exposeAddr p
                if decide (c.dm.inRange k a) then return .int k a else throw (.ub .ptrToIntRange) : Act Value) m :=
          fun _ _ _ => by cases k <;> first | rfl | exact absurd rfl hb
        rw [e] at h
        simp only [bind, StateT.bind, Except.bind] at h
        cases he : exposeAddr p m with
        | error e => rw [he] at h; cases h
        | ok x =>
          obtain ⟨a, m2⟩ := x
          obtain ⟨rfl, m2', h1, h2⟩ := exposeAddr_rel hr hq he
          rw [he] at h
          simp only at h
          split at h
          · rename_i hin
            cases h
            refine .ok (a := .int k p.addr) (m' := m2') ?_ ⟨.int hk ?_, h2⟩
            · rw [e]
              simp only [bind, StateT.bind, Except.bind, h1]
              rw [hc.tc.dm, ← hc.dm, ite_eq_left hin]; rfl
            · rw [← hc.dm]; exact of_decide_eq_true hin
          · cases h
    | agg bs => cases k <;> cases h
    | void => cases k <;> cases h
    | missing => cases k <;> cases h
  | pointer q t =>
    have hs := hs nofun
    have ht : tyOk t = true := by simpa [tyOk] using hd
    rw [ty_ptr]
    cases v with
    | int k' x =>
      obtain ⟨rfl, -⟩ := hv.slim (hs k' x rfl)
      cases h
      refine .ok (a := .ptr (m'.intToPtr (ctx'.dm.convert .ulong x).toNat)) (m' := m') rfl ⟨⟨?_, _, rfl, ?_⟩, .refl hr⟩
      · rw [intToPtr_addr, hc.dm, convUlong]; omega
      · rw [intToPtr_addr, intToPtr_addr, hc.dm, hc.tc.dm]
    | ptr p =>
      obtain ⟨hlt, p', rfl, hp⟩ := hv
      have e : ∀ (c : Ctx Stmt) (t : CType) (p : Pointer) (m : Mem), castVal c (.pointer q t) (.ptr p) m =
          (match sizeAlign c.dm c.tenv t with
          | some (_, al) =>
            if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw (.ub .misaligned) else return .ptr p
          | none => return .ptr p : Act Value) m := fun _ _ _ _ => rfl
      rw [e] at h
      have hsz : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = sizeAlign ctx.dm ctx.tenv t := by
        rw [hc.tc.dm, hc.size t ht, hc.dm]
      have hr' : VR (.ptr p) (.ptr p') ∧ PM f m m m' := ⟨⟨hlt, p', rfl, hp⟩, .refl hr⟩
      cases hz : sizeAlign ctx.dm ctx.tenv t with
      | none =>
        rw [hz] at h; cases h
        exact .ok (a := .ptr p') (m' := m') (by rw [e, hsz, hz]; rfl) hr'
      | some x =>
        obtain ⟨z, al⟩ := x
        rw [hz] at h
        simp only at h
        split at h
        · cases h
        rename_i hal
        cases h
        refine .ok (a := .ptr p') (m' := m') ?_ hr'
        rw [e, hsz, hz]
        simp only
        rw [ite_eq_right]
        · rfl
        · rintro ⟨h1, h2, h3⟩
          rw [hp] at h3
          refine hal ⟨?_, h2, h3⟩
          have : p ≠ .null := by rintro rfl; exact h3 (Nat.zero_mod _)
          simpa using this
    | agg bs => cases h
    | void => cases h
    | missing => cases h
  | array t n => cases v <;> cases h
  | function r ps vv => cases v <;> cases h
  | composite k tg => cases v <;> cases h
  | float k => simp [tyOk] at hd

/-! ## Names, members, constants -/

theorem lookupVar_rel (hc : CtxR used gs ctx ctx') {env env' : Env} (he : EnvR env env') {x : Ident} {m m1 : Mem}
    {p : Pointer} (h : lookupVar ctx env x m = .ok (p, m1)) (m' : Mem) :
    m1 = m ∧ ∃ q, lookupVar ctx' env' x m' = .ok (q, m') ∧ q.addr = p.addr ∧ p.addr < 4294967296 := by
  rcases he.lookup (x := x) with ⟨e1, e2⟩ | ⟨p', q, e1, e2, e3, e4⟩
  · unfold lookupVar at h ⊢
    rw [e1] at h
    rw [e2, hc.globals]
    simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h ⊢
    cases hg : ctx.globals.lookup x with
    | none => rw [hg] at h; cases h
    | some p' => rw [hg] at h; cases h; exact ⟨rfl, _, rfl, rfl, hc.globalAddr x _ hg⟩
  · unfold lookupVar at h ⊢
    rw [e1] at h
    rw [e2]
    cases h
    exact ⟨rfl, q, rfl, e3, e4⟩

theorem memberPtr_rel (hc : CtxR used gs ctx ctx') {k : CompositeKind} {tg fd : String} (ht : tg ≠ tag)
    {p q r : Pointer} (hq : q.addr = p.addr) {m m1 : Mem} (h : memberPtr ctx p k tg fd m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ ∃ r', memberPtr ctx' q k tg fd m' = .ok (r', m') ∧ r'.addr = r.addr ∧ r.addr < 4294967296 := by
  unfold memberPtr at h ⊢
  rw [hc.member k tg fd ht, hc.tc.dm]
  rw [hc.dm] at h
  cases ho : memberOffset? ctx.tenv k tg fd with
  | none => rw [ho] at h; cases h
  | some x =>
    obtain ⟨o, t⟩ := x
    rw [ho] at h
    cases h
    exact ⟨rfl, _, rfl, by simp only [hq], Nat.mod_lt _ (by decide)⟩

theorem funcVal_rel (hc : CtxR used gs ctx ctx') {g : Ident} {m m1 : Mem} {v : Value}
    (h : funcVal ctx g m = .ok (v, m1)) (m' : Mem) :
    m1 = m ∧ KR (.funcAddr g) v ∧ ∃ w, funcVal ctx' g m' = .ok (w, m') ∧ VR v w := by
  unfold funcVal at h ⊢
  rw [hc.funPtrs]
  cases hg : ctx.funPtrs.lookup g with
  | none => rw [hg] at h; cases h
  | some p => rw [hg] at h; cases h; exact ⟨rfl, rfl, _, rfl, hc.funAddr g p hg, p, rfl, rfl⟩

theorem asPtr_ok {v : Value} {p : Pointer} {m m1 : Mem} (h : asPtr v m = .ok (p, m1)) : v = .ptr p ∧ m1 = m := by
  cases v <;> cases h; exact ⟨rfl, rfl⟩

theorem asIntOf_self (k : IntKind) (x : Int) (m : Mem) : asIntOf k (.int k x) m = .ok (x, m) := by
  unfold asIntOf; simp only [ite_true]; rfl

theorem asIntOf_ok {k : IntKind} {v : Value} {x : Int} {m m1 : Mem} (h : asIntOf k v m = .ok (x, m1)) :
    v = .int k x ∧ m1 = m := by
  cases v with
  | int k' y =>
    by_cases hk : k' = k
    · subst hk; rw [asIntOf_self] at h; cases h; exact ⟨rfl, rfl⟩
    · unfold asIntOf at h; simp only [hk, ite_false] at h; cases h
  | _ => cases h

theorem asPtr_rel {v w : Value} (hv : VR v w) {p : Pointer} {m m1 : Mem} (h : asPtr v m = .ok (p, m1)) (m' : Mem) :
    m1 = m ∧ p.addr < 4294967296 ∧ ∃ q, asPtr w m' = .ok (q, m') ∧ q.addr = p.addr := by
  obtain ⟨rfl, rfl⟩ := asPtr_ok h
  obtain ⟨h1, q, rfl, h2⟩ := hv
  exact ⟨rfl, h1, q, rfl, h2⟩

/-! ## Operators on integers that fit a register -/

theorem width_pos (k : IntKind) : 0 < DataModel.ilp32.width k := DataModel.ilp32_positiveWidths k (IntKind.mem_all k)

theorem unopVal_rel (hc : CtxR used gs ctx ctx') {op : UnOp} {k : IntKind} (hk : wide .ilp32 k = false)
    {v w : Value} (hv : VR v w) {m m1 : Mem} {r : Value} (h : unopVal ctx op k v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int k x) ∧ unopVal ctx' op k w m' = .ok (r, m') ∧ VR r r := by
  unfold unopVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h ⊢
  cases ha : asIntOf k v m with
  | error e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨x, m2⟩ := x
    obtain ⟨rfl, rfl⟩ := asIntOf_ok ha
    obtain ⟨rfl, hx⟩ := hv.slim hk
    rw [ha] at h
    rw [asIntOf_self, hc.tc.dm]
    rw [hc.dm] at h
    cases op with
    | neg =>
      simp only [liftUB] at h ⊢
      cases hn : DataModel.ilp32.neg k x with
      | error e => rw [hn] at h; cases h
      | ok z =>
        rw [hn] at h; cases h
        exact ⟨rfl, ⟨z, rfl⟩, rfl, .int hk (DataModel.wrapOrOverflow_inRange _ _ _ _ (width_pos k) hn)⟩
    | bnot => cases h; exact ⟨rfl, ⟨_, rfl⟩, rfl, .int hk (DataModel.ofBits_inRange _ _ _ (width_pos k))⟩

theorem binopVal_rel (hc : CtxR used gs ctx ctx') {op : DataModel.ArithOp} {k : IntKind}
    (hk : wide .ilp32 k = false) {a : Int} (ha : DataModel.ilp32.inRange k a) {v w : Value}
    (hv : if op.isShift then ∀ k' x, v = .int k' x → ∃ k'', w = .int k'' x else VR v w)
    {m m1 : Mem} {r : Value} (h : binopVal ctx op k a v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int k x) ∧ binopVal ctx' op k a w m' = .ok (r, m') ∧ VR r r := by
  have e : ∀ (c : Ctx Stmt) (v : Value) (b : Int) (m : Mem),
      (if op.isShift then asInt v else asIntOf k v : Act Int) m = .ok (b, m) →
      binopVal c op k a v m = match c.dm.arith op k a b with
        | .ok z => .ok (.int k z, m)
        | .error u => .error (.ub u) := fun c v b m hb => by
    unfold binopVal
    simp only [bind, StateT.bind, Except.bind, hb]
    cases c.dm.arith op k a b <;> rfl
  have key : ∀ (b : Int), (op.isShift = false → DataModel.ilp32.inRange k b) →
      (if op.isShift then asInt v else asIntOf k v : Act Int) m = .ok (b, m) →
      (if op.isShift then asInt w else asIntOf k w : Act Int) m' = .ok (b, m') →
      m1 = m ∧ (∃ x, r = .int k x) ∧ binopVal ctx' op k a w m' = .ok (r, m') ∧ VR r r := by
    intro b hb h1 h2
    rw [e ctx v b m h1, hc.dm] at h
    rw [e ctx' w b m' h2, hc.tc.dm]
    cases hn : DataModel.ilp32.arith op k a b with
    | error e => rw [hn] at h; cases h
    | ok z =>
      rw [hn] at h; cases h
      exact ⟨rfl, ⟨z, rfl⟩, rfl, .int hk (DataModel.arith_inRange' _ op k a b z (width_pos k) ha hb hn)⟩
  cases hs : op.isShift with
  | true =>
    rw [hs] at key hv
    simp only [ite_true] at key hv
    cases v with
    | int k' x =>
      obtain ⟨k'', rfl⟩ := hv k' x rfl
      exact key x nofun rfl rfl
    | _ => unfold binopVal at h; rw [hs] at h; cases h
  | false =>
    rw [hs] at key hv
    simp only [Bool.false_eq_true, ite_false] at key hv
    cases ha' : asIntOf k v m with
    | error e =>
      unfold binopVal at h
      simp only [hs, Bool.false_eq_true, ite_false, bind, StateT.bind, Except.bind, ha'] at h; cases h
    | ok x =>
      obtain ⟨x, m2⟩ := x
      obtain ⟨rfl, rfl⟩ := asIntOf_ok ha'
      obtain ⟨rfl, hx⟩ := hv.slim hk
      exact key x (fun _ => hx) (asIntOf_self ..) (asIntOf_self ..)

theorem cmp_range (op : DataModel.CmpOp) (a b : Int) : DataModel.ilp32.inRange .int (DataModel.cmp op a b) := by
  unfold DataModel.cmp; split <;> decide

theorem cmpVal_rel {op : DataModel.CmpOp} {k : IntKind} (hk : wide .ilp32 k = false) {a : Int} {v w : Value}
    (hv : VR v w) {m m1 : Mem} {r : Value} (h : cmpVal op k a v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int .int x) ∧ cmpVal op k a w m' = .ok (r, m') ∧ VR r r := by
  unfold cmpVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h ⊢
  cases ha : asIntOf k v m with
  | error e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨x, m2⟩ := x
    obtain ⟨rfl, rfl⟩ := asIntOf_ok ha
    obtain ⟨rfl, hx⟩ := hv.slim hk
    rw [ha] at h; cases h
    rw [asIntOf_self]
    exact ⟨rfl, ⟨_, rfl⟩, rfl, .int rfl (cmp_range op a x)⟩

theorem intVal_VR (b : Bool) : VR (intVal b) (intVal b) := by
  cases b <;> exact .int rfl (by decide)

/-! ## Operators on pointers -/

theorem ptrCmpVal_rel {op : DataModel.CmpOp} {p p' : Pointer} (hp : p'.addr = p.addr) {v w : Value} (hv : VR v w)
    {m m1 : Mem} {r : Value} (h : ptrCmpVal op p v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int .int x) ∧ Does (ptrCmpVal op p' w) m' fun r' m1' => VR r r' ∧ m1' = m' := by
  unfold ptrCmpVal at h ⊢
  cases ha : asPtr v m with
  | error e => simp only [bind, StateT.bind, Except.bind, ha] at h; cases h
  | ok x =>
    obtain ⟨q, m2⟩ := x
    obtain ⟨rfl, -, q', hq', hq⟩ := asPtr_rel hv ha m'
    have heq : ∀ (c : Bool → Bool), (do
        let q ← asPtr v
        let m ← get
        return intVal (c (← liftUB (m.ptrEq p q))) : Act Value) m2 = .ok (r, m1) →
        m1 = m2 ∧ (∃ x, r = .int .int x) ∧ Does (do
          let q ← asPtr w
          let m ← get
          return intVal (c (← liftUB (m.ptrEq p' q))) : Act Value) m' fun r' m1' => VR r r' ∧ m1' = m' := by
      intro c h
      simp only [bind, StateT.bind, Except.bind, ha, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at h
      cases he : m2.ptrEq p q with
      | error e => rw [he] at h; cases h
      | ok b =>
        rw [he] at h; cases h
        refine ⟨rfl, ⟨_, rfl⟩, ?_⟩
        rcases ptrEq_rel (m' := m') hp hq he with e | ⟨u, e, hu⟩
        · refine .ok (a := intVal (c b)) (m' := m') ?_ ⟨intVal_VR _, rfl⟩
          simp only [bind, StateT.bind, Except.bind, hq', get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.pure, e]
          rfl
        · refine .lim (e := .ub u) ?_ hu
          simp only [bind, StateT.bind, Except.bind, hq', get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.pure, e]
          rfl
    have hrel : ∀ (op : DataModel.CmpOp), (do
        let q ← asPtr v
        let m ← get
        let (a, b) ← liftUB (m.ptrRel p q)
        return .int .int (DataModel.cmp op a b) : Act Value) m2 = .ok (r, m1) →
        m1 = m2 ∧ (∃ x, r = .int .int x) ∧ Does (do
          let q ← asPtr w
          let m ← get
          let (a, b) ← liftUB (m.ptrRel p' q)
          return .int .int (DataModel.cmp op a b) : Act Value) m' fun r' m1' => VR r r' ∧ m1' = m' := by
      intro op h
      simp only [bind, StateT.bind, Except.bind, ha, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at h
      cases he : m2.ptrRel p q with
      | error e => rw [he] at h; cases h
      | ok b =>
        rw [he] at h; cases h
        refine ⟨rfl, ⟨_, rfl⟩, ?_⟩
        rcases ptrRel_rel (m' := m') hp hq he with e | ⟨u, e, hu⟩
        · refine .ok (a := .int .int (DataModel.cmp op b.1 b.2)) (m' := m') ?_ ⟨.int rfl (cmp_range _ _ _), rfl⟩
          simp only [bind, StateT.bind, Except.bind, hq', get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.pure, e]
          rfl
        · refine .lim (e := .ub u) ?_ hu
          simp only [bind, StateT.bind, Except.bind, hq', get, getThe, MonadStateOf.get, StateT.get, pure,
            Except.pure, e]
          rfl
    cases op with
    | eq => exact heq id h
    | ne => exact heq not h
    | lt => exact hrel .lt h
    | le => exact hrel .le h
    | gt => exact hrel .gt h
    | ge => exact hrel .ge h

theorem ptrDiffVal_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {p p' : Pointer}
    (hp : p'.addr = p.addr) {v w : Value} (hv : VR v w)
    {m m1 : Mem} {r : Value} (h : ptrDiffVal ctx t p v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int .long x) ∧
      Does (ptrDiffVal ctx' (ty .ilp32 t) p' w) m' fun r' m1' => VR r r' ∧ m1' = m' := by
  unfold ptrDiffVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h
  cases ha : asPtr v m with
  | error e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨q, m2⟩ := x
    obtain ⟨rfl, -, q', hq', hq⟩ := asPtr_rel hv ha m'
    rw [ha] at h
    simp only at h
    cases hs : sizeAlign ctx.dm ctx.tenv t with
    | none => simp only [sizeAlignOf, hs] at h; cases h
    | some y =>
      obtain ⟨s, al⟩ := y
      have hs' : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
        rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
      have hs2 := hs'
      rw [hc.tc.dm] at hs2
      simp only [sizeAlignOf, hs, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get] at h
      split at h
      · cases h
      rename_i hin
      simp only [StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure] at h
      cases hd : m2.ptrDiff p q s with
      | error e => rw [hd] at h; cases h
      | ok d =>
        rw [hd] at h
        simp only [liftUB, pure, StateT.pure, Except.pure] at h
        split at h
        · rename_i hr
          cases h
          refine ⟨rfl, ⟨_, rfl⟩, ?_⟩
          rw [hc.dm] at hin hr
          rcases ptrDiff_rel (m' := m') hp hq hd with e | ⟨u, e, hu⟩
          · refine .ok (a := .int .long d) (m' := m') ?_ ⟨.int rfl (of_decide_eq_true hr), rfl⟩
            simp only [bind, StateT.bind, Except.bind, hq', sizeAlignOf, hs2, pure, StateT.pure, Except.pure, get,
              getThe, MonadStateOf.get, hc.tc.dm, hp, hq]
            rw [ite_eq_right hin]
            simp only [StateT.bind, StateT.get, bind, Except.bind, StateT.pure, pure, Except.pure, e, liftUB, hr,
              ite_true]
          · refine .lim (e := .ub u) ?_ hu
            simp only [bind, StateT.bind, Except.bind, hq', sizeAlignOf, hs2, pure, StateT.pure, Except.pure, get,
              getThe, MonadStateOf.get, hc.tc.dm, hp, hq]
            rw [ite_eq_right hin]
            simp only [StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure, e]
            rfl
        · cases h

/-- The integer added to a pointer, which the lowering reduces to an
`int`: the result is the same, or outside the object (§6.5.6p8). -/
theorem ptrAdd_narrow {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {p q r : Pointer}
    (hq : q.addr = p.addr) {n n' : Int} (hn : n' = n ∨ n' = Int.bmod n 4294967296) {s : Nat}
    (ho : m.ptrAdd p n s = .ok r) : r.addr < 4294967296 ∧
    ((∃ r', m'.ptrAdd q n' s = .ok r' ∧ r'.addr = r.addr) ∨ ∃ u, m'.ptrAdd q n' s = .error u ∧ Lim (.ub u)) := by
  have hr := ho
  unfold Mem.ptrAdd at hr
  simp only [bind, Except.bind] at hr
  cases hob : m.objectOf p with
  | error e => rw [hob] at hr; cases hr
  | ok x =>
    obtain ⟨i, a⟩ := x
    rw [hob] at hr
    simp only at hr
    split at hr
    · cases hr
    rename_i hin
    split at hr
    · cases hr
    rename_i hrin
    have hra : r.addr = ((p.addr : Int) + n * s).toNat := by cases hr; rfl
    have hsz : a.base + a.size < 4294967296 ∨ a.live = false := by
      cases hl : a.live with
      | false => exact .inr rfl
      | true =>
        have := h.fit0 (objectOf_ok hob).2 hl
        have := h.lim32
        exact .inl (by omega)
    have hlive : a.live = true := by
      unfold Mem.objectOf at hob
      split at hob
      · cases hob
      · split at hob
        · cases hob
        · split at hob
          · cases hob
          · split at hob
            · cases hob
            · cases hob; simp_all
    have hsz : a.base + a.size < 4294967296 := hsz.resolve_right (by simp [hlive])
    refine ⟨by omega, ?_⟩
    rcases hn with rfl | rfl
    · exact ptrAdd_rel h hq ho
    by_cases he : Int.bmod n 4294967296 = n
    · rw [he]; exact ptrAdd_rel h hq ho
    -- the reduced integer is `2^32` away: outside
    have hk : ∃ k : Int, k ≠ 0 ∧ Int.bmod n 4294967296 = n + k * 4294967296 := by
      refine ⟨-(Int.bdiv n 4294967296), fun e => ?_, ?_⟩
      · have := Int.bmod_add_bdiv n 4294967296
        have e : Int.bdiv n 4294967296 = 0 := by omega
        rw [e] at this
        exact he (by simpa using this)
      · have := Int.bmod_add_bdiv n 4294967296
        have e2 : ((4294967296 : Nat) : Int) = 4294967296 := rfl
        rw [e2] at this
        rw [Int.neg_mul, Int.mul_comm]; omega
    obtain ⟨k, hk0, hk⟩ := hk
    rw [hk]
    by_cases hs0 : s = 0
    · subst hs0
      have : m'.ptrAdd q (n + k * 4294967296) 0 = m'.ptrAdd q n 0 := by unfold Mem.ptrAdd; simp
      rw [this]; exact ptrAdd_rel h hq ho
    · right
      unfold Mem.ptrAdd
      simp only [bind, Except.bind]
      rcases objectOf_rel h hq hob (by omega) (by omega) with ⟨u, h1, h2⟩ | ⟨j, b, h1, h2⟩
      · rw [h1]; exact ⟨u, rfl, h2⟩
      · rw [h1]
        simp only
        split
        · exact ⟨_, rfl, trivial⟩
        · rename_i hin'
          obtain ⟨-, hab⟩ := h2 (by omega)
          rw [hq, hab.base, hab.size, ite_eq_left]
          · exact ⟨_, rfl, trivial⟩
          · have e : (p.addr : Int) + (n + k * 4294967296) * s = (p.addr + n * s) + k * s * 4294967296 := by
              rw [Int.add_mul, Int.mul_right_comm]; omega
            rw [e]
            have : k * s ≠ 0 := by
              intro h0
              rcases Int.mul_eq_zero.1 h0 with h0 | h0
              · exact hk0 h0
              · omega
            generalize k * (s : Int) = z at *
            omega

theorem ptrAddVal_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId}
    {p p' : Pointer} (hp : p'.addr = p.addr) {k' : IntKind} {x x' : Int}
    (hx : x' = x ∨ x' = Int.bmod x 4294967296) {m m1 m' : Mem} (hr : RR f m m') {v r : Value}
    (hv : ∀ k y, v = .int k y → y = x) (h : ptrAddVal ctx t p v m = .ok (r, m1)) :
    m1 = m ∧ (∃ p, r = .ptr p) ∧
      Does (ptrAddVal ctx' (ty .ilp32 t) p' (.int k' x')) m' fun r' m1' => VR r r' ∧ m1' = m' := by
  unfold ptrAddVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h
  cases v with
  | int k y =>
    obtain rfl := hv k y rfl
    simp only [asInt, pure, StateT.pure, Except.pure] at h
    cases hs : sizeAlign ctx.dm ctx.tenv t with
    | none => simp only [sizeAlignOf, hs] at h; cases h
    | some z =>
      obtain ⟨s, al⟩ := z
      have hs2 : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
        rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
      simp only [sizeAlignOf, hs, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get] at h
      cases ho : m.ptrAdd p y s with
      | error e => rw [ho] at h; cases h
      | ok q =>
        rw [ho] at h; cases h
        obtain ⟨h1, h2⟩ := ptrAdd_narrow hr.mr hp hx ho
        refine ⟨rfl, ⟨q, rfl⟩, ?_⟩
        rcases h2 with ⟨r', e, he⟩ | ⟨u, e, hu⟩
        · refine .ok (a := .ptr r') (m' := m') ?_ ⟨⟨h1, r', rfl, he⟩, rfl⟩
          simp only [bind, StateT.bind, Except.bind, asInt, sizeAlignOf, hs2, pure, StateT.pure, Except.pure, get,
            getThe, MonadStateOf.get, StateT.get, e]
          rfl
        · refine .lim (e := .ub u) ?_ hu
          simp only [bind, StateT.bind, Except.bind, asInt, sizeAlignOf, hs2, pure, StateT.pure, Except.pure, get,
            getThe, MonadStateOf.get, StateT.get, e]
          rfl
  | _ => cases h

end

end safecc.Front.Wide
