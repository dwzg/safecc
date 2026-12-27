-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Act

/-!
# Conversions and operators on related values

The actions on values that the lowering leaves as they are: those on
integers that fit a register and on pointers.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp

variable {chk : Bool}

variable {L : Prop}

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') X
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') X
local notation "PQ" => PostQ (ctx := ctx) (ctx' := ctx') X

/-- A value that the lowering leaves as it is, up to the provenance of a
pointer: not a wide integer. -/
def Slim (v : Value) : Prop := ∀ k x, v = .int k x → wide .ilp32 k = false

section
variable {f : AllocId → AllocId} {n : Nat}

theorem VR.slim {k : IntKind} {x : Int} {w : Value} (h : VR f n (.int k x) w) (hk : wide .ilp32 k = false)
    (hc : k.isChar = false) : w = .int k x ∧ DataModel.ilp32.inRange k x := by
  obtain ⟨h1, h2⟩ := h
  rw [hk] at h2
  refine ⟨h2.resolve_right fun h => ?_, h1⟩
  rw [hc] at h; cases h.1

theorem VR.wide {k : IntKind} {x : Int} {w : Value} (h : VR f n (.int k x) w) (hk : wide .ilp32 k = true) :
    HR (pr (rep x)) w ∧ DataModel.ilp32.inRange k x := by
  obtain ⟨h1, h2⟩ := h
  rw [hk] at h2
  exact ⟨h2, h1⟩

theorem VR.int {k : IntKind} {x : Int} (hk : Wide.wide .ilp32 k = false) (h : DataModel.ilp32.inRange k x) :
    VR f n (.int k x) (.int k x) := ⟨h, by rw [hk]; exact .inl rfl⟩

theorem VR.ofWide {k : IntKind} {x : Int} {w : Value} (hk : Wide.wide .ilp32 k = true)
    (h : DataModel.ilp32.inRange k x) (hw : HR (pr (rep x)) w) : VR f n (.int k x) w := ⟨h, by rw [hk]; exact hw⟩

end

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
    exact ⟨{ a with exposed := e a }, by rw [he, ha]; rfl, rfl, rfl⟩, fun i a b ha hb => by
    obtain ⟨e, he⟩ := expose_get m ids i
    rw [he, ha] at hb; cases hb; exact ⟨rfl, id⟩, rfl, rfl, rfl⟩

theorem expose_inv {m : Mem} {ids : List AllocId} {i : Nat} {a : Allocation}
    (h : (m.expose ids).allocs[i]? = some a) : ∃ b e, m.allocs[i]? = some b ∧ a = { b with exposed := e } := by
  obtain ⟨e, he⟩ := expose_get m ids i
  rw [he] at h
  obtain ⟨b, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨b, _, h1, rfl⟩

theorem expose_exp {m : Mem} {ids : List AllocId} {i : Nat} {a : Allocation} (h : m.allocs[i]? = some a) :
    ∃ b, (m.expose ids).allocs[i]? = some b ∧ b = { a with exposed := b.exposed } ∧
      (b.exposed = true ↔ a.exposed = true ∨ i ∈ ids) := by
  simp only [Mem.expose, List.getElem?_map, List.getElem?_zipIdx, h, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  simp only [Nat.zero_add]
  by_cases hi : ids.contains i = true
  · rw [ite_eq_left hi]; exact ⟨rfl, by simp only [true_iff]; exact .inr (by simpa using hi)⟩
  · rw [ite_eq_right hi]; exact ⟨rfl, ⟨.inl, fun h => h.resolve_right (by simpa using hi)⟩⟩

theorem expose_nil (m : Mem) : m.expose [] = m := by
  unfold Mem.expose
  have : (m.allocs.zipIdx.map fun (a, i) => if ([] : List AllocId).contains i then { a with exposed := true } else a) =
      m.allocs := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, List.getElem?_zipIdx]
    cases m.allocs[i]? <;> simp
  rw [this]

/-- Exposing objects, in the lowered program at least the counterparts. -/
theorem MR.expose {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') (ids ids' : List AllocId)
    (hids : ∀ i ∈ ids, f i ∈ ids') :
    MR X f (m.expose ids) (m'.expose ids') :=
  { h with
    get := fun i a ha => by
      obtain ⟨b, -, hb, -⟩ := expose_inv ha
      obtain ⟨c, hc, hr⟩ := h.get i b hb
      obtain ⟨a', h1, h2, h3⟩ := expose_exp (ids := ids) hb
      rw [ha] at h1; cases h1
      obtain ⟨c', h4, h5, h6⟩ := expose_exp (ids := ids') hc
      refine ⟨c', h4, ?_⟩
      rw [expose_len]
      have hr' : AR f m.allocs.length { b with exposed := a.exposed } { c with exposed := c'.exposed } :=
        { hr with exp := fun he => h6.2 ((h3.1 he).imp hr.exp fun hi => hids i hi) }
      rw [h2, h5]; exact hr'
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
    small := fun a ha => by
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 ha
      obtain ⟨b, e', hb, rfl⟩ := expose_inv (show (m.expose ids).allocs[i]? = some a by
        rw [List.getElem?_eq_getElem hi, e])
      exact h.small b (List.mem_of_getElem? hb)
    loc := fun x hx => by
      obtain ⟨⟨e, h1⟩, h2⟩ := h.loc x hx
      obtain ⟨e', he'⟩ := expose_get m' ids' x.1
      exact ⟨⟨_, by rw [he', h1]; rfl⟩, by simpa only [expose_len] using h2⟩
    sep := fun i j a b hij ha hb hla hlb => by
      obtain ⟨c, e, hc, rfl⟩ := expose_inv ha
      obtain ⟨d, e', hd, rfl⟩ := expose_inv hb
      exact h.sep i j c d hij hc hd hla hlb
    fit0 := fun {i a} ha hl => by
      obtain ⟨c, e, hc, rfl⟩ := expose_inv ha
      exact h.fit0 (a := c) hc hl
    fit := fun i a ha hl => by
      obtain ⟨c, e, hc, rfl⟩ := expose_inv ha
      exact h.fit i c hc hl }

/-- The allocation that a pointer belongs to. -/
def provIds : Provenance → List AllocId
  | .empty => []
  | .alloc i => [i]

theorem exposeAddr_eq (p : Pointer) (m : Mem) : exposeAddr p m = .ok (p.addr, m.expose (provIds p.prov)) := by
  unfold exposeAddr Mem.ptrToInt
  cases hp : p.prov with
  | empty =>
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, 
      set, StateT.set, MonadStateOf.set, StateT.pure, provIds, expose_nil]
  | alloc id =>
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, 
      set, StateT.set, MonadStateOf.set, StateT.pure, provIds]

/-- Exposing more in the lowered program only. -/
theorem R.exposeR {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') (ids : List AllocId) :
    RR f m (m'.expose ids) := by
  have h1 := h.mr.expose [] ids (by simp)
  rw [expose_nil] at h1
  exact { h with mr := h1, base := (expose_grow m' ids).base h.base }

theorem exposeAddr_rel {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') {p q : Pointer}
    (hq : PtrR f m.allocs.length p q) {a : Nat} {m1 : Mem} (he : exposeAddr p m = .ok (a, m1)) :
    a = p.addr ∧ m1.allocs.length = m.allocs.length ∧
      ∃ m1', exposeAddr q m' = .ok (p.addr, m1') ∧ RR f m1 m1' ∧ Ext f m f m1 := by
  rw [exposeAddr_eq] at he; cases he
  have hext : Ext f m f (m.expose (provIds p.prov)) := ⟨expose_grow m _, fun _ _ => rfl⟩
  refine ⟨rfl, expose_len _ _, _, by rw [exposeAddr_eq, hq.addr],
    h.step (h.mr.expose _ (provIds q.prov) (fun i hi => ?_)) hext (expose_grow m' _) ?_ rfl, hext⟩
  · cases hp : p.prov with
    | empty => rw [hp] at hi; cases hi
    | alloc j =>
      rw [hp] at hi
      simp only [provIds, List.mem_singleton] at hi
      subst hi
      rw [(hq.prov i hp).2]; exact List.mem_singleton.2 rfl
  · intro id a n ha hk
    obtain ⟨b, e, hb, rfl⟩ := expose_inv ha
    exact h.live id b n hb hk

/-! ## Truth and conversions -/

/-- Whether an integer that fits a register is not 0 (§6.8.4.1p2). -/
theorem truth_rel {f : AllocId → AllocId} {n : Nat} {k : IntKind} {x : Int} {w : Value}
    (hv : VR f n (.int k x) w) (hs : wide .ilp32 k = false) {m m1 : Mem} {b : Bool}
    (h : truth (.int k x) m = .ok (b, m1)) (m' : Mem) :
    m1 = m ∧ Does L (truth w) m' fun b' m1' => b' = b ∧ m1' = m' := by
  cases h
  exact ⟨rfl, .ok (Compiler.Kit.truth_num (hv.num (by rw [hs]; decide)) m') ⟨rfl, rfl⟩⟩

/-- Whether a pointer is not null (§6.5.9p6) is so of its address. -/
theorem truth_ptr {p : Pointer} {m m1 : Mem} {b : Bool} (h : truth (.ptr p) m = .ok (b, m1)) :
    m1 = m ∧ b = decide (p.addr ≠ 0) := by
  simp only [truth, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h
  cases he : m.ptrEq p .null with
  | error e => rw [he] at h; cases h
  | ok r =>
    rw [he] at h; cases h
    refine ⟨rfl, ?_⟩
    rw [ptrEq_ok he]
    show (!(p.addr == 0)) = _
    by_cases h0 : p.addr = 0 <;> simp [h0]

theorem conv_range (k : IntKind) (x : Int) : DataModel.ilp32.inRange k (DataModel.ilp32.convert k x) :=
  DataModel.convert_inRange _ _ _ (DataModel.ilp32_positiveWidths k (IntKind.mem_all k))

theorem convUlong (x : Int) : DataModel.ilp32.convert .ulong x = x % 4294967296 := by
  have : DataModel.ilp32.width .ulong = 32 := rfl
  simp [DataModel.convert, DataModel.isSigned, this]

theorem ty_ptr (q : Quals) (t : CType) : ty .ilp32 (.pointer q t) = .pointer q (ty .ilp32 t) := by rw [ty]

theorem castVal_int (c : Ctx Stmt) (k ks : IntKind) (x : Int) (m : Mem) :
    castVal c (.int k) (.int ks x) m = .ok (.int k (c.dm.convert k x), m) := by cases k <;> rfl

/-- A conversion that the lowering leaves as it is (§6.3.1.2, §6.3.1.3,
§6.3.2.2, §6.3.2.3). -/
theorem castVal_rel (hc : CtxR chk used gs ctx ctx') {d : CType} (hd : tyOk d = true)
    (hdw : ∀ k, d = .int k → wide .ilp32 k = false) {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m')
    {v w : Value} (hv : VR f m.allocs.length v w) (hs : d ≠ .void → Slim v)
    (hb : d = .int .bool → ∀ p, v ≠ .ptr p) {r : Value} (h : castVal ctx d v m = .ok (r, m1)) :
    Does L (castVal ctx' (ty .ilp32 d) w) m' fun r' m1' =>
      PQ f m m1 (fun f1 => VR f1 m1.allocs.length r r') m1' := by
  have same : ∀ {r r' : Value}, VR f m.allocs.length r r' → PQ f m m (fun f1 => VR f1 m.allocs.length r r') m' :=
    fun h => ⟨f, h, hr, .refl f m⟩
  cases d with
  | void =>
    have : castVal ctx .void v m = .ok (.void, m) := by cases v <;> rfl
    rw [this] at h; cases h
    refine .ok (a := .void) (m' := m') ?_ (same (show VR _ _ .void .void from rfl))
    rw [show ty .ilp32 .void = .void by simp [ty]]
    cases w <;> rfl
  | int k =>
    have hk := hdw k rfl
    have hs := hs nofun
    rw [ty_int, hk]
    simp only [Bool.false_eq_true, ite_false]
    cases v with
    | int k' x =>
      have : castVal ctx (.int k) (.int k' x) m = .ok (.int k (ctx.dm.convert k x), m) := by cases k <;> rfl
      rw [this] at h; cases h
      have hw := hv.2
      rw [hs k' x rfl] at hw
      have hin := conv_range k x
      rw [hc.dm]
      rcases hw with rfl | ⟨-, i, rfl⟩
      · refine .ok (a := .int k (ctx'.dm.convert k x)) (m' := m') (by cases k <;> rfl) (same ?_)
        rw [hc.tc.dm]; exact .int hk hin
      · by_cases hch : k.isChar = true
        · refine .ok (a := .byte k (ctx'.dm.convert k x) (.prov i)) (m' := m') ?_ (same ⟨hin, ?_⟩)
          · rw [Compiler.Kit.castVal_int_byte, ite_eq_left hch]; rfl
          · rw [hk, hc.tc.dm]
            exact .inr ⟨hch, i, rfl⟩
        · refine .ok (a := .int k (ctx'.dm.convert k x)) (m' := m') ?_ (same ?_)
          · rw [Compiler.Kit.castVal_int_byte, ite_eq_right hch]; rfl
          · rw [hc.tc.dm]; exact .int hk hin
    | ptr p =>
      obtain ⟨q, rfl, hq⟩ := hv
      by_cases hkb : k = .bool
      · subst hkb; exact absurd rfl (hb rfl p)
      · have e : ∀ (c : Ctx Stmt) (p : Pointer) (m : Mem), castVal c (.int k) (.ptr p) m =
            (do let a ← exposeAddr p
                if decide (c.dm.inRange k a) then return .int k a else throw (.ub .ptrToIntRange) : Act Value) m :=
          fun _ _ _ => by cases k <;> first | rfl | exact absurd rfl hkb
        rw [e] at h
        simp only [bind, StateT.bind, Except.bind] at h
        cases he : exposeAddr p m with
        | error e => rw [he] at h; cases h
        | ok x =>
          obtain ⟨a, m2⟩ := x
          obtain ⟨rfl, -, m2', h1, h2⟩ := exposeAddr_rel hr hq he
          rw [he] at h
          simp only at h
          split at h
          · rename_i hin
            cases h
            refine .ok (a := .int k p.addr) (m' := m2') ?_ ⟨f, .int hk ?_, h2⟩
            · rw [e]
              simp only [bind, StateT.bind, Except.bind, h1]
              rw [hc.tc.dm, ← hc.dm, ite_eq_left hin]; rfl
            · rw [← hc.dm]; exact of_decide_eq_true hin
          · cases h
    | byte k' x tg =>
      rw [Compiler.Kit.castVal_int_byte] at h
      by_cases hch : k.isChar = true
      · rw [ite_eq_left hch] at h; cases h
        rw [hc.dm]
        cases tg with
        | prov i =>
          obtain ⟨-, -, hi, rfl⟩ := hv
          refine .ok (a := .byte k (ctx'.dm.convert k x) (.prov (f i))) (m' := m') ?_ (same ⟨hch, conv_range k x, hi, by rw [hc.tc.dm]⟩)
          rw [Compiler.Kit.castVal_int_byte, ite_eq_left hch]; rfl
        | indet =>
          have hg : ∀ {v w : Value}, castVal ctx' (.int k) v m' = .ok (w, m') →
              VR f m.allocs.length (.byte k (DataModel.ilp32.convert k x) .indet) w →
              Does L (castVal ctx' (.int k) v) m' (fun r' m1' => PQ f m m
                (fun f1 => VR f1 m.allocs.length (.byte k (DataModel.ilp32.convert k x) .indet) r') m1') :=
            fun h1 h2 => .ok h1 (same h2)
          obtain ⟨-, rfl | ⟨y, -, rfl | ⟨i, rfl⟩⟩⟩ := hv
          · refine hg (w := .byte k (ctx'.dm.convert k 0) .indet) ?_ ⟨hch, .inl ?_⟩
            · rw [Compiler.Kit.castVal_int_byte, ite_eq_left hch]; rfl
            · rw [hc.tc.dm]; rcases isChar_iff.1 hch with rfl | rfl | rfl <;> rfl
          · exact hg (w := .int k (ctx'.dm.convert k y)) (castVal_int ..) ⟨hch, .inr ⟨_, by rw [hc.tc.dm]; exact conv_range k y, .inl rfl⟩⟩
          · refine hg (w := .byte k (ctx'.dm.convert k y) (.prov i)) ?_
              ⟨hch, .inr ⟨_, by rw [hc.tc.dm]; exact conv_range k y, .inr ⟨i, rfl⟩⟩⟩
            rw [Compiler.Kit.castVal_int_byte, ite_eq_left hch]; rfl
      · rw [ite_eq_right hch] at h
        cases tg with
        | indet => cases h
        | prov i =>
          cases h
          obtain ⟨-, -, hi, rfl⟩ := hv
          refine .ok (a := .int k (ctx'.dm.convert k x)) (m' := m') ?_ (same ?_)
          · rw [Compiler.Kit.castVal_int_byte, ite_eq_right hch]; rfl
          · rw [hc.dm, hc.tc.dm]; exact .int hk (conv_range k x)
    | agg bs => cases k <;> cases h
    | void => cases k <;> cases h
    | missing => cases k <;> cases h
  | pointer q t =>
    have hs := hs nofun
    have ht : tyOk t = true := by simpa [tyOk] using hd
    rw [ty_ptr]
    have hptr : ∀ {x : Int}, w.num? = some x → Does L (castVal ctx' (.pointer q (ty .ilp32 t)) w) m'
        (fun r' m1' => PQ f m m (fun f1 => VR f1 m.allocs.length (.ptr (m.intToPtr (ctx.dm.convert .ulong x).toNat)) r') m1') := fun {x} hx => by
      have e : castVal ctx' (.pointer q (ty .ilp32 t)) w m' =
          .ok (.ptr (m'.intToPtr (ctx'.dm.convert .ulong x).toNat), m') := by
        cases w with
        | int k y => cases hx; rfl
        | byte k y tg =>
          cases tg with
          | prov i => cases hx; rfl
          | indet => cases hx
        | _ => cases hx
      refine .ok e (same ⟨_, rfl, ?_⟩)
      rw [hc.dm, hc.tc.dm]
      exact intToPtr_rel hr.mr (by rw [convUlong]; omega)
    cases v with
    | int k' x =>
      cases h
      exact hptr (hv.num (by rw [hs k' x rfl]; decide))
    | ptr p =>
      obtain ⟨p', rfl, hp⟩ := hv
      have e : ∀ (c : Ctx Stmt) (t : CType) (p : Pointer) (m : Mem), castVal c (.pointer q t) (.ptr p) m =
          (match sizeAlign c.dm c.tenv t with
          | some (_, al) =>
            if p != .null ∧ al ≠ 0 ∧ p.addr % al ≠ 0 then throw (.ub .misaligned) else return .ptr p
          | none => return .ptr p : Act Value) m := fun _ _ _ _ => rfl
      rw [e] at h
      have hsz : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = sizeAlign ctx.dm ctx.tenv t := by
        rw [hc.tc.dm, hc.size t ht, hc.dm]
      have hr' := same (r := .ptr p) (r' := .ptr p') ⟨p', rfl, hp⟩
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
          rw [hp.addr] at h3
          refine hal ⟨?_, h2, h3⟩
          have : p ≠ .null := by rintro rfl; exact h3 (Nat.zero_mod _)
          simpa using this
    | byte k' x tg =>
      cases tg with
      | indet => cases h
      | prov i =>
        cases h
        obtain ⟨-, -, -, rfl⟩ := hv
        exact hptr rfl
    | agg bs => cases h
    | void => cases h
    | missing => cases h
  | array t n => cases v <;> cases h
  | function r ps vv => cases v <;> cases h
  | composite k tg => cases v <;> cases h
  | float k => simp [tyOk] at hd

/-! ## Names, members, constants -/

theorem lookupVar_rel (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m')
    {env env' : Env} (he : EnvR f m.allocs.length env env') {x : Ident}
    {p : Pointer} (h : lookupVar ctx env x m = .ok (p, m1)) :
    m1 = m ∧ p.prov ≠ .empty ∧ ∃ q, lookupVar ctx' env' x m' = .ok (q, m') ∧ PtrR f m.allocs.length p q := by
  rcases he.lookup (x := x) with ⟨e1, e2⟩ | ⟨p', q, e1, e2, e0, e3⟩
  · unfold lookupVar at h ⊢
    rw [e1] at h
    rw [e2, hc.globals]
    simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h ⊢
    cases hg : ctx.globals.lookup x with
    | none => rw [hg] at h; cases h
    | some p' => rw [hg] at h; cases h; exact ⟨rfl, (hr.globs x _ hg).1, _, rfl, (hr.globs x _ hg).2⟩
  · unfold lookupVar at h ⊢
    rw [e1] at h
    rw [e2]
    cases h
    exact ⟨rfl, e0, q, rfl, e3⟩

theorem memberPtr_rel (hc : CtxR chk used gs ctx ctx') {k : CompositeKind} {tg fd : String} (ht : tg ≠ tag)
    {f : AllocId → AllocId} {n : Nat} {p q r : Pointer} (hq : PtrR f n p q) {m m1 : Mem}
    (h : memberPtr ctx p k tg fd m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ ∃ r', memberPtr ctx' q k tg fd m' = .ok (r', m') ∧ PtrR f n r r' := by
  unfold memberPtr at h ⊢
  rw [hc.member k tg fd ht, hc.tc.dm]
  rw [hc.dm] at h
  cases ho : memberOffset? ctx.tenv k tg fd with
  | none => rw [ho] at h; cases h
  | some x =>
    obtain ⟨o, t⟩ := x
    rw [ho] at h
    cases h
    exact ⟨rfl, _, rfl, Nat.mod_lt _ (by decide), by simp only [hq.addr], hq.prov⟩

theorem funcVal_rel (hc : CtxR chk used gs ctx ctx') {g : Ident} {f : AllocId → AllocId} {m m' m1 : Mem}
    (hr : RR f m m') {v : Value} (h : funcVal ctx g m = .ok (v, m1)) :
    m1 = m ∧ KR (.funcAddr g) v ∧ ∃ w, funcVal ctx' g m' = .ok (w, m') ∧ VR f m.allocs.length v w := by
  unfold funcVal at h ⊢
  rw [hc.funPtrs]
  cases hg : ctx.funPtrs.lookup g with
  | none => rw [hg] at h; cases h
  | some p => rw [hg] at h; cases h; exact ⟨rfl, rfl, _, rfl, p, rfl, hr.fptrs g p hg⟩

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

theorem asPtr_rel {f : AllocId → AllocId} {n : Nat} {v w : Value} (hv : VR f n v w) {p : Pointer} {m m1 : Mem}
    (h : asPtr v m = .ok (p, m1)) (m' : Mem) :
    m1 = m ∧ ∃ q, asPtr w m' = .ok (q, m') ∧ PtrR f n p q := by
  obtain ⟨rfl, rfl⟩ := asPtr_ok h
  obtain ⟨q, rfl, h2⟩ := hv
  exact ⟨rfl, q, rfl, h2⟩

/-! ## Operators on integers that fit a register -/

theorem width_pos (k : IntKind) : 0 < DataModel.ilp32.width k := DataModel.ilp32_positiveWidths k (IntKind.mem_all k)

theorem unopVal_rel (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {n : Nat} {op : UnOp} {k : IntKind} (hk : wide .ilp32 k = false)
    (hch : k.isChar = false) {v w : Value} (hv : VR f n v w) {m m1 : Mem} {r : Value} (h : unopVal ctx op k v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int k x) ∧ unopVal ctx' op k w m' = .ok (r, m') ∧ VR f n r r := by
  unfold unopVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h ⊢
  cases ha : asIntOf k v m with
  | error e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨x, m2⟩ := x
    obtain ⟨rfl, rfl⟩ := asIntOf_ok ha
    obtain ⟨rfl, hx⟩ := hv.slim hk hch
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

theorem binopVal_rel (hc : CtxR chk used gs ctx ctx') {f : AllocId → AllocId} {n : Nat} {op : DataModel.ArithOp} {k : IntKind}
    (hk : wide .ilp32 k = false) (hch : k.isChar = false) {a : Int} (ha : DataModel.ilp32.inRange k a) {v w : Value}
    (hv : if op.isShift then ∀ k' x, v = .int k' x → ∃ k'', w = .int k'' x else VR f n v w)
    {m m1 : Mem} {r : Value} (h : binopVal ctx op k a v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int k x) ∧ binopVal ctx' op k a w m' = .ok (r, m') ∧ VR f n r r := by
  have e : ∀ (c : Ctx Stmt) (v : Value) (b : Int) (m : Mem),
      (if op.isShift then asPromInt v else asIntOf k v : Act Int) m = .ok (b, m) →
      binopVal c op k a v m = match c.dm.arith op k a b with
        | .ok z => .ok (.int k z, m)
        | .error u => .error (.ub u) := fun c v b m hb => by
    unfold binopVal
    simp only [bind, StateT.bind, Except.bind, hb]
    cases c.dm.arith op k a b <;> rfl
  have key : ∀ (b : Int), (op.isShift = false → DataModel.ilp32.inRange k b) →
      (if op.isShift then asPromInt v else asIntOf k v : Act Int) m = .ok (b, m) →
      (if op.isShift then asPromInt w else asIntOf k w : Act Int) m' = .ok (b, m') →
      m1 = m ∧ (∃ x, r = .int k x) ∧ binopVal ctx' op k a w m' = .ok (r, m') ∧ VR f n r r := by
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
      obtain ⟨rfl, hx⟩ := hv.slim hk hch
      exact key x (fun _ => hx) (asIntOf_self ..) (asIntOf_self ..)

theorem cmp_range (op : DataModel.CmpOp) (a b : Int) : DataModel.ilp32.inRange .int (DataModel.cmp op a b) := by
  unfold DataModel.cmp; split <;> decide

theorem cmpVal_rel {f : AllocId → AllocId} {n : Nat} {op : DataModel.CmpOp} {k : IntKind} (hk : wide .ilp32 k = false)
    (hch : k.isChar = false) {a : Int} {v w : Value}
    (hv : VR f n v w) {m m1 : Mem} {r : Value} (h : cmpVal op k a v m = .ok (r, m1)) (m' : Mem) :
    m1 = m ∧ (∃ x, r = .int .int x) ∧ cmpVal op k a w m' = .ok (r, m') ∧ VR f n r r := by
  unfold cmpVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h ⊢
  cases ha : asIntOf k v m with
  | error e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨x, m2⟩ := x
    obtain ⟨rfl, rfl⟩ := asIntOf_ok ha
    obtain ⟨rfl, hx⟩ := hv.slim hk hch
    rw [ha] at h; cases h
    rw [asIntOf_self]
    exact ⟨rfl, ⟨_, rfl⟩, rfl, .int rfl (cmp_range op a x)⟩

theorem intVal_VR {f : AllocId → AllocId} {n : Nat} (b : Bool) : VR f n (intVal b) (intVal b) := by
  cases b <;> exact .int rfl (by decide)

/-! ## Operators on pointers -/

/-- Equality of pointers is one of their addresses (§6.5.9p6). -/
theorem ptrCmpVal_eq {op : DataModel.CmpOp} (ho : (op == .eq || op == .ne) = true) {p : Pointer} {v : Value}
    {m m1 : Mem} {r : Value} (h : ptrCmpVal op p v m = .ok (r, m1)) :
    m1 = m ∧ ∃ q, v = .ptr q ∧ r = .int .int (DataModel.cmp op (p.addr : Int) q.addr) := by
  unfold ptrCmpVal at h
  cases ha : asPtr v m with
  | error e => simp only [bind, StateT.bind, Except.bind, ha] at h; cases h
  | ok x =>
    obtain ⟨q, m2⟩ := x
    obtain ⟨rfl, rfl⟩ := asPtr_ok ha
    have heq : ∀ (c : Bool → Bool), (do
        let q ← asPtr (.ptr q)
        let m ← get
        return intVal (c (← liftUB (m.ptrEq p q))) : Act Value) m2 = .ok (r, m1) →
        m1 = m2 ∧ r = intVal (c (p.addr == q.addr)) := by
      intro c h
      simp only [bind, StateT.bind, Except.bind, ha, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at h
      cases he : m2.ptrEq p q with
      | error e => rw [he] at h; cases h
      | ok b => rw [he] at h; cases h; exact ⟨rfl, by rw [← ptrEq_ok he]⟩
    cases op with
    | eq =>
      obtain ⟨rfl, rfl⟩ := heq id h
      refine ⟨rfl, q, rfl, ?_⟩
      by_cases hpq : p.addr = q.addr <;> simp [intVal, DataModel.cmp, DataModel.cmpBool, hpq, Int.ofNat_inj]
    | ne =>
      obtain ⟨rfl, rfl⟩ := heq not h
      refine ⟨rfl, q, rfl, ?_⟩
      by_cases hpq : p.addr = q.addr <;> simp [intVal, DataModel.cmp, DataModel.cmpBool, hpq, Int.ofNat_inj]
    | _ => cases ho

theorem ptrCmpVal_rel {op : DataModel.CmpOp} (ho : (op == .eq || op == .ne) = false) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : MR X f m m') {p p' : Pointer} (hp : PtrR f m.allocs.length p p') {v w : Value}
    (hv : VR f m.allocs.length v w) {r : Value} (h : ptrCmpVal op p v m = .ok (r, m1)) :
    m1 = m ∧ (∃ x, r = .int .int x ∧ DataModel.ilp32.inRange .int x) ∧ ptrCmpVal op p' w m' = .ok (r, m') := by
  unfold ptrCmpVal at h ⊢
  cases ha : asPtr v m with
  | error e => simp only [bind, StateT.bind, Except.bind, ha] at h; cases h
  | ok x =>
    obtain ⟨q, m2⟩ := x
    obtain ⟨rfl, q', hq', hq⟩ := asPtr_rel hv ha m'
    have hrel : ∀ (op : DataModel.CmpOp), (do
        let q ← asPtr v
        let m ← get
        let (a, b) ← liftUB (m.order p q)
        return .int .int (DataModel.cmp op a b) : Act Value) m2 = .ok (r, m1) →
        m1 = m2 ∧ (∃ x, r = .int .int x ∧ DataModel.ilp32.inRange .int x) ∧ (do
          let q ← asPtr w
          let m ← get
          let (a, b) ← liftUB (m.order p' q)
          return .int .int (DataModel.cmp op a b) : Act Value) m' = .ok (r, m') := by
      intro op h
      simp only [bind, StateT.bind, Except.bind, ha, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure] at h
      cases he : m2.order p q with
      | error e => rw [he] at h; cases h
      | ok b =>
        rw [he] at h; cases h
        refine ⟨rfl, ⟨_, rfl, cmp_range _ _ _⟩, ?_⟩
        simp only [bind, StateT.bind, Except.bind, hq', get, getThe, MonadStateOf.get, StateT.get, pure,
          Except.pure, order_rel hr hp hq he]
        rfl
    cases op with
    | eq => cases ho
    | ne => cases ho
    | lt => exact hrel .lt h
    | le => exact hrel .le h
    | gt => exact hrel .gt h
    | ge => exact hrel .ge h

theorem ptrDiffVal_rel (hc : CtxR chk used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : MR X f m m') {p p' : Pointer}
    (hp : PtrR f m.allocs.length p p') {v w : Value} (hv : VR f m.allocs.length v w)
    {r : Value} (h : ptrDiffVal ctx t p v m = .ok (r, m1)) :
    m1 = m ∧ (∃ x, r = .int .long x ∧ DataModel.ilp32.inRange .long x) ∧
      ptrDiffVal ctx' (ty .ilp32 t) p' w m' = .ok (r, m') := by
  unfold ptrDiffVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h
  cases ha : asPtr v m with
  | error e => rw [ha] at h; cases h
  | ok x =>
    obtain ⟨q, m2⟩ := x
    obtain ⟨rfl, q', hq', hq⟩ := asPtr_rel hv ha m'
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
      cases hd : m2.dist p q s with
      | error e => rw [hd] at h; cases h
      | ok d =>
        rw [hd] at h
        simp only [liftUB, pure, StateT.pure, Except.pure] at h
        split at h
        · rename_i hrg
          cases h
          rw [hc.dm] at hin hrg
          refine ⟨rfl, ⟨_, rfl, of_decide_eq_true hrg⟩, ?_⟩
          simp only [bind, StateT.bind, Except.bind, hq', sizeAlignOf, hs2, pure, StateT.pure, Except.pure, get,
            getThe, MonadStateOf.get, hc.tc.dm, hp.addr, hq.addr]
          rw [ite_eq_right hin]
          simp only [StateT.bind, StateT.get, bind, Except.bind, StateT.pure, pure, Except.pure,
            dist_rel hr hp hq hd, liftUB, hrg, ite_true]
        · cases h

/-- The integer added to a pointer, which the lowering reduces to an
`int`: it is one, since the object is smaller than 2 GB (§6.5.6p8). -/
theorem ptrAdd_narrow {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {p q r : Pointer}
    (hq : PtrR f m.allocs.length p q) {n n' : Int} (hn : n' = n ∨ n' = Int.bmod n 4294967296) {s : Nat}
    (ho : m.ptrAdd p n s = .ok r) : ∃ r', m'.ptrAdd q n' s = .ok r' ∧ PtrR f m.allocs.length r r' := by
  rcases hn with rfl | rfl
  · exact ptrAdd_rel h hq ho
  by_cases hs0 : s = 0
  · subst hs0
    have : m'.ptrAdd q (Int.bmod n 4294967296) 0 = m'.ptrAdd q n 0 := by unfold Mem.ptrAdd; simp
    rw [this]; exact ptrAdd_rel h hq ho
  have he : Int.bmod n 4294967296 = n := by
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
      split at hr
      · cases hr
      rename_i h1 h2
      have hsm := h.small a (List.mem_of_getElem? (objectOf_ok hob).2.1)
      have hb : -2147483648 < n * s ∧ n * s < 2147483648 := by omega
      have hs1 : (1 : Int) ≤ s := by omega
      have hle : n.natAbs ≤ (n * s).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right _ (by omega)
      rw [Int.bmod_def]
      omega
  rw [he]; exact ptrAdd_rel h hq ho

theorem move_narrow {f : AllocId → AllocId} {m m' : Mem} (h : MR X f m m') {p q r : Pointer}
    (hq : PtrR f m.allocs.length p q) {n n' : Int} (hn : n' = n ∨ n' = Int.bmod n 4294967296) {s : Nat}
    (ho : m.move 32 p n s = .ok r) : ∃ r', m'.move 32 q n' s = .ok r' ∧ PtrR f m.allocs.length r r' := by
  rcases Mem.move_ok ho with ⟨hc, -⟩ | ha
  · rcases hn with rfl | rfl
    · exact move_rel h hq ho
    by_cases hs0 : s = 0
    · subst hs0
      have : m'.move 32 q (Int.bmod n 4294967296) 0 = m'.move 32 q n 0 := by unfold Mem.move Mem.ptrAdd; simp
      rw [this]; exact move_rel h hq ho
    obtain ⟨-, -, -, h1, h2⟩ := Mem.regionStep_ok hc
    have hle : n.natAbs ≤ (n * s).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have he : Int.bmod n 4294967296 = n := by
      rw [Int.bmod_def]
      omega
    rw [he]; exact move_rel h hq ho
  · obtain ⟨r', h1, h2⟩ := ptrAdd_narrow h hq hn ha
    exact ⟨r', Mem.move_of h1, h2⟩

theorem ptrAddVal_rel (hc : CtxR chk used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId}
    {m m1 m' : Mem} (hr : RR f m m') {p p' : Pointer} (hp : PtrR f m.allocs.length p p') {w : Value} {x x' : Int}
    (hw : w.num? = some x')
    (hx : x' = x ∨ x' = Int.bmod x 4294967296) {v r : Value}
    (hv : ∀ y, v.num? = some y → y = x) (h : ptrAddVal ctx t p v m = .ok (r, m1)) :
    m1 = m ∧ (∃ p, r = .ptr p) ∧
      Does L (ptrAddVal ctx' (ty .ilp32 t) p' w) m' fun r' m1' => VR f m.allocs.length r r' ∧ m1' = m' := by
  unfold ptrAddVal at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h
  cases hn : asInt v m with
  | error e => rw [hn] at h; cases h
  | ok z =>
    obtain ⟨y, m2⟩ := z
    obtain ⟨hy, rfl⟩ := Compiler.Kit.asInt_ok hn
    obtain rfl := hv y hy
    rw [hn] at h
    simp only at h
    cases hs : sizeAlign ctx.dm ctx.tenv t with
    | none => simp only [sizeAlignOf, hs] at h; cases h
    | some z =>
      obtain ⟨s, al⟩ := z
      have hs2 : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
        rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
      simp only [sizeAlignOf, hs, pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get] at h
      have hw32 : 8 * ctx.dm.sizeofPointer = 32 := by rw [hc.dm]; rfl
      rw [hw32] at h
      cases ho : m.move 32 p y s with
      | error e => rw [ho] at h; cases h
      | ok q =>
        rw [ho] at h; cases h
        obtain ⟨r', e, he⟩ := move_narrow hr.mr hp hx ho
        have hw32' : 8 * ctx'.dm.sizeofPointer = 32 := by rw [hc.tc.dm]; rfl
        refine ⟨rfl, ⟨q, rfl⟩, .ok (a := .ptr r') (m' := m') ?_ ⟨⟨r', rfl, he⟩, rfl⟩⟩
        simp only [bind, StateT.bind, Except.bind, Compiler.Kit.asInt_num hw, sizeAlignOf, hs2, pure, StateT.pure, Except.pure, get,
          getThe, MonadStateOf.get, StateT.get, hw32', e]
        rfl

end

end safecc.Front.Wide
