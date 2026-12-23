-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.ActVal

/-!
# Assignments, objects and calls on related memories

The actions of the interpreter that change the memory.
-/

namespace safecc.Front.Wide

open safecc.C safecc.C.Interp
open safecc.Compiler.Kit (bind_ok pure_ok)

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') X
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') X

theorem PostM.trans {f f1 : AllocId → AllocId} {m m1 m2 m2' : Mem} (h : Ext f m f1 m1) (h' : PM f1 m1 m2 m2') :
    PM f m m2 m2' := by
  obtain ⟨f2, h1, h2⟩ := h'
  exact ⟨f2, h1, h.trans h2⟩

/-! ## Assignments -/

/-- Simple assignment (§6.5.16.1). -/
theorem assignVal_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : q.addr = p.addr) {v w r : Value} (hv : VR v w)
    (hf : Fit t v) (h : assignVal ctx t p v m = .ok (r, m1)) :
    (∀ k, t = .int k → ∃ x, r = .int k x) ∧ ((∀ k, t ≠ .int k) → ∀ k x, r ≠ .int k x) ∧ r ≠ .missing ∧
      Does (assignVal ctx' (ty .ilp32 t) q w) m' fun r' m1' => VR r r' ∧ PM f m m1 m1' := by
  obtain ⟨u, m2, h1, h2⟩ := bind_ok h
  obtain ⟨g1, hwf⟩ := storeVal_rel hc ht hr hq hv hf h1
  obtain ⟨rfl, k1, k2, k3, -⟩ := loadVal_src hc.dm ht hwf h2
  refine ⟨k1, k2, k3, ?_⟩
  unfold assignVal
  refine g1.bind ?_
  rintro _ m2' ⟨f2, hr2, he2⟩
  obtain ⟨-, -, -, -, g5⟩ := loadVal_rel hc ht hr2 hq h2
  refine g5.mono ?_
  rintro w' _ ⟨rfl, hv'⟩
  exact ⟨hv', f2, hr2, he2⟩

/-- Compound assignment to a pointer (§6.5.16.2, §6.5.6p8). -/
theorem ptrAssignAddVal_rel (hc : CtxR used gs ctx ctx') {t : CType} (ht : tyOk t = true) {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : RR f m m') {post : Bool} {p q old old' : Pointer} (hq : q.addr = p.addr)
    (ho : old'.addr = old.addr) (hol : old.addr < 4294967296) {k' : IntKind} {x x' : Int}
    (hx : x' = x ∨ x' = Int.bmod x 4294967296) {v r : Value} (hv : ∀ k y, v = .int k y → y = x)
    (h : ptrAssignAddVal ctx t post p old v m = .ok (r, m1)) :
    (∃ p, r = .ptr p) ∧ Does (ptrAssignAddVal ctx' (ty .ilp32 t) post q old' (.int k' x')) m' fun r' m1' =>
      VR r r' ∧ PM f m m1 m1' := by
  have e : ∀ (c : Ctx Stmt) (t : CType) (p old : Pointer) (v : Value), ptrAssignAddVal c t post p old v =
      (do let r ← ptrAddVal c t old v
          let new ← asPtr r
          storeVal c (.pointer {} t) p (.ptr new)
          return .ptr (if post then old else new) : Act Value) := fun c t p old v => by
    unfold ptrAssignAddVal ptrAddVal
    funext m
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
    cases asInt v m with
    | error e => rfl
    | ok y =>
      simp only
      cases sizeAlignOf c t y.2 with
      | error e => rfl
      | ok z =>
        simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]
        cases z.2.ptrAdd old y.1 z.1.1 <;> rfl
  rw [e] at h ⊢
  obtain ⟨r1, m2, h1, h⟩ := bind_ok h
  obtain ⟨rfl, ⟨new, rfl⟩, g1⟩ := ptrAddVal_rel hc ht (k' := k') ho hx hr hv h1
  obtain ⟨n2, m3, h2, h⟩ := bind_ok h
  cases h2
  obtain ⟨u, m4, h3, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨⟨_, rfl⟩, g1.bind ?_⟩
  rintro w m1' ⟨⟨hnl, new', rfl, hn⟩, rfl⟩
  refine Does.bind (P := fun a m2' => a = new' ∧ m2' = m1') (.ok rfl ⟨rfl, rfl⟩) ?_
  rintro new' m1' ⟨rfl, rfl⟩
  have ht' : tyOk (.pointer {} t) = true := by simpa [tyOk] using ht
  obtain ⟨g2, -⟩ := storeVal_rel hc ht' hr hq (v := .ptr new) (w := .ptr new') ⟨hnl, new', rfl, hn⟩
    (fun _ _ _ e => by cases e) h3
  rw [ty_ptr] at g2
  refine g2.bind fun _ m1' hpm => Does.pure ⟨?_, hpm⟩
  cases post
  · exact ⟨hnl, new', rfl, hn⟩
  · exact ⟨hol, old', rfl, ho⟩

/-- An object gets an indeterminate value (§6.2.4p6). -/
theorem uninitVar_rel (hc : CtxR used gs ctx ctx') {env env' : Env} (he : EnvR env env') {x : Ident} {t : CType}
    (ht : tyOk t = true) {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m')
    (h : uninitVar ctx env x t m = .ok ((), m1)) :
    Does (uninitVar ctx' env' x (ty .ilp32 t)) m' fun _ => PM f m m1 := by
  unfold uninitVar at h ⊢
  obtain ⟨p, m2, h1, h4⟩ := bind_ok h
  clear h
  obtain ⟨rfl, q, h2, h3, -⟩ := lookupVar_rel hc he h1 m'
  refine Does.bind (.ok h2 (P := fun a m1' => a = q ∧ m1' = m') ⟨rfl, rfl⟩) ?_
  rintro q m' ⟨rfl, rfl⟩
  have e : ∀ (c : Ctx Stmt) (t : CType) (p : Pointer) (s al : Nat) (m : Mem),
      sizeAlign c.dm c.tenv t = some (s, al) →
      uninitAt c p t m = match m.storeBytes p (List.replicate s .uninit) al with
        | .ok m1 => .ok ((), m1)
        | .error u => .error (.ub u) := fun c t p s al m hs => by
    unfold uninitAt
    simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
      MonadStateOf.get, StateT.get]
    cases m.storeBytes p (List.replicate s .uninit) al <;> rfl
  cases hs : sizeAlign ctx.dm ctx.tenv t with
  | none => unfold uninitAt at h4; simp only [sizeAlignOf, hs, bind, StateT.bind, Except.bind] at h4; cases h4
  | some z =>
    obtain ⟨s, al⟩ := z
    rw [e ctx t p s al _ hs] at h4
    cases hb : m2.storeBytes p (List.replicate s .uninit) al with
    | error u => rw [hb] at h4; cases h4
    | ok m3 =>
      rw [hb] at h4; cases h4
      -- as a store of these bytes
      have hs' : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
        rw [hc.tc.dm, hc.size t ht, ← hc.dm]; exact hs
      obtain ⟨g1, g2⟩ := storeBytes_R hr h3 (.refl _) hb
      rcases g2 with ⟨m1', k1, k2⟩ | ⟨u, k1, k2⟩
      · exact .ok (by rw [e ctx' _ q s al _ hs', k1]) k2
      · exact .lim (e := .ub u) (by rw [e ctx' _ q s al _ hs', k1]) k2

end

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') ({} : Loc)
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') ({} : Loc)

/-! ## The objects of a block -/

/-- The new objects of a block: named by the environments, at the same
addresses, and `f1` maps their identifiers. -/
structure Allocs (f : AllocId → AllocId) (m : Mem) (r : Env × List AllocId) (m1 : Mem) (r' : Env × List AllocId)
    (m1' : Mem) : Prop where
  pm : ∃ f1, RR f1 m1 m1' ∧ Ext f m f1 m1 ∧ r'.2 = r.2.map f1
  env : EnvR r.1 r'.1
  ids : ∀ id ∈ r.2, ∃ a, m1.allocs[id]? = some a ∧ a.kind = .object

theorem allocObject_R {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {s al : Nat} {id : AllocId} {b : Nat}
    (h : allocObject s al m = .ok ((id, b), m1)) :
    (∃ a, m1.allocs[id]? = some a ∧ a.kind = .object) ∧ b < 4294967296 ∧
    ∃ id' m1' f1, allocObject s al m' = .ok ((id', b), m1') ∧ RR f1 m1 m1' ∧ Ext f m f1 m1 ∧ id' = f1 id := by
  obtain ⟨rfl, hg, hlen, ha, m1', h1, h2, h3⟩ := hr.mr.allocObject rfl h
  have hext : Ext f m (fun i => if i = m.allocs.length then m'.allocs.length else f i) m1 :=
    ⟨hg, fun i hi => by simp only [ite_eq_right (Nat.ne_of_lt hi)]⟩
  have hinv := h
  rw [allocObject_eq] at hinv
  have hb : b < 4294967296 ∧ m1.floor = m.floor ∧
      ∀ (id : Nat) a n, m1.allocs[id]? = some a → a.kind = .function n → a.live = true := by
    cases hm : m.alloc .object s al false with
    | none => rw [hm] at hinv; cases hinv
    | some r =>
      obtain ⟨m2, id2⟩ := r
      rw [hm] at hinv
      simp only [Except.ok.injEq, Prod.mk.injEq] at hinv
      obtain ⟨⟨hid, hb⟩, rfl⟩ := hinv
      obtain ⟨a, ha, hk⟩ := ha
      have hfl : m2.floor = m.floor := by
        unfold Mem.alloc at hm; dsimp only at hm; split at hm <;> cases hm; rfl
      refine ⟨?_, hfl, fun id b n hb hk' => ?_⟩
      · rw [hid] at hb
        have e : (m2.allocs[m.allocs.length]!).base = a.base := by rw [getElem!_def, ha]
        rw [e] at hb
        have hl : a.live = true := by
          obtain ⟨c, hc, -, -, hl, -⟩ := Mem.alloc_slot hm
          rw [hid, ha] at hc; cases hc; exact hl
        have := h3.fit0 ha hl
        have := h3.lim32
        omega
      · by_cases hlt : id < m.allocs.length
        · exact hr.live id b n (by rw [← Mem.alloc_preserves hm hlt]; exact hb) hk'
        · have := (List.getElem?_eq_some_iff.1 hb).1
          have : id = m.allocs.length := by omega
          subst this
          rw [ha] at hb; cases hb
          rw [hk] at hk'; cases hk'
  exact ⟨ha, hb.1, _, m1', _, h1, hr.step h3 hext h2 hb.2.2 hb.2.1, hext, by simp only [ite_true]⟩

theorem allocObjects_rel (hc : CtxR used gs ctx ctx') : ∀ (ds : List (Ident × CType)) (r0 r0' : Env × List AllocId)
    {f : AllocId → AllocId} {m m' m1 : Mem} {r : Env × List AllocId},
    RR f m m' → ds.all (fun d => tyOk d.2) = true → EnvR r0.1 r0'.1 → r0'.2 = r0.2.map f →
    (∀ id ∈ r0.2, ∃ a, m.allocs[id]? = some a ∧ a.kind = .object) →
    ds.foldlM (allocStep ctx) r0 m = .ok (r, m1) →
    Does ((ds.map fun d => (d.1, ty .ilp32 d.2)).foldlM (allocStep ctx') r0') m'
      (Allocs (ctx := ctx) (ctx' := ctx') f m r m1)
  | [], r0, r0', f, m, m', m1, r, hr, _, he, hi, ho, h => by
    cases h
    exact .ok (a := r0') (m' := m') rfl ⟨⟨f, hr, .refl f m, hi⟩, he, ho⟩
  | (x, t) :: ds, (env, ids), (env', ids'), f, m, m', m1, r, hr, hd, he, hi, ho, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hd
    simp only [List.foldlM_cons, List.map_cons] at h ⊢
    obtain ⟨r1, m2, h1, h2⟩ := bind_ok h
    simp only [allocStep] at h1
    obtain ⟨z, m3, e1, g1⟩ := bind_ok h1
    clear h1
    obtain ⟨s, al⟩ := z
    have hsz : sizeAlign ctx.dm ctx.tenv t = some (s, al) ∧ m3 = m := by
      unfold sizeAlignOf at e1
      cases hs : sizeAlign ctx.dm ctx.tenv t with
      | none => rw [hs] at e1; cases e1
      | some y => rw [hs] at e1; cases e1; exact ⟨rfl, rfl⟩
    obtain ⟨hs, rfl⟩ := hsz
    obtain ⟨y, m4, e2, g2⟩ := bind_ok g1
    clear g1
    obtain ⟨id, b⟩ := y
    obtain ⟨rfl, rfl⟩ := pure_ok g2
    obtain ⟨hob, hb, id', m2', f1, e3, hr1, hx1, hid⟩ := allocObject_R hr e2
    have hs' : sizeAlign ctx'.dm ctx'.tenv (ty .ilp32 t) = some (s, al) := by
      rw [hc.tc.dm, hc.size t hd.1, ← hc.dm]; exact hs
    refine Does.bind (P := fun r' m1' => r' = ((x, ⟨.alloc id', b⟩) :: env', id' :: ids') ∧ m1' = m2') (.ok ?_ ⟨rfl, rfl⟩) ?_
    · simp only [allocStep, sizeAlignOf, hs', bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, e3]
    rintro _ m2' ⟨rfl, rfl⟩
    have ho1 : ∀ i ∈ ids, ∃ a, m4.allocs[i]? = some a ∧ a.kind = .object := fun i hi => by
      obtain ⟨a, ha, hk⟩ := ho i hi
      obtain ⟨c, hc, -, hk'⟩ := hx1.grow.get i a ha
      exact ⟨c, hc, hk'.trans hk⟩
    refine (allocObjects_rel hc ds ((x, ⟨.alloc id, b⟩) :: env, id :: ids) ((x, ⟨.alloc id', b⟩) :: env', id' :: ids') hr1 hd.2 ⟨rfl, ⟨rfl, hb⟩, he⟩ ?_ ?_ h2).mono ?_
    · simp only [List.map_cons, hid]
      congr 1
      have hi : ids' = ids.map f := hi
      rw [hi]
      refine List.map_congr_left fun i hi' => (hx1.same i ?_).symm
      obtain ⟨a, ha, -⟩ := ho i hi'
      exact (List.getElem?_eq_some_iff.1 ha).1
    · intro i hi'
      rcases List.mem_cons.1 hi' with rfl | hi'
      · exact hob
      · exact ho1 i hi'
    · rintro r' m1' ⟨⟨f2, k1, k2, k3⟩, k4, k5⟩
      exact ⟨⟨f2, k1, hx1.trans k2, k3⟩, k4, k5⟩

/-- The lifetimes of objects end (§6.2.4p2). -/
theorem killAll_rel : ∀ (ids : List AllocId) {f : AllocId → AllocId} {m m' : Mem}, RR f m m' →
    (∀ id ∈ ids, ∃ a, m.allocs[id]? = some a ∧ a.kind = .object) →
    RR f (ids.foldl Mem.kill m) ((ids.map f).foldl Mem.kill m') ∧ Ext f m f (ids.foldl Mem.kill m)
  | [], f, m, m', hr, _ => ⟨hr, .refl f m⟩
  | id :: ids, f, m, m', hr, ho => by
    obtain ⟨a, ha, hk⟩ := ho id List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := hr.mr.kill (List.getElem?_eq_some_iff.1 ha).1
    have hget : ∀ {j : Nat} {b : Allocation}, (m.kill id).allocs[j]? = some b → ∃ c, m.allocs[j]? = some c ∧
        b.kind = c.kind ∧ (j ≠ id → b = c) := fun {j b} hb => by
      simp only [Mem.kill, List.getElem?_modify] at hb
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
      refine ⟨c, hc, by split <;> rfl, fun hj => ?_⟩
      rw [ite_eq_right (Ne.symm hj)]
    have hext : Ext f m f (m.kill id) := ⟨h2, fun _ _ => rfl⟩
    have hr1 : RR f (m.kill id) (m'.kill (f id)) := hr.step h1 hext h3 (fun j b n hb hkb => by
      obtain ⟨c, hc, hkc, hbc⟩ := hget hb
      by_cases hj : j = id
      · subst hj
        rw [ha] at hc; cases hc
        rw [hkc, hk] at hkb; cases hkb
      · rw [hbc hj] at hkb ⊢; exact hr.live j c n hc hkb) rfl
    obtain ⟨g1, g2⟩ := killAll_rel ids hr1 fun i hi => by
      obtain ⟨b, hb, hkb⟩ := ho i (List.mem_cons_of_mem _ hi)
      obtain ⟨c, hc, -, hkc⟩ := h2.get i b hb
      exact ⟨c, hc, hkc.trans hkb⟩
    exact ⟨g1, hext.trans g2⟩

/-- The end of a block whose body went from `m1` to `m2`. -/
theorem Allocs.kill {f f1 : AllocId → AllocId} {m m1 m1' m2 m2' : Mem} {r r' : Env × List AllocId}
    (h : Allocs (ctx := ctx) (ctx' := ctx') f m r m1 r' m1') (h2 : Ext f m f1 m1) (h3 : r'.2 = r.2.map f1)
    (hp : PM f1 m1 m2 m2') : PM f m (r.2.foldl Mem.kill m2) (r'.2.foldl Mem.kill m2') := by
  obtain ⟨f2, k1, k2⟩ := hp
  have ho : ∀ id ∈ r.2, ∃ a, m2.allocs[id]? = some a ∧ a.kind = .object := fun i hi => by
    obtain ⟨a, ha, hk⟩ := h.ids i hi
    obtain ⟨c, hc, -, hkc⟩ := k2.grow.get i a ha
    exact ⟨c, hc, hkc.trans hk⟩
  have e : r'.2 = r.2.map f2 := by
    rw [h3]
    refine List.map_congr_left fun i hi => (k2.same i ?_).symm
    obtain ⟨a, ha, -⟩ := h.ids i hi
    exact (List.getElem?_eq_some_iff.1 ha).1
  rw [e]
  obtain ⟨g1, g2⟩ := killAll_rel r.2 k1 ho
  exact ⟨f2, g1, (h2.trans k2).trans g2⟩

/-- The room for the frames is counted (§5.2.4.1). -/
theorem R.frames {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') (n n' : Nat) (hn : n' = n) :
    RR f { m with frames := n } { m' with frames := n' } :=
  { mr := { h.mr with frames := by simpa using hn }
    base := ⟨h.base.limit, h.base.funs⟩
    funs := h.funs, live := h.live, floor := h.floor, limit := h.limit }

/-! ## Calls and returns -/

theorem tys_map (ts : List CType) : tys .ilp32 ts = ts.map (ty .ilp32) := by
  induction ts with
  | nil => simp [tys]
  | cons t ts ih => simp [tys, ih]

theorem ty_fun (r : CType) (ps : List CType) (v : Bool) :
    ty .ilp32 (.function r ps v) = .function (ty .ilp32 r) (ps.map (ty .ilp32)) v := by
  rw [ty, tys_map]

theorem fn_type (fd : FunDef) : (fn .ilp32 fd).type = ty .ilp32 fd.type := by
  simp [Fun.type, fn, ty_fun, Function.comp_def]

/-- The values of the arguments of a call. -/
def VRs : List Value → List Value → Prop
  | [], [] => True
  | v :: vs, w :: ws => VR v w ∧ VRs vs ws
  | _, _ => False

theorem VRs.length : ∀ {vs ws : List Value}, VRs vs ws → ws.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [VRs.length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The arguments fit the parameters. -/
def Fits : List CType → List Value → Prop
  | t :: ts, v :: vs => Fit t v ∧ Fits ts vs
  | _, _ => True

/-- The arguments are stored in the parameters (§6.9.1p10). -/
theorem storeArgs_rel (hc : CtxR used gs ctx ctx') {env env' : Env} (he : EnvR env env') :
    ∀ (ps : List (Ident × CType)) (vs ws : List Value) {f : AllocId → AllocId} {m m' m1 : Mem} {u : PUnit},
    RR f m m' → ps.all (fun d => tyOk d.2) = true → VRs vs ws → Fits (ps.map (·.2)) vs →
    forIn (ps.zip vs) PUnit.unit (fun x _ =>
      match x with
      | ((x, t), v) =>
        match env.lookup x with
        | some p => do
          storeVal ctx t p v
          pure (ForInStep.yield PUnit.unit)
        | none => do
          stuck "parameter"
          pure (ForInStep.yield PUnit.unit) : _ → _ → Act _) m = .ok (u, m1) →
    Does (forIn ((ps.map fun d => (d.1, ty .ilp32 d.2)).zip ws) PUnit.unit (fun x _ =>
      match x with
      | ((x, t), v) =>
        match env'.lookup x with
        | some p => do
          storeVal ctx' t p v
          pure (ForInStep.yield PUnit.unit)
        | none => do
          stuck "parameter"
          pure (ForInStep.yield PUnit.unit) : _ → _ → Act _)) m' fun _ => PM f m m1
  | [], vs, ws, f, m, m', m1, u, hr, _, _, _, h => by
    simp only [List.zip_nil_left, List.forIn_nil] at h
    cases h
    simp only [List.map_nil, List.zip_nil_left, List.forIn_nil]
    exact .ok (a := PUnit.unit) (m' := m') rfl (.refl hr)
  | _ :: _, [], [], f, m, m', m1, u, hr, _, _, _, h => by
    simp only [List.zip_nil_right, List.forIn_nil] at h
    cases h
    simp only [List.zip_nil_right, List.forIn_nil]
    exact .ok (a := PUnit.unit) (m' := m') rfl (.refl hr)
  | (x, t) :: ps, v :: vs, w :: ws, f, m, m', m1, u, hr, ht, hv, hf, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.forIn_cons, List.map_cons] at h ⊢
    obtain ⟨st, m2, h1, h2⟩ := bind_ok h
    rcases he.lookup (x := x) with ⟨e1, e2⟩ | ⟨p, q, e1, e2, e3, e4⟩
    · rw [e1] at h1
      obtain ⟨_, _, h3, -⟩ := bind_ok h1
      cases h3
    · simp only [e1] at h1
      simp only [e2]
      obtain ⟨y, m3, h3, h4⟩ := bind_ok h1
      obtain ⟨rfl, rfl⟩ := pure_ok h4
      obtain ⟨g1, -⟩ := storeVal_rel hc ht.1 hr e3 hv.1 hf.1 h3
      refine Does.bind (Does.bind g1 (Q := fun a m1' => a = ForInStep.yield PUnit.unit ∧ PM f m m3 m1')
        fun _ m1' hp => Does.pure ⟨rfl, hp⟩) ?_
      rintro _ m2' ⟨rfl, f1, hr1, hx1⟩
      exact (storeArgs_rel hc he ps vs ws hr1 ht.2 hv.2 hf.2 h2).mono fun _ _ hp => .trans hx1 hp
  | _ :: _, [], _ :: _, _, _, _, _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h, _, _ => h.elim

/-- The call of a function: the same one (§6.5.2.2p1), with the arguments
in its parameters. -/
theorem enterFun_rel (hc : CtxR used gs ctx ctx') {fty : CType} (hfty : tyOk fty = true) {fv fw : Value}
    (hfv : VR fv fw) {vs ws : List Value} (hvs : VRs vs ws)
    (hfit : ∀ r ps v, fty = .function r ps v → Fits ps vs) {f : AllocId → AllocId} {m m' m1 : Mem}
    (hr : RR f m m') {r : FunDef × Env × List AllocId} (h : enterFun ctx fty fv vs m = .ok (r, m1)) :
    fty = r.1.type ∧ okFn .ilp32 ctx.mainName r.1 = true ∧
      (∀ g ∈ Fp.calleesS (fn .ilp32 r.1).body, g ∈ used) ∧ (∀ g ∈ gensS .ilp32 r.1.body, g ∈ gs) ∧
      Does (enterFun ctx' (ty .ilp32 fty) fw ws) m' fun r' m1' => r'.1 = fn .ilp32 r.1 ∧
        Allocs (ctx := ctx) (ctx' := ctx') f m r.2 m1 r'.2 m1' := by
  unfold enterFun at h
  obtain ⟨p, m3, h3, h1⟩ := bind_ok h
  obtain ⟨fd, m2, h4, h2⟩ := bind_ok h1
  obtain ⟨rfl, hlt, q, hq1, hq⟩ := asPtr_rel hfv h3 m'
  obtain ⟨x, m4, h5, h6⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok h6
  clear h h1 h2 h6
  -- the function that is found
  have hfind : ∃ id a, p.prov = .alloc id ∧ ctx.funcs.lookup id = some fd ∧ m3.allocs[id]? = some a ∧
      a.base = p.addr ∧ pushFrame ctx fd m3 = .ok ((), m2) := by
    unfold lookupFun at h4
    cases hp : p.prov with
    | empty => simp only [hp] at h4; cases h4
    | alloc id =>
      simp only [hp] at h4
      obtain ⟨m5, m6, e1, h4⟩ := bind_ok h4
      cases e1
      cases hfu : ctx.funcs.lookup id with
      | none => simp only [hfu] at h4; cases h4
      | some fd' =>
        cases ha : m3.allocs[id]? with
        | none => simp only [hfu, ha] at h4; cases h4
        | some a =>
          simp only [hfu, ha] at h4
          split at h4
          · rename_i hb
            obtain ⟨u, m7, e2, h4⟩ := bind_ok h4
            obtain ⟨rfl, rfl⟩ := pure_ok h4
            exact ⟨id, a, rfl, hfu, ha, by simpa using hb, e2⟩
          · cases h4
  obtain ⟨id, a, hprov, hfu, ha, hbase, hpush⟩ := hfind
  obtain ⟨hroom, rfl⟩ := Compiler.Kit.pushFrame_ok hpush
  obtain ⟨hfid, a', n, ha', hkind⟩ := hr.funs id fd hfu
  rw [ha] at ha'; cases ha'
  have hlive := hr.live id a n ha hkind
  -- its type is the one of the call
  have hbp := h5
  unfold bindParams at hbp
  have htyp : ¬ ((fd.type != fty) = true ∨ (fd.params.length != vs.length) = true) := by
    intro hh; rw [ite_eq_left hh] at hbp; cases hbp
  have hfe : fty = fd.type := by
    by_cases he : fd.type = fty
    · exact he.symm
    · exact absurd (.inl (by simpa using he)) htyp
  rcases hc.funcs id fd hfu with hdum | ⟨hok, hfu', hcal, hgen⟩
  · -- no program calls a dummy
    exfalso
    unfold Dummy at hdum
    rw [hfe, Fun.type, hdum] at hfty
    simp [tyOk, S] at hfty
  refine ⟨hfe, hok, hcal, hgen, ?_⟩
  have hpar : fd.params.all (fun d => tyOk d.2) = true := by
    simp only [okFn, Bool.and_eq_true] at hok; exact hok.1.1.2
  rw [ite_eq_right htyp] at hbp
  obtain ⟨y, m6, h7, h8⟩ := bind_ok hbp
  obtain ⟨u, m7, h9, h10⟩ := bind_ok h8
  obtain ⟨rfl, rfl⟩ := pure_ok h10
  -- the lowered program finds the same function, or fails
  have hname : (fn .ilp32 fd).name = fd.name := rfl
  have hpush' : pushFrame ctx' (fn .ilp32 fd) m' =
      .ok ((), { m' with frames := m'.frames + ctx'.platform.frame (fn .ilp32 fd).name }) := by
    have : ¬ ctx'.platform.frameRoom < m'.frames + ctx'.platform.frame (fn .ilp32 fd).name := by
      rw [hc.platform, hname, show m'.frames = m3.frames from hr.mr.frames]; omega
    simp [pushFrame, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, this, set, StateT.set, MonadStateOf.set]
  have hlook : Does (lookupFun ctx' q) m' fun g m1' => g = fn .ilp32 fd ∧
      m1' = { m' with frames := m'.frames + ctx'.platform.frame (fn .ilp32 fd).name } := by
    unfold lookupFun
    split
    · rename_i j hj
      refine Does.bind (P := fun a m1' => a = m' ∧ m1' = m') (.ok rfl ⟨rfl, rfl⟩) ?_
      rintro _ m'' ⟨rfl, hm⟩
      subst hm
      split
      · rename_i g b hg hb
        split
        · rename_i hbb
          have hbb : b.base = q.addr := by simpa using hbb
          -- the allocations are the same
          have hjid : j = id := by
            by_cases hbl : b.live = true
            · obtain ⟨h, -⟩ := hr.mr.same ha hlive hb hbl (x := p.addr) (by omega) (by omega) (by omega) (by omega)
              exact h.trans hfid
            · obtain ⟨fd', hg'⟩ := hc.funcs' j g hg
              obtain ⟨hfj, c, n', hcj, hck⟩ := hr.funs j fd' hg'
              obtain ⟨b', hb', hab⟩ := hr.mr.get j c hcj
              rw [hfj, hb] at hb'; cases hb'
              exact absurd (hab.live.trans (hr.live j c n' hcj hck)) hbl
          subst hjid
          rw [hfu'] at hg; cases hg
          refine .ok (a := fn .ilp32 fd) ?_ ⟨rfl, rfl⟩
          simp only [bind, StateT.bind, Except.bind, hpush']; rfl
        · exact .lim (e := .ub .notAFunction) rfl trivial
      · exact .lim (e := .ub .notAFunction) rfl trivial
    · exact .lim (e := .ub .notAFunction) rfl trivial
  have hlen : ws.length = vs.length := hvs.length
  have hbp' : ¬ (((fn .ilp32 fd).type != ty .ilp32 fty) = true ∨
      ((fn .ilp32 fd).params.length != ws.length) = true) := by
    rw [fn_type, hfe, hlen]
    simp only [fn, List.length_map, bne_self_eq_false, Bool.false_eq_true, false_or]
    intro hh; exact htyp (.inr hh)
  have hr1 := hr.frames (m3.frames + ctx.platform.frame fd.name) (m'.frames + ctx'.platform.frame (fn .ilp32 fd).name)
    (by rw [hc.platform, hname, show m'.frames = m3.frames from hr.mr.frames])
  have e0 : ∀ (c : Ctx Stmt) ds, allocObjects c [] ds = ds.foldlM (allocStep c) ([], []) := fun _ _ => rfl
  rw [e0] at h7
  have g1 := allocObjects_rel hc fd.params ([], []) ([], []) hr1 hpar trivial rfl (by simp) h7
  have hfits : Fits (fd.params.map (·.2)) vs := hfit fd.ret _ false (by rw [hfe]; rfl)
  -- the frame is not one of the allocations
  have hext0 : Ext f m3 f { m3 with frames := m3.frames + ctx.platform.frame fd.name } :=
    ⟨⟨fun _ a ha => ⟨a, ha, rfl, rfl⟩, rfl⟩, fun _ _ => rfl⟩
  unfold enterFun
  refine Does.bind (P := fun a m1' => a = q ∧ m1' = m') (.ok hq1 ⟨rfl, rfl⟩) ?_
  rintro q m' ⟨rfl, rfl⟩
  refine hlook.bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Does.bind (P := fun r' m1' => Allocs (ctx := ctx) (ctx' := ctx') f m3 y m7 r' m1') ?_ ?_
  · unfold bindParams
    rw [ite_eq_right hbp', e0]
    refine g1.bind ?_
    rintro ⟨env', ids'⟩ m2' ⟨⟨f1, k1, k2, k3⟩, k4, k5⟩
    refine Does.bind (storeArgs_rel hc k4 fd.params vs ws k1 hpar hvs hfits h9) ?_
    rintro _ m3' ⟨f2, l1, l2⟩
    refine Does.pure ⟨⟨f2, l1, (hext0.trans k2).trans l2, ?_⟩, k4, fun i hi => ?_⟩
    · rw [k3]
      refine List.map_congr_left fun i hi => (l2.same i ?_).symm
      obtain ⟨a, ha, -⟩ := k5 i hi
      exact (List.getElem?_eq_some_iff.1 ha).1
    · obtain ⟨a, ha, hk⟩ := k5 i hi
      obtain ⟨c, hc, -, hkc⟩ := l2.grow.get i a ha
      exact ⟨c, hc, hkc.trans hk⟩
  · rintro r' m1' ha
    exact Does.pure ⟨rfl, ha⟩

/-- How a statement ended, in the two programs. -/
def OutR : Outcome → Outcome → Prop
  | .normal, o => o = .normal
  | .brk, o => o = .brk
  | .cont, o => o = .cont
  | .ret none, o => o = .ret none
  | .ret (some v), o => ∃ w, o = .ret (some w) ∧ VR v w
  | .goto l, o => o = .goto l

/-- The value of a call has the return type (§6.8.6.4p3, §6.9.1p12). -/
def KT (t : CType) : Value → Prop
  | .int k _ => t = .int k
  | .missing => True
  | _ => ∀ k, t ≠ .int k

theorem PostM.frames {f : AllocId → AllocId} {m m1 m1' : Mem} (h : PM f m m1 m1') (n n' : Nat) (hn : n' = n) :
    PM f m { m1 with frames := n } { m1' with frames := n' } := by
  obtain ⟨f1, h1, h2⟩ := h
  exact ⟨f1, h1.frames n n' hn, h2.trans ⟨⟨fun _ a ha => ⟨a, ha, rfl, rfl⟩, rfl⟩, fun _ _ => rfl⟩⟩

theorem ty_void {t : CType} (ht : tyOk t = true) : ty .ilp32 t = .void ↔ t = .void := by
  cases t with
  | int k => rw [ty_int]; split <;> simp [S]
  | float k => simp [tyOk] at ht
  | _ => simp [ty]

theorem PostM.frames_eq {f : AllocId → AllocId} {m m1 m1' : Mem} (h : PM f m m1 m1') : m1'.frames = m1.frames := by
  obtain ⟨f1, h1, -⟩ := h
  exact h1.mr.frames

/-- A returned value has the return type of the lowered function. -/
theorem retCheck_rel {t : CType} (hok : retOk t = true) (hv : t ≠ .void) (ht : tyOk t = true) {v w : Value}
    (h : VR v w) {m m1 : Mem} {u : Unit} (hc : retCheck t v m = .ok (u, m1)) :
    m1 = m ∧ KT t v ∧ retCheck (ty .ilp32 t) w = pure () := by
  cases t with
  | int k =>
    cases v with
    | int k' x =>
      by_cases hk : k' = k
      · subst hk
        unfold retCheck at hc
        simp only [ite_true] at hc
        cases hc
        refine ⟨rfl, rfl, ?_⟩
        rw [ty_int]
        by_cases hw : wide .ilp32 k' = true
        · obtain ⟨⟨bs, rfl, -⟩, -⟩ := h.wide hw
          rw [ite_eq_left hw]; rfl
        · obtain ⟨rfl, -⟩ := h.slim (by simpa using hw)
          rw [ite_eq_right hw]
          unfold retCheck; simp only [ite_true]
      · unfold retCheck at hc; simp only [hk, ite_false] at hc; cases hc
    | _ => cases hc
  | pointer q t =>
    cases v with
    | ptr p =>
      cases hc
      obtain ⟨-, q', rfl, -⟩ := h
      exact ⟨rfl, nofun, by rw [ty_ptr]; rfl⟩
    | _ => cases hc
  | composite k tg =>
    cases v with
    | agg bs =>
      cases hc
      obtain ⟨cs, rfl, -⟩ := h
      exact ⟨rfl, nofun, by rw [ty_comp]; rfl⟩
    | _ => cases hc
  | void => exact absurd rfl hv
  | _ => simp [retOk] at hok

/-- The return from a function (§6.8.6.4). -/
theorem leaveFun_rel (hc : CtxR used gs ctx ctx') {fd : FunDef} (hok : okFn .ilp32 ctx.mainName fd = true)
    {f : AllocId → AllocId} {m m1 m1' m2 m2' m3 : Mem} {r r' : Env × List AllocId}
    (ha : Allocs (ctx := ctx) (ctx' := ctx') f m r m1 r' m1') {out out' : Outcome} (ho : OutR out out')
    (hrv : ∀ v, out = .ret (some v) → fd.ret ≠ .void)
    {f1 : AllocId → AllocId} (hx : Ext f m f1 m1) (hi : r'.2 = r.2.map f1) (hpm : PM f1 m1 m2 m2') {v : Value}
    (h : leaveFun ctx fd r.2 out m2 = .ok (v, m3)) :
    KT fd.ret v ∧ Does (leaveFun ctx' (fn .ilp32 fd) r'.2 out') m2' fun w m3' => VR v w ∧ PM f m m3 m3' := by
  simp only [okFn, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hro, hrt⟩, -⟩, -⟩, hmain⟩ := hok
  have hfr : m2'.frames - ctx'.platform.frame (fn .ilp32 fd).name = m2.frames - ctx.platform.frame fd.name := by
    rw [hpm.frames_eq, hc.platform]; rfl
  have hk := ha.kill hx hi (hpm.frames _ _ hfr)
  generalize e1 : r.2.foldl Mem.kill { m2 with frames := m2.frames - ctx.platform.frame fd.name } = mk at hk
  generalize e2 : r'.2.foldl Mem.kill { m2' with
    frames := m2'.frames - ctx'.platform.frame (fn .ilp32 fd).name } = mk' at hk
  have hs : ∀ (o : Outcome), leaveFun ctx fd r.2 o m2 = (match o with
      | .ret (some v) => do retCheck fd.ret v; pure v
      | .ret none | .normal =>
        if fd.ret == .void then pure .void
        else if fd.name == ctx.mainName then pure (.int .int 0)
        else pure .missing
      | .brk | .cont => stuck "break or continue outside a loop"
      | .goto l => stuck s!"goto to an undefined label {l}" : Act Value) mk := fun o => by rw [← e1]; rfl
  have ht : ∀ (o : Outcome), leaveFun ctx' (fn .ilp32 fd) r'.2 o m2' = (match o with
      | .ret (some v) => do retCheck (ty .ilp32 fd.ret) v; pure v
      | .ret none | .normal =>
        if ty .ilp32 fd.ret == .void then pure .void
        else if fd.name == ctx'.mainName then pure (.int .int 0)
        else pure .missing
      | .brk | .cont => stuck "break or continue outside a loop"
      | .goto l => stuck s!"goto to an undefined label {l}" : Act Value) mk' := fun o => by rw [← e2]; rfl
  have hnone : (if fd.ret == .void then pure .void else if fd.name == ctx.mainName then pure (.int .int 0)
      else pure .missing : Act Value) mk = .ok (v, m3) → KT fd.ret v ∧
      Does (if ty .ilp32 fd.ret == .void then pure .void else if fd.name == ctx'.mainName then pure (.int .int 0)
        else pure .missing : Act Value) mk' fun w m3' => VR v w ∧ PM f m m3 m3' := by
    intro h
    have hiff : (ty .ilp32 fd.ret == .void) = (fd.ret == .void) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ty_void hrt
    rw [hiff, hc.mainName]
    by_cases hv : (fd.ret == .void) = true
    · rw [ite_eq_left hv] at h ⊢
      cases h
      refine ⟨?_, .ok (a := .void) (m' := mk') rfl ⟨show VR .void .void from rfl, hk⟩⟩
      have hv : fd.ret = .void := by simpa using hv
      rw [hv]; exact nofun
    · rw [ite_eq_right hv] at h ⊢
      by_cases hmn : (fd.name == ctx.mainName) = true
      · rw [ite_eq_left hmn] at h ⊢
        cases h
        have hri : fd.ret = I := by
          rcases Bool.or_eq_true _ _ ▸ hmain with h | h
          · have hmn : fd.name = ctx.mainName := by simpa using hmn
            rw [hmn] at h; simp at h
          · simpa using h
        exact ⟨hri, .ok (a := .int .int 0) (m' := mk') rfl ⟨.int rfl (by decide), hk⟩⟩
      · rw [ite_eq_right hmn] at h ⊢
        cases h
        exact ⟨trivial, .ok (a := .missing) (m' := mk') rfl ⟨show VR .missing .missing from rfl, hk⟩⟩
  unfold Does
  rw [hs] at h
  rw [ht]
  cases out with
  | normal => obtain rfl := ho; exact hnone h
  | ret o =>
    cases o with
    | none => obtain rfl := ho; exact hnone h
    | some v0 =>
      obtain ⟨w, rfl, hvw⟩ := ho
      obtain ⟨u, m4, h1, h2⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      obtain ⟨rfl, k1, k2⟩ := retCheck_rel hro (hrv v0 rfl) hrt hvw h1
      refine ⟨k1, .inr ⟨w, mk', ?_, hvw, hk⟩⟩
      simp only [k2]; rfl
  | brk => cases h
  | cont => cases h
  | goto l => cases h

end

section
variable {used : List Ident} {gs : List Gen} {ctx ctx' : Ctx Stmt} {X : Loc}

local notation "RR" => R (ctx := ctx) (ctx' := ctx') X
local notation "PM" => PostM (ctx := ctx) (ctx' := ctx') X

/-! ## Volatile objects of 32 bits or less -/

theorem emit_R {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') (e : Event) :
    PM f m { m with events := e :: m.events } { m' with events := e :: m'.events } :=
  ⟨f, { mr := { h.mr with events := by simp only [h.mr.events] }
        base := ⟨h.base.limit, h.base.funs⟩
        funs := h.funs, live := h.live, floor := h.floor, limit := h.limit },
    ⟨⟨fun _ a ha => ⟨a, ha, rfl, rfl⟩, rfl⟩, fun _ _ => rfl⟩⟩

theorem emit_R' {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m') (e : Event) :
    PM f m { m with events := e :: m.events } { m' with events := e :: m.events } := by
  have := emit_R h e
  rw [h.mr.events] at this
  exact this

/-- No object is where a device is. -/
theorem not_device (hc : CtxR used gs ctx ctx') {f : AllocId → AllocId} {m m' : Mem} (h : RR f m m')
    {b z : Nat} (h3 : max 4096 m.floor ≤ b ∧ b + z < m.limit) {x s : Nat} (hs : 0 < s)
    (h1 : b ≤ x) (h2 : x + s ≤ b + z) : inDevice ctx.platform x s = false := by
  cases hd : inDevice ctx.platform x s with
  | false => rfl
  | true =>
    have h4 := h.limit
    have h5 := h.floor
    rcases hc.devices x s hs hd with h6 | h6
    · rw [h5] at h3; omega
    · omega

theorem isDevice_eq (hc : CtxR used gs ctx ctx') {p q : Pointer} (hq : q.addr = p.addr) (s : Nat)
    (hp : p.prov = .empty) (hq' : q.prov = .empty) : isDeviceAccess ctx' q s = isDeviceAccess ctx p s := by
  unfold isDeviceAccess; rw [hc.platform, hq, hp, hq']

theorem sizeOf_pos (k : IntKind) : 0 < DataModel.ilp32.sizeOf k := by cases k <;> decide

/-- An access through a pointer with the provenance of an object to where
a device is fails. -/
theorem check_device (hc : CtxR used gs ctx ctx') {f : AllocId → AllocId} {m m' : Mem} (hr : RR f m m')
    {p q : Pointer} {s : Nat} (hs0 : 0 < s) (hq : q.addr = p.addr)
    (hin : inDevice ctx.platform p.addr s = true) (hpq : ¬ q.prov = .empty) (al : Nat) :
    ∃ u, m'.check q s al = .error u ∧ Lim (.ub u) := by
  unfold Mem.check
  cases hqp : q.prov with
  | empty => exact absurd hqp hpq
  | alloc i =>
    simp only
    cases hb : m'.allocs[i]? with
    | none => exact ⟨_, rfl, trivial⟩
    | some b =>
      simp only
      by_cases h1 : b.live = true
      · rw [ite_eq_right (by simp [h1])]
        by_cases h2 : b.kind = .object
        · rw [ite_eq_right (by simp [h2])]
          by_cases h3 : q.addr < b.base ∨ b.base + b.size < q.addr + s
          · rw [ite_eq_left h3]; exact ⟨_, rfl, trivial⟩
          · exfalso
            have := not_device hc hr (hr.mr.fit i b hb h1) hs0 (x := p.addr) (by omega) (by omega)
            rw [this] at hin; cases hin
        · rw [ite_eq_left (by simpa using h2)]; exact ⟨_, rfl, trivial⟩
      · rw [ite_eq_left (by simpa using h1)]; exact ⟨_, rfl, trivial⟩

/-- A volatile read (§6.7.3p7). -/
theorem volatileLoad_rel (hc : CtxR used gs ctx ctx') {k : IntKind} (hk : wide .ilp32 k = false)
    {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : q.addr = p.addr) {r : Value}
    (h : volatileLoad ctx k p m = .ok (r, m1)) :
    (∃ x, r = .int k x) ∧ Does (volatileLoad ctx' k q) m' fun r' m1' => VR r r' ∧ PM f m m1 m1' := by
  have ht : tyOk (.int k) = true := rfl
  have hty : ty .ilp32 (.int k) = .int k := by rw [ty_int, hk]; rfl
  generalize hs : DataModel.ilp32.sizeOf k = s
  have hs0 : 0 < s := hs ▸ sizeOf_pos k
  -- the two ways an access goes, for any context of this data model
  have hdev : ∀ (c : Ctx Stmt), c.dm = .ilp32 → ∀ (p : Pointer) (m : Mem), isDeviceAccess c p s = true →
      volatileLoad c k p m = (if s ≠ 0 ∧ p.addr % s ≠ 0 then .error (.ub .misaligned) else
        if k = .bool then (if deviceBits c.platform m.events.reverse p.addr s ≤ 1 then
          .ok (.int k (deviceBits c.platform m.events.reverse p.addr s),
            { m with events := .vread p.addr s (deviceBits c.platform m.events.reverse p.addr s) :: m.events })
          else .error (.ub .uninitialized))
        else .ok (.int k (DataModel.ilp32.convert k (deviceBits c.platform m.events.reverse p.addr s)),
          { m with events := (.vread p.addr s (
              DataModel.ilp32.convert k (deviceBits c.platform m.events.reverse p.addr s))) :: m.events })) := by
    intro c hd p m hda
    unfold volatileLoad
    simp only [sizeAlignOf, sizeAlign, hd, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hda,
      ite_true]
    split
    · rfl
    · simp only [get, getThe, MonadStateOf.get]
      split
      · split <;> (rename_i h2; simp only [StateT.bind, StateT.get, bind, Except.bind, pure, Except.pure, h2,
          ite_true, ite_false]; rfl)
      · rfl
  have hobj : ∀ (c : Ctx Stmt), c.dm = .ilp32 → ∀ (p : Pointer), isDeviceAccess c p s = false →
      volatileLoad c k p = (do
        let v ← loadVal c (.int k) p
        let x ← asInt v
        emit (.vread p.addr s x)
        return .int k x) := by
    intro c hd p hda
    unfold volatileLoad
    funext m
    simp only [sizeAlignOf, sizeAlign, hd, hs, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, hda,
      Bool.false_eq_true, ite_false]
  cases hd : isDeviceAccess ctx p s with
  | true =>
    rw [hdev ctx hc.dm p m hd] at h
    have hin : inDevice ctx.platform p.addr s = true := by
      unfold isDeviceAccess at hd; simp only [Bool.and_eq_true] at hd; exact hd.2
    by_cases hpq : q.prov = .empty
    · have hd' : isDeviceAccess ctx' q s = true := by
        unfold isDeviceAccess; rw [hc.platform, hq, hpq, hin]; rfl
      have h' := hdev ctx' hc.tc.dm q m' hd'
      rw [hc.platform, hr.mr.events, hq] at h'
      split at h
      · cases h
      rename_i hal
      rw [ite_eq_right hal] at h'
      split at h
      · rename_i hkb
        split at h
        · rename_i hle
          cases h
          rw [ite_eq_left hkb, ite_eq_left hle] at h'
          refine ⟨⟨_, rfl⟩, .ok h' ⟨.int hk ?_, ?_⟩⟩
          · subst hkb
            simp only [DataModel.inRange, DataModel.minValue, DataModel.maxValue, DataModel.isSigned,
              DataModel.width, Bool.false_eq_true, ite_false]
            omega
          · exact emit_R' hr _
        · cases h
      · rename_i hkb
        cases h
        rw [ite_eq_right hkb] at h'
        exact ⟨⟨_, rfl⟩, .ok h' ⟨.int hk (conv_range k _), by exact emit_R' hr _⟩⟩
    · -- a pointer into an object: it has no such address
      have hd' : isDeviceAccess ctx' q s = false := by
        unfold isDeviceAccess
        cases hqp : q.prov with
        | empty => exact absurd hqp hpq
        | alloc i => rfl
      refine ⟨?_, ?_⟩
      · split at h
        · cases h
        · split at h
          · split at h
            · cases h; exact ⟨_, rfl⟩
            · cases h
          · cases h; exact ⟨_, rfl⟩
      · rw [hobj ctx' hc.tc.dm q hd']
        refine .inl ?_
        have hchk := check_device hc hr hs0 hq hin hpq s
        obtain ⟨u, h1, h2⟩ := hchk
        refine ⟨.ub u, ?_, h2⟩
        have : loadVal ctx' (.int k) q m' = .error (.ub u) := by
          unfold loadVal Mem.loadBytes
          simp only [sizeAlignOf, sizeAlign, hc.tc.dm, hs, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure, get, getThe, MonadStateOf.get, StateT.get, h1]
          rfl
        simp only [bind, StateT.bind, Except.bind, this]
  | false =>
    rw [hobj ctx hc.dm p hd] at h
    obtain ⟨v, m2, h1, h2⟩ := bind_ok h
    obtain ⟨x, m3, h3, h4⟩ := bind_ok h2
    obtain ⟨u, m4, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    cases h5
    obtain ⟨rfl, g1, -, -, s', al', bs, hsz, hlb, -⟩ := loadVal_src hc.dm ht hr.mr.wf h1
    obtain ⟨y, rfl⟩ := g1 k rfl
    cases h3
    refine ⟨⟨_, rfl⟩, ?_⟩
    have hd' : isDeviceAccess ctx' q s = false := by
      unfold isDeviceAccess
      rw [hc.platform, hq]
      -- the access reaches an object
      have hsz' : s' = s := by
        simp only [sizeAlign, hc.dm, hs, Option.some.injEq, Prod.mk.injEq] at hsz; exact hsz.1.symm
      have hin : inDevice ctx.platform p.addr s = false := by
        unfold Mem.loadBytes at hlb
        simp only [bind, Except.bind] at hlb
        split at hlb
        · cases hlb
        rename_i z hz
        obtain ⟨a, ha, -, hl, -, hb1, hb2, -⟩ := Mem.check_some hz
        exact not_device hc hr (hr.mr.fit0 ha hl) hs0 hb1 (by rw [← hsz']; exact hb2)
      rw [hin, Bool.and_false]
    rw [hobj ctx' hc.tc.dm q hd']
    have g5 := (loadVal_rel hc ht hr hq h1).2.2.2.2
    rw [hty] at g5
    refine g5.bind ?_
    rintro w m' ⟨rfl, hv⟩
    obtain ⟨rfl, hin⟩ := hv.slim hk
    refine .ok (a := .int k x) (m' := { m' with events := .vread q.addr s x :: m'.events }) rfl ⟨.int hk hin, ?_⟩
    rw [hq]; exact emit_R hr _

/-- A volatile write (§6.7.3p7). -/
theorem volatileStore_rel (hc : CtxR used gs ctx ctx') {k : IntKind} (hk : wide .ilp32 k = false)
    {f : AllocId → AllocId} {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : q.addr = p.addr)
    {v w r : Value} (hv : VR v w) (hs : Slim v) (h : volatileStore ctx k p v m = .ok (r, m1)) :
    (∃ x, r = .int k x) ∧ Does (volatileStore ctx' k q w) m' fun r' m1' => VR r r' ∧ PM f m m1 m1' := by
  have ht : tyOk (.int k) = true := rfl
  have hty : ty .ilp32 (.int k) = .int k := by rw [ty_int, hk]; rfl
  cases v with
  | int k' y =>
    obtain ⟨rfl, -⟩ := hv.slim (hs k' y rfl)
    generalize hsz : DataModel.ilp32.sizeOf k = s
    have hs0 : 0 < s := hsz ▸ sizeOf_pos k
    generalize hx : DataModel.ilp32.convert k y = x
    have hxr : DataModel.ilp32.inRange k x := hx ▸ conv_range k y
    have hdev : ∀ (c : Ctx Stmt), c.dm = .ilp32 → ∀ (p : Pointer) (m : Mem), isDeviceAccess c p s = true →
        volatileStore c k p (.int k' y) m = (if s ≠ 0 ∧ p.addr % s ≠ 0 then .error (.ub .misaligned) else
          .ok (.int k x, { m with events := (.vwrite p.addr s x) :: m.events })) := by
      intro c hd p m hda
      unfold volatileStore
      simp only [sizeAlignOf, sizeAlign, hd, hsz, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        asInt, hx, hda, ite_true]
      split <;> rfl
    have hobj : ∀ (c : Ctx Stmt), c.dm = .ilp32 → ∀ (p : Pointer), isDeviceAccess c p s = false →
        volatileStore c k p (.int k' y) = (do
          storeVal c (.int k) p (.int k x)
          emit (.vwrite p.addr s x)
          return .int k x) := by
      intro c hd p hda
      unfold volatileStore
      funext m
      simp only [sizeAlignOf, sizeAlign, hd, hsz, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        asInt, hx, hda, Bool.false_eq_true, ite_false]
    cases hd : isDeviceAccess ctx p s with
    | true =>
      rw [hdev ctx hc.dm p m hd] at h
      have hin : inDevice ctx.platform p.addr s = true := by
        unfold isDeviceAccess at hd; simp only [Bool.and_eq_true] at hd; exact hd.2
      split at h
      · cases h
      rename_i hal
      cases h
      refine ⟨⟨_, rfl⟩, ?_⟩
      by_cases hpq : q.prov = .empty
      · have hd' : isDeviceAccess ctx' q s = true := by
          unfold isDeviceAccess; rw [hc.platform, hq, hpq, hin]; rfl
        have h' := hdev ctx' hc.tc.dm q m' hd'
        rw [hq, ite_eq_right hal] at h'
        exact .ok h' ⟨.int hk hxr, emit_R hr _⟩
      · have hd' : isDeviceAccess ctx' q s = false := by
          unfold isDeviceAccess
          cases hqp : q.prov with
          | empty => exact absurd hqp hpq
          | alloc i => rfl
        rw [hobj ctx' hc.tc.dm q hd']
        obtain ⟨u, h1, h2⟩ := check_device hc hr hs0 hq hin hpq s
        refine .inl ⟨.ub u, ?_, h2⟩
        have : storeVal ctx' (.int k) q (.int k x) m' = .error (.ub u) := by
          rw [storeVal_eq]
          have hl : (Mem.encodeInt s (DataModel.ilp32.convert k x)).length = s := by
            simp [Mem.encodeInt, Mem.leBytes_length]
          simp only [sizeAlignOf, sizeAlign, hc.tc.dm, hsz, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure, encodeVal, get, getThe, MonadStateOf.get, StateT.get, Mem.storeBytes, hl, h1, liftUB]
          rfl
        simp only [bind, StateT.bind, Except.bind, this]
    | false =>
      rw [hobj ctx hc.dm p hd] at h
      obtain ⟨u, m2, h1, h2⟩ := bind_ok h
      obtain ⟨u', m3, h3, h4⟩ := bind_ok h2
      obtain ⟨rfl, rfl⟩ := pure_ok h4
      cases h3
      refine ⟨⟨_, rfl⟩, ?_⟩
      have hd' : isDeviceAccess ctx' q s = false := by
        unfold isDeviceAccess
        rw [hc.platform, hq]
        have hin : inDevice ctx.platform p.addr s = false := by
          rw [storeVal_eq] at h1
          have hl : (Mem.encodeInt s (DataModel.ilp32.convert k x)).length = s := by
            simp [Mem.encodeInt, Mem.leBytes_length]
          simp only [sizeAlignOf, sizeAlign, hc.dm, hsz, bind, StateT.bind, Except.bind, pure, StateT.pure,
            Except.pure, encodeVal, get, getThe, MonadStateOf.get, StateT.get, Mem.storeBytes, hl] at h1
          cases hz : m.check p s s with
          | error e => rw [hz] at h1; cases h1
          | ok z =>
            obtain ⟨a, ha, -, hl, -, hb1, hb2, -⟩ := Mem.check_some hz
            exact not_device hc hr (hr.mr.fit0 ha hl) hs0 hb1 hb2
        rw [hin, Bool.and_false]
      rw [hobj ctx' hc.tc.dm q hd']
      have hfit : Fit (.int k) (.int k x) := fun _ _ _ e1 e2 => by cases e1; cases e2; rfl
      obtain ⟨g1, -⟩ := storeVal_rel hc ht hr hq (.int hk hxr) hfit h1
      rw [hty] at g1
      refine g1.bind ?_
      rintro _ m2' ⟨f1, hr1, hx1⟩
      refine .ok (a := .int k x) (m' := { m2' with events := .vwrite q.addr s x :: m2'.events }) rfl
        ⟨.int hk hxr, ?_⟩
      rw [hq]; exact .trans hx1 (emit_R hr1 _)
  | _ =>
    unfold volatileStore at h
    simp only [sizeAlignOf, sizeAlign, hc.dm, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
    cases h

/-! ## Compound assignment and `switch` at narrow kinds -/

theorem assignOpVal_rel (hc : CtxR used gs ctx ctx') {lk ck : IntKind} (hl : wide .ilp32 lk = false)
    (hk : wide .ilp32 ck = false) {op : DataModel.ArithOp} {post : Bool} {f : AllocId → AllocId}
    {m m' m1 : Mem} (hr : RR f m m') {p q : Pointer} (hq : q.addr = p.addr) {v w : Value}
    (hv : if op.isShift then ∀ k' x, v = .int k' x → ∃ k'', w = .int k'' x else VR v w) {old : Int} {m0 : Mem}
    (h0 : loadInt ctx lk p m = .ok (old, m0)) {r : Value}
    (h : assignOpVal ctx lk op ck post p old v m0 = .ok (r, m1)) :
    (∃ x, r = .int lk x) ∧ Does (do let o ← loadInt ctx' lk q; assignOpVal ctx' lk op ck post q o w) m' fun r' m1' =>
      VR r r' ∧ PM f m m1 m1' := by
  have ht : tyOk (.int lk) = true := rfl
  have hty : ty .ilp32 (.int lk) = .int lk := by rw [ty_int, hl]; rfl
  unfold loadInt at h0
  obtain ⟨o, m2, h1, h2⟩ := bind_ok h0
  obtain ⟨rfl, g1, -⟩ := loadVal_src hc.dm ht hr.mr.wf h1
  obtain ⟨y, rfl⟩ := g1 lk rfl
  cases h2
  have g5 := (loadVal_rel hc ht hr hq h1).2.2.2.2
  rw [hty] at g5
  -- the operator, the conversion and the store
  have e : ∀ (c : Ctx Stmt), c.dm = .ilp32 → ∀ (p : Pointer) (v : Value), assignOpVal c lk op ck post p old v =
      (do let r ← binopVal c op ck (DataModel.ilp32.convert ck old) v
          let res ← asInt r
          storeVal c (.int lk) p (.int lk (DataModel.ilp32.convert lk res))
          return .int lk (if post then old else DataModel.ilp32.convert lk res) : Act Value) := by
    intro c hd p v
    unfold assignOpVal binopVal
    funext m
    simp only [bind, StateT.bind, Except.bind, hd, pure, StateT.pure, Except.pure]
    cases (if op.isShift = true then asInt v else asIntOf ck v : Act Int) m with
    | error e => rfl
    | ok z =>
      simp only
      cases liftUB (DataModel.ilp32.arith op ck (DataModel.ilp32.convert ck old) z.1) z.2 <;> rfl
  rw [e ctx hc.dm] at h
  obtain ⟨r1, m3, h3, h4⟩ := bind_ok h
  obtain ⟨res, m4, h5, h6⟩ := bind_ok h4
  obtain ⟨u, m5, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := pure_ok h8
  obtain ⟨rfl, ⟨z, rfl⟩, h3', -⟩ := binopVal_rel hc hk (conv_range ck old) hv h3 m'
  cases h5
  refine ⟨⟨_, rfl⟩, ?_⟩
  unfold loadInt
  refine Does.bind (P := fun o m1' => (o = old ∧ m1' = m') ∧ DataModel.ilp32.inRange lk old) ?_ ?_
  · refine g5.bind ?_
    rintro w' m' ⟨rfl, hvw⟩
    obtain ⟨rfl, hor⟩ := hvw.slim hl
    exact .ok rfl ⟨⟨rfl, rfl⟩, hor⟩
  rintro _ m' ⟨⟨rfl, rfl⟩, hor⟩
  rw [e ctx' hc.tc.dm]
  refine Does.bind (P := fun o m1' => o = .int ck res ∧ m1' = m') (.ok h3' ⟨rfl, rfl⟩) ?_
  rintro _ m' ⟨rfl, rfl⟩
  refine Does.bind (P := fun o m1' => o = res ∧ m1' = m') (.ok rfl ⟨rfl, rfl⟩) ?_
  rintro _ m' ⟨rfl, rfl⟩
  have hfit : ∀ x, Fit (.int lk) (.int lk x) := fun _ _ _ _ e1 e2 => by cases e1; cases e2; rfl
  obtain ⟨g6, -⟩ := storeVal_rel hc ht hr hq (.int hl (conv_range lk _)) (hfit _) h7
  rw [hty] at g6
  refine g6.bind fun _ m1' hpm => Does.pure ⟨?_, hpm⟩
  cases post
  · exact .int hl (conv_range lk _)
  · exact .int hl hor

end

end safecc.Front.Wide
