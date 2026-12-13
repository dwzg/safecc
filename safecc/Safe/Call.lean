-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Elem
import safecc.C.Events

/-!
# The safe profile: declarations and calls

The objects a block declares and the parameters a call binds, against the
scopes the check gives them (`declVars`): a declaration gives the block
unassigned objects of their own (§6.2.4p6), and a call gives the function
its parameters, each assigned the value of its argument (§6.5.2.2p4,
§6.9.1p10). Leaving either ends the lifetime of these objects only.
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

/-! ## The scope of a list of declarations -/

section

variable {dm : DataModel} {tenv : TypeEnv}

theorem declVar_cases {b : Bool} {x : Ident} {t : CType} {v : Var}
    (h : declVar dm tenv b x t = some v) :
    (∃ k, t = .int k ∧ v = { name := x, kind := k, init := b }) ∨
      (b = false ∧ okType dm tenv depth t = true ∧
        v = { name := x, kind := .int, init := false, agg := some t }) := by
  unfold declVar at h
  split at h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · split at h
    · rename_i hc; cases h; exact .inr ⟨hc.1, hc.2, rfl⟩
    · cases h

theorem declVar_name {b : Bool} {x : Ident} {t : CType} {v : Var}
    (h : declVar dm tenv b x t = some v) : v.name = x := by
  rcases declVar_cases h with ⟨k, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

theorem declVars_cons {b : Bool} {x : Ident} {t : CType} {ds : List (Ident × CType)} {vs : List Var}
    (h : declVars dm tenv b ((x, t) :: ds) = .ok vs) :
    ∃ v vs', declVar dm tenv b x t = some v ∧ declVars dm tenv b ds = .ok vs' ∧
      vs = vs' ++ [v] := by
  simp only [declVars] at h
  split at h
  · rename_i v hv
    simp only [bind, Except.bind] at h
    cases hd : declVars dm tenv b ds with
    | error e => rw [hd] at h; cases h
    | ok vs' => rw [hd] at h; cases h; exact ⟨v, vs', hv, rfl, rfl⟩
  · cases h

/-- Parameters are integer objects. -/
theorem declVars_int : ∀ {ds : List (Ident × CType)} {vs : List Var} {x : Ident}
    {t : CType}, declVars dm tenv true ds = .ok vs → (x, t) ∈ ds → ∃ k, t = .int k
  | [], _, _, _, _, hm => by cases hm
  | (y, t') :: ds, vs, x, t, h, hm => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      rcases declVar_cases hv with ⟨k, rfl, -⟩ | ⟨hb, -⟩
      · exact ⟨k, rfl⟩
      · cases hb
    · exact declVars_int hd hm

theorem declVars_names {b : Bool} : ∀ {ds : List (Ident × CType)} {vs : List Var},
    declVars dm tenv b ds = .ok vs → vs.map (·.name) = (ds.map (·.1)).reverse
  | [], _, h => by cases h; rfl
  | (x, t) :: ds, vs, h => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    simp [declVars_names hd, declVar_name hv]

/-- The parameters of a function as a block would declare them. -/
theorem declVars_flag : ∀ {ds : List (Ident × CType)} {vs : List Var},
    declVars dm tenv true ds = .ok vs →
    declVars dm tenv false ds = .ok (vs.map fun v => { v with init := false })
  | [], _, h => by cases h; rfl
  | (x, t) :: ds, vs, h => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    rcases declVar_cases hv with ⟨k, rfl, rfl⟩ | ⟨hb, -⟩
    · simp [declVars, declVar, declVars_flag hd, bind, Except.bind]
    · cases hb

/-- A declared name of an integer object denotes the object of its
declaration. -/
theorem declVars_find {b : Bool} : ∀ {ds : List (Ident × CType)} {vs : List Var} {x : Ident}
    {k : IntKind}, declVars dm tenv b ds = .ok vs → (ds.map (·.1)).Nodup →
    (x, CType.int k) ∈ ds → ∃ w, Scope.find vs x = some w ∧ w.kind = k ∧ w.agg = none ∧ w.ro = false
  | [], _, _, _, _, _, hm => by cases hm
  | (y, t) :: ds, vs, x, k, h, hnd, hm => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Scope.find, List.find?_append]
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      have hnone : List.find? (fun v : Var => v.name == y) vs' = none := by
        rw [List.find?_eq_none]
        intro w hw hwx
        have : w.name ∈ vs'.map (·.name) := List.mem_map_of_mem hw
        rw [declVars_names hd, List.mem_reverse] at this
        exact hnd.1 (beq_iff_eq.1 hwx ▸ this)
      rcases declVar_cases hv with ⟨k', e', rfl⟩ | ⟨-, -, rfl⟩
      · cases e'; simp [hnone]
      · simp [declVar] at hv
    · obtain ⟨w, hw, hk⟩ := declVars_find hd hnd.2 hm
      simp only [Scope.find] at hw
      exact ⟨w, by simp [hw], hk⟩

end

/-! ## Assigning every object of a scope -/

theorem find_assign : ∀ {Γ : Scope} {x y : Ident} {w : Var}, Γ.find x = some w →
    ∃ w', (Γ.assign y).find x = some w' ∧ w'.kind = w.kind ∧ w'.agg = w.agg ∧ w'.ro = w.ro
  | [], _, _, _, h => by simp [Scope.find] at h
  | v :: Γ, x, y, w, h => by
    simp only [Scope.find, List.find?_cons] at h
    by_cases hvy : (v.name == y) = true
    · simp only [Scope.assign, hvy, ↓reduceIte, Scope.find, List.find?_cons]
      by_cases hvx : (v.name == x) = true
      · rw [hvx] at h; cases h; exact ⟨{ v with init := true }, by simp only [hvx], rfl, rfl, rfl⟩
      · have hvx' : (v.name == x) = false := by simpa using hvx
        rw [hvx'] at h
        exact ⟨w, by simp only [hvx']; exact h, rfl, rfl, rfl⟩
    · have hvy' : (v.name == y) = false := by simpa using hvy
      simp only [Scope.assign, hvy', Bool.false_eq_true, ↓reduceIte, Scope.find, List.find?_cons]
      by_cases hvx : (v.name == x) = true
      · rw [hvx] at h; cases h; exact ⟨_, by simp only [hvx], rfl, rfl, rfl⟩
      · have hvx' : (v.name == x) = false := by simpa using hvx
        rw [hvx'] at h
        obtain ⟨w', hw', hk⟩ := find_assign (y := y) (Γ := Γ) h
        exact ⟨w', by simp only [hvx']; exact hw', hk⟩

/-- The scope with every object assigned. -/
def allInit (Γ : Scope) : Scope := Γ.map fun v => { v with init := true }

theorem assign_names : ∀ (Γ : Scope) (x : Ident), (Γ.assign x).map (·.name) = Γ.map (·.name)
  | [], _ => rfl
  | v :: Γ, x => by
    simp only [Scope.assign]
    split
    · rfl
    · simp [assign_names Γ x]

theorem allInit_assign : ∀ (Γ : Scope) (x : Ident), allInit (Γ.assign x) = allInit Γ
  | [], _ => rfl
  | v :: Γ, x => by
    simp only [Scope.assign]
    split
    · rfl
    · simp only [allInit, List.map_cons, List.cons.injEq, true_and]
      exact allInit_assign Γ x

/-- After an assignment to `x`, the object named `x` is assigned, and
every object assigned before still is. -/
theorem assign_mem : ∀ {Γ : Scope} {x : Ident} {w : Var}, (Γ.map (·.name)).Nodup →
    w ∈ Γ.assign x → (w.name = x → w.init = true) ∧ ∃ v ∈ Γ, w.name = v.name ∧ (v.init = true → w.init = true)
  | [], _, _, _, h => by cases h
  | v :: Γ, x, w, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [Scope.assign] at h
    split at h
    · rename_i hvx
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨fun _ => rfl, v, List.mem_cons_self, rfl, fun _ => rfl⟩
      · refine ⟨fun hw => ?_, w, List.mem_cons_of_mem _ h, rfl, id⟩
        exact absurd (List.mem_map_of_mem (f := (·.name)) h) (by
          rw [hw, ← beq_iff_eq.1 hvx]; exact hnd.1)
    · rename_i hvx
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨fun hw => absurd (beq_iff_eq.2 hw) hvx, w, List.mem_cons_self, rfl, id⟩
      · obtain ⟨h1, v', hv', h2⟩ := assign_mem hnd.2 h
        exact ⟨h1, v', List.mem_cons_of_mem _ hv', h2⟩

theorem le_allInit_map (b : Bool) : ∀ ps : Scope,
    Le ps (allInit (ps.map fun v => { v with init := b }))
  | [] => trivial
  | _ :: ps => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, le_allInit_map b ps⟩

theorem le_allInit_self : ∀ {Γ : Scope}, (∀ v ∈ Γ, v.init = true) → Le (allInit Γ) Γ
  | [], _ => trivial
  | v :: _, h =>
    ⟨rfl, rfl, rfl, rfl, fun _ => h v List.mem_cons_self,
      fun i _ => Var.has_init (h v List.mem_cons_self) i,
      le_allInit_self fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

/-- The scope after assignments to the names `xs`, in order. -/
def assignAll (Γ : Scope) (xs : List Ident) : Scope := xs.foldl Scope.assign Γ

/-- Once every name of a scope has been assigned, every object is. -/
theorem le_assignAll : ∀ (xs : List Ident) (Γ : Scope), (Γ.map (·.name)).Nodup →
    (∀ v ∈ Γ, v.name ∈ xs ∨ v.init = true) → Le (allInit Γ) (assignAll Γ xs)
  | [], Γ, _, h => le_allInit_self fun v hv => (h v hv).resolve_left (by simp)
  | x :: xs, Γ, hnd, h => by
    have := le_assignAll xs (Γ.assign x) (by rw [assign_names]; exact hnd) fun w hw => by
      obtain ⟨h1, v, hv, hn, hi⟩ := assign_mem hnd hw
      rcases h v hv with hx | hx
      · rcases List.mem_cons.1 hx with e | hx
        · exact .inr (h1 (hn.trans e))
        · exact .inl (hn ▸ hx)
      · exact .inr (hi hx)
    rw [allInit_assign] at this
    exact this

/-! ## Declarations -/

variable {B : Type} {ctx : Ctx B}

/-- The typing with the type of one more allocation. -/
def setTy (Θ : Typing) (id : AllocId) (T : CType) : Typing := fun i => if i = id then T else Θ i

theorem setTy_self (Θ : Typing) (id : AllocId) (T : CType) : setTy Θ id T id = T := by
  simp [setTy]

theorem setTy_ne (Θ : Typing) {i id : AllocId} (T : CType) (h : i ≠ id) : setTy Θ id T i = Θ i := by
  simp [setTy, h]

/-- What a block's declarations give: the environment extended by as many
objects, of which the block's scope holds under a typing that gives the
new allocations their types and the old ones the types they had; all
beyond the allocations there were, none of which has changed. -/
def Declared (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat)
    (decls : List (Ident × CType)) (vs : List Var)
    (Γ : Scope) (env tl : Env) (ids0 : List AllocId) (m : Mem) (r : Env × List AllocId)
    (m' : Mem) : Prop :=
  ∃ (Θ' : Typing) (news : Env), (∀ i, i < m.allocs.length → Θ' i = Θ i) ∧
    r.1 = news ++ env ∧ news.length = decls.length ∧
    Vars dm tenv Θ' n m' (vs ++ Γ) (r.1 ++ tl) ∧
    m.allocs.length ≤ m'.allocs.length ∧
    (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
    (∀ i ∈ r.2, i ∈ ids0 ∨ m.allocs.length ≤ i) ∧
    (∀ i ∈ ids r.1, i ∈ ids env ∨ m.allocs.length ≤ i)

theorem allocFold {dm : DataModel} {tenv : TypeEnv} {n : Nat} (hpos : ∀ k, 0 < dm.sizeOf k)
    (f : Env × List AllocId → Ident × CType → Act (Env × List AllocId))
    (hf : ∀ env ids x t m s a, sizeAlign dm tenv t = some (s, a) → f (env, ids) (x, t) m =
      (allocObject s a >>= fun r =>
        pure ((x, ⟨.alloc r.1, r.2⟩) :: env, r.1 :: ids)) m) :
    ∀ (decls : List (Ident × CType)) (vs : List Var) (Γ : Scope) (env tl : Env)
      (ids0 : List AllocId) (Θ : Typing) (m : Mem), declVars dm tenv false decls = .ok vs →
      Vars dm tenv Θ n m Γ (env ++ tl) → n ≤ m.allocs.length →
      m.limit ≤ 2 ^ (8 * dm.sizeofPointer) →
      OkA (decls.foldlM f (env, ids0) m) (Declared dm tenv Θ n decls vs Γ env tl ids0 m)
  | [], vs, Γ, env, tl, ids0, Θ, m, hd, hv, _, _ => by
    cases hd
    exact ⟨Θ, [], fun _ _ => rfl, rfl, rfl, hv, Nat.le_refl _, fun _ _ => rfl, rfl,
      fun i hi => .inl hi, fun i hi => .inl hi⟩
  | (x, t) :: ds, vs, Γ, env, tl, ids0, Θ, m, hd, hv, hn, hlim => by
    obtain ⟨v, vs', hdv, hds, rfl⟩ := declVars_cons hd
    rw [List.foldlM_cons]
    have hty := setTy_self Θ m.allocs.length v.ty
    have hold : ∀ i, i < m.allocs.length → setTy Θ m.allocs.length v.ty i = Θ i :=
      fun i hi => setTy_ne Θ v.ty (Nat.ne_of_lt hi)
    have h1 : OkA (f (env, ids0) (x, t) m) (fun r m1 => ∃ base,
        r = ((x, ⟨.alloc m.allocs.length, base⟩) :: env, m.allocs.length :: ids0) ∧
        Slot dm tenv (setTy Θ m.allocs.length v.ty) n m1 v m.allocs.length
          ⟨.alloc m.allocs.length, base⟩ ∧
        m1.allocs.length = m.allocs.length + 1 ∧
        (∀ j, j < m.allocs.length → m1.allocs[j]? = m.allocs[j]?) ∧ m1.limit = m.limit) := by
      rcases declVar_cases hdv with ⟨k, rfl, rfl⟩ | ⟨-, hok, rfl⟩
      · rw [hf _ _ _ _ _ _ _ (rfl : sizeAlign dm tenv (.int k) = some (dm.sizeOf k, dm.sizeOf k))]
        refine OkA.bind (allocObject_agg (tenv := tenv) hpos (okType_int k) rfl m hlim) ?_
        rintro ⟨id, base⟩ m1 ⟨hid, hh, hlen, hpres, hl⟩
        dsimp only at hid hh
        subst hid
        exact ⟨base, rfl, Slot.ofInt rfl hty hh, hlen, hpres, hl⟩
      · obtain ⟨S, A, hS⟩ := (okType_wf _ _ hok).size
        have hnp : ∀ q U, t ≠ .pointer q U := fun q U e => by
          rw [e, okType_pointer] at hok
          cases hok
        rw [hf _ _ _ _ _ _ _ hS]
        refine OkA.bind (allocObject_agg hpos hok hS m hlim) ?_
        rintro ⟨id, base⟩ m1 ⟨hid, hh, hlen, hpres, hl⟩
        dsimp only at hid hh
        subst hid
        exact ⟨base, rfl,
          Slot.ofHoldsG rfl hnp hty (hh.mono fun o _ _ e => by simp [Var.has] at e), hlen,
          hpres, hl⟩
    refine OkA.bind h1 ?_
    rintro _ m1 ⟨base, rfl, hh, hlen, hpres, hl1⟩
    have hv1 : Vars dm tenv (setTy Θ m.allocs.length v.ty) n m1 (v :: Γ)
        ((x, ⟨.alloc m.allocs.length, base⟩) :: (env ++ tl)) :=
      ⟨declVar_name hdv, ⟨_, hh, fun hi => Nat.lt_irrefl _ (hv.ids_lt _ hi)⟩,
        (hv.of_eq (fun i hi => hpres i (hv.ids_lt i hi)) fun i hi => hpres i (by omega)).retype
          (fun i hi => hold i (hv.ids_lt i hi)) fun i hi => hold i (by omega)⟩
    refine (allocFold hpos f hf ds vs' _ ((x, ⟨.alloc m.allocs.length, base⟩) :: env) tl
      (m.allocs.length :: ids0) _ m1 hds hv1 (by omega) (by rw [hl1]; exact hlim)).mono ?_
    rintro r m2 ⟨Θ2, news, hΘ2, hr, hnl, hvs, hle, hsame, hlim2, hids, henv⟩
    refine ⟨Θ2, news ++ [(x, ⟨.alloc m.allocs.length, base⟩)],
      fun i hi => (hΘ2 i (by omega)).trans (hold i hi), by simp [hr], by simp [hnl],
      by simpa using hvs, by omega, fun j hj => (hsame j (by omega)).trans (hpres j hj),
      hlim2.trans hl1, fun i hi => ?_, fun i hi => ?_⟩
    · rcases hids i hi with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (Nat.le_refl _)
        · exact .inl h
      · exact .inr (by omega)
    · rcases henv i hi with h | h
      · simp only [ids, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inr (Nat.le_refl _)
        · exact .inl h
      · exact .inr (by omega)

/-- The declarations of a block (§6.8.2, §6.2.4p6). -/
theorem allocObjects_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {decls : List (Ident × CType)}
    {vs : List Var} {Γ : Scope} {env tl : Env} {Θ : Typing} {n : Nat} {m : Mem}
    (hd : declVars ctx.dm ctx.tenv false decls = .ok vs)
    (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ tl)) (hn : n ≤ m.allocs.length)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (allocObjects ctx env decls m) (Declared ctx.dm ctx.tenv Θ n decls vs Γ env tl [] m) := by
  unfold allocObjects
  refine allocFold (tenv := ctx.tenv) hpos _ (fun env ids x t m s a h => ?_) decls vs Γ env tl []
    Θ m hd hv hn hlim
  show (sizeAlignOf ctx t >>= _) m = _
  unfold sizeAlignOf
  rw [h]
  rfl

/-! ## The end of a lifetime -/

theorem kill_allocs (m : Mem) (id : AllocId) : (m.kill id).allocs.length = m.allocs.length ∧
    ∀ j, j ≠ id → (m.kill id).allocs[j]? = m.allocs[j]? := by
  refine ⟨by simp [Mem.kill], fun j hj => ?_⟩
  simp [Mem.kill, Ne.symm hj]

theorem killAll_allocs : ∀ (ids : List AllocId) (m : Mem),
    (ids.foldl Mem.kill m).allocs.length = m.allocs.length ∧
      ∀ j, j ∉ ids → (ids.foldl Mem.kill m).allocs[j]? = m.allocs[j]?
  | [], _ => ⟨rfl, fun _ _ => rfl⟩
  | id :: ids, m => by
    obtain ⟨h1, h2⟩ := killAll_allocs ids (m.kill id)
    obtain ⟨k1, k2⟩ := kill_allocs m id
    exact ⟨h1.trans k1, fun j hj => (h2 j fun h => hj (List.mem_cons_of_mem _ h)).trans
      (k2 j fun e => hj (e ▸ List.mem_cons_self))⟩

theorem killAll_eq (ids : List AllocId) (m : Mem) :
    killAll ids m = .ok ((), ids.foldl Mem.kill m) := rfl

/-! ## Calls -/

/-- The function a name designates is found, and its frame taken if there
is room (§6.5.2.2p1, §5.2.4.1). -/
theorem lookupFun_spec {p : Pointer} {id : AllocId} {fd : Fun B} {a : Allocation} {m : Mem}
    (hp : p.prov = .alloc id) (hf : ctx.funcs.lookup id = some fd) (ha : m.allocs[id]? = some a)
    (hb : a.base = p.addr) :
    OkA (lookupFun ctx p m) (fun f m' => f = fd ∧ m'.allocs = m.allocs ∧ m'.limit = m.limit) := by
  unfold lookupFun
  simp only [hp]
  refine OkA.eq_bind (a := m) (m1 := m) rfl ?_
  simp only [hf, ha, hb, beq_self_eq_true, ↓reduceIte]
  refine OkA.bind (P := fun _ m' => m'.allocs = m.allocs ∧ m'.limit = m.limit) ?_
    (fun _ _ h => ⟨rfl, h⟩)
  unfold pushFrame
  refine OkA.eq_bind (a := m) (m1 := m) rfl ?_
  by_cases hroom : ctx.platform.frameRoom < m.frames + ctx.platform.frame fd.name
  · simp only [hroom, ↓reduceIte]
    exact (show BenignF Fault.outOfMemory from trivial)
  · simp only [hroom, ↓reduceIte]
    exact (⟨rfl, rfl⟩ : m.allocs = m.allocs ∧ m.limit = m.limit)

/-- Storing the arguments in the parameters, one after the other
(§6.9.1p10). -/
theorem bindLoop {env : Env} {Θ : Typing} {n : Nat}
    (f : (Ident × CType) × Value → PUnit → Act (ForInStep PUnit))
    (hf : ∀ x k v p r m, env.lookup x = some p → f ((x, .int k), v) r m =
      (storeVal ctx (.int k) p v >>= fun _ => pure (ForInStep.yield PUnit.unit)) m) :
    ∀ (l : List ((Ident × CType) × Value)) (Δ : Scope) (m : Mem),
      Vars ctx.dm ctx.tenv Θ n m Δ env →
      (∀ e ∈ l, ∃ k k' y w, e.1.2 = .int k ∧ e.2 = .int k' y ∧ Δ.find e.1.1 = some w ∧ w.kind = k ∧
        w.agg = none ∧ w.ro = false) →
      OkA (forIn l PUnit.unit f m) (fun _ m' =>
        Vars ctx.dm ctx.tenv Θ n m' (assignAll Δ (l.map (·.1.1))) env ∧
        m'.allocs.length = m.allocs.length ∧ (∀ j, j ∉ ids env → m'.allocs[j]? = m.allocs[j]?) ∧
        m'.limit = m.limit)
  | [], Δ, m, hv, _ => ⟨hv, rfl, fun _ _ => rfl, rfl⟩
  | ((x, t), v) :: l, Δ, m, hv, hl => by
    obtain ⟨k, k', y, w, ht, hval, hfind, hk, hlen, hro⟩ := hl _ List.mem_cons_self
    dsimp only at ht hval hfind
    subst ht hval hk
    have hsc : Δ.scalar x = some w := by simp [Scope.scalar, hfind, hlen]
    obtain ⟨id, p, hlk, hh, hid, hm⟩ := hv.find_scalar hsc hro
    obtain ⟨m1, hs, hh1, hu⟩ := storeVal_int (k' := k') y hh
    rw [List.forIn_cons, Act_bind_apply, hf x _ _ p _ m hlk, Act_bind_apply, hs]
    refine (bindLoop f hf l (Δ.assign x) m1 (hm m1 hu hh1).1 fun e he => ?_).mono ?_
    · obtain ⟨k, k', y, w', h1, h2, h3, h4, h5, h6⟩ := hl e (List.mem_cons_of_mem _ he)
      obtain ⟨w'', hw'', hk', hl', hr'⟩ := find_assign (y := x) h3
      exact ⟨k, k', y, w'', h1, h2, hw'', hk'.trans h4, hl'.trans h5, hr'.trans h6⟩
    · rintro _ m2 ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2.trans hu.1, fun j hj => (h3 j hj).trans (hu.2 j fun e => hj (e ▸ hid)),
        h4.trans hu.3⟩

/-- Entering a function of the profile with integer arguments: its
parameters are assigned objects of their own (§6.5.2.2p4, §6.9.1p10),
beyond the allocations there were, none of which has changed. -/
theorem bindParams_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {fty : CType}
    {params : List (Ident × CType)} {args : List Value} {ps : List Var} (Θ : Typing) {n : Nat}
    {m : Mem}
    (hd : declVars ctx.dm ctx.tenv true params = .ok ps) (hnd : (params.map (·.1)).Nodup)
    (hlen : args.length = params.length) (hargs : ∀ v ∈ args, ∃ k x, v = Value.int k x)
    (hn : n ≤ m.allocs.length) (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (bindParams ctx fty fty params args m) (fun r m' => ∃ Θ' : Typing,
      (∀ i, i < m.allocs.length → Θ' i = Θ i) ∧ Vars ctx.dm ctx.tenv Θ' n m' ps r.1 ∧
      m.allocs.length ≤ m'.allocs.length ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (∀ i ∈ r.2, m.allocs.length ≤ i) ∧ (∀ i ∈ ids r.1, m.allocs.length ≤ i)) := by
  have hd0 := declVars_flag hd
  unfold bindParams
  simp only [bne_self_eq_false, Bool.false_eq_true, hlen, false_or, ↓reduceIte]
  refine OkA.bind (allocObjects_spec (Γ := []) (tl := []) (Θ := Θ) (n := n) hpos hd0 trivial hn
    hlim) ?_
  rintro ⟨env, ids1⟩ m1 ⟨Θ1, news, hΘ1, hr, hnl, hvs, hle, hsame, hlim1, hids, henv⟩
  dsimp only at hr hvs hids henv ⊢
  rw [List.append_nil, List.append_nil] at hvs
  have hloop := bindLoop (ctx := ctx) (env := env)
    (fun x _ => match List.lookup x.1.fst env with
      | some p => do
        storeVal ctx x.1.snd p x.snd
        pure (ForInStep.yield PUnit.unit)
      | none => do
        stuck "parameter"
        pure (ForInStep.yield PUnit.unit))
    (fun x k v p r m hl => by simp only [hl]) (params.zip args) _ m1 hvs fun e he => by
      obtain ⟨⟨x, t⟩, v⟩ := e
      have hp := (List.of_mem_zip he).1
      obtain ⟨k', y, rfl⟩ := hargs v (List.of_mem_zip he).2
      obtain ⟨k, rfl⟩ := declVars_int hd hp
      obtain ⟨w, hw, hk, hlen, hro⟩ := declVars_find hd0 hnd hp
      exact ⟨k, k', y, w, rfl, rfl, hw, hk, hlen, hro⟩
  refine OkA.bind hloop ?_
  rintro _ m2 ⟨h1, h2, h3, h4⟩
  have hnames : (params.zip args).map (fun e => e.1.1) = params.map (·.1) := by
    have : (params.zip args).map (fun e => e.1.1) = ((params.zip args).map Prod.fst).map (·.1) := by
      rw [List.map_map]; rfl
    rw [this, List.map_fst_zip (by omega)]
  rw [hnames] at h1
  have hvn := declVars_names hd0
  have hle' := le_assignAll (params.map (·.1)) _ (by rw [hvn]; exact List.pairwise_reverse.2 (List.Pairwise.imp Ne.symm hnd))
    fun v hv => .inl (by
      have : v.name ∈ (ps.map fun v => { v with init := false }).map (·.name) :=
        List.mem_map_of_mem hv
      rw [hvn, List.mem_reverse] at this
      exact this)
  refine ⟨Θ1, hΘ1, (h1.weaken hle').weaken (le_allInit_map false ps), by omega, fun j hj => ?_,
    h4.trans hlim1, fun i hi => (hids i hi).resolve_left (by simp),
    fun i hi => (henv i hi).resolve_left (by simp [ids])⟩
  exact (h3 j fun hi => by
    have := (henv j hi).resolve_left (by simp [ids])
    omega).trans (hsame j hj)

/-- Entering a function of the profile (§6.5.2.2). -/
theorem enterFun_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {p : Pointer} {id : AllocId} {fd : Fun B}
    {a : Allocation} (Θ : Typing) {n : Nat} {m : Mem} {args : List Value} {ps : List Var}
    (hp : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (ha : m.allocs[id]? = some a) (hb : a.base = p.addr)
    (hd : declVars ctx.dm ctx.tenv true fd.params = .ok ps) (hnd : (fd.params.map (·.1)).Nodup)
    (hlen : args.length = fd.params.length) (hargs : ∀ v ∈ args, ∃ k x, v = Value.int k x)
    (hn : n ≤ m.allocs.length) (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (enterFun ctx fd.type (.ptr p) args m) (fun r m' => ∃ Θ' : Typing, r.1 = fd ∧
      (∀ i, i < m.allocs.length → Θ' i = Θ i) ∧ Vars ctx.dm ctx.tenv Θ' n m' ps r.2.1 ∧
      m.allocs.length ≤ m'.allocs.length ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (∀ i ∈ r.2.2, m.allocs.length ≤ i) ∧ (∀ i ∈ ids r.2.1, m.allocs.length ≤ i)) := by
  unfold enterFun
  refine OkA.eq_bind (a := p) (m1 := m) rfl ?_
  refine OkA.bind (lookupFun_spec hp hf ha hb) ?_
  rintro _ m1 ⟨rfl, hm1, hl1⟩
  refine OkA.bind (bindParams_spec hpos Θ hd hnd hlen hargs (by rw [hm1]; exact hn)
    (by rw [hl1]; exact hlim)) ?_
  rintro r m2 ⟨Θ', h0, h1, h2, h3, h4, h5, h6⟩
  rw [hm1] at h0 h2 h3 h5 h6
  exact ⟨Θ', rfl, h0, h1, h2, h3, h4.trans hl1, h5, h6⟩

/-- The memory a function leaves: its frame given back and the lifetime
of its parameters ended (§6.2.4p6). -/
def leaveMem (ctx : Ctx B) (fd : Fun B) (ids : List AllocId) (m : Mem) : Mem :=
  ids.foldl Mem.kill { m with frames := m.frames - ctx.platform.frame fd.name }

theorem leaveMem_allocs (fd : Fun B) (ids : List AllocId) (m : Mem) :
    (leaveMem ctx fd ids m).allocs.length = m.allocs.length ∧
      ∀ j, j ∉ ids → (leaveMem ctx fd ids m).allocs[j]? = m.allocs[j]? :=
  killAll_allocs ids _

theorem leaveMem_limit (fd : Fun B) (ids : List AllocId) (m : Mem) :
    (leaveMem ctx fd ids m).limit = m.limit := by
  unfold leaveMem
  rw [Mem.foldl_kill_limit]

theorem bind_eq {α β : Type} {x : Act α} {f : α → Act β} {m m1 : Mem} {a : α}
    (h : x m = .ok (a, m1)) : (x >>= f) m = f a m1 := by
  rw [Act_bind_apply, h]

theorem popFrame_eq (fd : Fun B) (m : Mem) :
    popFrame ctx fd m = .ok ((), { m with frames := m.frames - ctx.platform.frame fd.name }) := rfl

/-- A `void` function returns (§6.8.6.4p1, §6.9.1p12). -/
theorem leaveFun_void {fd : Fun B} {ids : List AllocId} {out : Outcome} {m : Mem}
    (h : (fd.ret == CType.void) = true) (ho : out = .normal ∨ out = .ret none) :
    leaveFun ctx fd ids out m = .ok (.void, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  rcases ho with rfl | rfl <;> (simp only [h, ↓reduceIte]; rfl)

/-- `main` reaches its closing brace: it returns 0 (§5.1.2.2.3). -/
theorem leaveFun_main {fd : Fun B} {ids : List AllocId} {m : Mem}
    (h : (fd.ret == CType.void) = false) (hm : (fd.name == ctx.mainName) = true) :
    leaveFun ctx fd ids .normal m = .ok (.int .int 0, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  simp only [h, hm, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A function returns an integer of its return type (§6.8.6.4p3). -/
theorem leaveFun_ret {fd : Fun B} {ids : List AllocId} {m : Mem} {k : IntKind} (x : Int)
    (h : fd.ret = .int k) :
    leaveFun ctx fd ids (.ret (some (.int k x))) m = .ok (.int k x, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  simp only [h]
  rw [bind_eq (retCheck_int k x _)]
  rfl

end safecc.Safe
