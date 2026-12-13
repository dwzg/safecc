-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Elem
import safecc.C.Events

/-!
# The safe profile: declarations and calls

The objects a block declares and the parameters a call binds, against the
scopes the check gives them (`declVars`): a declaration gives the block
unassigned objects of their own (§6.2.4p6), and a call gives the function
its parameters, each assigned the value of its argument (§6.5.2.2p4,
§6.9.1p10): an integer, a pointer to an assigned object there was
before the call, or the value of a structure (`ValOK`). Leaving either
ends the lifetime of these objects only.
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

/-! ## The scope of a list of declarations -/

section

variable {dm : DataModel} {tenv : TypeEnv}

/-- The entry of a scope for an object of type `t` named `x` when its
lifetime starts (§6.2.4p6): nothing is assigned. -/
def freshVar (x : Ident) : CType → Var
  | .int k => { name := x, kind := k, init := false }
  | .pointer q U => { name := x, kind := .int, init := false, agg := some (.pointer q U), ro := q.const }
  | t => { name := x, kind := .int, init := false, agg := some t }

/-- The scope of a list of declarations when their lifetimes start, in
the order of the interpreter's environment (the last one first). -/
def freshVars : List (Ident × CType) → Scope
  | [] => []
  | (x, t) :: ds => freshVars ds ++ [freshVar x t]

theorem freshVar_name (x : Ident) (t : CType) : (freshVar x t).name = x := by
  unfold freshVar
  split <;> rfl

theorem freshVar_ty (x : Ident) (t : CType) : (freshVar x t).ty = t := by
  unfold freshVar
  split <;> rfl

theorem freshVars_names : ∀ ds : List (Ident × CType),
    (freshVars ds).map (·.name) = (ds.map (·.1)).reverse
  | [] => rfl
  | (x, t) :: ds => by simp [freshVars, freshVars_names ds, freshVar_name]

/-- An object that is not a pointer, when its lifetime starts. -/
theorem freshVar_obj {x : Ident} {t : CType} (hnp : ∀ q U, t ≠ .pointer q U) :
    (∀ q U, (freshVar x t).agg ≠ some (.pointer q U)) ∧ (freshVar x t).ro = false ∧
      ∀ o, (freshVar x t).ini o = false := by
  unfold freshVar
  split
  · exact ⟨nofun, rfl, fun _ => rfl⟩
  · rename_i q U
    exact absurd rfl (hnp q U)
  · exact ⟨fun q U e => hnp q U (Option.some.inj e), rfl, fun o => by simp [Var.ini, Var.has]⟩

theorem declVar_cases {b : Bool} {x : Ident} {t : CType} {v : Var}
    (h : declVar dm tenv b x t = some v) :
    (∃ k, t = .int k ∧ v = { name := x, kind := k, init := b }) ∨
      (∃ q U, b = true ∧ t = .pointer q U ∧
        v = { name := x, kind := .int, init := true, agg := some (.pointer q U), ro := q.const }) ∨
      (okType dm tenv depth t = true ∧ (b = false ∨ isStruct t = true) ∧
        (∀ q U, t ≠ .pointer q U) ∧ v = { name := x, kind := .int, init := b, agg := some t }) := by
  unfold declVar at h
  split at h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · split at h
    · rename_i hc; cases h; exact .inr (.inl ⟨_, _, hc.1, rfl, rfl⟩)
    · cases h
  · split at h
    · rename_i hnp hc
      cases h
      refine .inr (.inr ⟨hc.1, hc.2, fun q U e => ?_, rfl⟩)
      rw [e, okType_pointer] at hc
      exact absurd hc.1 (by simp)
    · cases h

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

/-- The type of a parameter of the profile: an integer type, a pointer
type or a structure type (§6.9.1p7). -/
def ParamTy : CType → Prop
  | .int _ => True
  | .pointer _ _ => True
  | .composite .struct _ => True
  | _ => False

/-- The objects a block declares: of the types of the profile, with
nothing assigned (§6.2.4p6). -/
theorem declVars_block : ∀ {ds : List (Ident × CType)} {vs : List Var},
    declVars dm tenv false ds = .ok vs →
    vs = freshVars ds ∧ ∀ d ∈ ds, okType dm tenv depth d.2 = true
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | (x, t) :: ds, vs, h => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    obtain ⟨rfl, hok⟩ := declVars_block hd
    rcases declVar_cases hv with ⟨k, rfl, rfl⟩ | ⟨q, U, hb, -⟩ | ⟨hok', -, hnp, rfl⟩
    · refine ⟨rfl, fun d hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact okType_int k
      · exact hok d hm
    · cases hb
    · refine ⟨?_, fun d hm => ?_⟩
      · simp only [freshVars, List.append_cancel_left_eq, List.cons.injEq, and_true]
        unfold freshVar
        split
        · simp [declVar] at hv
        · rename_i q U
          exact absurd rfl (hnp q U)
        · rfl
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact hok'
        · exact hok d hm

/-- The scope with every object assigned. -/
def allInit (Γ : Scope) : Scope := Γ.map fun v => { v with init := true }

/-- The parameters of a function: objects of integer, pointer and
structure types, which the call assigns (§6.9.1p10). -/
theorem declVars_params : ∀ {ds : List (Ident × CType)} {ps : List Var},
    declVars dm tenv true ds = .ok ps →
    ps = allInit (freshVars ds) ∧ ∀ d ∈ ds, ParamTy d.2 ∧
      (okType dm tenv depth d.2 = true ∨ ∃ q U, d.2 = .pointer q U)
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | (x, t) :: ds, vs, h => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    obtain ⟨rfl, hok⟩ := declVars_params hd
    rcases declVar_cases hv with ⟨k, rfl, rfl⟩ | ⟨q, U, -, rfl, rfl⟩ | ⟨hok', hb, -, rfl⟩
    · refine ⟨by simp [freshVars, freshVar, allInit], fun d hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨trivial, .inl (okType_int k)⟩
      · exact hok d hm
    · refine ⟨by simp [freshVars, freshVar, allInit], fun d hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨trivial, .inr ⟨_, _, rfl⟩⟩
      · exact hok d hm
    · have hst : isStruct t = true := hb.resolve_left (by simp)
      obtain ⟨tag, rfl⟩ : ∃ tag, t = .composite .struct tag := by
        unfold isStruct at hst
        split at hst
        · exact ⟨_, rfl⟩
        · cases hst
      refine ⟨by simp [freshVars, freshVar, allInit], fun d hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨trivial, .inl hok'⟩
      · exact hok d hm

/-- A declared name denotes the object of its declaration. -/
theorem freshVars_find : ∀ {ds : List (Ident × CType)} {x : Ident} {t : CType},
    (ds.map (·.1)).Nodup → (x, t) ∈ ds → Scope.find (freshVars ds) x = some (freshVar x t)
  | [], _, _, _, hm => by cases hm
  | (y, t') :: ds, x, t, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [freshVars, Scope.find, List.find?_append]
    rcases List.mem_cons.1 hm with e | hm
    · obtain ⟨rfl, rfl⟩ : x = y ∧ t = t' := by simpa using e
      have hnone : List.find? (fun v : Var => v.name == x) (freshVars ds) = none := by
        rw [List.find?_eq_none]
        intro w hw hwx
        have : w.name ∈ (freshVars ds).map (·.name) := List.mem_map_of_mem hw
        rw [freshVars_names, List.mem_reverse] at this
        exact hnd.1 (beq_iff_eq.1 hwx ▸ this)
      simp [hnone, freshVar_name]
    · have := freshVars_find hnd.2 hm
      simp only [Scope.find] at this
      simp [this]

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
    (hptr : 0 < dm.sizeofPointer)
    (f : Env × List AllocId → Ident × CType → Act (Env × List AllocId))
    (hf : ∀ env ids x t m s a, sizeAlign dm tenv t = some (s, a) → f (env, ids) (x, t) m =
      (allocObject s a >>= fun r =>
        pure ((x, ⟨.alloc r.1, r.2⟩) :: env, r.1 :: ids)) m) :
    ∀ (decls : List (Ident × CType)) (Γ : Scope) (env tl : Env)
      (ids0 : List AllocId) (Θ : Typing) (m : Mem),
      (∀ d ∈ decls, okType dm tenv depth d.2 = true ∨ ∃ q U, d.2 = .pointer q U) →
      Vars dm tenv Θ n m Γ (env ++ tl) → n ≤ m.allocs.length →
      m.limit ≤ 2 ^ (8 * dm.sizeofPointer) →
      OkA (decls.foldlM f (env, ids0) m)
        (Declared dm tenv Θ n decls (freshVars decls) Γ env tl ids0 m)
  | [], Γ, env, tl, ids0, Θ, m, _, hv, _, _ => by
    exact ⟨Θ, [], fun _ _ => rfl, rfl, rfl, hv, Nat.le_refl _, fun _ _ => rfl, rfl,
      fun i hi => .inl hi, fun i hi => .inl hi⟩
  | (x, t) :: ds, Γ, env, tl, ids0, Θ, m, hok, hv, hn, hlim => by
    rw [List.foldlM_cons]
    have hty : setTy Θ m.allocs.length t m.allocs.length = (freshVar x t).ty := by
      rw [setTy_self, freshVar_ty]
    have hold : ∀ i, i < m.allocs.length → setTy Θ m.allocs.length t i = Θ i :=
      fun i hi => setTy_ne Θ t (Nat.ne_of_lt hi)
    have h1 : OkA (f (env, ids0) (x, t) m) (fun r m1 => ∃ base,
        r = ((x, ⟨.alloc m.allocs.length, base⟩) :: env, m.allocs.length :: ids0) ∧
        Slot dm tenv (setTy Θ m.allocs.length t) n m1 (freshVar x t) m.allocs.length
          ⟨.alloc m.allocs.length, base⟩ ∧
        m1.allocs.length = m.allocs.length + 1 ∧
        (∀ j, j < m.allocs.length → m1.allocs[j]? = m.allocs[j]?) ∧ m1.limit = m.limit) := by
      rcases hok (x, t) List.mem_cons_self with hk | ⟨q, U, ht⟩
      · dsimp only at hk
        obtain ⟨S, A, hS⟩ := (okType_wf _ _ hk).size
        have hnp : ∀ q U, t ≠ .pointer q U := fun q U e => by
          rw [e, okType_pointer] at hk
          cases hk
        obtain ⟨hnp', hro, hini⟩ := freshVar_obj (x := x) hnp
        rw [hf _ _ _ _ _ _ _ hS]
        refine OkA.bind (allocObject_agg hpos hk hS m hlim) ?_
        rintro ⟨id, base⟩ m1 ⟨hid, hh, hlen, hpres, hl⟩
        dsimp only at hid hh
        subst hid
        refine ⟨base, rfl, (Slot.obj_iff hnp').2 ⟨hty, ?_⟩, hlen, hpres, hl⟩
        rw [freshVar_ty, hro]
        exact hh.mono fun o _ _ e => by rw [hini o] at e; cases e
      · dsimp only at ht
        subst ht
        rw [hf _ _ _ _ _ _ _
          (rfl : sizeAlign dm tenv (.pointer q U) = some (dm.sizeofPointer, dm.sizeofPointer))]
        refine OkA.bind (allocObject_cell hptr m) ?_
        rintro ⟨id, base⟩ m1 ⟨hid, hcell, hlen, hpres, hl⟩
        dsimp only at hid hcell
        subst hid
        exact ⟨base, rfl, (Slot.ptr_iff (v := freshVar x (.pointer q U)) rfl).2
          ⟨hty, hcell, nofun⟩, hlen, hpres, hl⟩
    refine OkA.bind h1 ?_
    rintro _ m1 ⟨base, rfl, hh, hlen, hpres, hl1⟩
    have hv1 : Vars dm tenv (setTy Θ m.allocs.length t) n m1 (freshVar x t :: Γ)
        ((x, ⟨.alloc m.allocs.length, base⟩) :: (env ++ tl)) :=
      ⟨freshVar_name x t, ⟨_, hh, fun hi => Nat.lt_irrefl _ (hv.ids_lt _ hi)⟩,
        (hv.of_eq (fun i hi => hpres i (hv.ids_lt i hi)) fun i hi => hpres i (by omega)).retype
          (fun i hi => hold i (hv.ids_lt i hi)) fun i hi => hold i (by omega)⟩
    refine (allocFold hpos hptr f hf ds _ ((x, ⟨.alloc m.allocs.length, base⟩) :: env) tl
      (m.allocs.length :: ids0) _ m1 (fun d hd => hok d (List.mem_cons_of_mem _ hd)) hv1
      (by omega) (by rw [hl1]; exact hlim)).mono ?_
    rintro r m2 ⟨Θ2, news, hΘ2, hr, hnl, hvs, hle, hsame, hlim2, hids, henv⟩
    refine ⟨Θ2, news ++ [(x, ⟨.alloc m.allocs.length, base⟩)],
      fun i hi => (hΘ2 i (by omega)).trans (hold i hi), by simp [hr], by simp [hnl],
      by simpa [freshVars] using hvs, by omega,
      fun j hj => (hsame j (by omega)).trans (hpres j hj),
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

/-- Objects of the types of the profile and pointers get allocations of
their own (§6.2.4p6). -/
theorem allocObjects_fresh (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {decls : List (Ident × CType)} {Γ : Scope} {env tl : Env} {Θ : Typing} {n : Nat} {m : Mem}
    (hok : ∀ d ∈ decls, okType ctx.dm ctx.tenv depth d.2 = true ∨ ∃ q U, d.2 = .pointer q U)
    (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ tl)) (hn : n ≤ m.allocs.length)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (allocObjects ctx env decls m)
      (Declared ctx.dm ctx.tenv Θ n decls (freshVars decls) Γ env tl [] m) := by
  unfold allocObjects
  refine allocFold (tenv := ctx.tenv) hpos hptr _ (fun env ids x t m s a h => ?_) decls Γ env tl []
    Θ m hok hv hn hlim
  show (sizeAlignOf ctx t >>= _) m = _
  unfold sizeAlignOf
  rw [h]
  rfl

/-- The declarations of a block (§6.8.2, §6.2.4p6). -/
theorem allocObjects_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {decls : List (Ident × CType)}
    {vs : List Var} {Γ : Scope} {env tl : Env} {Θ : Typing} {n : Nat} {m : Mem}
    (hd : declVars ctx.dm ctx.tenv false decls = .ok vs)
    (hv : Vars ctx.dm ctx.tenv Θ n m Γ (env ++ tl)) (hn : n ≤ m.allocs.length)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (allocObjects ctx env decls m) (Declared ctx.dm ctx.tenv Θ n decls vs Γ env tl [] m) := by
  obtain ⟨rfl, hok⟩ := declVars_block hd
  exact allocObjects_fresh hpos hptr (fun d hd => .inl (hok d hd)) hv hn hlim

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

/-- A value a parameter of type `t` takes (§6.5.2.2p4): an integer, a
pointer to an assigned object of the type the parameter points to,
allocated before the call (`Pointee`), or a value of the structure type
(`AggVal`). -/
def ValOK (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m : Mem) :
    CType → Value → Prop
  | .pointer q U, v => ∃ qv, v = .ptr qv ∧ Pointee dm tenv Θ n m U q.const qv
  | .composite .struct tag, v => ∃ bs, v = .agg bs ∧ AggVal dm tenv (.composite .struct tag) bs
  | _, v => ∃ k y, v = Value.int k y

theorem ValOK.upd {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m m' : Mem}
    {t : CType} {v : Value} {id : AllocId} (h : ValOK dm tenv Θ n m t v)
    (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?) (hn : n ≤ id) :
    ValOK dm tenv Θ n m' t v := by
  unfold ValOK at h ⊢
  split at h
  · obtain ⟨qv, rfl, hp⟩ := h
    exact ⟨qv, rfl, hp.upd ho (.inl hn)⟩
  · exact h
  · exact h

/-- The entry of a parameter of type `t`. -/
def ParamVar (t : CType) (w : Var) : Prop :=
  match t with
  | .int k => w.kind = k ∧ w.agg = none ∧ w.ro = false
  | .pointer q U => w.agg = some (.pointer q U) ∧ w.ro = q.const
  | .composite .struct tag => w.agg = some (.composite .struct tag) ∧ w.ro = false
  | _ => False

theorem paramVar_fresh (x : Ident) {t : CType} (h : ParamTy t) : ParamVar t (freshVar x t) := by
  cases t with
  | int k => exact ⟨rfl, rfl, rfl⟩
  | pointer q U => exact ⟨rfl, rfl⟩
  | composite ck tag =>
    cases ck with
    | struct => exact ⟨rfl, rfl⟩
    | union => exact h.elim
  | _ => exact h.elim

theorem ParamVar.of_eq {t : CType} {w w' : Var} (h : ParamVar t w) (hk : w'.kind = w.kind)
    (ha : w'.agg = w.agg) (hr : w'.ro = w.ro) : ParamVar t w' := by
  unfold ParamVar at h ⊢
  split at h
  · exact ⟨hk.trans h.1, ha.trans h.2.1, hr.trans h.2.2⟩
  · exact ⟨ha.trans h.1, hr.trans h.2⟩
  · exact ⟨ha.trans h.1, hr.trans h.2⟩
  · exact h

/-- Storing the arguments in the parameters, one after the other
(§6.9.1p10). -/
theorem bindLoop (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {Θ : Typing} {n : Nat}
    (f : (Ident × CType) × Value → PUnit → Act (ForInStep PUnit))
    (hf : ∀ x t v p r m, env.lookup x = some p → f ((x, t), v) r m =
      (storeVal ctx t p v >>= fun _ => pure (ForInStep.yield PUnit.unit)) m)
    (hown : ∀ i ∈ ids env, n ≤ i) :
    ∀ (l : List ((Ident × CType) × Value)) (Δ : Scope) (m : Mem),
      Vars ctx.dm ctx.tenv Θ n m Δ env →
      (∀ e ∈ l, ∃ w, Δ.find e.1.1 = some w ∧ ParamVar e.1.2 w) →
      (∀ e ∈ l, ValOK ctx.dm ctx.tenv Θ n m e.1.2 e.2) →
      OkA (forIn l PUnit.unit f m) (fun _ m' =>
        Vars ctx.dm ctx.tenv Θ n m' (assignAll Δ (l.map (·.1.1))) env ∧
        m'.allocs.length = m.allocs.length ∧ (∀ j, j ∉ ids env → m'.allocs[j]? = m.allocs[j]?) ∧
        m'.limit = m.limit)
  | [], Δ, m, hv, _, _ => ⟨hv, rfl, fun _ _ => rfl, rfl⟩
  | ((x, t), v) :: l, Δ, m, hv, hl, hvals => by
    obtain ⟨w, hfind, hpv⟩ := hl _ List.mem_cons_self
    have hval := hvals _ List.mem_cons_self
    dsimp only at hfind hpv hval
    have hstep : ∃ id p m1, env.lookup x = some p ∧ id ∈ ids env ∧
        storeVal ctx t p v m = .ok ((), m1) ∧ Upd id m m1 ∧
        Vars ctx.dm ctx.tenv Θ n m1 (Δ.assign x) env := by
      cases t with
      | int k =>
        obtain ⟨hk, hlen, hro⟩ := hpv
        obtain ⟨k', y, rfl⟩ := hval
        subst hk
        have hsc : Δ.scalar x = some w := by simp [Scope.scalar, hfind, hlen]
        obtain ⟨id, p, hlk, hh, hid, hm⟩ := hv.find_scalar hsc hro
        obtain ⟨m1, hs, hh1, hu⟩ := storeVal_int (k' := k') y hh
        exact ⟨id, p, m1, hlk, hid, hs, hu, (hm m1 hu hh1).1⟩
      | pointer q U =>
        obtain ⟨hagg, hro⟩ := hpv
        obtain ⟨qv, rfl, hpt⟩ := hval
        obtain ⟨id, p, hlk, hslot, hid, hm⟩ := hv.find hfind
        obtain ⟨hty, hcell, -⟩ := (Slot.ptr_iff hagg).1 hslot
        obtain ⟨m1, hs, hcell1, hP, hu⟩ := storeVal_ptr (ctx := ctx) (qv := qv) q U hcell hpt.addr_lt
        refine ⟨id, p, m1, hlk, hid, hs, hu, (hm m1 hu.2 (.inl (hown id hid))).1 ?_⟩
        refine (Slot.ptr_iff (v := { w with init := true }) hagg).2 ⟨hty, hcell1, fun _ => ⟨qv, hP, ?_⟩⟩
        rw [hro]
        exact hpt.upd hu.2 (.inl (hown id hid))
      | composite ck tag =>
        cases ck with
        | union => exact hpv.elim
        | struct =>
          obtain ⟨hagg, hro⟩ := hpv
          obtain ⟨bs, rfl, hbv⟩ := hval
          obtain ⟨id, p, hlk, hslot, hid, hm⟩ := hv.find hfind
          obtain ⟨hty, hG⟩ := hslot.toG hagg nofun
          rw [hro] at hG
          obtain ⟨m1, hs, hh1, hu, -, -⟩ := storeVal_agg (ctx := ctx) hpos hG Sub.root hbv
          rw [Nat.add_zero] at hs
          refine ⟨id, p, m1, hlk, hid, hs, hu, (hm m1 hu.2 (.inl (hown id hid))).1 ?_⟩
          refine Slot.ofHoldsG (v := { w with init := true }) hagg nofun hty ?_
          rw [show ({ w with init := true } : Var).ro = false from hro]
          refine hh1.mono fun j kj hlj _ => ?_
          simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
          exact .inl ⟨(j, kj), hlj.mem_leaves _ hG.ok, (Nat.zero_add j).symm⟩
      | _ => exact hpv.elim
    obtain ⟨id, p, m1, hlk, hid, hs, hu, hv1⟩ := hstep
    rw [List.forIn_cons, Act_bind_apply, hf x _ _ p _ m hlk, Act_bind_apply, hs]
    refine (bindLoop hpos f hf hown l (Δ.assign x) m1 hv1 (fun e he => ?_) fun e he =>
      (hvals e (List.mem_cons_of_mem _ he)).upd hu.2 (hown id hid)).mono ?_
    · obtain ⟨w', h3, h4⟩ := hl e (List.mem_cons_of_mem _ he)
      obtain ⟨w'', hw'', hk', hl', hr'⟩ := find_assign (y := x) h3
      exact ⟨w'', hw'', h4.of_eq hk' hl' hr'⟩
    · rintro _ m2 ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2.trans hu.1, fun j hj => (h3 j hj).trans (hu.2 j fun e => hj (e ▸ hid)),
        h4.trans hu.3⟩

/-- The values of the arguments, in a memory where the allocations of the
call are as they were. -/
theorem ValOK.of_eq {dm : DataModel} {tenv : TypeEnv} {Θ Θ' : Typing} {n : Nat} {m m' : Mem}
    {t : CType} {v : Value} (h : ValOK dm tenv Θ n m t v)
    (hm : ∀ j, j < n → m'.allocs[j]? = m.allocs[j]?) (hΘ : ∀ i, i < n → Θ' i = Θ i) :
    ValOK dm tenv Θ' n m' t v := by
  unfold ValOK at h ⊢
  split at h
  · obtain ⟨qv, rfl, hp⟩ := h
    exact ⟨qv, rfl, (hp.pres fun j hj => Pres.of_eq (hm j hj)).retype hΘ⟩
  · exact h
  · exact h

/-- Entering a function of the profile: its parameters are assigned
objects of their own (§6.5.2.2p4, §6.9.1p10), beyond the allocations
there were, none of which has changed. A parameter of pointer type points
to an object there was before. -/
theorem bindParams_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {fty : CType}
    {params : List (Ident × CType)} {args : List Value} {ps : List Var} (Θ : Typing) {m : Mem}
    (hd : declVars ctx.dm ctx.tenv true params = .ok ps) (hnd : (params.map (·.1)).Nodup)
    (hlen : args.length = params.length)
    (hargs : ∀ e ∈ params.zip args, ValOK ctx.dm ctx.tenv Θ m.allocs.length m e.1.2 e.2)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (bindParams ctx fty fty params args m) (fun r m' => ∃ Θ' : Typing,
      (∀ i, i < m.allocs.length → Θ' i = Θ i) ∧
      Vars ctx.dm ctx.tenv Θ' m.allocs.length m' ps r.1 ∧
      m.allocs.length ≤ m'.allocs.length ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (∀ i ∈ r.2, m.allocs.length ≤ i) ∧ (∀ i ∈ ids r.1, m.allocs.length ≤ i)) := by
  obtain ⟨rfl, hpt⟩ := declVars_params hd
  unfold bindParams
  simp only [bne_self_eq_false, Bool.false_eq_true, hlen, false_or, ↓reduceIte]
  refine OkA.bind (allocObjects_fresh (Γ := []) (tl := []) (Θ := Θ) (n := m.allocs.length) hpos hptr
    (fun d hd => ?_) trivial (Nat.le_refl _) hlim) ?_
  · exact (hpt d hd).2
  rintro ⟨env, ids1⟩ m1 ⟨Θ1, news, hΘ1, hr, hnl, hvs, hle, hsame, hlim1, hids, henv⟩
  dsimp only at hr hvs hids henv ⊢
  rw [List.append_nil, List.append_nil] at hvs
  have hown : ∀ i ∈ ids env, m.allocs.length ≤ i := fun i hi =>
    (henv i hi).resolve_left (by simp [ids])
  have hloop := bindLoop (ctx := ctx) hpos (env := env)
    (fun x _ => match List.lookup x.1.fst env with
      | some p => do
        storeVal ctx x.1.snd p x.snd
        pure (ForInStep.yield PUnit.unit)
      | none => do
        stuck "parameter"
        pure (ForInStep.yield PUnit.unit))
    (fun x t v p r m hl => by simp only [hl]) hown (params.zip args) _ m1 hvs (fun e he => by
      obtain ⟨⟨x, t⟩, v⟩ := e
      have hp := (List.of_mem_zip he).1
      exact ⟨_, freshVars_find hnd hp, paramVar_fresh x (hpt _ hp).1⟩) fun e he =>
        (hargs e he).of_eq hsame hΘ1
  refine OkA.bind hloop ?_
  rintro _ m2 ⟨h1, h2, h3, h4⟩
  have hnames : (params.zip args).map (fun e => e.1.1) = params.map (·.1) := by
    have : (params.zip args).map (fun e => e.1.1) = ((params.zip args).map Prod.fst).map (·.1) := by
      rw [List.map_map]; rfl
    rw [this, List.map_fst_zip (by omega)]
  rw [hnames] at h1
  have hvn := freshVars_names params
  have hle' := le_assignAll (params.map (·.1)) _ (by rw [hvn]; exact List.pairwise_reverse.2 (List.Pairwise.imp Ne.symm hnd))
    fun v hv => .inl (by
      have : v.name ∈ (freshVars params).map (·.name) := List.mem_map_of_mem hv
      rw [hvn, List.mem_reverse] at this
      exact this)
  refine ⟨Θ1, hΘ1, h1.weaken hle', by omega, fun j hj => ?_,
    h4.trans hlim1, fun i hi => (hids i hi).resolve_left (by simp), hown⟩
  exact (h3 j fun hi => by
    have := hown j hi
    omega).trans (hsame j hj)

/-- Entering a function of the profile (§6.5.2.2). -/
theorem enterFun_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {p : Pointer} {id : AllocId} {fd : Fun B}
    {a : Allocation} (Θ : Typing) {m : Mem} {args : List Value} {ps : List Var}
    (hp : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (ha : m.allocs[id]? = some a) (hb : a.base = p.addr)
    (hd : declVars ctx.dm ctx.tenv true fd.params = .ok ps) (hnd : (fd.params.map (·.1)).Nodup)
    (hlen : args.length = fd.params.length)
    (hargs : ∀ e ∈ fd.params.zip args, ValOK ctx.dm ctx.tenv Θ m.allocs.length m e.1.2 e.2)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (enterFun ctx fd.type (.ptr p) args m) (fun r m' => ∃ Θ' : Typing, r.1 = fd ∧
      (∀ i, i < m.allocs.length → Θ' i = Θ i) ∧
      Vars ctx.dm ctx.tenv Θ' m.allocs.length m' ps r.2.1 ∧
      m.allocs.length ≤ m'.allocs.length ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (∀ i ∈ r.2.2, m.allocs.length ≤ i) ∧ (∀ i ∈ ids r.2.1, m.allocs.length ≤ i)) := by
  unfold enterFun
  refine OkA.eq_bind (a := p) (m1 := m) rfl ?_
  have hargs1 : ∀ m1 : Mem, m1.allocs = m.allocs → ∀ e ∈ fd.params.zip args,
      ValOK ctx.dm ctx.tenv Θ m1.allocs.length m1 e.1.2 e.2 := fun m1 hm1 e he => by
    rw [hm1]
    exact (hargs e he).of_eq (fun j _ => by rw [hm1]) fun _ _ => rfl
  refine OkA.bind (lookupFun_spec hp hf ha hb) ?_
  rintro _ m1 ⟨rfl, hm1, hl1⟩
  refine OkA.bind (bindParams_spec hpos hptr Θ hd hnd hlen (hargs1 m1 hm1)
    (by rw [hl1]; exact hlim)) ?_
  rintro r m2 ⟨Θ', h0, h1, h2, h3, h4, h5, h6⟩
  rw [hm1] at h0 h1 h2 h3 h5 h6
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

/-- A function returns a value of the structure type it returns
(§6.8.6.4p3). -/
theorem leaveFun_agg {fd : Fun B} {ids : List AllocId} {m : Mem} {tag : String}
    (bs : List MemByte) (h : fd.ret = .composite .struct tag) :
    leaveFun ctx fd ids (.ret (some (.agg bs))) m = .ok (.agg bs, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  simp only [h]
  rfl

end safecc.Safe
