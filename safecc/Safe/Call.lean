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
ends the lifetime of these objects only. Where the function has
parameters declared with `__counted_by`, the arguments for the pointers
point to as many elements as the arguments for their counts say
(`CntArgs`), and so do the parameters when the body starts (`CntPre`,
`CntArgs.pre`).
-/

namespace safecc.Safe

open safecc.C
open safecc.C.Interp
open safecc.C.Machine (act_bind_apply M_bind_apply Act_bind_apply)

/-! ## The scope of a list of declarations -/

section

variable [PtrInv] {dm : DataModel} {tenv : TypeEnv}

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

omit [PtrInv] in
theorem freshVar_name (x : Ident) (t : CType) : (freshVar x t).name = x := by
  unfold freshVar
  split <;> rfl

omit [PtrInv] in
theorem freshVar_tgt (x : Ident) (t : CType) : (freshVar x t).tgt = none := by
  unfold freshVar
  split <;> rfl

omit [PtrInv] in
theorem freshVars_tgt : ∀ {ds : List (Ident × CType)} {v : Var}, v ∈ freshVars ds → v.tgt = none
  | [], _, h => by simp [freshVars] at h
  | (x, t) :: ds, v, h => by
    simp only [freshVars, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact freshVars_tgt h
    · exact freshVar_tgt x t

omit [PtrInv] in
theorem freshVar_ty (x : Ident) (t : CType) : (freshVar x t).ty = t := by
  unfold freshVar
  split <;> rfl

omit [PtrInv] in
theorem freshVars_names : ∀ ds : List (Ident × CType),
    (freshVars ds).map (·.name) = (ds.map (·.1)).reverse
  | [] => rfl
  | (x, t) :: ds => by simp [freshVars, freshVars_names ds, freshVar_name]

omit [PtrInv] in
theorem freshVars_form : ∀ {ds : List (Ident × CType)} {v : Var}, v ∈ freshVars ds → ∃ x t, v = freshVar x t
  | [], _, h => by cases h
  | (x, t) :: ds, v, h => by
    simp only [freshVars, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact freshVars_form h
    · exact ⟨x, t, rfl⟩

omit [PtrInv] in
theorem freshVar_hidden (x : Ident) (t : CType) : (freshVar x t).hidden = false := by
  apply Var.not_hidden_fix
  unfold freshVar
  split <;> rfl

omit [PtrInv] in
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

omit [PtrInv] in
theorem declVar_cases {b : Bool} {x : Ident} {t : CType} {v : Var}
    (h : declVar dm tenv b x t = some v) :
    (∃ k, t = .int k ∧ v = { name := x, kind := k, init := b }) ∨
      (∃ q U, t = .pointer q U ∧
        v = { name := x, kind := .int, init := b, agg := some (.pointer q U), ro := q.const }) ∨
      ((okType dm tenv depth t = true ∧ smallTy dm tenv t = true) ∧ (b = false ∨ isStruct t = true) ∧
        (∀ q U, t ≠ .pointer q U) ∧ v = { name := x, kind := .int, init := b, agg := some t }) := by
  unfold declVar at h
  split at h
  · cases h; exact .inl ⟨_, rfl, rfl⟩
  · split at h
    · cases h; exact .inr (.inl ⟨_, _, rfl, rfl⟩)
    · cases h
  · split at h
    · rename_i hnp hc
      cases h
      refine .inr (.inr ⟨⟨hc.1, hc.2.2⟩, hc.2.1, fun q U e => ?_, rfl⟩)
      rw [e, okType_pointer] at hc
      exact absurd hc.1 (by simp)
    · cases h

omit [PtrInv] in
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

omit [PtrInv] in
/-- The objects a block declares: of the types of the profile, with
nothing assigned (§6.2.4p6). -/
theorem declVars_block : ∀ {ds : List (Ident × CType)} {vs : List Var},
    declVars dm tenv false ds = .ok vs →
    vs = freshVars ds ∧
      ∀ d ∈ ds, (okType dm tenv depth d.2 = true ∧ smallTy dm tenv d.2 = true) ∨ ∃ q U, d.2 = .pointer q U
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | (x, t) :: ds, vs, h => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    obtain ⟨rfl, hok⟩ := declVars_block hd
    rcases declVar_cases hv with ⟨k, rfl, rfl⟩ | ⟨q, U, rfl, rfl⟩ | ⟨hok', -, hnp, rfl⟩
    · refine ⟨rfl, fun d hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inl ⟨okType_int k, rfl⟩
      · exact hok d hm
    · refine ⟨rfl, fun d hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr ⟨_, _, rfl⟩
      · exact hok d hm
    · refine ⟨?_, fun d hm => ?_⟩
      · simp only [freshVars, List.append_cancel_left_eq, List.cons.injEq, and_true]
        unfold freshVar
        split
        · simp [declVar] at hv
        · rename_i q U
          exact absurd rfl (hnp q U)
        · rfl
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact .inl hok'
        · exact hok d hm

/-- The scope with every object assigned. -/
def allInit (Γ : Scope) : Scope := Γ.map fun v => { v with init := true }

omit [PtrInv] in
/-- The parameters of a function: objects of integer, pointer and
structure types, which the call assigns (§6.9.1p10). -/
theorem declVars_params : ∀ {ds : List (Ident × CType)} {ps : List Var},
    declVars dm tenv true ds = .ok ps →
    ps = allInit (freshVars ds) ∧ ∀ d ∈ ds, ParamTy d.2 ∧
      ((okType dm tenv depth d.2 = true ∧ smallTy dm tenv d.2 = true) ∨ ∃ q U, d.2 = .pointer q U)
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | (x, t) :: ds, vs, h => by
    obtain ⟨v, vs', hv, hd, rfl⟩ := declVars_cons h
    obtain ⟨rfl, hok⟩ := declVars_params hd
    rcases declVar_cases hv with ⟨k, rfl, rfl⟩ | ⟨q, U, rfl, rfl⟩ | ⟨hok', hb, -, rfl⟩
    · refine ⟨by simp [freshVars, freshVar, allInit], fun d hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨trivial, .inl ⟨okType_int k, rfl⟩⟩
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

omit [PtrInv] in
theorem freshVar_adr (x : Ident) (t : CType) : (freshVar x t).adr = none := by
  unfold freshVar
  split <;> rfl

omit [PtrInv] in
theorem freshVars_adr : ∀ {ds : List (Ident × CType)} {v : Var}, v ∈ freshVars ds → v.adr = none
  | [], _, h => by cases h
  | (x, t) :: ds, v, h => by
    simp only [freshVars, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact freshVars_adr h
    · exact freshVar_adr x t

omit [PtrInv] in
/-- A declared name denotes the object of its declaration. -/
theorem freshVars_find : ∀ {ds : List (Ident × CType)} {x : Ident} {t : CType},
    (ds.map (·.1)).Nodup → (x, t) ∈ ds →
    List.find? (fun v => v.name == x) (freshVars ds) = some (freshVar x t)
  | [], _, _, _, hm => by cases hm
  | (y, t') :: ds, x, t, hnd, hm => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [freshVars, List.find?_append]
    rcases List.mem_cons.1 hm with e | hm
    · obtain ⟨rfl, rfl⟩ : x = y ∧ t = t' := by simpa using e
      have hnone : List.find? (fun v : Var => v.name == x) (freshVars ds) = none := by
        rw [List.find?_eq_none]
        intro w hw hwx
        have : w.name ∈ (freshVars ds).map (·.name) := List.mem_map_of_mem hw
        rw [freshVars_names, List.mem_reverse] at this
        exact hnd.1 (beq_iff_eq.1 hwx ▸ this)
      simp [hnone, freshVar_name]
    · simp [freshVars_find hnd.2 hm]

end

variable [PtrInv]

/-! ## Assigning every object of a scope -/

omit [PtrInv] in
theorem find_assign : ∀ {Γ : Scope} {x y : Ident} {w : Var}, Γ.find x = some w →
    ∃ w', (Γ.assign y).find x = some w' ∧ w'.kind = w.kind ∧ w'.agg = w.agg ∧ w'.ro = w.ro ∧
      w'.cnt = w.cnt ∧ w'.out = w.out ∧ w'.fn = w.fn
  | [], _, _, _, h => by simp [Scope.find] at h
  | v :: Γ, x, y, w, h => by
    by_cases hvy : (v.name == y) = true
    · simp only [Scope.assign, hvy, ↓reduceIte]
      by_cases hvx : (v.name == x) = true
      · obtain ⟨ha, rfl⟩ := Scope.find_cons_eq hvx h
        exact ⟨{ v with init := true }, by simp [Scope.find, hvx, ha], rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hvx' : (v.name == x) = false := by simpa using hvx
        rw [Scope.find_cons_ne hvx'] at h
        exact ⟨w, by rw [Scope.find_cons_ne (by exact hvx')]; exact h, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hvy' : (v.name == y) = false := by simpa using hvy
      simp only [Scope.assign, hvy', Bool.false_eq_true, ↓reduceIte]
      by_cases hvx : (v.name == x) = true
      · obtain ⟨ha, rfl⟩ := Scope.find_cons_eq hvx h
        exact ⟨_, by simp only [Scope.find, hvx, ha, Option.isNone_none, ↓reduceIte], rfl, rfl, rfl, rfl,
          rfl, rfl⟩
      · have hvx' : (v.name == x) = false := by simpa using hvx
        rw [Scope.find_cons_ne hvx'] at h
        obtain ⟨w', hw', hk⟩ := find_assign (y := y) (Γ := Γ) h
        exact ⟨w', by rw [Scope.find_cons_ne hvx']; exact hw', hk⟩

omit [PtrInv] in
theorem assign_names : ∀ (Γ : Scope) (x : Ident), (Γ.assign x).map (·.name) = Γ.map (·.name)
  | [], _ => rfl
  | v :: Γ, x => by
    simp only [Scope.assign]
    split
    · rfl
    · simp [assign_names Γ x]

omit [PtrInv] in
theorem allInit_assign : ∀ (Γ : Scope) (x : Ident), allInit (Γ.assign x) = allInit Γ
  | [], _ => rfl
  | v :: Γ, x => by
    simp only [Scope.assign]
    split
    · rfl
    · simp only [allInit, List.map_cons, List.cons.injEq, true_and]
      exact allInit_assign Γ x

omit [PtrInv] in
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

omit [PtrInv] in
theorem le_allInit_self : ∀ {Γ : Scope}, (∀ v ∈ Γ, v.init = true) → Le (allInit Γ) Γ
  | [], _ => trivial
  | v :: _, h =>
    ⟨rfl, rfl, rfl, rfl, fun _ => h v List.mem_cons_self,
      fun i _ => Var.has_init (h v List.mem_cons_self) i, (fun h => by simp at h),
      fun _ => Fact.leAll_refl _, le_allInit_self fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

/-- The scope after assignments to the names `xs`, in order. -/
def assignAll (Γ : Scope) (xs : List Ident) : Scope := xs.foldl Scope.assign Γ

omit [PtrInv] in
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
def setTy (Θ : Typing) (id : AllocId) (T : CType) : Typing :=
  { Θ with ty := fun i => if i = id then T else Θ i }

omit [PtrInv] in
theorem setTy_self (Θ : Typing) (id : AllocId) (T : CType) : setTy Θ id T id = T := by
  simp [setTy]

omit [PtrInv] in
theorem setTy_ne (Θ : Typing) {i id : AllocId} (T : CType) (h : i ≠ id) : setTy Θ id T i = Θ i := by
  simp [setTy, h]

/-- What a block's declarations give: the environment extended by as many
objects, of which the block's scope holds under a typing that gives the
new allocations their types and the old ones the types they had; all
beyond the allocations there were, none of which has changed, and none
exposed (`Hid`). -/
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
    (∀ i ∈ ids r.1, i ∈ ids env ∨ m.allocs.length ≤ i) ∧ Θ'.cnt = Θ.cnt ∧ Θ'.op = Θ.op ∧ Θ'.fn = Θ.fn ∧
    Θ'.adr = Θ.adr ∧ (Hid m → Hid m')

theorem allocFold {dm : DataModel} {tenv : TypeEnv} {n : Nat} (hpos : ∀ k, 0 < dm.sizeOf k)
    (hptr : 0 < dm.sizeofPointer)
    (f : Env × List AllocId → Ident × CType → Act (Env × List AllocId))
    (hf : ∀ env ids x t m s a, sizeAlign dm tenv t = some (s, a) → f (env, ids) (x, t) m =
      (allocObject s a (freshBytes t s) >>= fun r =>
        pure ((x, ⟨.alloc r.1, r.2⟩) :: env, r.1 :: ids)) m) :
    ∀ (decls : List (Ident × CType)) (Γ : Scope) (env tl : Env)
      (ids0 : List AllocId) (Θ : Typing) (m : Mem),
      (∀ d ∈ decls, (okType dm tenv depth d.2 = true ∧ smallTy dm tenv d.2 = true) ∨ ∃ q U, d.2 = .pointer q U) →
      Vars dm tenv Θ n m Γ (env ++ tl) → n ≤ m.allocs.length →
      m.limit ≤ 2 ^ (8 * dm.sizeofPointer) →
      OkA (decls.foldlM f (env, ids0) m)
        (Declared dm tenv Θ n decls (freshVars decls) Γ env tl ids0 m)
  | [], Γ, env, tl, ids0, Θ, m, _, hv, _, _ => by
    exact ⟨Θ, [], fun _ _ => rfl, rfl, rfl, hv, Nat.le_refl _, fun _ _ => rfl, rfl,
      fun i hi => .inl hi, fun i hi => .inl hi, rfl, rfl, rfl, rfl, id⟩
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
        (∀ j, j < m.allocs.length → m1.allocs[j]? = m.allocs[j]?) ∧ m1.limit = m.limit ∧
        (Hid m → Hid m1)) := by
      rcases hok (x, t) List.mem_cons_self with ⟨hk, hsm⟩ | ⟨q, U, ht⟩
      · dsimp only at hk hsm
        obtain ⟨S, A, hS⟩ := (okType_wf _ _ hk).size
        have hnp : ∀ q U, t ≠ .pointer q U := fun q U e => by
          rw [e, okType_pointer] at hk
          cases hk
        obtain ⟨hnp', hro, hini⟩ := freshVar_obj (x := x) hnp
        rw [hf _ _ _ _ _ _ _ hS]
        refine OkA.bind (allocObject_agg hpos hk hsm hS _ m hlim) ?_
        rintro ⟨id, base⟩ m1 ⟨hid, hh, hlen, hpres, hl, hhd⟩
        dsimp only at hid hh
        subst hid
        refine ⟨base, rfl, (Slot.obj_iff hnp' (freshVar_hidden x t)).2 ⟨hty, ?_⟩, hlen, hpres, hl,
          hhd⟩
        rw [freshVar_ty, hro]
        exact hh.mono fun o _ _ e => by rw [hini o] at e; cases e
      · dsimp only at ht
        subst ht
        rw [hf _ _ _ _ _ _ _
          (rfl : sizeAlign dm tenv (.pointer q U) = some (dm.sizeofPointer, dm.sizeofPointer))]
        refine OkA.bind (allocObject_cell hptr _ m hlim) ?_
        rintro ⟨id, base⟩ m1 ⟨hid, hcell, hlen, hpres, hl, hhd⟩
        dsimp only at hid hcell
        subst hid
        exact ⟨base, rfl, (Slot.ptr_iff (v := freshVar x (.pointer q U)) rfl rfl rfl rfl rfl rfl).2
          ⟨hty, hcell, nofun⟩, hlen, hpres, hl, hhd⟩
    refine OkA.bind h1 ?_
    rintro _ m1 ⟨base, rfl, hh, hlen, hpres, hl1, hhd1⟩
    have hv1 : Vars dm tenv (setTy Θ m.allocs.length t) n m1 (freshVar x t :: Γ)
        ((x, ⟨.alloc m.allocs.length, base⟩) :: (env ++ tl)) :=
      ⟨freshVar_name x t, ⟨_, .of_slot hh (freshVar_adr x t), fun hi => Nat.lt_irrefl _ (hv.ids_lt _ hi), AtOK.none (.inr (freshVar_tgt x t))⟩,
        (hv.of_eq (fun i hi => hpres i (hv.ids_lt i hi)) fun i hi => hpres i (by omega)).retype
          (fun i hi => hold i (hv.ids_lt i hi)) (fun i hi => hold i (by omega)) (fun _ => rfl) rfl rfl rfl⟩
    refine (allocFold hpos hptr f hf ds _ ((x, ⟨.alloc m.allocs.length, base⟩) :: env) tl
      (m.allocs.length :: ids0) _ m1 (fun d hd => hok d (List.mem_cons_of_mem _ hd)) hv1
      (by omega) (by rw [hl1]; exact hlim)).mono ?_
    rintro r m2 ⟨Θ2, news, hΘ2, hr, hnl, hvs, hle, hsame, hlim2, hids, henv, hc2, hop2, hfn2, hadr2, hhd2⟩
    refine ⟨Θ2, news ++ [(x, ⟨.alloc m.allocs.length, base⟩)],
      fun i hi => (hΘ2 i (by omega)).trans (hold i hi), by simp [hr], by simp [hnl],
      by simpa [freshVars] using hvs, by omega,
      fun j hj => (hsame j (by omega)).trans (hpres j hj),
      hlim2.trans hl1, fun i hi => ?_, fun i hi => ?_, hc2, hop2, hfn2, hadr2, fun h => hhd2 (hhd1 h)⟩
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
    (hok : ∀ d ∈ decls, (okType ctx.dm ctx.tenv depth d.2 = true ∧ smallTy ctx.dm ctx.tenv d.2 = true) ∨ ∃ q U, d.2 = .pointer q U)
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
  exact allocObjects_fresh hpos hptr hok hv hn hlim

/-! ## The end of a lifetime -/

omit [PtrInv] in
theorem kill_allocs (m : Mem) (id : AllocId) : (m.kill id).allocs.length = m.allocs.length ∧
    ∀ j, j ≠ id → (m.kill id).allocs[j]? = m.allocs[j]? := by
  refine ⟨by simp [Mem.kill], fun j hj => ?_⟩
  simp [Mem.kill, Ne.symm hj]

omit [PtrInv] in
theorem killAll_allocs : ∀ (ids : List AllocId) (m : Mem),
    (ids.foldl Mem.kill m).allocs.length = m.allocs.length ∧
      ∀ j, j ∉ ids → (ids.foldl Mem.kill m).allocs[j]? = m.allocs[j]?
  | [], _ => ⟨rfl, fun _ _ => rfl⟩
  | id :: ids, m => by
    obtain ⟨h1, h2⟩ := killAll_allocs ids (m.kill id)
    obtain ⟨k1, k2⟩ := kill_allocs m id
    exact ⟨h1.trans k1, fun j hj => (h2 j fun h => hj (List.mem_cons_of_mem _ h)).trans
      (k2 j fun e => hj (e ▸ List.mem_cons_self))⟩

omit [PtrInv] in
theorem killAll_eq (ids : List AllocId) (m : Mem) :
    killAll ids m = .ok ((), ids.foldl Mem.kill m) := rfl

/-! ## Calls -/

omit [PtrInv] in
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
null pointer or a pointer to an assigned object of the type the parameter
points to, allocated before the call (`PointeeN`), or a value of the structure type
(`AggVal`). -/
def ValOK (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m : Mem) :
    CType → Value → Prop
  | .pointer q U, v => ∃ qv, v = .ptr qv ∧ PointeeN dm tenv Θ n m U q.const qv
  | .composite .struct tag, v => ∃ bs, v = .agg bs ∧ AggVal dm tenv (.composite .struct tag) bs
  | _, v => ∃ k y, v = Value.int k y

/-- Whether a type is a pointer to a function (§6.2.5p20). -/
def isFnPtr : CType → Bool
  | .pointer _ U => isFn U
  | _ => false

/-- Whether the parameter `p` is left unassigned where the arguments are
stored, though it holds the pointer: one declared with `__counted_by`
(`cs`), or a pointer to a function (`Var.count`). -/
def unset (cs : List (Ident × Ident)) (p : Ident × CType) : Bool :=
  (cs.lookup p.1).isSome && isPtr p.2 || isFnPtr p.2

/-- The value of the argument for the parameter `p` of a function whose
out-parameters are `os` (`Var.out`) and whose pointers declared with
`__counted_by` are those `cs` has: for an out-parameter, a pointer to an
object the function may assign, which may be unassigned (`OutArg`); for a
pointer declared with `__counted_by`, a pointer, which may point one past
the last element of an array (§6.5.6p8): what it points to is what the
count says (`CntPre`); likewise for a pointer to a function, which the
call says more of (`FnArgs`); for another parameter, a value it takes
(`ValOK`). -/
def ParOK (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m : Mem) (os : List Ident)
    (cs : List (Ident × Ident)) (p : Ident × CType) (v : Value) : Prop :=
  if os.contains p.1 = true then
    ∃ q U qv, p.2 = .pointer q U ∧ v = .ptr qv ∧ OutArg dm tenv Θ n m U qv
  else if unset cs p = true then
    ∃ q U qv, p.2 = .pointer q U ∧ v = .ptr qv ∧ qv.addr < 2 ^ (8 * dm.sizeofPointer)
  else ValOK dm tenv Θ n m p.2 v

/-- The value of the argument for the parameter `p`, where the parameters
`us` are left unassigned when the arguments are stored (§6.9.1p10): for
those, a pointer that can be stored (§6.2.6.1); for another parameter, a
value it takes (`ValOK`). -/
def ParSt (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m : Mem) (us : List Ident)
    (p : Ident × CType) (v : Value) : Prop :=
  if us.contains p.1 = true then
    ∃ q U qv, p.2 = .pointer q U ∧ v = .ptr qv ∧ qv.addr < 2 ^ (8 * dm.sizeofPointer)
  else ValOK dm tenv Θ n m p.2 v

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

theorem ParSt.upd {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m m' : Mem}
    {us : List Ident} {p : Ident × CType} {v : Value} {id : AllocId}
    (h : ParSt dm tenv Θ n m us p v)
    (ho : ∀ i, i ≠ id → m'.allocs[i]? = m.allocs[i]?) (hn : n ≤ id) :
    ParSt dm tenv Θ n m' us p v := by
  unfold ParSt at h ⊢
  by_cases hc : us.contains p.1 = true
  · simp only [hc, ↓reduceIte] at h ⊢
    exact h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h.upd ho hn

/-- The entry of a parameter of type `t`. -/
def ParamVar (t : CType) (w : Var) : Prop :=
  match t with
  | .int k => w.kind = k ∧ w.agg = none ∧ w.ro = false ∧ w.fix = false
  | .pointer q U =>
    w.agg = some (.pointer q U) ∧ w.ro = q.const ∧ w.cnt = none ∧ w.out = false ∧ w.fn = false ∧
      w.tgt = none ∧ w.mv = none
  | .composite .struct tag => w.agg = some (.composite .struct tag) ∧ w.ro = false
  | _ => False

omit [PtrInv] in
theorem paramVar_fresh (x : Ident) {t : CType} (h : ParamTy t) : ParamVar t (freshVar x t) := by
  cases t with
  | int k => exact ⟨rfl, rfl, rfl, rfl⟩
  | pointer q U => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | composite ck tag =>
    cases ck with
    | struct => exact ⟨rfl, rfl⟩
    | union => exact h.elim
  | _ => exact h.elim

/-- What the parameter of type `t` in allocation `id` holds once the value
`v` of its argument has been stored in it (§6.9.1p10): an integer,
converted to the type of the parameter (§6.5.2.2p7), or the pointer. -/
def StoredAt (dm : DataModel) (m : Mem) (id : AllocId) : CType → Value → Prop
  | .int kc, .int _ y => Fixed dm m kc (dm.convert kc y) id
  | .pointer _ _, .ptr qv => HoldsP dm m id qv
  | _, _ => True

omit [PtrInv] in
theorem StoredAt.of_eq {dm : DataModel} {m m' : Mem} {id : AllocId} {t : CType} {v : Value}
    (h : StoredAt dm m id t v) (he : m'.allocs[id]? = m.allocs[id]?) : StoredAt dm m' id t v := by
  unfold StoredAt at h ⊢
  split
  · exact Fixed.of_eq h he
  · exact HoldsP.of_eq h he
  · trivial

/-- The parameter named in `e` holds the value of its argument. -/
def Stored (dm : DataModel) (env : Env) (m : Mem) (e : (Ident × CType) × Value) : Prop :=
  ∃ p id, env.lookup e.1.1 = some p ∧ p.prov = .alloc id ∧ StoredAt dm m id e.1.2 e.2

omit [PtrInv] in
theorem ids_of_lookup : ∀ {env : Env} {x : Ident} {p : Pointer} {id : AllocId},
    env.lookup x = some p → p.prov = .alloc id → id ∈ ids env
  | [], _, _, _, h, _ => by cases h
  | (y, p0) :: env, x, p, id, h, hp => by
    simp only [List.lookup] at h
    split at h
    · cases h
      simp only [ids, hp]
      exact List.mem_cons_self
    · have := ids_of_lookup h hp
      simp only [ids]
      split
      · exact List.mem_cons_of_mem _ this
      · exact this

/-- Two names denote two objects. -/
theorem Vars.lookup_ne {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem} :
    ∀ {Γ : Scope} {env : Env} {x y : Ident} {p p' : Pointer} {id : AllocId},
    Vars dm tenv Θ n m Γ env → env.lookup x = some p → env.lookup y = some p' → x ≠ y →
    p.prov = .alloc id → p'.prov ≠ .alloc id
  | _, [], _, _, _, _, _, _, h, _, _, _ => by cases h
  | [], _ :: _, _, _, _, _, _, hv, _, _, _, _ => hv.elim
  | v :: Γ, (z, p0) :: env, x, y, p, p', id, hv, hx, hy, hne, hp => by
    obtain ⟨-, ⟨id0, hh, hid, -⟩, ht⟩ := hv
    simp only [List.lookup] at hx hy
    split at hx
    · rename_i hxz
      cases hx
      split at hy
      · rename_i hyz
        exact absurd ((beq_iff_eq.1 hxz).trans (beq_iff_eq.1 hyz).symm) hne
      · intro hp'
        have e : id0 = id := by
          have := hh.prov
          rw [hp] at this
          cases this
          rfl
        exact hid (e ▸ ids_of_lookup hy hp')
    · split at hy
      · cases hy
        intro hp'
        have e : id0 = id := by
          have := hh.prov
          rw [hp'] at this
          cases this
          rfl
        exact hid (e ▸ ids_of_lookup hx hp)
      · exact Vars.lookup_ne ht hx hy hne hp

omit [PtrInv] in
theorem find_assign_ne : ∀ {Γ : Scope} {x y : Ident}, y ≠ x → (Γ.assign x).find y = Γ.find y
  | [], _, _, _ => rfl
  | v :: Γ, x, y, h => by
    simp only [Scope.assign]
    split
    · rename_i hvx
      have hvy : (v.name == y) = false := by
        rw [beq_iff_eq] at hvx
        simp only [hvx, beq_eq_false_iff_ne]
        exact Ne.symm h
      simp only [Scope.find, hvy, Bool.false_eq_true, ↓reduceIte]
    · simp only [Scope.find]
      split
      · rfl
      · exact find_assign_ne h

/-- Storing the arguments in the parameters, one after the other
(§6.9.1p10). Only the parameters change, and each holds the value of its
argument afterwards (`Stored`). The parameters that are not
out-parameters (`os`) are assigned; an out-parameter holds the pointer,
but the function sees it as one to an object it fills (`Var.outify`). -/
theorem bindLoop (hpos : ∀ k, 0 < ctx.dm.sizeOf k) {env : Env} {Θ : Typing} {n : Nat}
    (f : (Ident × CType) × Value → PUnit → Act (ForInStep PUnit))
    (hf : ∀ x t v p r m, env.lookup x = some p → f ((x, t), v) r m =
      (storeVal ctx t p v >>= fun _ => pure (ForInStep.yield PUnit.unit)) m)
    (hown : ∀ i ∈ ids env, n ≤ i) (os : List Ident) :
    ∀ (l : List ((Ident × CType) × Value)) (Δ : Scope) (m : Mem),
      Vars ctx.dm ctx.tenv Θ n m Δ env →
      (∀ e ∈ l, ∃ w, Δ.find e.1.1 = some w ∧ ParamVar e.1.2 w ∧
        (os.contains e.1.1 = true → w.init = false)) →
      (∀ e ∈ l, ParSt ctx.dm ctx.tenv Θ n m os e.1 e.2) →
      (l.map (·.1.1)).Nodup →
      OkA (forIn l PUnit.unit f m) (fun _ m' =>
        Vars ctx.dm ctx.tenv Θ n m' (assignAll Δ ((l.map (·.1.1)).filter fun x => !os.contains x))
          env ∧
        m'.allocs.length = m.allocs.length ∧ (∀ j, j ∉ ids env → m'.allocs[j]? = m.allocs[j]?) ∧
        m'.limit = m.limit ∧
        (∀ j, (∀ e ∈ l, ∀ p, env.lookup e.1.1 = some p → p.prov ≠ .alloc j) →
          m'.allocs[j]? = m.allocs[j]?) ∧
        (∀ e ∈ l, Stored ctx.dm env m' e) ∧ (Hid m → Hid m'))
  | [], Δ, m, hv, _, _, _ => ⟨hv, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, nofun, id⟩
  | ((x, t), v) :: l, Δ, m, hv, hl, hvals, hnd => by
    obtain ⟨w, hfind, hpv, hwi⟩ := hl _ List.mem_cons_self
    have hval := hvals _ List.mem_cons_self
    dsimp only at hfind hpv hval hwi
    have hstep : ∃ id p m1, env.lookup x = some p ∧ id ∈ ids env ∧ p.prov = .alloc id ∧
        storeVal ctx t p v m = .ok ((), m1) ∧ Upd id m m1 ∧
        Vars ctx.dm ctx.tenv Θ n m1 (if os.contains x = true then Δ else Δ.assign x) env ∧
        StoredAt ctx.dm m1 id t v := by
      cases hx : os.contains x
      case true =>
        -- an out-parameter or a pointer declared with `__counted_by`: it
        -- holds the pointer, and stays unassigned
        simp only [ParSt, hx, ↓reduceIte] at hval
        obtain ⟨q, U, qv, rfl, rfl, hpt⟩ := hval
        obtain ⟨hagg, hro, hcn, hout, hfn, htg, hmv⟩ := hpv
        obtain ⟨id, p, hlk, hslot, hid, hm⟩ := hv.find hfind
        obtain ⟨hty, hcell, -⟩ := (Slot.ptr_iff hagg hcn hout hro hfn hmv).1 hslot
        obtain ⟨m1, hs, hcell1, hP, hu⟩ := storeVal_ptr (ctx := ctx) (qv := qv) q U hcell hpt
        refine ⟨id, p, m1, hlk, hid, hslot.prov, hs, hu,
          (hm m1 hu.2 (.inl (hown id hid))).2 ?_ fun _ _ _ => htg, hP⟩
        exact (Slot.ptr_iff hagg hcn hout hro hfn hmv).2 ⟨hty, hcell1, fun h => by rw [hwi hx] at h; cases h⟩
      simp only [ParSt, hx, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      cases t with
      | int k =>
        obtain ⟨hk, hlen, hro, hfx⟩ := hpv
        obtain ⟨k', y, rfl⟩ := hval
        subst hk
        have hsc : Δ.scalar x = some w := by simp [Scope.scalar, hfind, hlen]
        obtain ⟨id, p, hlk, hh, hid, hm⟩ := hv.find_scalar hsc hro fun h => by
          rw [Var.not_hidden_fix hfx] at h; cases h
        obtain ⟨m1, hs, hh1, hu, hfx⟩ :=
          storeVal_int_fixed (k' := k') (width_pos (hpos w.kind)) y hh
        exact ⟨id, p, m1, hlk, hid, hh.prov, hs, hu, (hm m1 hu hh1).1, hfx⟩
      | pointer q U =>
        obtain ⟨hagg, hro, hcn, hout, hfn, htg, hmv⟩ := hpv
        obtain ⟨qv, rfl, hpt⟩ := hval
        obtain ⟨id, p, hlk, hslot, hid, hm⟩ := hv.find hfind
        obtain ⟨hty, hcell, -⟩ := (Slot.ptr_iff hagg hcn hout hro hfn hmv).1 hslot
        obtain ⟨m1, hs, hcell1, hP, hu⟩ := storeVal_ptr (ctx := ctx) (qv := qv) q U hcell hpt.addr_lt
        refine ⟨id, p, m1, hlk, hid, hslot.prov, hs, hu,
          (hm m1 hu.2 (.inl (hown id hid))).1 ?_, hP⟩
        refine (Slot.ptr_iff (v := { w with init := true }) hagg hcn hout hro hfn hmv).2
          ⟨hty, hcell1, fun _ => ⟨qv, hP, ?_⟩⟩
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
          refine ⟨id, p, m1, hlk, hid, hslot.prov, hs, hu,
            (hm m1 hu.2 (.inl (hown id hid))).1 ?_, True.intro⟩
          refine Slot.ofHoldsG (v := { w with init := true }) hagg nofun hty ?_
          rw [show ({ w with init := true } : Var).ro = false from hro]
          refine hh1.mono fun j kj hlj _ => ?_
          simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
          exact .inl ⟨(j, kj), hlj.mem_leaves _ hG.ok, (Nat.zero_add j).symm⟩
      | _ => exact hpv.elim
    obtain ⟨id, p, m1, hlk, hid, hprov, hs, hu, hv1, hst1⟩ := hstep
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.forIn_cons, Act_bind_apply, hf x _ _ p _ m hlk, Act_bind_apply, hs]
    have hΔ : assignAll Δ (((x :: l.map (·.1.1))).filter fun x => !os.contains x) =
        assignAll (if os.contains x = true then Δ else Δ.assign x)
          ((l.map (·.1.1)).filter fun x => !os.contains x) := by
      cases hx : os.contains x <;>
        simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, assignAll, List.foldl_cons]
    refine (bindLoop hpos f hf hown os l _ m1 hv1 (fun e he => ?_) (fun e he =>
      (hvals e (List.mem_cons_of_mem _ he)).upd hu.2 (hown id hid)) hnd.2).mono ?_
    · obtain ⟨w', h3, h4, h5⟩ := hl e (List.mem_cons_of_mem _ he)
      have hne : e.1.1 ≠ x := fun ex => hnd.1 (List.mem_map.2 ⟨e, he, ex⟩)
      split
      · exact ⟨w', h3, h4, h5⟩
      · rw [find_assign_ne hne]
        exact ⟨w', h3, h4, h5⟩
    · rintro _ m2 ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rw [List.map_cons, hΔ]
      have hother : ∀ e ∈ l, ∀ p', env.lookup e.1.1 = some p' → p'.prov ≠ .alloc id :=
        fun e he p' hp' => Vars.lookup_ne hv hlk hp'
          (fun ex => hnd.1 (List.mem_map.2 ⟨e, he, ex.symm⟩)) hprov
      refine ⟨h1, h2.trans hu.1, fun j hj => (h3 j hj).trans (hu.2 j fun e => hj (e ▸ hid)),
        h4.trans hu.3, fun j hj => ?_, fun e he => ?_, fun h => h7 (hu.hid h)⟩
      · refine (h5 j fun e he p' hp' => hj e (List.mem_cons_of_mem _ he) p' hp').trans
          (hu.2 j fun ej => ?_)
        exact hj _ List.mem_cons_self p hlk (by rw [ej]; exact hprov)
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨p, id, hlk, hprov, hst1.of_eq (h5 id hother)⟩
        · exact h6 e he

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

theorem ParOK.of_eq {dm : DataModel} {tenv : TypeEnv} {Θ Θ' : Typing} {n : Nat} {m m' : Mem}
    {os : List Ident} {cs : List (Ident × Ident)} {p : Ident × CType} {v : Value}
    (h : ParOK dm tenv Θ n m os cs p v)
    (hm : ∀ j, j < n → m'.allocs[j]? = m.allocs[j]?) (hΘ : ∀ i, i < n → Θ' i = Θ i) :
    ParOK dm tenv Θ' n m' os cs p v := by
  unfold ParOK at h ⊢
  by_cases hc : os.contains p.1 = true
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨q, U, qv, h1, h2, h3⟩ := h
    exact ⟨q, U, qv, h1, h2, h3.of_eq hm hΘ⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hk : unset cs p = true
    · simp only [hk, ↓reduceIte] at h ⊢
      exact h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h.of_eq hm hΘ

/-- `K` is the value of the count `c` in a call: the constant it is (`szOf`), or the argument
for it converted to the type of its parameter (§6.5.2.2p7). -/
def CntVal (dm : DataModel) (params : List (Ident × CType)) (args : List Value) (c : Ident) (K : Int) : Prop :=
  match szOf c with
  | some n => K = n
  | none => ∃ kc k y, ((c, CType.int kc), Value.int k y) ∈ params.zip args ∧ K = dm.convert kc y

/-- What `__counted_by` asks of the arguments of a call (`counts`: each
pointer with its count): the argument for the pointer points to the first
of as many objects of the type the parameter points to as the count is,
that is, the argument for the count converted to the type of its
parameter (§6.5.2.2p7). -/
def CntPre (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m : Mem)
    (params : List (Ident × CType)) (counts : List (Ident × Ident)) (args : List Value) : Prop :=
  ∀ a c q U qv, counts.lookup a = some c → isFn U = false →
    ((a, CType.pointer q U), Value.ptr qv) ∈ params.zip args →
    ∃ K s al, CntVal dm params args c K ∧
      sizeAlign dm tenv U = some (s, al) ∧ qv.addr % al = 0 ∧
      (qv = Pointer.null ∨ InObj dm tenv Θ n m qv) ∧
      ∀ i : Nat, (i : Int) < K →
        Pointee dm tenv Θ n m U q.const ⟨qv.prov, qv.addr + i * s⟩

theorem CntPre.of_eq {dm : DataModel} {tenv : TypeEnv} {Θ Θ' : Typing} {n : Nat} {m m' : Mem}
    {params : List (Ident × CType)} {cs : List (Ident × Ident)} {args : List Value}
    (h : CntPre dm tenv Θ n m params cs args)
    (hm : ∀ j, j < n → m'.allocs[j]? = m.allocs[j]?) (hΘ : ∀ i, i < n → Θ' i = Θ i) :
    CntPre dm tenv Θ' n m' params cs args := by
  intro a c q U qv hc hU hmem
  obtain ⟨K, s, al, h1, h2, ha, hvd, h3⟩ := h a c q U qv hc hU hmem
  exact ⟨K, s, al, h1, h2, ha, hvd.imp_right fun h =>
    (h.pres fun j hj => Pres.of_eq (hm j hj)).agree (.of_eq hΘ), fun i hi =>
    ((h3 i hi).pres fun j hj => Pres.of_eq (hm j hj)).retype hΘ⟩

/-- The value each parameter of an integer type gets in a call: the
argument converted to its type (§6.5.2.2p7). For the counts of the
function, this is what the typing of the call has (`Typing.cnt`). -/
def cntOf (dm : DataModel) (params : List (Ident × CType)) (args : List Value) (c : Ident) : Int :=
  match (params.zip args).find? (fun e => e.1.1 == c) with
  | some ((_, .int kc), .int _ y) => dm.convert kc y
  | _ => 0

omit [PtrInv] in
theorem find_nodup {α : Type} (f : α → Ident) : ∀ {l : List α} {e : α}, (l.map f).Nodup → e ∈ l →
    l.find? (fun e' => f e' == f e) = some e
  | [], _, _, h => by cases h
  | a :: l, e, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : (f a == f e) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun ex => hnd.1 (ex ▸ List.mem_map_of_mem h)
      simp only [List.find?_cons, hne]
      exact find_nodup f hnd.2 h

/-- The parameters of pointer type declared with `__counted_by` (`cs`). -/
def cntPtrs (cs : List (Ident × Ident)) (params : List (Ident × CType)) : List Ident :=
  (params.filter fun p => unset cs p).map (·.1)

omit [PtrInv] in
theorem cntPtrs_contains {cs : List (Ident × Ident)} {params : List (Ident × CType)}
    {x : Ident} {t : CType} (hnd : (params.map (·.1)).Nodup) (hxt : (x, t) ∈ params) :
    (cntPtrs cs params).contains x = unset cs (x, t) := by
  cases h : unset cs (x, t)
  · rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨⟨x', t'⟩, hm, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
    dsimp only at e
    subst e
    obtain ⟨hm, hf⟩ := List.mem_filter.1 hm
    have e1 := find_nodup (·.1) hnd hm
    have e2 := find_nodup (·.1) hnd hxt
    dsimp only at e1 e2
    rw [e1] at e2
    cases e2
    rw [h] at hf
    cases hf
  · exact List.contains_iff_mem.2 (List.mem_map.2 ⟨(x, t), List.mem_filter.2 ⟨hxt, h⟩, rfl⟩)

/-- What the arguments give the parameters, where the out-parameters and
the pointers declared with `__counted_by` are left unassigned. -/
theorem ParOK.toSt {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem}
    {os : List Ident} {cs : List (Ident × Ident)} {params : List (Ident × CType)}
    {p : Ident × CType} {v : Value} (hnd : (params.map (·.1)).Nodup) (hp : p ∈ params)
    (h : ParOK dm tenv Θ n m os cs p v) : ParSt dm tenv Θ n m (os ++ cntPtrs cs params) p v := by
  unfold ParOK at h
  unfold ParSt
  have hcp := cntPtrs_contains (cs := cs) hnd hp
  by_cases hc : os.contains p.1 = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨q, U, qv, h1, h2, h3⟩ := h
    simp only [List.contains_append, hc, Bool.true_or, ↓reduceIte]
    exact ⟨q, U, qv, h1, h2, h3.addr_lt⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have hc' : os.contains p.1 = false := by simpa using hc
    by_cases hk : unset cs p = true
    · simp only [hk, ↓reduceIte] at h
      simp only [List.contains_append, hc', hcp, hk, Bool.false_or, ↓reduceIte]
      exact h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      have hk' : unset cs p = false := by simpa using hk
      simp only [List.contains_append, hc', hcp, hk', Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
      exact h

omit [PtrInv] in
theorem cntOf_eq {dm : DataModel} {params : List (Ident × CType)} {args : List Value}
    {c : Ident} {kc k : IntKind} {y : Int} (hnd : (params.map (·.1)).Nodup)
    (hlen : args.length = params.length)
    (h : ((c, CType.int kc), Value.int k y) ∈ params.zip args) :
    cntOf dm params args c = dm.convert kc y := by
  have hn : ((params.zip args).map (fun e => e.1.1)).Nodup := by
    have : (params.zip args).map (fun e => e.1.1) = ((params.zip args).map Prod.fst).map (·.1) := by
      rw [List.map_map]; rfl
    rw [this, List.map_fst_zip (by omega)]
    exact hnd
  have hf := find_nodup (fun e : (Ident × CType) × Value => e.1.1) hn h
  dsimp only at hf
  unfold cntOf
  rw [hf]

/-- The pointer to a function the call gives each parameter that is one
(`Var.fn`), with the function's type, by the parameter's name. -/
def fnOf (params : List (Ident × CType)) (args : List Value) (x : Ident) :
    Option (CType × Pointer) :=
  match (params.zip args).find? (fun e => e.1.1 == x) with
  | some ((_, .pointer _ U), .ptr qv) => if isFn U then some (U, qv) else none
  | _ => none

omit [PtrInv] in
theorem fnOf_eq {params : List (Ident × CType)} {args : List Value}
    {x : Ident} {q : Quals} {U : CType} {qv : Pointer} (hnd : (params.map (·.1)).Nodup)
    (hlen : args.length = params.length) (hU : isFn U = true)
    (h : ((x, CType.pointer q U), Value.ptr qv) ∈ params.zip args) :
    fnOf params args x = some (U, qv) := by
  have hn : ((params.zip args).map (fun e => e.1.1)).Nodup := by
    have : (params.zip args).map (fun e => e.1.1) = ((params.zip args).map Prod.fst).map (·.1) := by
      rw [List.map_map]; rfl
    rw [this, List.map_fst_zip (by omega)]
    exact hnd
  have hf := find_nodup (fun e : (Ident × CType) × Value => e.1.1) hn h
  dsimp only at hf
  unfold fnOf
  rw [hf]
  simp [hU]

omit [PtrInv] in
/-- What the typing has for a parameter that is a pointer to a function:
the argument for it. -/
theorem fnOf_some {params : List (Ident × CType)} {args : List Value} {x : Ident} {U : CType}
    {p : Pointer} (h : fnOf params args x = some (U, p)) :
    ∃ q, ((x, CType.pointer q U), Value.ptr p) ∈ params.zip args ∧ isFn U = true := by
  unfold fnOf at h
  split at h
  · rename_i y q U' qv hf
    split at h
    · rename_i hU
      cases h
      have hm := List.mem_of_find?_eq_some hf
      have hy : y = x := by simpa using List.find?_some hf
      subst hy
      exact ⟨q, hm, hU⟩
    · cases h
  · cases h

omit [PtrInv] in
theorem mem_zip_left {α β : Type} : ∀ {l1 : List α} {l2 : List β} {x : α},
    l2.length = l1.length → x ∈ l1 → ∃ y, (x, y) ∈ l1.zip l2
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, hl, _ => by cases hl
  | a :: l1, b :: l2, x, hl, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := mem_zip_left (l2 := l2) (by simpa using hl) h
      exact ⟨y, by simp [hy]⟩

omit [PtrInv] in
theorem allInit_fresh_mem : ∀ {ds : List (Ident × CType)} {v : Var}, v ∈ allInit (freshVars ds) →
    ∃ x t, (x, t) ∈ ds ∧ v = { freshVar x t with init := true }
  | [], _, h => by simp [allInit, freshVars] at h
  | (x, t) :: ds, v, h => by
    simp only [allInit, freshVars, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨x', t', hm, rfl⟩ := allInit_fresh_mem (ds := ds) h
      exact ⟨x', t', List.mem_cons_of_mem _ hm, rfl⟩
    · exact ⟨x, t, List.mem_cons_self, rfl⟩

omit [PtrInv] in
theorem Var.count_name (cs : List (Ident × Ident)) (v : Var) : (v.count cs).name = v.name := by
  unfold Var.count
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

omit [PtrInv] in
theorem Var.count_agg (cs : List (Ident × Ident)) (v : Var) : (v.count cs).agg = v.agg := by
  unfold Var.count
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

omit [PtrInv] in
theorem freshVar_agg_none {x : Ident} {t : CType} (h : (freshVar x t).agg = none) :
    ∃ k, t = .int k := by
  unfold freshVar at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h
  · cases h

omit [PtrInv] in
theorem lookup_mem {β : Type} : ∀ {l : List (Ident × β)} {a : Ident} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (x, y) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hx
      cases h
      have := eq_of_beq hx
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- What the function that calls establishes for the parameters declared
with `__counted_by` (`cs`): where the argument for the count is an
integer, the argument for the pointer points to the first of as many
objects as that integer converted to the type of the count
(§6.5.2.2p7). -/
def CntArgs (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m : Mem)
    (params : List (Ident × CType)) (counts : List (Ident × Ident)) (args : List Value) : Prop :=
  ∀ a c q U qv K, counts.lookup a = some c → isFn U = false →
    ((a, CType.pointer q U), Value.ptr qv) ∈ params.zip args → CntVal dm params args c K →
    ∃ s al, sizeAlign dm tenv U = some (s, al) ∧ qv.addr % al = 0 ∧
      (qv = Pointer.null ∨ InObj dm tenv Θ n m qv) ∧
      ∀ i : Nat, (i : Int) < K →
        Pointee dm tenv Θ n m U q.const ⟨qv.prov, qv.addr + i * s⟩

/-- In a function the check accepts, each count is a parameter of an
integer type (`countsOk`), so its argument is an integer. -/
theorem CntArgs.pre {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem}
    {params : List (Ident × CType)} {cs : List (Ident × Ident)} {args : List Value}
    {ps : List Var} {os : List Ident} (hd : declVars dm tenv true params = .ok ps)
    (hlen : args.length = params.length)
    (hco : countsOk cs (ps.map (Var.count cs)) = true)
    (hvals : ∀ e ∈ params.zip args, ParOK dm tenv Θ n m os cs e.1 e.2)
    (h : CntArgs dm tenv Θ n m params cs args) : CntPre dm tenv Θ n m params cs args := by
  obtain ⟨rfl, -⟩ := declVars_params hd
  intro a c q U qv hc hU hmem
  have hm := lookup_mem hc
  unfold countsOk at hco
  have hall := List.all_eq_true.1 hco (a, c) hm
  simp only [Bool.and_eq_true] at hall
  obtain ⟨-, h2⟩ := hall
  cases hz : szOf c with
  | some n =>
    have hv : CntVal dm params args c n := by unfold CntVal; rw [hz]
    obtain ⟨s, al, h3⟩ := h a c q U qv n hc hU hmem hv
    exact ⟨n, s, al, hv, h3⟩
  | none =>
  simp only [hz, Option.isSome_none, Bool.false_or] at h2
  split at h2
  · rename_i w hw
    have hwm := List.mem_of_find?_eq_some hw
    have hwn : w.name = c := by simpa using List.find?_some hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hwm
    obtain ⟨x, t, hxt, rfl⟩ := allInit_fresh_mem hv
    have hagg : (freshVar x t).agg = none := by
      have := Var.hidden_agg h2
      rw [Var.count_agg] at this
      exact this
    obtain ⟨kc, rfl⟩ := freshVar_agg_none hagg
    rw [Var.count_name] at hwn
    have hx : x = c := hwn
    subst hx
    obtain ⟨y, hy⟩ := mem_zip_left hlen hxt
    obtain ⟨k, y', rfl⟩ : ∃ k y', y = Value.int k y' := by
      have hv := hvals _ hy
      unfold ParOK at hv
      split at hv
      · obtain ⟨_, _, _, he, -⟩ := hv
        cases he
      · split at hv
        · obtain ⟨_, _, _, he, -⟩ := hv
          cases he
        · exact hv
    have hv : CntVal dm params args x (dm.convert kc y') := by
      unfold CntVal; rw [hz]; exact ⟨kc, k, y', hy, rfl⟩
    obtain ⟨s, al, h3⟩ := h a x q U qv _ hc hU hmem hv
    exact ⟨_, s, al, hv, h3⟩
  · cases h2

omit [PtrInv] in
theorem Var.count_adr (cs : List (Ident × Ident)) (v : Var) : (Var.count cs v).adr = v.adr := by
  unfold Var.count
  repeat' split
  all_goals rfl

omit [PtrInv] in
theorem Var.outify_adr (os : List Ident) (v : Var) : (Var.outify os v).adr = v.adr := by
  unfold Var.outify
  split <;> rfl

omit [PtrInv] in
/-- The entry of a parameter in the scope of a function's parameters. -/
theorem find_params {params : List (Ident × CType)} {cs : List (Ident × Ident)}
    {os : List Ident} {x : Ident} {t : CType} (hnd : (params.map (·.1)).Nodup)
    (hxt : (x, t) ∈ params) :
    Scope.find (((allInit (freshVars params)).map (Var.count cs)).map (Var.outify os)) x =
      some (Var.outify os (Var.count cs { freshVar x t with init := true })) := by
  rw [Scope.find_eq_find? (by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
    rw [Var.outify_adr, Var.count_adr]
    exact (freshVars_adr hz : z.adr = none)), List.find?_map]
  have e0 : ((fun v : Var => v.name == x) ∘ Var.outify os) = fun v => v.name == x := by
    funext v
    simp only [Function.comp]
    unfold Var.outify
    split <;> rfl
  have e1 : ((fun v : Var => v.name == x) ∘ Var.count cs) = fun v => v.name == x := by
    funext v
    simp [Var.count_name]
  have e2 : ((fun v : Var => v.name == x) ∘ fun v : Var => { v with init := true }) =
      fun v => v.name == x := by
    funext v
    rfl
  have := freshVars_find hnd hxt
  unfold allInit
  rw [e0, List.find?_map, e1, List.find?_map, e2, this]
  rfl

omit [PtrInv] in
/-- What the check of a function's out-parameters (`outsOk`) says of the
parameters: each is of a pointer type, to a type that is not `const`, and
not declared with `__counted_by`. -/
theorem outsOk_params {dm : DataModel} {tenv : TypeEnv} {params : List (Ident × CType)}
    {cs : List (Ident × Ident)} {os : List Ident} (hnd : (params.map (·.1)).Nodup)
    (h : outsOk dm tenv os ((allInit (freshVars params)).map (Var.count cs)) = true) :
    ∀ x t, (x, t) ∈ params → os.contains x = true →
      (∃ q U, t = .pointer q U ∧ q.const = false ∧ isFn U = false) ∧ cs.lookup x = none := by
  intro x t hxt hx
  have hx' : x ∈ os := by simpa using hx
  have h1 := List.all_eq_true.1 h x hx'
  have hf : ((allInit (freshVars params)).map (Var.count cs)).find? (fun v => v.name == x) =
      some (Var.count cs { freshVar x t with init := true }) := by
    rw [List.find?_map]
    have e : ((fun v : Var => v.name == x) ∘ Var.count cs) = fun v => v.name == x := by
      funext v
      simp [Var.count_name]
    rw [e]
    have := freshVars_find hnd hxt
    unfold allInit
    rw [List.find?_map]
    have e2 : ((fun v : Var => v.name == x) ∘ fun v : Var => { v with init := true }) =
        fun v => v.name == x := by
      funext v
      rfl
    rw [e2, this]
    rfl
  rw [hf] at h1
  dsimp only at h1
  rw [Var.count_agg] at h1
  cases t with
  | pointer q U =>
    simp only [freshVar] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h1
    have hnf : isFn U = false := by
      cases e : isFn U
      · rfl
      · rw [okPte_fn e] at h1
        cases h1.2
    refine ⟨⟨q, U, rfl, ?_, hnf⟩, ?_⟩
    · have := h1.1.1
      revert this
      simp only [Var.count]
      split <;> simp
    · have := h1.1.2
      revert this
      simp only [Var.count]
      split
      · rename_i hf
        rw [okPte_fn hf] at h1
        cases h1.2
      · simp
  | _ => simp [freshVar] at h1
/-- An entry of a scope whose names are distinct, with the object of the
environment at its place: the name denotes that object. -/
theorem Vars.zip_lookup {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem} :
    ∀ {Γ : Scope} {env : Env} {v : Var} {x : Ident} {p : Pointer},
    Vars dm tenv Θ n m Γ env → (Γ.map (·.name)).Nodup → (v, (x, p)) ∈ Γ.zip env →
    env.lookup x = some p ∧ v.name = x
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, hv, _, _ => hv.elim
  | w :: Γ, (y, p0) :: env, v, x, p, hv, hnd, h => by
    obtain ⟨hy, -, ht⟩ := hv
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨by simp [List.lookup], hy⟩
    · obtain ⟨h1, h2⟩ := Vars.zip_lookup ht hnd.2 h
      have hne : (x == y) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        refine hnd.1 ?_
        rw [hy, ← e, ← h2]
        exact List.mem_map_of_mem (List.of_mem_zip h).1
      exact ⟨by simp only [List.lookup, hne]; exact h1, h2⟩

/-- Another typing and other entries for the objects of a function: the
typing has the counts `C`, gives each object the type of its new entry
and agrees with the old one elsewhere, if each object is the object of
its new entry under such a typing. -/
theorem Vars.remap {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem}
    {C : Ident → Int} {O : AllocId → Pointer} {F : Ident → Option (CType × Pointer)}
    {f : Var → Var} (hname : ∀ v, (f v).name = v.name) :
    ∀ {Γ : Scope} {env : Env}, Vars dm tenv Θ n m Γ env → (∀ v ∈ Γ, (f v).tgt = none ∧ v.adr = none ∧ (f v).adr = none) →
    (∀ i ∈ ids env, n ≤ i) →
    (∀ v x p id, (v, (x, p)) ∈ Γ.zip env → Slot dm tenv Θ n m v id p →
      ∀ Θ' : Typing, Θ'.cnt0 = C → Θ'.op = O → Θ'.fn = F → (∀ i, i < n → Θ' i = Θ i) →
      Θ' id = (f v).gty → Slot dm tenv Θ' n m (f v) id p) →
    ∃ Θ' : Typing, Θ'.cnt0 = C ∧ Θ'.op = O ∧ Θ'.fn = F ∧ Θ'.adr = none ∧ (∀ i, i ∉ ids env → Θ' i = Θ i) ∧
      Vars dm tenv Θ' n m (Γ.map f) env
  | [], [], _, _, _, _ => ⟨⟨Θ.ty, C, O, F, none⟩, rfl, rfl, rfl, rfl, fun _ _ => rfl, trivial⟩
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, htg, hown, hs => by
    obtain ⟨hx, ⟨id, hh, hid, -⟩, ht⟩ := h
    have hp := hh.prov
    have hidm : id ∈ ids ((x, p) :: env) := by
      simp only [ids, hp]
      exact List.mem_cons_self
    have hsub : ∀ i ∈ ids env, i ∈ ids ((x, p) :: env) := fun i hi => by
      simp only [ids, hp]
      exact List.mem_cons_of_mem _ hi
    obtain ⟨Θt, hC, hO, hF, hA, hΘt, hvt⟩ := Vars.remap hname ht
      (fun w hw => htg w (List.mem_cons_of_mem _ hw)) (fun i hi => hown i (hsub i hi))
      (fun v' x' p' id' hz => hs v' x' p' id' (by
        simp only [List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hz))
    have hlt : ∀ i, i < n → i ∉ ids env := fun i hi hm => by
      have := hown i (hsub i hm)
      omega
    have hnid : ∀ i, i < n → i ≠ id := fun i hi e => by
      have := hown id hidm
      omega
    refine ⟨⟨fun i => if i = id then (f v).gty else Θt i, C, O, F, none⟩, rfl, rfl, rfl, rfl, fun i hi => ?_,
      ?_⟩
    · have hne : i ≠ id := fun e => hi (e ▸ hidm)
      show (if i = id then (f v).gty else Θt i) = Θ i
      simp only [hne, ↓reduceIte]
      exact hΘt i fun hm => hi (hsub i hm)
    · show Vars dm tenv _ n m (f v :: Γ.map f) ((x, p) :: env)
      refine ⟨(hname v).trans hx, ⟨id, .of_slot ?_ (htg v List.mem_cons_self).2.2, hid,
        AtOK.none (.inr (htg v List.mem_cons_self).1)⟩, ?_⟩
      · refine hs v x p id (by simp) (hh.slot (htg v List.mem_cons_self).2.1) _ rfl rfl rfl (fun i hi => ?_) ?_
        · show (if i = id then (f v).gty else Θt i) = Θ i
          simp only [hnid i hi, ↓reduceIte]
          exact hΘt i (hlt i hi)
        · show (if id = id then (f v).gty else Θt id) = (f v).gty
          simp only [↓reduceIte]
      · refine hvt.retype (fun i hi => ?_) (fun i hi => ?_) (fun c => ?_) ?_ ?_ hA.symm
        · have hne : i ≠ id := fun e => hid (e ▸ hi)
          show (if i = id then (f v).gty else Θt i) = Θt i
          simp only [hne, ↓reduceIte]
        · show (if i = id then (f v).gty else Θt i) = Θt i
          simp only [hnid i hi, ↓reduceIte]
        · unfold Typing.cnt
          rw [hC]
        · show O = Θt.op
          rw [hO]
        · show F = Θt.fn
          rw [hF]

/-- The scope with every object assigned but the out-parameters `os`. -/
def initExcept (os : List Ident) (Γ : Scope) : Scope :=
  Γ.map fun v => if os.contains v.name = true then v else { v with init := true }

omit [PtrInv] in
theorem initExcept_assign (os : List Ident) : ∀ (Γ : Scope) (x : Ident), os.contains x = false →
    initExcept os (Γ.assign x) = initExcept os Γ
  | [], _, _ => rfl
  | v :: Γ, x, hx => by
    simp only [Scope.assign]
    split
    · rename_i hvx
      have e : v.name = x := beq_iff_eq.1 hvx
      simp only [initExcept, List.map_cons, e, hx, Bool.false_eq_true, ↓reduceIte]
    · simp only [initExcept, List.map_cons, List.cons.injEq, true_and]
      exact initExcept_assign os Γ x hx

omit [PtrInv] in
theorem le_initExcept_self (os : List Ident) : ∀ {Γ : Scope},
    (∀ v ∈ Γ, os.contains v.name = true ∨ v.init = true) → Le (initExcept os Γ) Γ
  | [], _ => trivial
  | v :: Γ, h => by
    have ht : Le (initExcept os Γ) Γ :=
      le_initExcept_self os fun w hw => h w (List.mem_cons_of_mem _ hw)
    show Le ((if os.contains v.name = true then v else { v with init := true }) ::
      initExcept os Γ) (v :: Γ)
    by_cases hc : os.contains v.name = true
    · simp only [hc, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, id, fun _ => id, fun _ _ h => ⟨h, by assumption⟩,
        fun _ => Fact.leAll_refl _, ht⟩
    · have hi := (h v List.mem_cons_self).resolve_left hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, fun _ => hi, fun i _ => Var.has_init hi i, (fun h => by simp at h),
        fun _ => Fact.leAll_refl _, ht⟩

omit [PtrInv] in
/-- Once every name of a scope but the out-parameters has been assigned,
every object but those is. -/
theorem le_assignAll_except (os : List Ident) : ∀ (xs : List Ident) (Γ : Scope),
    (Γ.map (·.name)).Nodup → (∀ x ∈ xs, os.contains x = false) →
    (∀ v ∈ Γ, os.contains v.name = true ∨ v.name ∈ xs ∨ v.init = true) →
    Le (initExcept os Γ) (assignAll Γ xs)
  | [], Γ, _, _, h => le_initExcept_self os fun v hv =>
    (h v hv).imp_right fun h => h.resolve_left (by simp)
  | x :: xs, Γ, hnd, hxs, h => by
    have := le_assignAll_except os xs (Γ.assign x) (by rw [assign_names]; exact hnd)
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) fun w hw => by
        obtain ⟨h1, v, hv, hn, hi⟩ := assign_mem hnd hw
        rcases h v hv with hc | hx | hx
        · exact .inl (by rw [hn]; exact hc)
        · rcases List.mem_cons.1 hx with e | hx
          · exact .inr (.inr (h1 (hn.trans e)))
          · exact .inr (.inl (hn ▸ hx))
        · exact .inr (.inr (hi hx))
    rw [initExcept_assign os Γ x (hxs x List.mem_cons_self)] at this
    exact this

omit [PtrInv] in
theorem initExcept_fresh_mem (os : List Ident) : ∀ {ds : List (Ident × CType)} {v : Var},
    v ∈ initExcept os (freshVars ds) → ∃ x t, (x, t) ∈ ds ∧
      v = if os.contains x = true then freshVar x t else { freshVar x t with init := true }
  | [], _, h => by simp [initExcept, freshVars] at h
  | (x, t) :: ds, v, h => by
    simp only [initExcept, freshVars, List.map_append, List.mem_append, List.map_cons,
      List.map_nil, List.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨y, u, hm, rfl⟩ := initExcept_fresh_mem os h
      exact ⟨y, u, List.mem_cons_of_mem _ hm, rfl⟩
    · refine ⟨x, t, List.mem_cons_self, ?_⟩
      simp only [freshVar_name]

omit [PtrInv] in
theorem freshVar_init (x : Ident) (t : CType) : (freshVar x t).init = false := by
  unfold freshVar
  split <;> rfl

omit [PtrInv] in
theorem Var.outify_count_init (os : List Ident) (cs : List (Ident × Ident)) (v : Var)
    (h : os.contains v.name = true) :
    Var.outify os (Var.count cs { v with init := true }) = Var.outify os (Var.count cs v) := by
  have e1 : (Var.count cs { v with init := true }).name = v.name := by
    unfold Var.count; split <;> (try split) <;> rfl
  have e2 : (Var.count cs v).name = v.name := by
    unfold Var.count; split <;> (try split) <;> rfl
  simp only [Var.outify, e1, e2, h, ↓reduceIte]
  cases v with
  | mk name kind init agg ro done fix cnt val out =>
    cases agg with
    | none => simp only [Var.count]; split <;> rfl
    | some T => cases T <;> first | rfl | (simp only [Var.count]; split <;> rfl)

/-- A parameter as the function has it (`Var.count`, `Var.outify`): an
out-parameter is unassigned, every other parameter assigned. -/
def parVar (os : List Ident) (cs : List (Ident × Ident)) (v : Var) : Var :=
  Var.outify os (Var.count cs { v with init := true })

omit [PtrInv] in
theorem initExcept_map (os us : List Ident) (cs : List (Ident × Ident)) : ∀ Γ : Scope,
    (initExcept us Γ).map (parVar os cs) =
      ((allInit Γ).map (Var.count cs)).map (Var.outify os)
  | [] => rfl
  | v :: Γ => by
    simp only [initExcept, allInit, List.map_cons, List.cons.injEq] at *
    refine ⟨?_, initExcept_map os us cs Γ⟩
    split <;> rfl

open Classical in
/-- The pointers the out-parameters `os` of a call hold (`Typing.op`): at
the allocation of an out-parameter, the pointer it holds in `m`; a null
pointer elsewhere. -/
noncomputable def outOp (dm : DataModel) (m : Mem) (os : List Ident) (env : Env) (id : AllocId) :
    Pointer :=
  if ∃ x p, os.contains x = true ∧ env.lookup x = some p ∧ p.prov = .alloc id then
    if h : ∃ qv, HoldsP dm m id qv then h.choose else Pointer.null
  else Pointer.null

omit [PtrInv] in
theorem outOp_out {dm : DataModel} {m : Mem} {os : List Ident} {env : Env} {x : Ident}
    {p qv : Pointer} {id : AllocId} (hptr : 0 < dm.sizeofPointer) (hx : os.contains x = true)
    (hl : env.lookup x = some p) (hp : p.prov = .alloc id) (hP : HoldsP dm m id qv) :
    outOp dm m os env id = qv := by
  have h1 : ∃ x p, os.contains x = true ∧ env.lookup x = some p ∧ p.prov = .alloc id :=
    ⟨x, p, hx, hl, hp⟩
  have h2 : ∃ qv, HoldsP dm m id qv := ⟨qv, hP⟩
  unfold outOp
  simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  exact HoldsP.unique hptr h2.choose_spec hP

omit [PtrInv] in
theorem outOp_none {dm : DataModel} {m : Mem} {os : List Ident} {env : Env} {id : AllocId}
    (h : ∀ x p, os.contains x = true → env.lookup x = some p → p.prov ≠ .alloc id) :
    outOp dm m os env id = Pointer.null := by
  unfold outOp
  have h0 : ¬∃ x p, os.contains x = true ∧ env.lookup x = some p ∧ p.prov = .alloc id :=
    fun ⟨x, p, h1, h2, h3⟩ => h x p h1 h2 h3
  simp only [h0, ↓reduceIte]

/-- The pointer the typing has for each out-parameter `os` of a call
(`Typing.op`), at the allocation of the parameter, which is of the
parameter's type: the argument for it (§6.5.2.2p4). -/
def OpAt (Θ : Typing) (os : List Ident) (env : Env) (params : List (Ident × CType))
    (args : List Value) : Prop :=
  ∀ e ∈ params.zip args, os.contains e.1.1 = true → ∀ qv, e.2 = .ptr qv →
    ∃ p id, env.lookup e.1.1 = some p ∧ p.prov = .alloc id ∧ Θ id = e.1.2 ∧ Θ.op id = qv

/-- What a call leaves at the argument for each out-parameter `os`: a
null pointer, or a pointer to an object of the type the parameter points
to, every integer object of which is assigned (`OutDone`), so that the
caller may read it (§6.3.2.1p2). -/
def OutPost (dm : DataModel) (tenv : TypeEnv) (Θ : Typing) (n : Nat) (m : Mem) (os : List Ident)
    (params : List (Ident × CType)) (args : List Value) : Prop :=
  ∀ e ∈ params.zip args, os.contains e.1.1 = true →
    ∃ q U qv, e.1.2 = .pointer q U ∧ e.2 = .ptr qv ∧ OutDone dm tenv Θ n m U qv

/-- The objects of a scope in which nothing is `const` may be assigned. -/
theorem Vars.writable {dm : DataModel} {tenv : TypeEnv} {Θ : Typing} {n : Nat} {m : Mem} : ∀ {Γ : Scope} {env : Env},
    Vars dm tenv Θ n m Γ env → (∀ v ∈ Γ, v.adr = none ∧ (v.ro = false ∨ ∃ q U, v.agg = some (.pointer q U))) →
    ∀ i ∈ ids env, ∀ a, m.allocs[i]? = some a → a.readOnly = false
  | [], [], _, _, _, hi => by simp [ids] at hi
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | v :: Γ, (x, p) :: env, h, hp, i, hi => by
    obtain ⟨-, ⟨id, hh, -⟩, ht⟩ := h
    simp only [ids, hh.prov, List.mem_cons] at hi
    rcases hi with rfl | hi
    · intro a ha
      obtain ⟨h1, h2⟩ := hp v List.mem_cons_self
      have hs := hh.slot h1
      rcases v.ptr_cases with ⟨q, U, hl⟩ | hnp
      · obtain ⟨⟨-, ⟨a', g1, -, -, -, g5, -⟩, -⟩, -⟩ := (Slot.ptr_iffg hl).1 hs
        rw [ha] at g1; cases g1; exact g5
      · obtain ⟨⟨-, a', S, A, g1, -, -, -, g5, -⟩, -⟩ := (Slot.obj_iffx hnp).1 hs
        rw [ha] at g1; cases g1
        exact g5 (h2.resolve_right fun ⟨q, U, e⟩ => hnp q U e)
    · exact Vars.writable ht (fun w hw => hp w (List.mem_cons_of_mem _ hw)) i hi

/-- The parameters of a function as `__counted_by` has them
(`Var.count`) and as its out-parameters `os` are (`Var.outify`), once the
arguments are stored in them: a count holds the value the typing of the
call has for it, a pointer that is counted points to as many elements
(`CntPre`), and an out-parameter holds the pointer the typing has for it
(`Typing.op`), to an object the function may assign (`OutP`). -/
theorem count_vars {dm : DataModel} {tenv : TypeEnv} {params : List (Ident × CType)}
    {args : List Value} (cs : List (Ident × Ident)) (os : List Ident) {Θ : Typing} {n : Nat}
    {m : Mem} {env : Env} (hptr : 0 < dm.sizeofPointer)
    (hnd : (params.map (·.1)).Nodup) (hlen : args.length = params.length)
    (hv : Vars dm tenv Θ n m (initExcept (os ++ cntPtrs cs params) (freshVars params)) env)
    (hown : ∀ i ∈ ids env, n ≤ i)
    (hvals : ∀ e ∈ params.zip args, ParOK dm tenv Θ n m os cs e.1 e.2)
    (hst : ∀ e ∈ params.zip args, Stored dm env m e)
    (hcnt : CntPre dm tenv Θ n m params cs args)
    (hos : ∀ x t, (x, t) ∈ params → os.contains x = true →
      (∃ q U, t = .pointer q U ∧ q.const = false ∧ isFn U = false) ∧ cs.lookup x = none) :
    ∃ Θ' : Typing, (∀ i, i < n → Θ' i = Θ i) ∧
      Vars dm tenv Θ' n m (((allInit (freshVars params)).map (Var.count cs)).map (Var.outify os))
        env ∧ OpAt Θ' os env params args ∧ Θ'.fn = fnOf params args ∧ Θ'.adr = none := by
  have hndΓ : ((initExcept (os ++ cntPtrs cs params) (freshVars params)).map (·.name)).Nodup := by
    have : (initExcept (os ++ cntPtrs cs params) (freshVars params)).map (·.name) =
        (params.map (·.1)).reverse := by
      rw [← freshVars_names]
      simp only [initExcept, List.map_map]
      congr 1
      funext v
      simp only [Function.comp]
      split <;> rfl
    rw [this]
    exact List.pairwise_reverse.2 (List.Pairwise.imp Ne.symm hnd)
  have key : ∀ v x p id, (v, (x, p)) ∈ (initExcept (os ++ cntPtrs cs params) (freshVars params)).zip env →
      Slot dm tenv Θ n m v id p → ∀ Θ' : Typing, Θ'.cnt0 = cntOf dm params args →
      Θ'.op = outOp dm m os env → Θ'.fn = fnOf params args → (∀ i, i < n → Θ' i = Θ i) →
      Θ' id = (parVar os cs v).gty →
      Slot dm tenv Θ' n m (parVar os cs v) id p := by
    intro v x p id hz hslot Θ' hC hO hFn hn hid
    obtain ⟨hlk, hname⟩ := hv.zip_lookup hndΓ hz
    obtain ⟨x', t, hxt, rfl⟩ := initExcept_fresh_mem (os ++ cntPtrs cs params) (List.of_mem_zip hz).1
    have hx' : x' = x := by
      rw [← hname]
      split <;> exact (freshVar_name x' t).symm
    subst hx'
    have hF : parVar os cs (if (os ++ cntPtrs cs params).contains x' = true then freshVar x' t
        else { freshVar x' t with init := true }) =
        Var.outify os (Var.count cs { freshVar x' t with init := true }) := by
      split <;> rfl
    rw [hF] at hid ⊢
    obtain ⟨a, ha⟩ := mem_zip_left hlen hxt
    have hval := hvals _ ha
    obtain ⟨p', id', hlk', hprov', hsa⟩ := hst _ ha
    dsimp only at hlk' hsa hval
    rw [hlk] at hlk'
    cases hlk'
    have eid : id' = id := by
      have := hslot.prov
      rw [hprov'] at this
      cases this
      rfl
    subst eid
    -- no out-parameter but `x'` is in the allocation of `x'`
    have hother : ∀ y p, y ≠ x' → env.lookup y = some p → p.prov ≠ .alloc id' := fun y p hy hp =>
      Vars.lookup_ne hv hlk hp (Ne.symm hy) hprov'
    cases hx : os.contains x'
    case true =>
      -- an out-parameter
      obtain ⟨⟨q, U, rfl, hq, hnf⟩, hcs⟩ := hos x' t hxt hx
      simp only [ParOK, hx, ↓reduceIte] at hval
      obtain ⟨q', U', qv, he, rfl, hoa⟩ := hval
      cases he
      have hus : (os ++ cntPtrs cs params).contains x' = true := by
        simp only [List.contains_append, hx, Bool.true_or]
      simp only [hus, ↓reduceIte] at hslot
      have hcv : Var.outify os (Var.count cs { freshVar x' (.pointer q U) with init := true }) =
          { name := x', kind := .int, init := false, agg := some (.pointer q U), ro := q.const,
            cnt := cs.lookup x', out := true, done := [] } := by
        have hx' : x' ∈ os := by simpa using hx
        simp [Var.count, Var.outify, freshVar, hx', hnf]
      rw [hcv] at hid ⊢
      obtain ⟨⟨-, hsp⟩, -⟩ := (Slot.ptr_iffx (v := freshVar x' (.pointer q U)) rfl rfl).1 hslot
      have hop : Θ'.op id' = qv := by rw [hO]; exact outOp_out hptr hx hlk hprov' hsa
      refine (Slot.ptr_iffx rfl rfl).2 ⟨⟨hid.trans (Var.gty_eq rfl (.inl rfl)), hsp.1, fun h => by cases h⟩,
        fun hf => by simp [Var.frozen] at hf, fun c _ _ _ hc => by simp [hcs] at hc,
        fun q' U' _ hl => ?_, fun q' U' hl => ?_, (fun _ _ hf => by cases hf),
        fun _ _ h => absurd rfl h⟩
      case refine_2 =>
        have hl' : (some (CType.pointer q U) : Option CType) = some (.pointer q' U') := hl
        cases hl'
        rfl
      have hl' : (some (CType.pointer q U) : Option CType) = some (.pointer q' U') := hl
      cases hl'
      refine ⟨hq, by rw [hop]; exact hsa, ?_⟩
      rw [hop]
      exact hoa.imp_right fun h => (h.retype hn).mono fun o h => by simp [Var.has] at h
    case false =>
    have hnout : ∀ w, Var.outify os (Var.count cs w) = Var.count cs w ∨ w.name ≠ x' :=
      fun w => by
        by_cases e : w.name = x'
        · refine .inl ?_
          have hx' : x' ∉ os := by simpa using hx
          simp [Var.outify, Var.count_name, e, hx']
        · exact .inr e
    have hfv : Var.outify os (Var.count cs { freshVar x' t with init := true }) =
        Var.count cs { freshVar x' t with init := true } :=
      (hnout _).resolve_right (by simp [freshVar_name])
    rw [hfv] at hid ⊢
    have hcp := cntPtrs_contains (cs := cs) hnd hxt
    simp only [ParOK, hx, Bool.false_eq_true, ↓reduceIte] at hval
    have hopn : Θ'.op id' = Pointer.null := by
      rw [hO]
      refine outOp_none fun y p hy hp => hother y p ?_ hp
      intro e
      rw [e, hx] at hy
      cases hy
    cases t with
    | int k =>
      have hus : (os ++ cntPtrs cs params).contains x' = false := by
        rw [List.contains_append, hx, hcp]
        simp [unset, isPtr, isFnPtr]
      simp only [hus, Bool.false_eq_true, ↓reduceIte] at hslot
      simp only [unset, isPtr, isFnPtr, Bool.and_false, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte] at hval
      obtain ⟨k', y, rfl⟩ : ∃ k' y, a = Value.int k' y := hval
      have hnp0 : ∀ q U, ({ freshVar x' (.int k) with init := true } : Var).agg ≠
          some (.pointer q U) := fun q U e => by simp [freshVar] at e
      by_cases hany : (cs.any (fun r => r.2 == x') && (szOf x').isNone) = true
      · have hnz : szOf x' = none := Option.isNone_iff_eq_none.1 (Bool.and_eq_true _ _ ▸ hany).2
        have hcv : Var.count cs { freshVar x' (.int k) with init := true } =
            { name := x', kind := k, init := true, fix := true, ro := true } := by
          simp only [Var.count, freshVar, hany, ↓reduceIte]
        rw [hcv] at hid ⊢
        obtain ⟨⟨-, hG⟩, -⟩ := (Slot.obj_iffx hnp0).1 hslot
        refine (Slot.obj_iffx (fun q U e => by simp at e)).2
          ⟨⟨hid, hG.mono_ro fun _ => rfl⟩, fun _ => ?_, (fun c q U _ hc => by simp at hc),
            (fun q U ho => by simp at ho), (fun q U e => by simp at e), (fun q U _ e => by simp at e),
            fun q U _ e => by simp at e⟩
        show Fixed dm m k (Θ'.cnt x') id'
        unfold Typing.cnt
        rw [hnz]
        dsimp only
        rw [hC, cntOf_eq hnd hlen ha]
        exact hsa
      · have hcv : Var.count cs { freshVar x' (.int k) with init := true } =
            { freshVar x' (.int k) with init := true } := by
          simp only [Var.count, freshVar, hany, Bool.false_eq_true, ↓reduceIte]
        rw [hcv] at hid ⊢
        exact hslot.retype_plain rfl rfl rfl rfl rfl (hid.trans hslot.1.1.symm) hn
    | pointer q U =>
      by_cases hfu : isFn U = true
      · -- a pointer to a function: it holds what the call gave it, which
        -- the typing has (`fnOf`)
        have hun : unset cs (x', .pointer q U) = true := by simp [unset, isFnPtr, hfu]
        have hus : (os ++ cntPtrs cs params).contains x' = true := by
          rw [List.contains_append, hcp, hun]
          simp
        simp only [hus, ↓reduceIte] at hslot
        simp only [hun, ↓reduceIte] at hval
        obtain ⟨q', U', qv, he, rfl, -⟩ := hval
        cases he
        have hcv : Var.count cs { freshVar x' (.pointer q U) with init := true } =
            { name := x', kind := .int, init := false, agg := some (.pointer q U), ro := q.const,
              fn := true } := by
          simp [Var.count, freshVar, hfu]
        rw [hcv] at hid ⊢
        obtain ⟨⟨-, hsp⟩, -⟩ := (Slot.ptr_iffx (v := freshVar x' (.pointer q U)) rfl rfl).1 hslot
        refine (Slot.ptr_iffx rfl rfl).2 ⟨⟨hid.trans (Var.gty_eq rfl (.inl rfl)), hsp.1, fun h => by cases h⟩,
          (fun hf => by simp [Var.frozen] at hf), (fun c _ _ _ hc => by simp at hc),
          (fun _ _ ho => by simp at ho), fun q' U' hl => ?_, fun q' U' _ hl => ?_,
          fun _ _ h => absurd rfl h⟩
        · have hl' : (some (CType.pointer q U) : Option CType) = some (.pointer q' U') := hl
          cases hl'
          rfl
        · have hl' : (some (CType.pointer q U) : Option CType) = some (.pointer q' U') := hl
          cases hl'
          exact ⟨qv, by rw [hFn]; exact fnOf_eq hnd hlen hfu ha, hsa⟩
      have hfu' : isFn U = false := by simpa using hfu
      cases hcl : cs.lookup x' with
      | none =>
        -- a pointer: it is assigned
        have hun : unset cs (x', .pointer q U) = false := by simp [unset, isFnPtr, hfu', hcl]
        have hus : (os ++ cntPtrs cs params).contains x' = false := by
          rw [List.contains_append, hx, hcp, hun]
          rfl
        simp only [hus, Bool.false_eq_true, ↓reduceIte] at hslot
        simp only [hun, Bool.false_eq_true, ↓reduceIte] at hval
        obtain ⟨qv, rfl, hpt⟩ : ∃ qv, a = Value.ptr qv ∧ PointeeN dm tenv Θ n m U q.const qv :=
          hval
        have hcv : Var.count cs { freshVar x' (.pointer q U) with init := true } =
            { name := x', kind := .int, init := true, agg := some (.pointer q U), ro := q.const,
              cnt := none } := by
          simp [Var.count, freshVar, hcl, hfu']
        rw [hcv] at hid ⊢
        obtain ⟨⟨-, hsp⟩, -⟩ :=
          (Slot.ptr_iffx (v := { freshVar x' (.pointer q U) with init := true }) rfl rfl).1 hslot
        exact (Slot.ptr_iff rfl rfl rfl rfl rfl rfl).2 ⟨hid.trans (Var.gty_eq rfl (.inl rfl)), hsp.retype hn⟩
      | some c =>
        -- a pointer declared with `__counted_by`: it points to as many
        -- elements as its count says (§6.5.6p8)
        have hun : unset cs (x', .pointer q U) = true := by simp [unset, isPtr, hcl]
        have hus : (os ++ cntPtrs cs params).contains x' = true := by
          rw [List.contains_append, hcp, hun]
          simp
        simp only [hus, ↓reduceIte] at hslot
        simp only [hun, ↓reduceIte] at hval
        obtain ⟨q', U', qv, he, rfl, -⟩ := hval
        cases he
        have hcv : Var.count cs { freshVar x' (.pointer q U) with init := true } =
            { name := x', kind := .int, init := true, agg := some (.pointer q U), ro := q.const,
              cnt := some c } := by
          simp [Var.count, freshVar, hcl, hfu']
        rw [hcv] at hid ⊢
        obtain ⟨⟨-, hsp⟩, -⟩ := (Slot.ptr_iffx (v := freshVar x' (.pointer q U)) rfl rfl).1 hslot
        refine (Slot.ptr_iffx rfl rfl).2 ⟨⟨hid.trans (Var.gty_eq rfl (.inl rfl)), hsp.1, fun h => by cases h⟩,
          (fun hf => by simp [Var.frozen] at hf), fun c' q' U' _ hc hl _ => ⟨?_, hopn⟩,
          (fun _ _ ho => by simp at ho), fun q' U' hl => ?_, (fun _ _ hf => by simp at hf),
          fun _ _ h => absurd rfl h⟩
        case refine_2 =>
          have hl' : (some (CType.pointer q U) : Option CType) = some (.pointer q' U') := hl
          cases hl'
          rfl
        have hl' : (some (CType.pointer q U) : Option CType) = some (.pointer q' U') := hl
        cases hl'
        have hc' : c = c' := Option.some.inj hc
        subst hc'
        obtain ⟨K, s, al, hK, hsz, hal, hvd, hall⟩ := hcnt x' c q U qv hcl hfu' ha
        refine ⟨qv, s, al, hsa, hsz, hal, hvd.imp_right (·.agree (.of_eq hn)), fun i hi => ?_⟩
        have hKe : Θ'.cnt c = K := ?_
        · exact (hall i (hKe ▸ hi)).retype hn
        unfold Typing.cnt
        unfold CntVal at hK
        split
        · rename_i n hz
          rw [hz] at hK
          exact hK.symm
        · rename_i hz
          rw [hz] at hK
          obtain ⟨kc, k, y, hmem, rfl⟩ := hK
          rw [hC, cntOf_eq hnd hlen hmem]
    | _ =>
      have hus : (os ++ cntPtrs cs params).contains x' = false := by
        rw [List.contains_append, hx, hcp]
        simp [unset, isPtr, isFnPtr]
      simp only [hus, Bool.false_eq_true, ↓reduceIte] at hslot
      exact hslot.retype_plain rfl rfl rfl rfl rfl (hid.trans hslot.1.1.symm) hn
  obtain ⟨Θ', -, hO', hF', hA', hΘ', hv'⟩ := Vars.remap (C := cntOf dm params args)
    (O := outOp dm m os env) (F := fnOf params args) (f := parVar os cs)
    (fun v => by
      show (Var.outify os (Var.count cs { v with init := true })).name = v.name
      unfold Var.outify
      split <;> exact Var.count_name cs _) hv (fun v hv => by
        have h0 : v.tgt = none ∧ v.adr = none := by
          simp only [initExcept, List.mem_map] at hv
          obtain ⟨w, hw, rfl⟩ := hv
          split <;> exact ⟨(freshVars_tgt hw : w.tgt = none), (freshVars_adr hw : w.adr = none)⟩
        refine ⟨?_, h0.2, ((Var.outify_adr _ _).trans (Var.count_adr _ _)).trans h0.2⟩
        show (Var.outify os (Var.count cs { v with init := true })).tgt = none
        unfold Var.outify Var.count
        repeat' split
        all_goals exact h0.1) hown key
  have hv'' : Vars dm tenv Θ' n m
      (((allInit (freshVars params)).map (Var.count cs)).map (Var.outify os)) env := by
    rw [← initExcept_map os (os ++ cntPtrs cs params)]
    exact hv'
  refine ⟨Θ', fun i hi => hΘ' i fun hm => by have := hown i hm; omega, hv'', ?_, hF', hA'⟩
  rintro ⟨⟨x, t⟩, a⟩ he hx qv hq
  dsimp only at hx hq ⊢
  subst hq
  obtain ⟨p, id, hlk, hp, hsa⟩ := hst _ he
  obtain ⟨⟨q, U, rfl, -, hnf⟩, -⟩ := hos x _ (List.of_mem_zip he).1 hx
  obtain ⟨id0, p0, hl0, hs0, -⟩ := hv''.find (find_params hnd (List.of_mem_zip he).1)
  dsimp only at hlk hsa
  rw [hlk] at hl0
  cases hl0
  have e : id0 = id := by
    have := hs0.prov
    rw [hp] at this
    cases this
    rfl
  subst e
  refine ⟨p, id0, hlk, hp, ?_, by rw [hO']; exact outOp_out hptr hx hlk hp hsa⟩
  rw [hs0.1.1]
  have hx' : x ∈ os := by simpa using hx
  simp [Var.gty, Var.hidden, Var.outify, Var.count, freshVar, Var.ty, hx', hnf]

/-- Entering a function of the profile: its parameters are assigned
objects of their own (§6.5.2.2p4, §6.9.1p10), beyond the allocations
there were, none of which has changed. A parameter of pointer type points
to an object there was before, and to as many as its count says where it
is declared with `__counted_by` (`CntPre`, `Var.count`). -/
theorem bindParams_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {fty fdty : CType} (hty : callable fdty fty = true)
    {params : List (Ident × CType)} {args : List Value} {ps : List Var} (Θ : Typing) {m : Mem}
    (cs : List (Ident × Ident)) (os : List Ident)
    (hd : declVars ctx.dm ctx.tenv true params = .ok ps) (hnd : (params.map (·.1)).Nodup)
    (hlen : args.length = params.length)
    (hargs : ∀ e ∈ params.zip args, ParOK ctx.dm ctx.tenv Θ m.allocs.length m os cs e.1 e.2)
    (hcnt : CntPre ctx.dm ctx.tenv Θ m.allocs.length m params cs args)
    (hos : ∀ x t, (x, t) ∈ params → os.contains x = true →
      (∃ q U, t = .pointer q U ∧ q.const = false ∧ isFn U = false) ∧ cs.lookup x = none)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (bindParams ctx fty fdty params args m) (fun r m' => ∃ Θ' : Typing,
      (∀ i, i < m.allocs.length → Θ' i = Θ i) ∧
      Vars ctx.dm ctx.tenv Θ' m.allocs.length m' ((ps.map (Var.count cs)).map (Var.outify os)) r.1 ∧
      OpAt Θ' os r.1 params args ∧ Θ'.fn = fnOf params args ∧ Θ'.adr = none ∧
      m.allocs.length ≤ m'.allocs.length ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (∀ i ∈ r.2, m.allocs.length ≤ i) ∧ (∀ i ∈ ids r.1, m.allocs.length ≤ i ∧ ∀ a, m'.allocs[i]? = some a → a.readOnly = false) ∧
      (Hid m → Hid m') ∧ ∀ e ∈ params.zip args, Stored ctx.dm r.1 m' e) := by
  obtain ⟨rfl, hpt⟩ := declVars_params hd
  unfold bindParams
  simp only [hty, Bool.not_true, bne_self_eq_false, Bool.false_eq_true, hlen, false_or, ↓reduceIte]
  refine OkA.bind (allocObjects_fresh (Γ := []) (tl := []) (Θ := Θ) (n := m.allocs.length) hpos hptr
    (fun d hd => ?_) trivial (Nat.le_refl _) hlim) ?_
  · exact (hpt d hd).2
  rintro ⟨env, ids1⟩ m1 ⟨Θ1, news, hΘ1, hr, hnl, hvs, hle, hsame, hlim1, hids, henv, -, -, -, -, hhd1⟩
  dsimp only at hr hvs hids henv ⊢
  rw [List.append_nil, List.append_nil] at hvs
  have hown : ∀ i ∈ ids env, m.allocs.length ≤ i := fun i hi =>
    (henv i hi).resolve_left (by simp [ids])
  have hnames : (params.zip args).map (fun e => e.1.1) = params.map (·.1) := by
    have : (params.zip args).map (fun e => e.1.1) = ((params.zip args).map Prod.fst).map (·.1) := by
      rw [List.map_map]; rfl
    rw [this, List.map_fst_zip (by omega)]
  have hloop := bindLoop (ctx := ctx) hpos (env := env)
    (fun x _ => match List.lookup x.1.fst env with
      | some p => do
        storeVal ctx x.1.snd p x.snd
        pure (ForInStep.yield PUnit.unit)
      | none => do
        stuck "parameter"
        pure (ForInStep.yield PUnit.unit))
    (fun x t v p r m hl => by simp only [hl]) hown (os ++ cntPtrs cs params) (params.zip args) _ m1
    hvs (fun e he => by
      obtain ⟨⟨x, t⟩, v⟩ := e
      have hp := (List.of_mem_zip he).1
      exact ⟨_, (Scope.find_eq_find? fun v hv => freshVars_adr hv).trans (freshVars_find hnd hp), paramVar_fresh x (hpt _ hp).1,
        fun _ => freshVar_init x t⟩) (fun e he =>
        ((hargs e he).of_eq hsame hΘ1).toSt hnd (List.of_mem_zip he).1) (by rw [hnames]; exact hnd)
  refine OkA.bind hloop ?_
  rintro _ m2 ⟨h1, h2, h3, h4, -, h6, h7⟩
  rw [hnames] at h1
  have hvn := freshVars_names params
  have hle' := le_assignAll_except (os ++ cntPtrs cs params)
    ((params.map (·.1)).filter fun x => !(os ++ cntPtrs cs params).contains x) _
    (by rw [hvn]; exact List.pairwise_reverse.2 (List.Pairwise.imp Ne.symm hnd))
    (fun x hx => by simpa using (List.mem_filter.1 hx).2)
    fun v hv => by
      have : v.name ∈ (freshVars params).map (·.name) := List.mem_map_of_mem hv
      rw [hvn, List.mem_reverse] at this
      cases hc : (os ++ cntPtrs cs params).contains v.name
      · exact .inr (.inl (List.mem_filter.2 ⟨this, by rw [hc]; rfl⟩))
      · exact .inl rfl
  have hsame2 : ∀ j, j < m.allocs.length → m2.allocs[j]? = m.allocs[j]? := fun j hj =>
    (h3 j fun hi => by
      have := hown j hi
      omega).trans (hsame j hj)
  have hsame12 : ∀ j, j < m.allocs.length → m2.allocs[j]? = m1.allocs[j]? := fun j hj =>
    h3 j fun hi => by
      have := hown j hi
      omega
  obtain ⟨Θ2, hΘ2, hvc, hop, hfn, hadr⟩ := count_vars cs os hptr hnd hlen (h1.weaken hle') hown
    (fun e he => ((hargs e he).of_eq hsame hΘ1).of_eq hsame12 fun _ _ => rfl) h6
    (hcnt.of_eq hsame2 hΘ1) hos
  exact ⟨Θ2, fun i hi => (hΘ2 i hi).trans (hΘ1 i hi), hvc, hop, hfn, hadr, by omega, hsame2,
    h4.trans hlim1, fun i hi => (hids i hi).resolve_left (by simp), fun i hi => ⟨hown i hi,
      (h1.weaken hle').writable (fun v hv => by
        obtain ⟨x, t, -, rfl⟩ := initExcept_fresh_mem (os ++ cntPtrs cs params) hv
        have hf : (freshVar x t).adr = none ∧ ((freshVar x t).ro = false ∨ ∃ q U, (freshVar x t).agg = some (.pointer q U)) := by
          unfold freshVar
          split
          · exact ⟨rfl, .inl rfl⟩
          · exact ⟨rfl, .inr ⟨_, _, rfl⟩⟩
          · exact ⟨rfl, .inl rfl⟩
        split <;> exact hf) i hi⟩, fun h => h7 (hhd1 h), h6⟩

/-- Entering a function of the profile (§6.5.2.2). -/
theorem enterFun_spec (hpos : ∀ k, 0 < ctx.dm.sizeOf k) (hptr : 0 < ctx.dm.sizeofPointer)
    {p : Pointer} {id : AllocId} {fd : Fun B}
    {a : Allocation} (Θ : Typing) {m : Mem} {args : List Value} {ps : List Var}
    (hp : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd) (ha : m.allocs[id]? = some a) (hb : a.base = p.addr)
    (os : List Ident)
    (hd : declVars ctx.dm ctx.tenv true fd.params = .ok ps) (hnd : (fd.params.map (·.1)).Nodup)
    (hlen : args.length = fd.params.length)
    (hargs : ∀ e ∈ fd.params.zip args,
      ParOK ctx.dm ctx.tenv Θ m.allocs.length m os fd.counts e.1 e.2)
    (hcnt : CntPre ctx.dm ctx.tenv Θ m.allocs.length m fd.params fd.counts args)
    (hos : ∀ x t, (x, t) ∈ fd.params → os.contains x = true →
      (∃ q U, t = .pointer q U ∧ q.const = false ∧ isFn U = false) ∧ fd.counts.lookup x = none)
    (hlim : m.limit ≤ 2 ^ (8 * ctx.dm.sizeofPointer)) :
    OkA (enterFun ctx fd.type (.ptr p) args m) (fun r m' => ∃ Θ' : Typing, r.1 = fd ∧
      (∀ i, i < m.allocs.length → Θ' i = Θ i) ∧
      Vars ctx.dm ctx.tenv Θ' m.allocs.length m'
        ((ps.map (Var.count fd.counts)).map (Var.outify os)) r.2.1 ∧
      OpAt Θ' os r.2.1 fd.params args ∧ Θ'.fn = fnOf fd.params args ∧ Θ'.adr = none ∧
      m.allocs.length ≤ m'.allocs.length ∧
      (∀ j, j < m.allocs.length → m'.allocs[j]? = m.allocs[j]?) ∧ m'.limit = m.limit ∧
      (∀ i ∈ r.2.2, m.allocs.length ≤ i) ∧ (∀ i ∈ ids r.2.1, m.allocs.length ≤ i ∧ ∀ a, m'.allocs[i]? = some a → a.readOnly = false) ∧
      (Hid m → Hid m') ∧ ∀ e ∈ fd.params.zip args, Stored ctx.dm r.2.1 m' e) := by
  unfold enterFun
  refine OkA.eq_bind (a := p) (m1 := m) rfl ?_
  have hargs1 : ∀ m1 : Mem, m1.allocs = m.allocs → ∀ e ∈ fd.params.zip args,
      ParOK ctx.dm ctx.tenv Θ m1.allocs.length m1 os fd.counts e.1 e.2 := fun m1 hm1 e he => by
    rw [hm1]
    exact (hargs e he).of_eq (fun j _ => by rw [hm1]) fun _ _ => rfl
  have hcnt1 : ∀ m1 : Mem, m1.allocs = m.allocs →
      CntPre ctx.dm ctx.tenv Θ m1.allocs.length m1 fd.params fd.counts args := fun m1 hm1 => by
    rw [hm1]
    exact hcnt.of_eq (fun j _ => by rw [hm1]) fun _ _ => rfl
  refine OkA.bind (lookupFun_spec hp hf ha hb) ?_
  rintro _ m1 ⟨rfl, hm1, hl1⟩
  refine OkA.bind (bindParams_spec hpos hptr (callable_type _) Θ _ os hd hnd hlen (hargs1 m1 hm1) (hcnt1 m1 hm1)
    hos (by rw [hl1]; exact hlim)) ?_
  rintro r m2 ⟨Θ', h0, h1, hop, hfn, hadr, h2, h3, h4, h5, h6, h7, h8⟩
  rw [hm1] at h0 h1 h2 h3 h5 h6
  exact ⟨Θ', rfl, h0, h1, hop, hfn, hadr, h2, h3, h4.trans hl1, h5, h6,
    fun h => h7 (show Hid m1 by unfold Hid; rw [hm1]; exact h), h8⟩

/-- The memory a function leaves: its frame given back and the lifetime
of its parameters ended (§6.2.4p6). -/
def leaveMem (ctx : Ctx B) (fd : Fun B) (ids : List AllocId) (m : Mem) : Mem :=
  ids.foldl Mem.kill { m with frames := m.frames - ctx.platform.frame fd.name }

omit [PtrInv] in
theorem leaveMem_allocs (fd : Fun B) (ids : List AllocId) (m : Mem) :
    (leaveMem ctx fd ids m).allocs.length = m.allocs.length ∧
      ∀ j, j ∉ ids → (leaveMem ctx fd ids m).allocs[j]? = m.allocs[j]? :=
  killAll_allocs ids _

omit [PtrInv] in
theorem Hid.killAll : ∀ (ids : List AllocId) {m : Mem}, Hid m → Hid (ids.foldl Mem.kill m)
  | [], _, h => h
  | id :: ids, _, h => Hid.killAll ids (h.kill id)

omit [PtrInv] in
theorem leaveMem_hid (fd : Fun B) (ids : List AllocId) {m : Mem} (h : Hid m) :
    Hid (leaveMem ctx fd ids m) :=
  Hid.killAll ids (m := { m with frames := m.frames - ctx.platform.frame fd.name }) h

omit [PtrInv] in
theorem leaveMem_limit (fd : Fun B) (ids : List AllocId) (m : Mem) :
    (leaveMem ctx fd ids m).limit = m.limit := by
  unfold leaveMem
  rw [Mem.foldl_kill_limit]

omit [PtrInv] in
theorem bind_eq {α β : Type} {x : Act α} {f : α → Act β} {m m1 : Mem} {a : α}
    (h : x m = .ok (a, m1)) : (x >>= f) m = f a m1 := by
  rw [Act_bind_apply, h]

omit [PtrInv] in
theorem popFrame_eq (fd : Fun B) (m : Mem) :
    popFrame ctx fd m = .ok ((), { m with frames := m.frames - ctx.platform.frame fd.name }) := rfl

omit [PtrInv] in
/-- A `void` function returns (§6.8.6.4p1, §6.9.1p12). -/
theorem leaveFun_void {fd : Fun B} {ids : List AllocId} {out : Outcome} {m : Mem}
    (h : (fd.ret == CType.void) = true) (ho : out = .normal ∨ out = .ret none) :
    leaveFun ctx fd ids out m = .ok (.void, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  rcases ho with rfl | rfl <;> (simp only [h, ↓reduceIte]; rfl)

omit [PtrInv] in
/-- `main` reaches its closing brace: it returns 0 (§5.1.2.2.3). -/
theorem leaveFun_main {fd : Fun B} {ids : List AllocId} {m : Mem}
    (h : (fd.ret == CType.void) = false) (hm : (fd.name == ctx.mainName) = true) :
    leaveFun ctx fd ids .normal m = .ok (.int .int 0, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  simp only [h, hm, Bool.false_eq_true, ↓reduceIte]
  rfl

omit [PtrInv] in
/-- A function returns an integer of its return type (§6.8.6.4p3). -/
theorem leaveFun_ret {fd : Fun B} {ids : List AllocId} {m : Mem} {k : IntKind} (x : Int)
    (h : fd.ret = .int k) :
    leaveFun ctx fd ids (.ret (some (.int k x))) m = .ok (.int k x, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  simp only [h]
  rw [bind_eq (retCheck_int k x _)]
  rfl

omit [PtrInv] in
/-- A function returns a value of the structure type it returns
(§6.8.6.4p3). -/
theorem leaveFun_agg {fd : Fun B} {ids : List AllocId} {m : Mem} {tag : String}
    (bs : List MemByte) (h : fd.ret = .composite .struct tag) :
    leaveFun ctx fd ids (.ret (some (.agg bs))) m = .ok (.agg bs, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  simp only [h]
  rfl


omit [PtrInv] in
/-- A function returns a pointer (§6.8.6.4p3). -/
theorem leaveFun_ptr {fd : Fun B} {ids : List AllocId} {m : Mem} {q : Quals} {U : CType}
    (qv : Pointer) (h : fd.ret = .pointer q U) :
    leaveFun ctx fd ids (.ret (some (.ptr qv))) m = .ok (.ptr qv, leaveMem ctx fd ids m) := by
  unfold leaveFun
  rw [bind_eq (popFrame_eq fd m), bind_eq (killAll_eq ids _)]
  simp only [h]
  rfl

end safecc.Safe
