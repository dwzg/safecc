-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabDim
import safecc.Front.Sem.ElabSize
import safecc.Front.Sem.Fun

/-!
# The elaborator on declarators with functions

The declarators of the fragment that are function declarators: that of a
declaration of a function (`lprotoDecl`, §6.7.6.3), whose parameter type
list the elaborator turns into the types of the parameters
(`elabParams_proto`), and that of a pointer to a function, `T (*x)(params)`
(`ldeclr`, §6.7.6.1). The elaborator gives a declarator of a declaration
of the fragment the identifier and the type `ldeclr` gives
(`ldeclr_elab`), so it declares an object of the fragment in a block as
the surface semantics does (`elabDecl_obj`, `elabDecl_init`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-- Unfold the monad of the elaborator in `h`. -/
macro "esimp " h:ident : tactic => `(tactic| simp [err, throw, throwThe, MonadExceptOf.throw,
  StateT.lift, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
  modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind, Except.bind,
  pure, StateT.pure, Except.pure] at $h:ident)

/-- The tags in scope name the same types in the elaborator. -/
def TagsOk (st : String → Option (CompositeKind × String)) (s : Elab.St) : Prop :=
  ∀ tg k c, st tg = some (k, c) →
    s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c }

/-- The declaration specifiers of the fragment give the type `lbase`
gives, and nothing else (§6.7.2p2, §6.7.2.3p7, §6.7.3). -/
theorem elabSpecs_lbase {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {t0 : CType} {c0 : Qual} {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (hb : lbase st td specs = some (t0, c0)) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } := by
  rcases lbase_cases hb with ⟨ks, k, hp, hk, rfl⟩ | ⟨u, tag, k, core, hsu, htg, hk, rfl⟩ |
    ⟨y, c, c', -, -, hy, hty, rfl⟩ | ⟨tag, -, hen, rfl⟩
  · exact elabSpecs_primTy hp hk h
  · exact elabSpecs_su hsu (ht _ _ _ htg) rfl hk h
  · exact elabSpecs_td hy (htd _ _ _ hty).1 h
  · exact elabSpecs_enumRef hen h

theorem stbind_ok {α β : Type} {x : E α} {f : α → E β} {s : Elab.St} {r : β × Elab.St}
    (h : StateT.bind x f s = .ok r) : ∃ a s1, x s = .ok (a, s1) ∧ f a s1 = .ok r := by
  simp only [StateT.bind, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    exact ⟨v.1, v.2, hv, h⟩

/-- A list of parameters whose names were checked is what was elaborated. -/
theorem checkedParams_ok {p : E (List (Option String × QType))} {s s' : Elab.St}
    {r : List (Option String × QType)} (h : checkedParams p s = .ok (r, s')) : p s = .ok (r, s') := by
  unfold checkedParams at h
  obtain ⟨r1, s1, h1, h⟩ := stbind_ok h
  obtain ⟨u, s2, h2, h⟩ := stbind_ok h
  cases h
  suffices hs : s' = s1 by rw [hs]; exact h1
  unfold checkParams at h2
  obtain ⟨g, s3, h3, h2⟩ := stbind_ok h2
  cases h3
  revert h2
  cases dupName ((s1.ids.headD []).filter (!isParam ·)) (r.filterMap (·.1)) with
  | some x => intro h2; exact absurd h2 err_ok
  | none => intro h2; cases h2; rfl

/-- `Elab.withScope` in an empty scope is `Elab.inScope`. -/
theorem withScope_in {α : Type} {p : E α} {s s' : Elab.St} {r : α × Scope} (h : withScope {} p s = .ok (r, s')) :
    inScope p s = .ok (r.1, s') := by
  unfold withScope at h
  unfold inScope
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    pure, StateT.pure, Except.pure] at h ⊢
  rcases h1 : p { s with ids := [] :: s.ids, tags := [] :: s.tags } with _ | ⟨r1, s1⟩ <;>
    rw [h1] at h <;> dsimp only at h ⊢
  · cases h
  · cases h; rfl

/-- `Elab.paramList`: the parameters that `p` gives in a new scope, and the other
declarations of it. -/
theorem paramList_ok {p : E (List (Option String × QType))} {s s' : Elab.St}
    {r : List (Option String × QType)} {sc : Scope} (h : paramList p s = .ok ((r, sc), s')) :
    ∃ s1, p { s with ids := [] :: s.ids, tags := [] :: s.tags } = .ok (r, s1) ∧
      s' = { s1 with ids := s1.ids.drop 1, tags := s1.tags.drop 1 } ∧
      sc = { ids := (s1.ids.head?.getD []).filter (!isParam ·), tags := s1.tags.head?.getD [] } := by
  unfold paramList withScope at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    pure, StateT.pure, Except.pure] at h
  rcases h1 : checkedParams p { s with ids := [] :: s.ids, tags := [] :: s.tags } with _ | ⟨r1, s1⟩ <;>
    rw [h1] at h <;> dsimp only at h
  · cases h
  · cases h
    exact ⟨s1, checkedParams_ok h1, rfl, rfl⟩

/-- `s'` is the state `s`, but for parameters that are in scope in the innermost
scope (`Elab.bindParam`). -/
def ParamsIn (s s' : Elab.St) : Prop :=
  ∃ f fs fr, s.ids = f :: fs ∧ (∀ b ∈ fr, isParam b = true) ∧ s' = { s with ids := (fr ++ f) :: fs }

theorem ParamsIn.refl {s : Elab.St} (h : s.ids ≠ []) : ParamsIn s s := by
  obtain ⟨f, fs, hs⟩ := List.exists_cons_of_ne_nil h
  exact ⟨f, fs, [], hs, by simp, by rw [List.nil_append, ← hs]⟩

theorem ParamsIn.trans {s1 s2 s3 : Elab.St} (h1 : ParamsIn s1 s2) (h2 : ParamsIn s2 s3) : ParamsIn s1 s3 := by
  obtain ⟨f, fs, fr, e, hf, rfl⟩ := h1
  obtain ⟨f', fs', fr', e', hf', rfl⟩ := h2
  cases e'
  refine ⟨f, fs, fr' ++ fr, e, fun b hb => ?_, by rw [List.append_assoc]⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact hf' b hb
  · exact hf b hb

theorem ParamsIn.ne {s1 s2 : Elab.St} (h : ParamsIn s1 s2) : s2.ids ≠ [] := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h; simp

/-- The scope of a parameter list that declares parameters only. -/
theorem ParamsIn.leave {s s1 : Elab.St} (h : ParamsIn { s with ids := [] :: s.ids, tags := [] :: s.tags } s1) :
    { s1 with ids := s1.ids.drop 1, tags := s1.tags.drop 1 } = s ∧
      ({ ids := (s1.ids.head?.getD []).filter (!isParam ·), tags := s1.tags.head?.getD [] } : Scope) = {} := by
  obtain ⟨f, fs, fr, e, hf, rfl⟩ := h
  cases e
  refine ⟨rfl, ?_⟩
  simp only [List.head?_cons, Option.getD_some, List.append_nil, Scope.mk.injEq, and_true]
  exact List.filter_eq_nil_iff.2 fun b hb => by simp [hf b hb]

/-! ## The types of the declarators -/

theorem baseTy_ptrDecl : ∀ (ptrs : List (List String)) (t : CType) (c : Qual),
    baseTy t = true → baseTy (ptrDecl (t, c) ptrs).1 = true
  | [], _, _, h => h
  | _ :: qs, _, _, _ => baseTy_ptrDecl qs _ _ rfl

/-- The types typedef names name in declarations: integer,
structure, union, pointer and array types (§6.7.8p3: object types of the
fragment), and function types. -/
def TdShape (td : String → Option (CType × Qual)) : Prop :=
  ∀ x t c, td x = some (t, c) → DeclShape t c

/-- The typedef names of the fragment name types of the shape the
declarators need (§6.7.8p3). -/
theorem TdOk.shape {td : String → Option (CType × Qual)} {ids : List (List (String × Binding))}
    (h : TdOk td ids) : TdShape td := fun x t c hx => (h x t c hx).2

theorem TdShape.none : TdShape (fun _ => none) := fun _ _ _ h => by cases h

/-- A new scope, empty, hides no typedef name (§6.2.1p4). -/
theorem TdOk.push {td : String → Option (CType × Qual)} {ids : List (List (String × Binding))}
    (h : TdOk td ids) : TdOk td ([] :: ids) := by
  intro x t c hx
  obtain ⟨h1, h2⟩ := h x t c hx
  exact ⟨by simpa [List.findSome?] using h1, h2⟩

theorem findSome_param {ids : List (List (String × Binding))} {x y : String} {b : Binding} (h : y ≠ x) :
    ∀ {f fs}, ids = f :: fs → (((x, b) :: f) :: fs).findSome? (·.lookup y) = ids.findSome? (·.lookup y) := by
  rintro f fs rfl
  simp [List.findSome?_cons, List.lookup, beq_false_of_ne h]

theorem hideId_some {α : Type} {f : String → Option α} {x : Option String} {y : String} {a : α}
    (h : hideId f x y = some a) : f y = some a ∧ ∀ z, x = some z → y ≠ z := by
  cases x with
  | none => exact ⟨h, fun _ h => by cases h⟩
  | some z =>
    simp only [hideId] at h
    split at h
    · cases h
    · rename_i hn; exact ⟨h, fun _ e => by cases e; exact hn⟩

theorem TdShape.hide {td : String → Option (CType × Qual)} (h : TdShape td) (x : Option String) :
    TdShape (hideId td x) := fun y t c hy => h y t c (hideId_some hy).1

/-- A parameter is in scope after its declarator (`Elab.bindParam`), and hides what
its identifier named before (`hideId`). -/
theorem bindParam_ok {x : Option String} {t : QType} {s s' : Elab.St} {u : Unit} (hne : s.ids ≠ [])
    (h : bindParam x t s = .ok (u, s')) :
    ParamsIn s s' ∧ (∀ st, TagsOk st s → TagsOk st s') ∧ (∀ td, TdOk td s.ids → TdOk (hideId td x) s'.ids) ∧
      ∀ (dm : DataModel) (ec : String → Option Int), IceAgrees dm (PEnv.ofEcs ec) s →
        IceAgrees dm (PEnv.ofEcs (hideId ec x)) s' := by
  obtain ⟨f, fs, hs⟩ := List.exists_cons_of_ne_nil hne
  cases x with
  | none =>
    cases h
    exact ⟨.refl hne, fun _ h => h, fun _ h => h, fun _ _ h => h⟩
  | some x =>
    simp only [bindParam, bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, hs, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨⟨f, fs, [(x, .var x t false)], hs, by simp [isParam], rfl⟩, fun _ h => h, fun td htd y ty c hy => ?_,
      fun dm ec h => ⟨h.dm, fun y v hy => ?_, fun _ _ _ h => by simp [PEnv.ofEcs] at h⟩⟩
    · obtain ⟨h1, h2⟩ := hideId_some hy
      rw [findSome_param (h2 x rfl) hs]
      exact htd y ty c h1
    · simp only [PEnv.ofEcs, Option.map_eq_some_iff] at hy
      obtain ⟨a, hy, e⟩ := hy
      cases e
      obtain ⟨h1, h2⟩ := hideId_some hy
      show List.findSome? _ (((x, Binding.var x t false) :: f) :: fs) = _
      rw [findSome_param (h2 x rfl) hs]
      exact h.enum y _ (by simp [PEnv.ofEcs, h1])

/-- The object types of the fragment have the shape `TdShape` asks. -/
theorem objTy_shape {E : TypeEnv} {t : CType} (h : objTy E t = true) :
    baseTy t = true ∨ ∃ e n, t = .array e n := by
  cases t with
  | array e n => exact .inr ⟨e, n, rfl⟩
  | float => exact .inl h
  | _ => first | exact .inl rfl | simp [objTy] at h

/-- The types a typedef name of the fragment names have that shape. -/
theorem tdTy_shape {E : TypeEnv} {t : CType} {c : Qual} (h : tdTy E t c = true) : DeclShape t c := by
  simp only [tdTy, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ((h | ⟨h, hc⟩) | h) | h
  · exact (objTy_shape h).imp_right .inl
  · obtain rfl : c = {} := by simpa using hc
    obtain ⟨r, ps, v, rfl, -⟩ := fnTy_fun h
    exact .inr (.inr ⟨⟨r, ps, v, rfl⟩, rfl⟩)
  · unfold incTd at h
    split at h
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inr ⟨⟨_, _, _, rfl⟩, by simpa using h⟩)
    · cases h
  · unfold flexTy at h
    split at h
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · cases h

/-- The types `lbase` gives are integer, structure, union types, or those
typedef names name. -/
theorem lbase_ty {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (htd : TdShape td) {specs : List Ast.Spec}
    {t0 : CType} {c0 : Qual} (hb : lbase st td specs = some (t0, c0)) :
    DeclShape t0 c0 := by
  have hb0 := hb
  rcases lbase_cases hb with ⟨ks, k, -, hk, rfl⟩ | ⟨u, tag, k, core, -, -, -, rfl⟩ |
    ⟨y, c, c', hp, hs, ht, h, rfl⟩ | ⟨tag, -, -, rfl⟩
  · exact .inl (primTy_type hk).2.2
  · exact .inl rfl
  · rcases htd _ _ _ h with h' | h' | ⟨⟨r, ps, v, rfl⟩, rfl⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · refine .inr (.inr ⟨⟨r, ps, v, rfl⟩, ?_⟩)
      by_cases hc : c = {}
      · subst hc; rfl
      · simp [lbase, hp, hs, ht, h, funTy, hc] at hb0
  · exact .inl rfl

/-- The declaration specifiers of the return type of a function of the
fragment, with the pointer declarators `ptrs` (`lfunDecl`): specifiers
that name the type `t0` with the qualifiers `c0` (`lbaseP`), with which the pointer declarators
give no array type (§6.7.6.3p1), or `void` without pointer declarators
(§6.9.1p3). -/
def RetSpecs (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) (t0 : CType) (c0 : Qual) (ptrs : List (List String)) : Prop :=
  lbaseP st td specs ptrs = some (t0, c0) ∧ retTy (ptrDecl (t0, c0) ptrs).1 = true ∨
    voidSpecs specs = true ∧ t0 = .void ∧ c0 = {} ∧ ptrs = []

/-- The specifiers of a return type name a type. -/
theorem RetSpecs.lbaseP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {t0 : CType} {c0 : Qual}
    {ptrs : List (List String)} (h : RetSpecs st td specs t0 c0 ptrs) :
    ∃ ps, Sem.lbaseP st td specs ps = some (t0, c0) := by
  rcases h with ⟨hb, -⟩ | ⟨hv, rfl, rfl, -⟩
  · exact ⟨_, hb⟩
  · exact ⟨_, voidSpecs_lbaseP hv⟩

theorem voidSpecs_eq {specs : List Ast.Spec} (h : voidSpecs specs = true) :
    specs = [.prim "void"] := by
  unfold voidSpecs at h
  split at h
  · rfl
  · cases h

/-- The types the declarators of the fragment give, without an array
declarator: those of `baseTy`, or an array or a function type a typedef
name names, without pointer declarators. -/
theorem lbaseP_shape {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (htd : TdShape td) {specs : List Ast.Spec}
    {ptrs : List (List String)} {t0 : CType} {c0 : Qual} (hb : lbaseP st td specs ptrs = some (t0, c0)) :
    DeclShape (ptrDecl (t0, c0) ptrs).1 (ptrDecl (t0, c0) ptrs).2 := by
  rcases lbaseP_cases hb with hb' | ⟨-, -, hp, rfl⟩
  · cases ptrs with
    | nil => exact lbase_ty htd hb'
    | cons _ qs => exact .inl (baseTy_ptrDecl qs _ _ rfl)
  · cases ptrs with
    | nil => exact absurd rfl hp
    | cons _ qs => exact .inl (baseTy_ptrDecl qs _ _ rfl)

/-- The type of a parameter (`ladjust`) is of `baseTy`. -/
theorem ladjust_baseTy {tc : CType × Qual} {t : CType} (h : ladjust tc = some t)
    (hs : DeclShape tc.1 tc.2) : baseTy t = true := by
  obtain ⟨t0, c⟩ := tc
  rcases hs with hs | ⟨e, n, rfl⟩ | ⟨⟨r, ps, v, rfl⟩, rfl⟩
  · cases t0 <;> simp only [baseTy, Bool.false_eq_true] at hs <;> simp only [ladjust] at h <;>
      cases h <;> first | rfl | exact hs
  · simp only [ladjust] at h
    cases h; rfl
  · cases h; rfl

/-- The type of a parameter (`ladjust`) is the type the elaborator
adjusts to (`adjustParam`, §6.7.6.3p7), and `lqual` its qualifiers. -/
theorem ladjust_adjust {tc : CType × Qual} {t : CType} (h : ladjust tc = some t)
    (hs : DeclShape tc.1 tc.2) :
    adjustParam { ty := tc.1, const := tc.2.const, volatile := tc.2.volatile } =
      { ty := t, const := (lqual tc).const, volatile := (lqual tc).volatile } := by
  obtain ⟨t0, c⟩ := tc
  rcases hs with hs | ⟨e, n, rfl⟩ | ⟨⟨r, ps, v, rfl⟩, rfl⟩
  · cases t0 <;> simp [baseTy] at hs <;> simp only [ladjust] at h <;> cases h <;>
      simp_all [adjustParam, lqual]
  · simp only [ladjust] at h
    cases h; rfl
  · cases h; rfl

theorem lbaseP_ne_nil {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {ptrs : List (List String)}
    {tc : CType × Qual} (hb : lbaseP st td [] ptrs = some tc) : False := by
  have hk : primTy [] = none := rfl
  simp [lbaseP, lbase, primSpecs, hk] at hb

theorem stripCount_const {ptrs : List (List String)} {x : String}
    (hq : ptrs.all pquOk = true) :
    stripCount (.mk ptrs (.ident x)) = .mk ptrs (.ident x) := by
  unfold stripCount
  simp only [bareDecl]
  split
  · rename_i q rest _ heq
    have hq' : pquOk q = true :=
      List.all_eq_true.1 hq q (List.mem_reverse.1 (by rw [heq]; exact List.mem_cons_self ..))
    have hf : q.filter (fun k => (Ast.countedBy? k).isNone) = q := pquOk_filter hq'
    rw [hf, ← heq, List.reverse_reverse]
  · rfl

/-- The elaborator takes from the declarator of a parameter that is an
identifier the `__counted_by` that `uncount` takes. -/
theorem stripCount_uncount (ptrs : List (List String)) (x : String) :
    stripCount (.mk ptrs (.ident x)) = .mk (uncount ptrs) (.ident x) := by
  unfold stripCount uncount
  simp only [bareDecl]
  rcases h : ptrs.reverse with _ | ⟨q, rest⟩
  · simp only [List.reverse_eq_nil_iff] at h
    simp [h]
  · rfl

/-- The identifier `lprotoDecl` gives is that of the declarator. -/
theorem lprotoDecl_name {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {x y : String} {pps : List Ast.Param} {r : CType} {tys : List CType}
    (h : lprotoDecl st td specs (.mk ptrs (.func (.ident x) pps false)) = some (y, r, tys)) :
    y = x := by
  simp only [lprotoDecl] at h
  have key : ∀ (o : Option (List CType)) (f : List CType → CType), (o.map fun ts => (x, f ts, ts)) =
      some (y, r, tys) → y = x := by
    intro o f ho
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 ho
    simp only [Prod.mk.injEq] at he
    exact he.1.symm
  revert h
  split
  · split
    · exact key _ (fun _ => _)
    · intro h; cases h
  · split
    · exact key _ (fun _ => _)
    · intro h; cases h

/-- Parameters whose pointer declarators have no `__counted_by`. -/
def NoCounts (ps : List Ast.Param) : Prop :=
  ∀ p ∈ ps, ∃ ss ptrs d, p = .mk ss (.mk ptrs d) ∧ ptrs.all pquOk = true

theorem getLast_countOf {ptrs : List (List String)} (hq : ptrs.all pquOk = true) :
    ptrs.getLast?.bind Ast.countOf = none := by
  rcases h : ptrs.getLast? with _ | q
  · rfl
  · exact pquOk_countOf (List.all_eq_true.1 hq q (List.mem_of_getLast? h))

/-- Without `__counted_by`, no parameter is counted. -/
theorem paramCounts_none {ps : List Ast.Param} (hn : NoCounts ps)
    (params : List (Option String × QType)) (s : Elab.St) :
    paramCounts ps params s = .ok ([], s) := by
  unfold paramCounts
  simp only [bind, StateT.bind, Except.bind]
  rw [forIn_eq _ _ (fun _ b => b)]
  · have e : ∀ l : List (Ast.Param × Nat), l.foldl (fun b _ => b) ([] : List (Nat × Nat)) = [] := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [e]; rfl
  · intro a ha b
    obtain ⟨ss, ptrs, d, he, hq⟩ := hn a.1 (List.fst_mem_of_mem_zipIdx ha)
    obtain ⟨p, i⟩ := a
    dsimp only at he
    subst he
    simp only [getLast_countOf hq]
    rfl

/-- A loop of the elaborator whose body leaves the state alone leaves it
alone. -/
theorem forIn_keepS {α β : Type} {f : α → β → E (ForInStep β)}
    (hf : ∀ a b s r s', f a b s = .ok (r, s') → s' = s) :
    ∀ (l : List α) (b : β) (s s' : Elab.St) (r : β), forIn l b f s = .ok (r, s') → s' = s
  | [], b, s, s', r, h => by
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  | a :: l, b, s, s', r, h => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    rcases h1 : f a b s with _ | ⟨y, s2⟩ <;> rw [h1] at h
    · cases h
    · cases hf a b s _ _ h1
      cases y with
      | done => simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      | yield b2 => exact forIn_keepS hf l b2 s s' r h

/-- The elaborator reads which parameters are declared with
`__counted_by`, and changes nothing. -/
theorem paramCounts_keep {ps : List Ast.Param} {params : List (Option String × QType)}
    {s s' : Elab.St} {r : List (Nat × Nat)} (h : paramCounts ps params s = .ok (r, s')) : s' = s := by
  unfold paramCounts at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  rename_i v h1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  refine forIn_keepS (fun a b s r s' h => ?_) _ _ _ _ _ h1
  obtain ⟨⟨ss, ⟨ptrs, d⟩⟩, i⟩ := a
  dsimp only at h
  rcases hc : ptrs.getLast?.bind Ast.countOf with _ | x <;> simp only [hc] at h
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
  rcases hj : List.findIdx? (fun x_1 => x_1.fst == some x) params with _ | j <;> simp only [hj] at h
  · exact absurd h err_bind_ok
  rcases hpi : params[i]? with _ | ⟨_, ⟨ti, _, _⟩⟩ <;>
    rcases hpj : params[j]? with _ | ⟨_, ⟨tj, _, _⟩⟩ <;>
    try (simp only [hpi, hpj] at h; exact absurd h err_bind_ok)
  rw [hpi, hpj] at h
  cases ti <;> cases tj <;> (try exact absurd h err_bind_ok)
  dsimp only at h
  split at h
  · exact absurd h err_bind_ok
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm

theorem elabSpecs_void {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (h : elabSpecs n [.prim "void"] s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := .void } } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ specStep] at h
  · simp [specStep, PrimCount.add, PrimCount.total, PrimCount.type, pure, StateT.pure,
      Except.pure] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · intro x hx b s
    simp only [List.mem_singleton] at hx
    subst hx; rfl

/-- `void` as the parameter type list: no parameters (§6.7.6.3p10). -/
theorem elabParams_void {n : Nat} {s s' : Elab.St} {r : List (Option String × QType)}
    (h : elabParams n [.mk [.prim "void"] (.mk [] .none)] s = .ok (r, s')) :
    s' = s ∧ r = [(none, { ty := .void })] := by
  cases n with
  | zero => rw [elabParams] at h; exact absurd h err_ok
  | succ n =>
  rw [elabParams] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := elabSpecs_void h1
  simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
  have hsq : stripArrayQuals (.mk [] .none) = (.mk [] .none, []) := by
    simp [stripArrayQuals, stripDirectQuals]
  simp only [hsq, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Ast.countOf,
    List.findSome?_nil, Option.isSome_none, List.isEmpty_nil] at h
  have hsc : stripCount (.mk [] .none) = .mk [] .none := rfl
  rw [hsc] at h
  obtain ⟨⟨di, s2⟩, h2, h⟩ := bind_ok.1 h
  cases n with
  | zero => rw [elabDeclarator] at h2; exact absurd h2 err_ok
  | succ n =>
  rw [elabDeclarator] at h2
  obtain ⟨-, h2⟩ := ite_err_ok h2
  simp only [bind, StateT.bind, Except.bind, List.forIn_nil, pure, StateT.pure, Except.pure] at h2
  cases n with
  | zero => rw [elabDirect] at h2; exact absurd h2 err_ok
  | succ n =>
  simp only [elabDirect, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨⟨r', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [elabParams, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem elabSpecs_ret {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {t0 : CType} {c0 : Qual} {ptrs : List (List String)} {n : Nat} {s s' : Elab.St} {info : SpecInfo}
    (hb : RetSpecs st td specs t0 c0 ptrs) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } := by
  rcases hb with ⟨hb, -⟩ | ⟨hv, rfl, rfl, -⟩
  · exact elabSpecs_lbaseP hb ht htd h
  · rw [voidSpecs_eq hv] at h
    exact elabSpecs_void h

/-! ## Declarators of functions -/


theorem lprotoParam_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {p : Ast.Param}
    {t : CType} (h : lprotoParam st td p = some t) :
    ∃ specs ptrs d t0 c0, p = .mk specs (.mk ptrs d) ∧
      lbaseP st td specs ptrs = some (t0, c0) ∧ ptrs.all pquOk = true ∧
      (((d = .none ∨ ∃ x, d = .ident x) ∧ ladjust (ptrDecl (t0, c0) ptrs) = some t) ∨
        ∃ d' sz, d = .array d' [] sz ∧ (d' = .none ∨ ∃ x, d' = .ident x) ∧
          parElTy (ptrDecl (t0, c0) ptrs).1 = true ∧ protoSize sz = true ∧
          t = .pointer (ptrDecl (t0, c0) ptrs).2.quals (ptrDecl (t0, c0) ptrs).1) := by
  obtain ⟨specs, ptrs, d⟩ := p
  rcases hb : lbaseP st td specs ptrs with _ | ⟨t0, c0⟩
  · exfalso
    cases d with
    | array d' q sz => cases d' <;> cases q <;> simp [lprotoParam, hb] at h
    | _ => simp [lprotoParam, hb] at h
  refine ⟨specs, ptrs, d, t0, c0, rfl, hb, ?_⟩
  cases d with
  | ident x | none =>
    simp only [lprotoParam, hb] at h
    split at h
    · rename_i hc
      first
      | exact ⟨hc, .inl ⟨.inl rfl, h⟩⟩
      | exact ⟨hc, .inl ⟨.inr ⟨_, rfl⟩, h⟩⟩
    · cases h
  | array d' q sz =>
    cases d' <;> cases q <;> simp only [lprotoParam, hb, reduceCtorEq] at h
    all_goals
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases h
        first
        | exact ⟨hc.1.1, .inr ⟨_, sz, rfl, .inl rfl, hc.1.2, hc.2, rfl⟩⟩
        | exact ⟨hc.1.1, .inr ⟨_, sz, rfl, .inr ⟨_, rfl⟩, hc.1.2, hc.2, rfl⟩⟩
      · cases h
  | _ => simp [lprotoParam] at h

theorem stripCount_bare {ptrs : List (List String)} {d : Ast.DirectDecl}
    (hd : d = .none ∨ ∃ x, d = .ident x) (hq : ptrs.all pquOk = true) :
    stripCount (.mk ptrs d) = .mk ptrs d := by
  rcases hd with rfl | ⟨x, rfl⟩
  · unfold stripCount
    simp only [bareDecl]
    split
    · rename_i q rest _ heq
      have hq' : pquOk q = true :=
        List.all_eq_true.1 hq q (List.mem_reverse.1 (by rw [heq]; exact List.mem_cons_self ..))
      have hf : q.filter (fun k => (Ast.countedBy? k).isNone) = q := pquOk_filter hq'
      rw [hf, ← heq, List.reverse_reverse]
    · rfl
  · exact stripCount_const hq

/-- The declarator of a parameter of the fragment, named or not, with
pointer declarators whose qualifiers are of the fragment (`pquOk`). -/
theorem elabDeclarator_bare {n : Nat} {base : QType} {ptrs : List (List String)}
    {d : Ast.DirectDecl} {s s' : Elab.St} {di : DeclInfo} (hd : d = .none ∨ ∃ x, d = .ident x)
    (hq : ptrs.all pquOk = true)
    (h : elabDeclarator n base (.mk ptrs d) s = .ok (di, s')) :
    s' = s ∧ di.name = d.name? ∧ di.ty = ptrs.foldl ptrQ base := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ] at h
  · cases n with
    | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
    | succ n =>
      dsimp only at h
      rw [elabDirect.eq_def] at h
      rcases hd with rfl | ⟨x, rfl⟩ <;>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
        exact ⟨h.2.symm, by rw [← h.1]; rfl, by rw [← h.1]⟩
  · intro q hq' b s
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl

/-- The elaborator on the array declarator of a parameter of a function
declaration of the fragment, named or not, of elements of an integer or
pointer type, of a size that is none or an integer constant greater than
zero (§6.7.6.2): an array of them. -/
theorem elabDeclarator_parrP {n : Nat} {t0 : CType} {c0 : Qual} {ptrs : List (List String)}
    {d : Ast.DirectDecl} {sz : Option Ast.Expr} {s s' : Elab.St} {di : DeclInfo}
    (hd : d = .none ∨ ∃ x, d = .ident x)
    (hq : ptrs.all pquOk = true) (hsz : protoSize sz = true)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } (.mk ptrs (.array d [] sz)) s =
      .ok (di, s')) :
    s' = s ∧ di.name = d.name? ∧ ∃ len : Nat, di.ty =
      { ty := .array (ptrDecl (t0, c0) ptrs).1 len, const := (ptrDecl (t0, c0) ptrs).2.const,
        volatile := (ptrDecl (t0, c0) ptrs).2.volatile } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  generalize ptrDecl (t0, c0) ptrs = tc at h ⊢
  dsimp only at h
  cases n with
  | zero => rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDirect.eq_def] at h
  dsimp only at h
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
    StateT.bind, Except.bind] at h
  rw [show isComplete tc.1 s = .ok ((sizeAlign s.dm s.tenv tc.1).isSome, s) from rfl] at h
  dsimp only at h
  split at h
  · exact absurd h err_bind_ok
  simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
    bind, Except.bind] at h
  split at h
  · exact absurd h err_bind_ok
  obtain ⟨⟨len, s2⟩, h1, h4⟩ := bind_ok.1 h
  have hs2 : s2 = s := by
    rcases sz with _ | e
    · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
      exact h1.2.symm
    · obtain ⟨v, hv, hv0⟩ : ∃ v, litSize e = some v ∧ 0 < v := by
        simpa [protoSize, Option.any_eq_true] using hsz
      simp only [StateT.bind] at h1
      obtain ⟨⟨⟨k1, r2⟩, s3⟩, h3, h5⟩ := bind_ok.1 h1
      obtain ⟨rfl, hr⟩ := sizeOk_lit s e v _ _ _ _ hv h3
      simp only at hr
      subst hr
      have hv' : ¬ (r2 ≤ 0) := by omega
      simp only [hv', ↓reduceIte, StateT.pure, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h5
      exact h5.2.symm
  subst hs2
  dsimp only at h4
  cases n with
  | zero => rw [elabDirect.eq_def] at h4; exact absurd h4 err_ok
  | succ n =>
  rw [elabDirect.eq_def] at h4
  rcases hd with rfl | ⟨x, rfl⟩ <;> dsimp only at h4 <;>
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4 <;>
    exact ⟨h4.2.symm, by rw [← h4.1]; rfl, len, by rw [← h4.1]⟩

/-- The elaborator on the parameter declarations of a function
declaration of the fragment (§6.7.6.3p7): the types of the parameters,
which are in scope after it. -/
theorem elabParams_proto {st : String → Option (CompositeKind × String)}
    :
    ∀ (ps : List Ast.Param) (td : String → Option (CType × Qual)) (L : List CType) (n : Nat) (s s' : Elab.St)
      (r : List (Option String × QType)), TdShape td →
    lprotoParamL st td ps = some L → TagsOk st s → TdOk td s.ids → s.ids ≠ [] → elabParams n ps s = .ok (r, s') →
    ParamsIn s s' ∧ r.map (·.2.ty) = L
  | [], _, L, n, s, s', r, _, hm, _, _, hne, h => by
    simp only [lprotoParamL, Option.some.injEq] at hm
    subst hm
    cases n with
    | zero => rw [elabParams] at h; exact absurd h err_ok
    | succ n =>
      simp only [elabParams, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2 ▸ .refl hne, by simp [← h.1]⟩
  | p :: ps, td, L, n, s, s', r, hsh, hm, ht, htd, hne, h => by
    simp only [lprotoParamL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨t, hp, L', hL', rfl⟩ := hm
    cases n with
    | zero => rw [elabParams] at h; exact absurd h err_ok
    | succ n =>
    obtain ⟨specs, ptrs, d, t0, c0, rfl, hb, hq, hcase⟩ := lprotoParam_some hp
    rcases hcase with ⟨hd, hc⟩ | ⟨d', sz, rfl, hd', hsc, hsz, rfl⟩
    rotate_left
    · rw [elabParams] at h
      simp only [bind, StateT.bind, Except.bind] at h
      obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
      obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb ht htd h1
      simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
      have hsq : stripArrayQuals (.mk ptrs (.array d' [] sz)) =
          (.mk ptrs (.array d' [] sz), []) := by
        rcases hd' with rfl | ⟨x, rfl⟩ <;> simp [stripArrayQuals, stripDirectQuals, bareDecl]
      have hsc' : stripCount (.mk ptrs (.array d' [] sz)) = .mk ptrs (.array d' [] sz) := by
        rcases hd' with rfl | ⟨x, rfl⟩ <;> simp [stripCount, bareDecl]
      simp only [hsq, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Ast.countOf,
        List.findSome?_nil, Option.isSome_none, hsc', List.isEmpty_nil] at h
      obtain ⟨di, s2, h2, h4⟩ := stbind_ok h
      obtain ⟨rfl, hnm, len, hdi⟩ := elabDeclarator_parrP hd' hq hsz h2
      obtain ⟨u, s2', hbp, h4⟩ := stbind_ok h4
      obtain ⟨kb, tb, db, -⟩ := bindParam_ok hne hbp
      obtain ⟨r', s3, h3, h5⟩ := stbind_ok h4
      obtain ⟨k3, hr'⟩ := elabParams_proto ps _ L' n _ s3 r' (hsh.hide _) hL' (tb _ ht)
        (by have := db _ htd; rw [hnm] at this; exact this) kb.ne h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine ⟨kb.trans k3, ?_⟩
      simp [hr', hdi, adjustParam]
    rw [elabParams] at h
    simp only [bind, StateT.bind, Except.bind] at h
    obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb ht htd h1
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
    have hsc := stripCount_bare hd hq
    rcases hd with rfl | ⟨x, rfl⟩ <;>
      simp only [stripArrayQuals, stripDirectQuals, List.contains_nil, Bool.false_eq_true,
        ↓reduceIte, Ast.countOf, List.findSome?_nil, Option.isSome_none, hsc,
        List.isEmpty_nil] at h
    all_goals
      obtain ⟨di, s2, h2, h4⟩ := stbind_ok h
      obtain ⟨rfl, hnm, hdi⟩ := elabDeclarator_bare (by simp) hq h2
      obtain ⟨u, s2', hbp, h4⟩ := stbind_ok h4
      obtain ⟨kb, tb, db, -⟩ := bindParam_ok hne hbp
      obtain ⟨r', s3, h3, h5⟩ := stbind_ok h4
      obtain ⟨k3, hr'⟩ := elabParams_proto ps _ L' n _ s3 r' (hsh.hide _) hL' (tb _ ht)
        (by have := db _ htd; rw [hnm] at this; exact this) kb.ne h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine ⟨kb.trans k3, ?_⟩
      simp only [List.map_cons, hr', List.cons.injEq, and_true]
      rw [hdi, ptrQ_fold _ _ _ hq]
      rw [ladjust_adjust hc (lbaseP_shape hsh hb)]

theorem lprotoParam_baseTy {st : String → Option (CompositeKind × String)}
    :
    ∀ {ps : List Ast.Param} {td : String → Option (CType × Qual)} {L : List CType}, TdShape td →
      lprotoParamL st td ps = some L →
      (∀ t ∈ L, baseTy t = true) ∧ ∀ p ∈ ps, ∃ specs d, p = .mk specs d ∧ specs ≠ [] ∧
        ∃ ptrs, d.1 = ptrs ∧ ptrs.all pquOk = true
  | [], _, L, _, h => by
    simp only [lprotoParamL, Option.some.injEq] at h
    subst h; simp
  | p :: ps, td, L, hsh, h => by
    simp only [lprotoParamL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t, hp, L', hL', rfl⟩ := h
    obtain ⟨ht, hs⟩ := lprotoParam_baseTy (hsh.hide _) hL'
    obtain ⟨specs, ptrs, d, t0, c0, rfl, hb, hq, hcase⟩ := lprotoParam_some hp
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · rcases hcase with ⟨-, hc⟩ | ⟨-, -, -, -, -, -, rfl⟩
        · exact ladjust_baseTy hc (lbaseP_shape hsh hb)
        · rfl
      · exact ht a ha
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · refine ⟨specs, _, rfl, ?_, ptrs, rfl, hq⟩
        rintro rfl
        exact lbaseP_ne_nil hb
      · exact hs a ha

/-- The parameter type list of a function declaration of the fragment is
not an identifier list, and its parameters have no `__counted_by`. -/
theorem lprotoParams_props {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) {pps : List Ast.Param}
    {tys : List CType} (h : lprotoParams st td pps = some tys) :
    Ast.identList? pps = none ∧ pps.isEmpty = false ∧ NoCounts pps ∧ ∀ t ∈ tys, baseTy t = true := by
  unfold lprotoParams at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, fun p hp => ?_, by simp⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨_, [], _, rfl, rfl⟩
  · rename_i hne _
    obtain ⟨hty, hs⟩ := lprotoParam_baseTy hsh h
    refine ⟨?_, ?_, fun p hp => ?_, hty⟩
    · cases pps with
      | nil => exact absurd rfl hne
      | cons p pps =>
        obtain ⟨specs, d, rfl, hsp, -⟩ := hs _ (List.mem_cons_self ..)
        simp only [Ast.identList?, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.mapM_cons, Option.bind_eq_bind]
        cases specs with
        | nil => exact absurd rfl hsp
        | cons _ _ => rfl
    · cases pps with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    · obtain ⟨specs, ⟨ptrs, d⟩, rfl, -, _, rfl, hq⟩ := hs p hp
      exact ⟨specs, ptrs, d, rfl, hq⟩

/-- The elaborator on the parameter type list of a function declaration
of the fragment, in its scope (§6.2.1p4): the state after it is the one
before, and the types are those of the parameters. -/
theorem inScope_proto {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) {pps : List Ast.Param}
    {tys : List CType} {n : Nat} {s s' : Elab.St}
    {r : List (Option String × QType)} (hps : lprotoParams st td pps = some tys) (ht : TagsOk st s)
    (htd : TdOk td s.ids)
    {sc : Scope} (h : paramList (elabParams n pps) s = .ok ((r, sc), s')) :
    s' = s ∧ sc = {} ∧ ((r = [(none, { ty := .void })] ∧ tys = []) ∨
      r.map (·.2.ty) = tys) := by
  obtain ⟨s1, h1, rfl, rfl⟩ := paramList_ok h
  have ht' : TagsOk st { s with ids := [] :: s.ids, tags := [] :: s.tags } :=
    fun tg k c h' => ht tg k c h'
  have key : ParamsIn { s with ids := [] :: s.ids, tags := [] :: s.tags } s1 ∧
      ((r = [(none, { ty := .void })] ∧ tys = []) ∨
        r.map (·.2.ty) = tys) := by
    unfold lprotoParams at hps
    split at hps
    · cases hps
    · cases hps
      obtain ⟨e1, e2⟩ := elabParams_void h1
      exact ⟨by rw [e1]; exact .refl (by simp), .inl ⟨e2, rfl⟩⟩
    · obtain ⟨e1, e2⟩ := elabParams_proto _ _ _ _ _ _ _ hsh hps ht' htd.push (by simp) h1
      exact ⟨e1, .inr e2⟩
  exact ⟨key.1.leave.1, key.1.leave.2, key.2⟩

theorem lprotoDecl_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    (h : lprotoDecl st td specs d = some (x, ret, tys)) :
    ∃ ptrs pps va ts t0 c0, d = .mk ptrs (.func (.ident x) pps va) ∧ RetSpecs st td specs t0 c0 ptrs ∧
      ptrs.all pquOk = true ∧ lprotoParams st td pps = some ts ∧
      (va && ts.isEmpty) = false ∧ (tys = if va then ts ++ [argsTy] else ts) ∧ ret = (ptrDecl (t0, c0) ptrs).1 := by
  unfold lprotoDecl at h
  split at h
  · rename_i ptrs x' pps va
    rcases hb : lbaseP st td specs ptrs with _ | ⟨t0, c0⟩ <;> rw [hb] at h <;> dsimp only at h
    · split at h
      · rename_i hp
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
        obtain ⟨⟨hv, rfl⟩, -⟩ := hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨ts, hps, hva⟩ := Option.bind_eq_some_iff.1 hps
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨[], pps, va, ts, .void, {}, rfl, .inr ⟨hv, rfl, rfl, rfl⟩, rfl, hps, lellipsis_ne hva, lellipsis_some hva, rfl⟩
      · cases h
    · split at h
      · rename_i hp
        simp only [Bool.and_eq_true] at hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨ts, hps, hva⟩ := Option.bind_eq_some_iff.1 hps
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨ptrs, pps, va, ts, t0, c0, rfl, .inl ⟨hb, hp.1.2⟩, hp.1.1, hps, lellipsis_ne hva, lellipsis_some hva, rfl⟩
      · cases h
  · cases h

/-- `lprotoDecl_some` for a parameter type list without an ellipsis. -/
theorem lprotoDecl_fixed {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {pps : List Ast.Param} {y x : String} {ret : CType} {tys : List CType}
    (h : lprotoDecl st td specs (.mk ptrs (.func (.ident y) pps false)) = some (x, ret, tys)) :
    ∃ t0 c0, y = x ∧ RetSpecs st td specs t0 c0 ptrs ∧
      ptrs.all pquOk = true ∧ lprotoParams st td pps = some tys ∧
      ret = (ptrDecl (t0, c0) ptrs).1 := by
  obtain ⟨ptrs', pps', va, ts, t0, c0, he, hb, hpt, hps, -, hva, rfl⟩ := lprotoDecl_some h
  simp only [Ast.Declarator.mk.injEq, Ast.DirectDecl.func.injEq, Ast.DirectDecl.ident.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  simp only [Bool.false_eq_true, ↓reduceIte] at hva
  subst hva
  exact ⟨t0, c0, rfl, hb, hpt, hps, rfl⟩

/-- The return type of a function of the fragment is of `baseTy`, or `void`
(§6.7.6.3p1). -/
theorem RetSpecs.baseTy {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) {specs : List Ast.Spec} {t0 : CType} {c0 : Qual}
    {ptrs : List (List String)} (hb : RetSpecs st td specs t0 c0 ptrs) :
    (Sem.baseTy (ptrDecl (t0, c0) ptrs).1 || (ptrDecl (t0, c0) ptrs).1 == .void) = true := by
  rcases hb with ⟨hb, hr⟩ | ⟨-, rfl, rfl, rfl⟩
  · rcases lbaseP_shape hsh hb with h | ⟨e, n, h⟩ | ⟨⟨r, ps, v, h⟩, -⟩
    · simp [h]
    · rw [h] at hr; cases hr
    · rw [h] at hr; cases hr
  · simp [ptrDecl]

/-- The elaborator on the declarator of a function declaration of the
fragment (§6.7.6.3): the identifier and the function type with a
prototype, with no `__counted_by`. -/
theorem elabDeclarator_proto {st : String → Option (CompositeKind × String)}
    {ptrs : List (List String)} {x : String} {pps : List Ast.Param}
    {t0 : CType} {c0 : Qual} {tys : List CType} {va : Bool} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Qual)} (hsh : TdShape td)
    (hbt : (baseTy (ptrDecl (t0, c0) ptrs).1 || (ptrDecl (t0, c0) ptrs).1 == .void) = true)
    (hpt : ptrs.all pquOk = true)
    (hps : lprotoParams st td pps = some tys) (hva : (va && tys.isEmpty) = false) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } (.mk ptrs (.func (.ident x) pps va)) s =
      .ok (di, s')) :
    s' = s ∧ di.name = some x ∧
      di.ty = { ty := .function (ptrDecl (t0, c0) ptrs).1 (if va then tys ++ [argsTy] else tys) false } ∧ di.counts = [] := by
  have hq := hpt
  obtain ⟨hid, hne, hnc, hbase⟩ := lprotoParams_props hsh hps
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hf : isFunc (ptrDecl (t0, c0) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, c0) ptrs).1 <;> simp [baseTy, isFunc]
  simp only [hf, hid, hne, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
  generalize (ptrDecl (t0, c0) ptrs).1 = r at h hbt ⊢
  cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true,
    reduceCtorEq, beq_iff_eq] at hbt <;> dsimp only at h <;>
  · rcases h1 : paramList (elabParams n pps) s with _ | ⟨⟨r, sc⟩, s1⟩
    · simp only [bind, StateT.bind, h1, Except.bind] at h; cases h
    obtain ⟨rfl, rfl, hr⟩ := inScope_proto hsh hps ht htd h1
    simp only [bind, StateT.bind, h1, Except.bind] at h
    have hv : (r.any fun x => x.snd.ty == CType.void) = false ∨
        (r = [(none, { ty := .void })] ∧ tys = []) := by
      rcases hr with h' | h'
      · exact .inr h'
      · refine .inl ?_
        rw [List.any_eq_false]
        intro a ha
        have := hbase a.2.ty (h' ▸ List.mem_map_of_mem (f := fun x => x.2.ty) ha)
        revert this; cases a.2.ty <;> simp [baseTy]
    cases n with
    | zero =>
      obtain ⟨_, h1, -⟩ := paramList_ok h1
      rw [elabParams] at h1; exact absurd h1 err_ok
    | succ n =>
    split at h
    · have hp0 : tys = [] := by
        rcases hr with ⟨-, h'⟩ | h'
        · exact h'
        · rcases tys with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at h'
          have := hbase a (by simp)
          simp_all [baseTy]
      subst hp0
      simp only [List.any_nil, show (va && ([] : List (Option String × QType)).isEmpty) = false from hva, Bool.false_eq_true, ↓reduceIte, elabDirect,
        Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        paramCounts_none hnc, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by cases va <;> rfl, rfl⟩
    · rename_i hn'
      have hty : r.map (·.2.ty) = tys := by
        rcases hr with ⟨rfl, -⟩ | h'
        · exact (hn' rfl).elim
        · exact h'
      have hv' : (r.any fun x => x.snd.ty == CType.void) = false := by
        rcases hv with hv | ⟨rfl, -⟩
        · exact hv
        · exact (hn' rfl).elim
      have hva' : (va && r.isEmpty) = false := by rw [← hva, ← hty, List.isEmpty_map]
      simp only [hv', hva', Bool.false_eq_true, ↓reduceIte, elabDirect,
        Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        paramCounts_none hnc, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by cases va <;> simp [hty], rfl⟩

/-- The elaborator on the declarator of a function with an empty list (§6.7.6.3p14): the function type has no prototype,
and a definition has no parameters. -/
theorem elabDeclarator_fun0 {ptrs : List (List String)} {x : String} {t0 : CType} {c0 : Qual} {n : Nat}
    {s s' : Elab.St} {di : DeclInfo}
    (hbt : (baseTy (ptrDecl (t0, c0) ptrs).1 || (ptrDecl (t0, c0) ptrs).1 == .void) = true)
    (hq : ptrs.all pquOk = true)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } (.mk ptrs (.func (.ident x) [] false)) s =
      .ok (di, s')) :
    s' = s ∧ di = {
      name := some x
      ty := { ty := .function (ptrDecl (t0, c0) ptrs).1 [] true }
      params := some [] } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hf : isFunc (ptrDecl (t0, c0) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, c0) ptrs).1 <;> simp [baseTy, isFunc]
  have hid : (Ast.identList? []).isSome = false := rfl
  simp only [hf, hid, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
  generalize (ptrDecl (t0, c0) ptrs).1 = r at h hbt ⊢
  cases n with
  | zero =>
    cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at hbt <;>
    · dsimp only at h
      simp only [elabDirect, bind, StateT.bind, Except.bind] at h
      exact absurd h (by intro h; cases h)
  | succ n =>
    cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at hbt <;>
    · dsimp only at h
      simp only [elabDirect, Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩

/-- What `lfnTy` reads: a function type with the parameter types of the list, or for an empty list the one without a
prototype (§6.7.6.3p14). -/
theorem lfnTy_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)}
    {pps : List Ast.Param} {ft : CType} (h : lfnTy st td specs ptrs pps = some ft) :
    ∃ t0 c0 tys v, RetSpecs st td specs t0 c0 ptrs ∧ ptrs.all pquOk = true ∧
      ft = .function (ptrDecl (t0, c0) ptrs).1 tys v ∧
      (v = false ∧ lprotoParams st td pps = some tys ∨ v = true ∧ pps = [] ∧ tys = []) := by
  unfold lfnTy at h
  split at h
  · obtain ⟨⟨_, r, tys⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨t0, c0, -, hb, hpt, -, rfl⟩ := lprotoDecl_fixed hl
    exact ⟨t0, c0, [], true, hb, hpt, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨⟨_, r, tys⟩, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨t0, c0, -, hb, hpt, hps, rfl⟩ := lprotoDecl_fixed hl
    exact ⟨t0, c0, tys, false, hb, hpt, rfl, .inl ⟨rfl, hps⟩⟩

/-- The elaborator on the declarator of a function, `T x(params)` or `T x()`, whose type is that of `lfnTy`. -/
theorem elabDeclarator_fnTy {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs : List (List String)} {x : String}
    {pps : List Ast.Param} {ft : CType} (hf : lfnTy st td specs ptrs pps = some ft) :
    ∃ t0 c0 r tys v, RetSpecs st td specs t0 c0 ptrs ∧ ft = .function r tys v ∧
      ∀ n s di s', TagsOk st s → TdOk td s.ids →
        elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile }
          (.mk ptrs (.func (.ident x) pps false)) s = .ok (di, s') →
        s' = s ∧ di.name = some x ∧ di.ty = { ty := .function r tys v } := by
  obtain ⟨t0, c0, tys, v, hb, hpt, rfl, hps⟩ := lfnTy_some hf
  refine ⟨t0, c0, _, tys, v, hb, rfl, fun n s di s' ht htd h => ?_⟩
  rcases hps with ⟨rfl, hps⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, -⟩ := elabDeclarator_proto htd.shape (hb.baseTy htd.shape) hpt hps rfl ht htd h
    exact ⟨h1, h2, h3⟩
  · obtain ⟨rfl, rfl⟩ := elabDeclarator_fun0 (hb.baseTy htd.shape) hpt h
    exact ⟨rfl, rfl, rfl⟩

/-- The elaborator on a declarator in parentheses, with a pointer
declarator, followed by a parameter type list, as `T (*x)(params)`
(§6.7.6.1, §6.7.6.3): what it gives for the declarator in the parentheses,
of the function type with a prototype, in the same state. -/
theorem elabDeclarator_fnOuter {st : String → Option (CompositeKind × String)}
    {specs : List Ast.Spec} {ptrs qs : List (List String)} {q : List String}
    {dd : Ast.DirectDecl} {pps : List Ast.Param}
    {t0 : CType} {c0 : Qual} {tys : List CType} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Qual)} (hsh : TdShape td)
    (hb : RetSpecs st td specs t0 c0 ptrs) (hpt : ptrs.all pquOk = true)
    (hps : lprotoParams st td pps = some tys) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile }
      (.mk ptrs (.func (.paren (.mk (q :: qs) dd)) pps false)) s = .ok (di, s')) :
    ∃ n', elabDeclarator n' { ty := .function (ptrDecl (t0, c0) ptrs).1 tys false }
      (.mk (q :: qs) dd) s = .ok (di, s') := by
  have hq := hpt
  obtain ⟨hid, hne, hnc, hbase⟩ := lprotoParams_props hsh hps
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hbt := hb.baseTy hsh
  have hf : isFunc (ptrDecl (t0, c0) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, c0) ptrs).1 <;> simp [baseTy, isFunc]
  simp only [hf, hid, hne, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
  generalize (ptrDecl (t0, c0) ptrs).1 = r at h hbt ⊢
  cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true,
    reduceCtorEq, beq_iff_eq] at hbt <;> dsimp only at h <;>
  · rcases h1 : paramList (elabParams n pps) s with _ | ⟨⟨r, sc⟩, s1⟩
    · simp only [bind, StateT.bind, h1, Except.bind] at h; cases h
    obtain ⟨rfl, rfl, hr⟩ := inScope_proto hsh hps ht htd h1
    simp only [bind, StateT.bind, h1, Except.bind] at h
    have hv : (r.any fun x => x.snd.ty == CType.void) = false ∨
        (r = [(none, { ty := .void })] ∧ tys = []) := by
      rcases hr with h' | h'
      · exact .inr h'
      · refine .inl ?_
        rw [List.any_eq_false]
        intro a ha
        have := hbase a.2.ty (h' ▸ List.mem_map_of_mem (f := fun x => x.2.ty) ha)
        revert this; cases a.2.ty <;> simp [baseTy]
    cases n with
    | zero =>
      obtain ⟨_, h1, -⟩ := paramList_ok h1
      rw [elabParams] at h1; exact absurd h1 err_ok
    | succ n =>
    split at h
    · have hp0 : tys = [] := by
        rcases hr with ⟨-, h'⟩ | h'
        · exact h'
        · rcases tys with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at h'
          have := hbase a (by simp)
          simp_all [baseTy]
      subst hp0
      simp only [List.any_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind,
        Except.bind, Parse.isJustName] at h
      rw [elabDirect] at h
      split at h
      · cases h
      rename_i v h2
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, h2⟩
    · rename_i hn'
      have hty : r.map (·.2.ty) = tys := by
        rcases hr with ⟨rfl, -⟩ | h'
        · exact (hn' rfl).elim
        · exact h'
      have hv' : (r.any fun x => x.snd.ty == CType.void) = false := by
        rcases hv with hv | ⟨rfl, -⟩
        · exact hv
        · exact (hn' rfl).elim
      subst hty
      simp only [hv', Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, Except.bind,
        Parse.isJustName] at h
      rw [elabDirect] at h
      split at h
      · cases h
      rename_i v h2
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, h2⟩

/-- `elabDeclarator_fnOuter` for an empty list: the function type has no prototype (§6.7.6.3p14). -/
theorem elabDeclarator_fnOuter0 {ptrs qs : List (List String)} {q : List String}
    {dd : Ast.DirectDecl} {t0 : CType} {c0 : Qual} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    (hbt : (baseTy (ptrDecl (t0, c0) ptrs).1 || (ptrDecl (t0, c0) ptrs).1 == .void) = true)
    (hq : ptrs.all pquOk = true)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile }
      (.mk ptrs (.func (.paren (.mk (q :: qs) dd)) [] false)) s = .ok (di, s')) :
    ∃ n', elabDeclarator n' { ty := .function (ptrDecl (t0, c0) ptrs).1 [] true }
      (.mk (q :: qs) dd) s = .ok (di, s') := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  obtain ⟨-, h⟩ := ite_err_ok h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hf : isFunc (ptrDecl (t0, c0) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, c0) ptrs).1 <;> simp [baseTy, isFunc]
  have hid : (Ast.identList? []).isSome = false := rfl
  simp only [hf, hid, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
  generalize (ptrDecl (t0, c0) ptrs).1 = r at h hbt ⊢
  cases n with
  | zero =>
    cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at hbt <;>
    · dsimp only at h
      simp only [elabDirect, bind, StateT.bind, Except.bind] at h
      exact absurd h (by intro h; cases h)
  | succ n =>
    cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true, reduceCtorEq, beq_iff_eq] at hbt <;>
    · dsimp only at h
      simp only [Parse.isJustName, bind, StateT.bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at h
      rw [elabDirect] at h
      split at h
      · cases h
      rename_i v h2
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, h2⟩

/-- `elabDeclarator_fnOuter` and `elabDeclarator_fnOuter0`: the function type is that of `lfnTy`. -/
theorem elabDeclarator_fnTyOuter {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs qs : List (List String)}
    {q : List String} {dd : Ast.DirectDecl} {pps : List Ast.Param} {ft : CType}
    (hf : lfnTy st td specs ptrs pps = some ft) :
    ∃ ps t0 c0, lbaseP st td specs ps = some (t0, c0) ∧
      ∀ n s di s', TagsOk st s → TdOk td s.ids →
        elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile }
          (.mk ptrs (.func (.paren (.mk (q :: qs) dd)) pps false)) s = .ok (di, s') →
        ∃ n', elabDeclarator n' { ty := ft } (.mk (q :: qs) dd) s = .ok (di, s') := by
  obtain ⟨t0, c0, tys, v, hb, hpt, rfl, hps⟩ := lfnTy_some hf
  obtain ⟨ps, hb'⟩ := hb.lbaseP
  refine ⟨ps, t0, c0, hb', fun n s di s' ht htd h => ?_⟩
  rcases hps with ⟨rfl, hps⟩ | ⟨rfl, rfl, rfl⟩
  · exact elabDeclarator_fnOuter htd.shape hb hpt hps ht htd h
  · exact elabDeclarator_fnOuter0 (hb.baseTy htd.shape) hpt h

/-- What the elaborator has of a declarator of the fragment (`ldcl`): the identifier and the type, and for an object no
more. -/
def DR (di : DeclInfo) (x : String) (t : CType) (c : Qual) : Prop :=
  di.name = some x ∧ di.ty = { ty := t, const := c.const, volatile := c.volatile } ∧
    (funTy t = false → di = { name := some x, ty := { ty := t, const := c.const, volatile := c.volatile } })

/-- The elaborator on a function declarator (§6.7.6.3) around the direct declarator `d`: it goes on with `d` and the
function type with a prototype, and adds the parameters if `d` is the identifier. -/
theorem elabDirect_func {st : String → Option (CompositeKind × String)} {td : String → Option (CType × Qual)}
    (hsh : TdShape td) {d : Ast.DirectDecl} {pps : List Ast.Param} {t : CType} {k v va : Bool} {tys : List CType} {n : Nat}
    {s s' : Elab.St} {di : DeclInfo} (hr : retTy t = true) (hps : lprotoParams st td pps = some tys) (hva : (va && tys.isEmpty) = false)
    (ht : TagsOk st s)
    (htd : TdOk td s.ids) (h : elabDirect (n + 1) { ty := t, const := k, volatile := v } (.func d pps va) s = .ok (di, s')) :
    ∃ r s1, elabDirect n { ty := .function t (if va then tys ++ [argsTy] else tys) false } d s = .ok (r, s1) ∧
      (Parse.isJustName d = false → s' = s1 ∧ di = r) ∧
      (Parse.isJustName d = true → s' = s1 ∧ di.name = r.name ∧ di.ty = r.ty) := by
  obtain ⟨hid, hne, hnc, hbase⟩ := lprotoParams_props hsh hps
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hf : isFunc t = false := by cases t <;> simp [retTy, isFunc] at hr ⊢
  simp only [hf, hid, hne, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
  cases t <;> simp only [retTy, Bool.false_eq_true] at hr <;> dsimp only at h <;>
  · rcases h1 : paramList (elabParams n pps) s with _ | ⟨⟨r, sc⟩, s1⟩
    · simp only [bind, StateT.bind, h1, Except.bind] at h; cases h
    obtain ⟨rfl, rfl, hr⟩ := inScope_proto hsh hps ht htd h1
    simp only [bind, StateT.bind, h1, Except.bind] at h
    have hv : (r.any fun x => x.snd.ty == CType.void) = false ∨
        (r = [(none, { ty := .void })] ∧ tys = []) := by
      rcases hr with h' | h'
      · exact .inr h'
      · refine .inl ?_
        rw [List.any_eq_false]
        intro a ha
        have := hbase a.2.ty (h' ▸ List.mem_map_of_mem (f := fun x => x.2.ty) ha)
        revert this; cases a.2.ty <;> simp [baseTy]
    split at h
    · have hp0 : tys = [] := by
        rcases hr with ⟨-, h'⟩ | h'
        · exact h'
        · rcases tys with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at h'
          have := hbase a (by simp)
          simp_all [baseTy]
      subst hp0
      obtain rfl : va = false := by simpa using hva
      simp only [List.any_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind,
        Except.bind, List.map_nil] at h
      split at h
      · cases h
      rename_i v h2
      refine ⟨v.1, v.2, h2, fun hj => ?_, fun hj => ?_⟩
      · simp only [hj, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · simp only [hj, ↓reduceIte, StateT.bind, bind, Except.bind] at h
        split at h
        · cases h
        rename_i h3
        have := paramCounts_keep h3
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨this, rfl, rfl⟩
    · rename_i hn'
      have hty : r.map (·.2.ty) = tys := by
        rcases hr with ⟨rfl, -⟩ | h'
        · exact (hn' rfl).elim
        · exact h'
      have hv' : (r.any fun x => x.snd.ty == CType.void) = false := by
        rcases hv with hv | ⟨rfl, -⟩
        · exact hv
        · exact (hn' rfl).elim
      subst hty
      have hva' : (va && r.isEmpty) = false := by rw [← hva, List.isEmpty_map]
      simp only [hv', hva', Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, Except.bind] at h
      split at h
      · cases h
      rename_i v h2
      have hl : List.map (fun x => x.2.ty) (if va = true then r ++ [(some argsName, ({ ty := argsTy } : QType))] else r) =
          if va then r.map (·.2.ty) ++ [argsTy] else r.map (·.2.ty) := by cases va <;> simp
      rw [hl] at h2
      refine ⟨v.1, v.2, h2, fun hj => ?_, fun hj => ?_⟩
      · simp only [hj, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · simp only [hj, ↓reduceIte, StateT.bind, bind, Except.bind] at h
        split at h
        · cases h
        rename_i h3
        have := paramCounts_keep h3
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨this, rfl, rfl⟩

/-- `elabDirect_func` for an empty list (§6.7.6.3p14): the function type has no prototype. -/
theorem elabDirect_func0 {d : Ast.DirectDecl} {t : CType} {k v : Bool} {n : Nat}
    {s s' : Elab.St} {di : DeclInfo} (hr : retTy t = true)
    (h : elabDirect (n + 1) { ty := t, const := k, volatile := v } (.func d [] false) s = .ok (di, s')) :
    ∃ r, elabDirect n { ty := .function t [] true } d s = .ok (r, s') ∧
      (Parse.isJustName d = false → di = r) ∧
      (Parse.isJustName d = true → di.name = r.name ∧ di.ty = r.ty) := by
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hf : isFunc t = false := by cases t <;> simp [retTy, isFunc] at hr ⊢
  have hid : (Ast.identList? []).isSome = false := rfl
  simp only [hf, hid, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at h
  cases t <;> simp only [retTy, Bool.false_eq_true] at hr <;> dsimp only at h <;>
  · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
    split at h
    · cases h
    rename_i v h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨v.1, h2, fun hj => ?_, fun hj => ?_⟩
    · simp [hj]
    · simp [hj]

/-- A declarator that is just the identifier gives it the type it gets. -/
theorem ldclD_name {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} : ∀ (d : Ast.DirectDecl) {tc : CType × Qual} {x : String} {t : CType} {c : Qual},
    Parse.isJustName d = true → ldclD sz st td tc d = some (x, t, c) → tc = (t, c)
  | .ident _, _, _, _, _, _, h => by simp only [ldclD, Option.some.injEq, Prod.mk.injEq] at h; exact h.2
  | .paren (.mk [] d), tc, x, t, c, hj, h => by
    simp only [ldclD, ldcl, List.all_nil, restrictFn_nil, Bool.not_false, Bool.and_self, ↓reduceIte, ptrDecl] at h
    exact ldclD_name d (by simpa [Parse.isJustName] using hj) h
  | .paren (.mk (_ :: _) _), _, _, _, _, hj, _ | .none, _, _, _, _, hj, _ | .array .., _, _, _, _, hj, _
  | .func .., _, _, _, _, hj, _ => by simp [Parse.isJustName] at hj

mutual
/-- The elaborator on a declarator of the fragment (`ldcl`, §6.7.6). -/
theorem ldcl_elab {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {s : Elab.St} (hsh : TdShape td) (hsz : SizeOk sz s) (ht : TagsOk st s)
    (htd : TdOk td s.ids) : ∀ (d : Ast.Declarator) (tc : CType × Qual) (n : Nat) (di : DeclInfo) (s' : Elab.St) (x : String)
    (t : CType) (c : Qual), ldcl sz st td tc d = some (x, t, c) →
    elabDeclarator n { ty := tc.1, const := tc.2.const, volatile := tc.2.volatile } d s = .ok (di, s') →
    s' = s ∧ DR di x t c
  | .mk ptrs d, (t0, c0), n, di, s', x, t, c, hd, h => by
    simp only [ldcl] at hd
    split at hd
    · rename_i hq
      have hq := (Bool.and_eq_true_iff.1 hq).1
      cases n with
      | zero => rw [elabDeclarator] at h; exact absurd h err_ok
      | succ n =>
      rw [elabDeclarator] at h
      obtain ⟨-, h⟩ := ite_err_ok h
      simp only [bind, StateT.bind, Except.bind] at h
      rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
        have hc : pquOk q = true := List.all_eq_true.1 hq q hq'
        have ha : q.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
        simp only [ha, Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
        rfl)] at h
      rw [ptrQ_fold _ _ _ hq] at h
      exact ldclD_elab hsh hsz ht htd d _ n di s' x t c hd h
    · cases hd

/-- `ldcl_elab` for a direct declarator. -/
theorem ldclD_elab {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {s : Elab.St} (hsh : TdShape td) (hsz : SizeOk sz s) (ht : TagsOk st s)
    (htd : TdOk td s.ids) : ∀ (d : Ast.DirectDecl) (tc : CType × Qual) (n : Nat) (di : DeclInfo) (s' : Elab.St) (x : String)
    (t : CType) (c : Qual), ldclD sz st td tc d = some (x, t, c) →
    elabDirect n { ty := tc.1, const := tc.2.const, volatile := tc.2.volatile } d s = .ok (di, s') →
    s' = s ∧ DR di x t c
  | d, tc, 0, di, s', x, t, c, hd, h => by rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | .ident y, tc, n + 1, di, s', x, t, c, hd, h => by
    simp only [ldclD, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    rw [elabDirect.eq_def] at h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | .paren d, tc, n + 1, di, s', x, t, c, hd, h => by
    simp only [ldclD] at hd
    rw [elabDirect.eq_def] at h
    exact ldcl_elab hsh hsz ht htd d tc n di s' x t c hd h
  | .array d q so, tc, n + 1, di, s', x, t, c, hd, h => by
    obtain ⟨e, v, rfl, rfl, hsv, hv, hd⟩ | ⟨rfl, rfl, hd0⟩ : (∃ e v, so = some e ∧ q = [] ∧ sz e = some v ∧ 0 < v ∧
        ldclD sz st td (.array tc.1 v.toNat, tc.2) d = some (x, t, c)) ∨
        so = none ∧ q = [] ∧ ldclD sz st td (.array tc.1 0, tc.2) d = some (x, t, c) := by
      cases q with
      | cons _ _ => cases so <;> simp [ldclD] at hd
      | nil =>
        cases so with
        | none =>
          simp only [ldclD] at hd
          split at hd
          · exact .inr ⟨rfl, rfl, hd⟩
          · cases hd
        | some e =>
          simp only [ldclD] at hd
          split at hd
          · split at hd
            · rename_i v hsv hv
              exact .inl ⟨e, _, rfl, rfl, hsv, by simpa using (Bool.and_eq_true_iff.1 hv).1, hd⟩
            · cases hd
          · cases hd
    rotate_left
    · -- no size: an array of unknown size
      rw [elabDirect.eq_def] at h
      dsimp only at h
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
        StateT.bind, Except.bind] at h
      rw [show isComplete tc.1 s = .ok ((sizeAlign s.dm s.tenv tc.1).isSome, s) from rfl] at h
      dsimp only at h
      split at h
      · exact absurd h err_bind_ok
      simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
        bind, Except.bind] at h
      split at h
      · exact absurd h err_bind_ok
      simp only [StateT.bind, StateT.pure, pure, Except.pure, bind, Except.bind] at h
      exact ldclD_elab hsh hsz ht htd d (.array tc.1 0, tc.2) n di s' x t c hd0 h
    rw [elabDirect.eq_def] at h
    dsimp only at h
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind,
      StateT.bind, Except.bind] at h
    rw [show isComplete tc.1 s = .ok ((sizeAlign s.dm s.tenv tc.1).isSome, s) from rfl] at h
    dsimp only at h
    split at h
    · exact absurd h err_bind_ok
    simp only [StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure,
      bind, Except.bind] at h
    split at h
    · exact absurd h err_bind_ok
    obtain ⟨⟨len, s2⟩, h1, h⟩ := bind_ok.1 h
    simp only [StateT.bind] at h1
    obtain ⟨⟨⟨k1, r2⟩, s3⟩, h3, h4⟩ := bind_ok.1 h1
    obtain ⟨rfl, hr⟩ := hsz e v _ _ _ _ hsv h3
    simp only at hr
    subst hr
    have hv' : ¬ (r2 ≤ 0) := by omega
    simp only [hv', ↓reduceIte, StateT.pure, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ldclD_elab hsh hsz ht htd d (.array tc.1 r2.toNat, tc.2) n di s' x t c hd h
  | .func d [] false, tc, n + 1, di, s', x, t, c, hd, h => by
    simp only [ldclD] at hd
    split at hd
    rotate_left
    · cases hd
    rename_i hr
    obtain ⟨r, h1, h2, h3⟩ := elabDirect_func0 hr h
    obtain ⟨rfl, hn, hty, ho⟩ := ldclD_elab hsh hsz ht htd d (.function tc.1 [] true, {}) n r s' x t c hd h1
    cases hj : Parse.isJustName d with
    | false =>
      obtain rfl := h2 hj
      exact ⟨rfl, hn, hty, ho⟩
    | true =>
      obtain ⟨e1, e2⟩ := h3 hj
      have := ldclD_name d hj hd
      simp only [Prod.mk.injEq] at this
      exact ⟨rfl, e1.trans hn, e2.trans hty, fun hf => by rw [← this.1] at hf; cases hf⟩
  | .func _ [] true, _, _ + 1, _, _, _, _, _, hd, _ => by simp [ldclD, lprotoParams] at hd
  | .func d (p :: pps) va, tc, n + 1, di, s', x, t, c, hd, h => by
    obtain ⟨ts, hps, hva, hr, hd⟩ : ∃ ts, lprotoParams st td (p :: pps) = some ts ∧ (va && ts.isEmpty) = false ∧
        retTy tc.1 = true ∧
        ldclD sz st td (.function tc.1 (if va then ts ++ [argsTy] else ts) false, {}) d = some (x, t, c) := by
      simp only [ldclD] at hd
      split at hd
      · rename_i ts' hps
        obtain ⟨ts, hps, hl⟩ := Option.bind_eq_some_iff.1 hps
        split at hd
        · rename_i hr
          exact ⟨ts, hps, lellipsis_ne hl, (Bool.and_eq_true_iff.1 hr).1, by rw [← lellipsis_some hl]; exact hd⟩
        · cases hd
      · cases hd
    obtain ⟨r, s1, h1, h2, h3⟩ := elabDirect_func hsh hr hps hva ht htd h
    obtain ⟨rfl, hn, hty, ho⟩ := ldclD_elab hsh hsz ht htd d (.function tc.1 (if va then ts ++ [argsTy] else ts) false, {}) n r s1
      x t c hd h1
    cases hj : Parse.isJustName d with
    | false =>
      obtain ⟨rfl, rfl⟩ := h2 hj
      exact ⟨rfl, hn, hty, ho⟩
    | true =>
      obtain ⟨rfl, e1, e2⟩ := h3 hj
      have := ldclD_name d hj hd
      simp only [Prod.mk.injEq] at this
      exact ⟨rfl, e1.trans hn, e2.trans hty, fun hf => by rw [← this.1] at hf; cases hf⟩
  | .none, tc, n + 1, di, s', x, t, c, hd, h => by simp [ldclD] at hd
end

/-- The elaborator on a declarator in parentheses, with a pointer
declarator, followed by a parameter type list, as `T (*x)(params)`
(§6.7.6.1, §6.7.6.3): that of the declarator in the parentheses, of the
function type with a prototype. -/
theorem elabDeclarator_fnDeclr {sz : Ast.Expr → Option Int}
    {st : String → Option (CompositeKind × String)}
    {specs : List Ast.Spec} {ptrs qs : List (List String)} {q : List String}
    {dd : Ast.DirectDecl} {x : String} {t : CType} {pps : List Ast.Param}
    {t0 : CType} {c0 : Qual} {tys : List CType} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Qual)} (hsh : TdShape td)
    (hb : RetSpecs st td specs t0 c0 ptrs) (hpt : ptrs.all pquOk = true)
    (hps : lprotoParams st td pps = some tys) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (hsz : SizeOk sz s) (hqs : (q :: qs).all pquOk = true)
    (hdd : ldirect sz (ptrDecl (.function (ptrDecl (t0, c0) ptrs).1 tys false, {}) (q :: qs)).1
      dd = some (x, t))
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile }
      (.mk ptrs (.func (.paren (.mk (q :: qs) dd)) pps false)) s = .ok (di, s')) :
    s' = s ∧ di = { name := some x, ty :=
      { ty := t, const := (ptrDecl (.function (ptrDecl (t0, c0) ptrs).1 tys false, {}) (q :: qs)).2.const,
        volatile := (ptrDecl (.function (ptrDecl (t0, c0) ptrs).1 tys false, {}) (q :: qs)).2.volatile } } := by
  obtain ⟨n', h'⟩ := elabDeclarator_fnOuter hsh hb hpt hps ht htd h
  have hf := ptrQ_fold (q :: qs) (.function (ptrDecl (t0, c0) ptrs).1 tys false) {} hqs
  obtain ⟨e1, e2⟩ := elabDeclarator_ldirect hsz hqs (by rw [hf]; exact hdd) h'
  exact ⟨e1, by rw [e2, hf]⟩

/-- The elaborator on the declarator of a pointer to a function, `T (*x)(
params )` (§6.7.6.1, §6.7.6.3): the identifier and the pointer to the
function type with a prototype. -/
theorem elabDeclarator_fnPtr {st : String → Option (CompositeKind × String)}
    {specs : List Ast.Spec} {ptrs : List (List String)} {x : String} {pps : List Ast.Param}
    {t0 : CType} {c0 : Qual} {tys : List CType} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Qual)} (hsh : TdShape td)
    (hb : RetSpecs st td specs t0 c0 ptrs) (hpt : ptrs.all pquOk = true)
    (hps : lprotoParams st td pps = some tys) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false)) s =
      .ok (di, s')) :
    s' = s ∧ di.name = some x ∧
      di.ty = { ty := .pointer {} (.function (ptrDecl (t0, c0) ptrs).1 tys false) } := by
  obtain ⟨rfl, rfl⟩ := elabDeclarator_fnDeclr hsh hb hpt hps ht htd (sizeOk_lit s) (by decide) rfl h
  exact ⟨rfl, rfl, rfl⟩

/-- The elaborator on the declarator `T (*x(params))(params')` (`lfunDecl`,
`lprotoFn`, §6.7.6.1, §6.7.6.3p5): from the type the specifiers name, what
it gives for `(*x(params))`, of the function type pointed to. -/
theorem elabDeclarator_retFn {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ptrs qs : List (List String)}
    {q : List String} {dd : Ast.DirectDecl} {pps : List Ast.Param} {ft : CType}
    (hf : lfnTy st td specs ptrs pps = some ft) :
    ∃ ps t0 c0, lbaseP st td specs ps = some (t0, c0) ∧
      (∀ n s di s', TagsOk st s → TdOk td s.ids →
        elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile }
          (.mk ptrs (.func (.paren (.mk (q :: qs) dd)) pps false)) s = .ok (di, s') →
        ∃ n', elabDeclarator n' { ty := ft, const := false } (.mk (q :: qs) dd) s = .ok (di, s')) ∧
      (baseTy (ptrDecl (ft, {}) (q :: qs)).1 || (ptrDecl (ft, {}) (q :: qs)).1 == .void) = true := by
  obtain ⟨ps, t0, c0, hb, hD⟩ := elabDeclarator_fnTyOuter (q := q) (qs := qs) (dd := dd) hf
  obtain ⟨_, _, _, _, -, -, rfl, -⟩ := lfnTy_some hf
  refine ⟨ps, t0, c0, hb, hD, ?_⟩
  simp only [Bool.or_eq_true]
  exact .inl (baseTy_ptrDecl qs _ _ rfl)

/-! ## Declarations of the fragment -/

/-- The elaborator on the specifiers and the declarator of a declaration of
the fragment (`ldeclr`, §6.7.6): the specifiers name a type, from which
the declarator gives the identifier and the type `ldeclr` gives. -/
theorem ldeclr1_elab {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} (h : ldeclr1 sz st td specs d = some (x, t, c)) :
    ∃ ps t0 c0, lbaseP st td specs ps = some (t0, c0) ∧
      ∀ s, SizeOk sz s → TagsOk st s → TdOk td s.ids →
        DeclrAs s { ty := t0, const := c0.const, volatile := c0.volatile } d x t c := by
  unfold ldeclr1 at h
  split at h
  · split at h
    · rename_i q qs dd pps _ ft hf
      split at h
      · rename_i hqs
        obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        have hq := (Bool.and_eq_true_iff.1 hqs).1
        obtain ⟨ps, t0, c0, hb, hD⟩ := elabDeclarator_fnTyOuter (q := q) (qs := qs) (dd := dd) hf
        refine ⟨ps, t0, c0, hb, fun s hsz ht htd n di s' h1 => ?_⟩
        obtain ⟨n', h2⟩ := hD n s di s' ht htd h1
        have hfo := ptrQ_fold (q :: qs) ft {} hq
        obtain ⟨e1, e2⟩ := elabDeclarator_ldirect hsz hq (by rw [hfo]; exact hd) h2
        exact ⟨e1, by rw [e2, hfo]⟩
      · cases h
    · cases h
  · split at h
    · rename_i tc0 hb
      obtain ⟨t0, c0⟩ := tc0
      split at h
      · rename_i hq
        have hq := (Bool.and_eq_true_iff.1 hq).1
        obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine ⟨_, t0, c0, hb, fun s hsz _ _ n di s' h1 => ?_⟩
        have := elabDeclarator_ldirect hsz hq (by rw [ptrQ_fold _ _ _ hq]; exact hd) h1
        rwa [ptrQ_fold _ _ _ hq] at this
      · cases h
    · cases h

/-- `ldeclr1_elab` for the pointers to arrays too (`ldeclr`). -/
theorem ldeclr_elab {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} (h : ldeclr sz st td specs d = some (x, t, c)) :
    ∃ ps t0 c0, lbaseP st td specs ps = some (t0, c0) ∧
      ∀ s, SizeOk sz s → TagsOk st s → TdOk td s.ids →
        DeclrAs s { ty := t0, const := c0.const, volatile := c0.volatile } d x t c := by
  rcases ldeclr_cases h with h | h
  rotate_left
  · obtain ⟨⟨t0, c0⟩, hb, hd, hf⟩ := ldeclr2_some h
    have hb' : ∃ ps, lbaseP st td specs ps = some (t0, c0) := by
      rcases hb with ⟨rfl, he⟩ | hb
      · cases he; exact ⟨_, voidSpecs_lbaseP rfl⟩
      · exact hb
    obtain ⟨ps, hb'⟩ := hb'
    refine ⟨ps, t0, c0, hb', fun s hsz ht htd n di s' h1 => ?_⟩
    obtain ⟨h1, -, -, h2⟩ := ldcl_elab htd.shape hsz ht htd d (t0, c0) n di s' x t c hd h1
    exact ⟨h1, h2 hf⟩
  rcases ldeclr12_some h with h | ⟨ptrs, dd, ⟨t0, c0⟩, u, q, qs, d', rfl, hb, hp, ha, hq, h⟩
  · exact ldeclr1_elab h
  · obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨_, t0, c0, hb, fun s hsz _ _ n di s' h1 => ?_⟩
    cases n with
    | zero => rw [elabDeclarator] at h1; exact absurd h1 err_ok
    | succ n =>
    rw [elabDeclarator] at h1
    obtain ⟨-, h1⟩ := ite_err_ok h1
    simp only [bind, StateT.bind, Except.bind] at h1
    rw [forIn_yield _ _ ptrQ] at h1
    · dsimp only at h1
      rw [ptrQ_fold _ _ _ hp] at h1
      obtain ⟨m, h2⟩ := elabDirect_ptrArr hsz dd n _ ha h1
      have := elabDeclarator_ldirect hsz hq (by rw [ptrQ_fold _ _ _ hq]; exact hd) h2
      rwa [ptrQ_fold _ _ _ hq] at this
    · intro q' hq' b s
      have hc : pquOk q' = true := List.all_eq_true.1 hp q' hq'
      have ha' : q'.contains "_Atomic" = false := pquOk_contains hc (by decide) (by decide) (by decide)
      simp only [ha', Bool.false_eq_true, ↓reduceIte, pquOk_countOf hc, Option.isSome_none]
      rfl

/-- The declaration specifiers of a member declaration name the type `t0`,
with the qualifiers `c0`: a type of `lbaseP` or `lbase` (§6.7.2p2). -/
def MemSpecs (st : String → Option (CompositeKind × String)) (td : String → Option (CType × Qual))
    (specs : List Ast.Spec) (t0 : CType) (c0 : Qual) : Prop :=
  (∃ ps, lbaseP st td specs ps = some (t0, c0)) ∨ lbase st td specs = some (t0, c0)

/-- The elaborator on the specifiers of a member declaration: the type they
name (`elabSpecs_lbase`). -/
theorem MemSpecs.elab {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {t0 : CType} {c0 : Qual}
    {n : Nat} {s s' : Elab.St} {info : SpecInfo} (hb : MemSpecs st td specs t0 c0)
    (ht : TagsOk st s) (htd : TdOk td s.ids) (h : elabSpecs n specs s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile } } := by
  rcases hb with ⟨ps, hb⟩ | hb
  · obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb ht htd h
    exact ⟨rfl, rfl⟩
  · exact elabSpecs_lbase hb ht htd h

/-- Specifiers name one type. -/
theorem MemSpecs.unique {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {t0 t1 : CType} {c0 c1 : Qual}
    (h0 : MemSpecs st td specs t0 c0) (h1 : MemSpecs st td specs t1 c1) : t0 = t1 ∧ c0 = c1 := by
  have key : ∀ {t c t' c'}, (∃ ps, lbaseP st td specs ps = some (t, c)) →
      lbase st td specs = some (t', c') → t = t' ∧ c = c' := by
    rintro t c t' c' ⟨ps, h⟩ h'
    rcases lbaseP_cases h with h | ⟨h, -, -, -⟩ <;> rw [h] at h' <;> cases h'
    exact ⟨rfl, rfl⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · obtain ⟨p0, h0⟩ := h0
    obtain ⟨p1, h1⟩ := h1
    cases lbaseP_unique h0 h1
    exact ⟨rfl, rfl⟩
  · exact key h0 h1
  · obtain ⟨h2, h3⟩ := key h1 h0
    exact ⟨h2.symm, h3.symm⟩
  · rw [h0] at h1; cases h1; exact ⟨rfl, rfl⟩

/-- The elaborator on the specifiers and the declarator of a member
declaration of the fragment (`lmdeclr`, §6.7.2.1): as `ldeclr_elab`. -/
theorem lmdeclr_elab {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} (h : lmdeclr sz st td specs d = some (x, t, c)) :
    ∃ t0 c0, MemSpecs st td specs t0 c0 ∧
      ∀ s, SizeOk sz s → TagsOk st s → TdOk td s.ids → DeclrAs s { ty := t0, const := c0.const, volatile := c0.volatile } d x t c := by
  unfold lmdeclr at h
  split at h
  · rename_i r hr
    cases h
    obtain ⟨ps, t0, c0, hb, hD⟩ := ldeclr_elab hr
    exact ⟨t0, c0, .inl ⟨ps, hb⟩, fun s hsz ht htd => hD s hsz ht htd⟩
  · split at h
    · rename_i tc0 ptrs dd hb _
      obtain ⟨t0, c0⟩ := tc0
      split at h
      · rename_i hq
        obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        refine ⟨t0, c0, .inr hb, fun s hsz _ _ n di s' h1 => ?_⟩
        have := elabDeclarator_ldirect hsz hq (by rw [ptrQ_fold _ _ _ hq]; exact hd) h1
        rwa [ptrQ_fold _ _ _ hq] at this
      · cases h
    · cases h

/-- The type a declarator of the fragment gives an array or a function
type is not a function type (§6.2.5p1): the fragment's declarations
declare no function. -/
theorem ldeclr_notFunc {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec}
    {d : Ast.Declarator} {x : String} {t : CType} {c : Qual}
    (h : ldeclr sz st td specs d = some (x, t, c)) : isFunc t = false := by
  have hp : ∀ (qs : List (List String)) (tc : CType × Qual), baseTy tc.1 = true →
      isFunc (ptrDecl tc qs).1 = false := by
    intro qs tc htc
    have := baseTy_ptrDecl qs tc.1 tc.2 htc
    revert this
    cases (ptrDecl tc qs).1 <;> simp [baseTy, isFunc]
  have h' := ldeclr_cases h
  clear h
  rcases h' with h | h
  rotate_left
  · obtain ⟨-, -, -, hf⟩ := ldeclr2_some h
    revert hf
    cases t <;> simp [funTy, isFunc]
  replace h := ldeclr12_some h
  rcases h with h | ⟨ptrs, dd, tc0, u, q, qs, d', rfl, hb, -, ha, hq, h⟩
  rotate_left
  · obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases ldirect_cases _ hd with ⟨-, rfl⟩ | ⟨e, n, rfl⟩
    · exact hp _ (.pointer _ _, _) rfl
    · rfl
  unfold ldeclr1 at h
  split at h
  · split at h
    · split at h
      · obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        rcases ldirect_cases _ hd with ⟨-, rfl⟩ | ⟨e, n, rfl⟩
        · exact hp _ (.pointer _ _, _) rfl
        · rfl
      · cases h
    · cases h
  · split at h
    · rename_i hb
      split at h
      · rename_i hq
        obtain ⟨⟨y, t'⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        rcases ldirect_cases _ hd with ⟨-, rfl⟩ | ⟨e, n, rfl⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          rename_i ptrs _ _ _ tc0
          cases ptrs with
          | nil =>
            have h' : funTy tc0.1 = false := by simpa using hq.2
            show isFunc tc0.1 = false
            revert h'
            cases tc0.1 <;> simp [funTy, isFunc]
          | cons q qs => exact hp qs (.pointer _ _, _) rfl
        · rfl
      · cases h
    · cases h

/-- The elaborator on the specifiers and the declarator of a typedef
declaration of the fragment (`ltdeclr`, §6.7.8): the specifiers name a
type, from which the declarator gives the identifier and the type. -/
theorem ltdeclr_elab {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {t : CType} {c : Qual} (h : ltdeclr sz st td specs d = some (x, t, c)) :
    ∃ ps t0 c0, lbaseP st td specs ps = some (t0, c0) ∧
      ∀ s, SizeOk sz s → TagsOk st s → TdOk td s.ids →
        ∀ n di s', elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } d s = .ok (di, s') →
          s' = s ∧ di.name = some x ∧ di.ty = { ty := t, const := c.const, volatile := c.volatile } := by
  unfold ltdeclr at h
  split at h
  · obtain ⟨⟨t0, c0⟩, h1, hd⟩ := Option.bind_eq_some_iff.1 h
    have hb : ∃ ps, lbaseP st td specs ps = some (t0, c0) := by
      split at h1
      · rename_i hv
        cases h1
        exact ⟨_, voidSpecs_lbaseP hv⟩
      · exact ⟨_, h1⟩
    obtain ⟨ps, hb⟩ := hb
    exact ⟨ps, t0, c0, hb, fun s hsz ht htd n di s' h1 =>
      have h2 := ldcl_elab htd.shape hsz ht htd _ (t0, c0) n di s' x t c hd h1
      ⟨h2.1, h2.2.1, h2.2.2.1⟩⟩
  · obtain ⟨t', hf, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨t0, c0, r, tys, v, hb, rfl, hD⟩ := elabDeclarator_fnTy hf
    obtain ⟨ps, hb'⟩ := hb.lbaseP
    exact ⟨ps, t0, c0, hb', fun s _ ht htd n di s' h1 => hD n s di s' ht htd h1⟩
  · obtain ⟨ps, t0, c0, hb, hD⟩ := ldeclr_elab h
    exact ⟨ps, t0, c0, hb, fun s h1 h2 h3 n di s' h4 => by
      obtain ⟨rfl, rfl⟩ := hD s h1 h2 h3 n di s' h4
      exact ⟨rfl, rfl, rfl⟩⟩

theorem ldecl_some {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {d : Ast.Decl}
    {x : String}
    {t : CType} {c : Qual} {i : Option Ast.Init}
    (h : ldecl sz st td d = some (x, t, c, i)) : ∃ specs dr i0,
    d = .decl specs [⟨dr, i0⟩] ∧ i = i0.map (unbraceAt t) ∧
      ldeclr sz st td specs dr = some (x, t, c) := by
  unfold ldecl at h
  split at h
  · rename_i specs dr i'
    obtain ⟨⟨x', t', c'⟩, hd, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨specs, dr, i', rfl, rfl, hd⟩
  · cases h

/-- What the elaborator does with a declaration of an object of the fragment in a
block is what it does with its declarators. -/
theorem DeclRun.of {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {d : Ast.Decl} {r : String × CType × Qual × Option Ast.Init}
    {s s' : Elab.St} {out : List Stmt} (hd : ldecl sz st td d = some r) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (hl : 2 ≤ s.ids.length) (h : elabDecl d s = .ok (out, s')) : DeclRun st td d s out s' := by
  obtain ⟨specs, dr, i0, rfl, -, hdr⟩ := ldecl_some (x := r.1) (t := r.2.1) (c := r.2.2.1) (i := r.2.2.2) hd
  obtain ⟨ps, t0, c0, hb, -⟩ := ldeclr_elab hdr
  obtain ⟨info, s1, h1, h2⟩ := elabDecl_run hl (List.cons_ne_nil _ _) h
  obtain ⟨rfl, hi⟩ := elabSpecs_lbaseP hb ht htd h1
  refine ⟨specs, _, info, rfl, fun ps' t0' c0' hb' => (elabSpecs_lbaseP hb' ht htd h1).2, ?_⟩
  subst hi
  exact h2

/-- A declaration of the fragment without an initializer, in a block:
the elaborator gives it a core object of its type, whose name no object
of the function or of the program has, binds its identifier to it in
the innermost scope, adds it to the objects of the innermost block, and
makes it indeterminate where the declaration is (§6.2.4p6). -/
theorem elabDecl_obj {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}
    {s s' : Elab.St} (hs : Sane dm) (ha : PAgrees dm σ s ctx env) {d : Ast.Decl} {x : String}
    {t : CType}
    {c : Qual}
    {out : List Stmt} (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, none)) (hot : objTy σ.tags t = true)
    (hbz : ∀ core r s2, core ∉ s.used → s.isGlobalName core = false →
      bitZero fuel t (.var core)
        { s with used := core :: s.used, ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } = .ok (r, s2) →
      s2 =
        { s with used := core :: s.used, ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) })
    (hl : 2 ≤ s.ids.length) (h : DeclRun σ.stags σ.tds d s out s') :
    ∃ core zs, out = [seqs (.uninit core t :: zs.map Stmt.expr)] ∧ core ∉ s.used ∧ s.isGlobalName core = false ∧
      (∃ s2, bitZero fuel t (.var core)
        { s with used := core :: s.used, ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } = .ok (zs, s2)) ∧
      s' = { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false)
        blocks := addBlock s.blocks core t } := by
  obtain ⟨specs, dr, i0, rfl, hi, hdr⟩ := ldecl_some hd
  cases i0 with
  | some _ => cases hi
  | none =>
    obtain ⟨ps, t0, c0, hb, hD⟩ := ldeclr_elab hdr
    obtain ⟨_, _, info, he, hi, h⟩ := h
    cases he
    cases hi _ _ _ hb
    exact elabDecl_base hl
      (hD s (sizeOk_lsizeT hs ha.sz) ha.stag ha.tdef) (by rw [ha.tenv]; exact hot)
      hbz h

theorem unbraceAt_scalar {t : CType} {i : Ast.Init} (ht : scalarTy t = true) :
    unbraceAt t i = unbrace i := by
  cases t <;> simp_all [scalarTy, unbraceAt]

/-- A declaration of the fragment with an expression as initializer, in a
block. -/
theorem elabDecl_init {dm : DataModel} {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}
    {s s' : Elab.St} (hs : Sane dm) (ha : PAgrees dm σ s ctx env) {d : Ast.Decl} {x : String}
    {t : CType} {c : Qual} {e : Ast.Expr}
    {out : List Stmt} (hd : ldecl (lsizeT dm σ) σ.stags σ.tds d = some (x, t, c, some (.expr e)))
    (ht : scalarTy t = true ∨ ∃ k tag, t = .composite k tag) (hvi : c.volatile = true → volSet t = true)
    (hl : 2 ≤ s.ids.length) (h : DeclRun σ.stags σ.tds d s out s') :
    ∃ core, core ∉ s.used ∧ s.isGlobalName core = false ∧
      ∃ n v0 s1 v s2 val s3,
      elabExpr n e { s with
        used := core :: s.used
        ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } = .ok (v0, s1) ∧
      rval v0 s1 = .ok (v, s2) ∧ convertTo t { v with src := some e } "initialization" s2 = .ok (val, s3) ∧
      out = [litSel x (.expr (setStore t c.volatile (.var core) val)) .skip] ∧ ∃ s4, s4 = litSel x s3 { s with
          used := core :: s.used
          ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ false) } ∧
      s' = { s4 with
        ids := bindIds s4.ids x (.var core ⟨t, c.const, c.volatile⟩ false)
        blocks := addBlock s4.blocks core t } := by
  obtain ⟨specs, dr, i0, rfl, hi, hdr⟩ := ldecl_some hd
  obtain ⟨ps, t0, c0, hb, hD⟩ := ldeclr_elab hdr
  cases i0 with
  | none => cases hi
  | some i1 =>
    simp only [Option.map_some, Option.some.injEq] at hi
    have hx : ExprInit t i1 e := by
      rcases ht with ht | ⟨k, tag, rfl⟩
      · exact .inl ⟨ht, by rw [← unbraceAt_scalar ht]; exact hi.symm⟩
      · exact .inr ⟨⟨k, tag, rfl⟩, hi.symm⟩
    obtain ⟨_, _, info, he, hi', h⟩ := h
    cases he
    cases hi' _ _ _ hb
    exact elabDecl_baseI
      (hD s (sizeOk_lsizeT hs ha.sz) ha.stag ha.tdef) hl hvi hx h

end safecc.Front.Sem
