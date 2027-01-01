-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabLStmt

/-!
# The elaborator on objects with static storage duration in blocks

A declaration with `static` in a block (§6.2.4p3, §6.7.1p3) gives no core
statement: the elaborator adds the object to those of the program, under
a name of its own (`Elab.newStat`), with the items of its constant
initializer (`staticInit`, §6.7.9p4), as the surface semantics gives it
(`lstatObj`), and binds the identifier to it (`itemsC_stat`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel}

/-- A loop of the elaborator keeps an invariant of the state that each
step keeps. -/
theorem forIn_stInv {α β : Type} (P : Elab.St → Prop) {l : List α} {f : α → β → E (ForInStep β)}
    (hf : ∀ a ∈ l, ∀ b s r s', P s → f a b s = .ok (r, s') → P s') :
    ∀ (b : β) (s : Elab.St) (r : β) (s' : Elab.St), P s → forIn l b f s = .ok (r, s') → P s' := by
  induction l with
  | nil =>
    intro b s r s' hs h
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hs
  | cons a l ih =>
    intro b s r s' hs h
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at h
    obtain ⟨⟨st, s1⟩, h1, h⟩ := bind_ok.1 h
    have hs1 := hf a (List.mem_cons_self ..) b s _ s1 hs h1
    cases st with
    | done b' =>
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hs1
    | yield b' => exact ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) b' s1 r s' hs1 h

theorem staticItems_state {t : QType} {leaves : List Leaf} {used : Nat} {s s' : Elab.St}
    {r : List InitItem × CType}
    (hcons : ∀ l ∈ leaves, ∀ l' ∈ leaves, ∀ j j', l.pick = some j → l'.pick = some j' →
      l.off = l'.off → l.ty = l'.ty → j = j')
    (h : staticItems t leaves used s = .ok (r, s')) :
    ∃ refs, s' = { s with refs := refs } ∧ r.2 = completeArray t.ty used := by
  replace h := staticItems_C h
  unfold staticItemsC at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨rl, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨e1, e2, -⟩ := resolveUnions_ok hcons h1
  subst s1
  clear e1
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h
  obtain ⟨⟨st1, s2⟩, h2, h⟩ := bind_ok.1 h
  have hP2 : ∃ refs, s2 = { s with refs := refs } := by
    refine forIn_stInv (fun S => ∃ refs, S = { s with refs := refs }) ?_ _ _ _ _ ⟨s.refs, rfl⟩ h2
    intro l hl' b S r S' hS h
    obtain ⟨refs, rfl⟩ := hS
    obtain ⟨cv, S1, hc, h⟩ := stbind_ok h
    simp only [Elab.cval, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
      StateT.pure, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    rcases hb : l.bits with _ | ⟨bit, w⟩ <;> simp only [hb] at h
    rotate_left
    · generalize l.ty = ty at h
      generalize bitCst s.dm s.ecs l cv = v at h
      cases ty <;> rcases v with _ | v <;> simp only at h
      all_goals first
        | exact absurd h err_bind_ok
        | (rcases hbl : bitLeaf s.dm l bit w v b.reverse with _ | its <;> simp only [hbl] at h
           · exact absurd h err_bind_ok
           · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
             exact ⟨refs, h.2.symm⟩)
    rcases hcst : l.cst s.dm s.ecs with _ | c <;> simp only [hcst] at h
    rotate_left
    · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨refs, h.2.symm⟩
    obtain ⟨cv2, S2, hc, h⟩ := stbind_ok h
    simp only [Elab.cval, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure,
      StateT.pure, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    generalize l.ty = ty at h
    cases ty <;> rcases cv2 with _ | ⟨k, v⟩ | ⟨_ | x, d⟩ | b <;> try simp only at h
    case float.some.quad fk =>
      cases fk <;> first
        | (simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
           exact ⟨refs, h.2.symm⟩)
        | exact absurd h err_bind_ok
    all_goals first
      | (simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
         exact ⟨refs, h.2.symm⟩)
      | exact absurd h err_bind_ok
      | (split at h
         · exact absurd h err_bind_ok
         · obtain ⟨u, S3, h3, h⟩ := stbind_ok h
           simp only [noteRef, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet
             ] at h3
           obtain ⟨-, rfl⟩ := h3
           simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
           exact ⟨_, h.2.symm⟩)
  obtain ⟨refs, rfl⟩ := hP2
  simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨refs, h.2.symm, by rw [← h.1]⟩

/-- What the constant initializer of an object with static storage
duration of the fragment does to the elaborator's state (§6.7.9p4): it
keeps what the elaboration of an expression keeps (`PKeeps`), and notes
the objects whose addresses it takes (`refs`). The type it gives is the
declared type `t` completed by the initializer, `T` (`ldim`,
§6.7.9p22). -/
theorem staticInit_state {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} (hs : PSane dm) (hc : ctx.dm = dm) {s : Elab.St}
    (ha : PAgrees dm σ s ctx env) {t T : CType} {i0 : Ast.Init}
    (hT : ldim dm σ.ecs σ.tags σ.bits t (some (unbraceAt t i0)) = T)
    (hot : objTy σ.tags T = true) (hio : linitSOk dm σ T (unbraceAt t i0) = true)
    (hst : lstaticOk σ.tags T (unbraceAt t i0) = true)
    {items : List InitItem} {ty' : CType} {s' : Elab.St} {c : Qual}
    (h : staticInit { ty := t, const := c.const, volatile := c.volatile } i0 s = .ok ((items, ty'), s')) :
    ty' = T ∧ ∃ s1 refs, PKeeps s s1 ∧ s' = { s1 with refs := refs } := by
  unfold staticInit at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨⟨leaves, used⟩, s1⟩, h1, h⟩ := bind_ok.1 h
  suffices hk : PKeeps s s1 ∧
      (∀ l ∈ eover dm σ.tags leaves, ∀ l' ∈ eover dm σ.tags leaves, ∀ j j', l.pick = some j →
        l'.pick = some j' → l.off = l'.off → l.ty = l'.ty → j = j') ∧ completeArray t used = T by
    have h' := staticItems_eover h
    rw [(ha.keep hk.1).dm, (ha.keep hk.1).tenv] at h'
    obtain ⟨refs, rfl, hty⟩ := staticItems_state hk.2.1 h'
    exact ⟨hty.trans hk.2.2, s1, refs, hk.1, rfl⟩
  by_cases hsc : scalarTy t = true
  · have hTt : T = t := by
      rw [← hT]; exact ldim_ne _ (by intro e he; subst he; simp [scalarTy] at hsc)
    subst hTt
    rw [unbraceAt_scalar hsc] at hio
    obtain ⟨e, he⟩ : ∃ e, unbrace i0 = .expr e := by
      rcases hu : unbrace i0 with e | ⟨items, b⟩
      · exact ⟨e, rfl⟩
      · rw [hu] at hio
        cases T <;> simp [scalarTy, linitSOk] at hsc hio
    rw [he] at hio
    replace hio : linitOk dm σ T _ = true := hio
    obtain ⟨n', v0, s2, v, s3, val, h2, h3, h4, hr⟩ := initObject_scalar _ hsc he h1
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨k1, -⟩ := elabStore_ok (r1 := fun _ => .error .unseq) (lv := .var "") hs hc
      (elabBelow hs hc (n' + 1)) ha
      hio hot (fun _ _ _ _ _ h => by cases h) (Nat.lt_succ_self n') h2 h3 h4
    exact ⟨k1, (by
      intro l hl l' hl' j j' hj
      rw [List.mem_singleton.1 (eover_sub hl)] at hj; cases hj), by cases T <;> simp_all [scalarTy, completeArray]⟩
  · obtain ⟨items, b, hi⟩ : ∃ items b, unbraceAt t i0 = .list items b := by
      rcases hu : unbraceAt t i0 with e | ⟨items, b⟩
      · rw [hu] at hio hst hT
        have hTt : T = t := ldim_expr hT hio
        subst hTt
        have ht : (∃ e len, T = .array e len) ∨ (∃ k tag, T = .composite k tag) := by
          cases T <;> simp_all [scalarTy, objTy]
        rcases ht with ⟨elem, len, rfl⟩ | ⟨k, tag, rfl⟩
        · simp only [linitSOk, linitOk] at hio
          split at hio <;> simp_all
        · simp [lstaticOk] at hst
      · exact ⟨items, b, rfl⟩
    rw [hi] at hio hT
    simp only [linitSOk, Bool.and_eq_true] at hio
    obtain ⟨⟨hag, hagg⟩, hls⟩ := hio
    have hagg' : (∃ e len, T = .array e len) ∨ (∃ k tag, T = .composite k tag) := by
      revert hagg; cases T <;> simp
    rcases hsl : lobj dm σ.ecs σ.tags σ.bits (lok dm σ) lfuel _ 0 [] (.list items b) with _ | sls <;>
      rw [hsl] at hls
    · cases hls
    obtain ⟨hL, hcT⟩ := initObject_ldim (lv0 := .var "") hs hc ha hT hag hagg' hsl (Bool.and_eq_true_iff.1 hls).2 hi h1
    simp only [Bool.and_eq_true] at hls
    exact ⟨hL.keeps hs hc (elabBelow hs hc _) ha,
      ((hL.over hs hc (elabBelow hs hc _) ha σ.tags).pickOk hls.1.1.2).1, hcT⟩

/-- The first declaration of an object with static storage duration in
a translation unit (§6.9.2), as `declareObj` records it. -/
def gobj (c : Ident) (ty : QType) (init : Option (List InitItem)) (tent : Bool) (u : Nat)
    (internal : Bool) : GlobalObj :=
  { name := c, ty := ty, init := init, tentative := tent, unit := u, internal := internal }

theorem declareObj_new {x : String} {c : Ident} {ty : QType} {ini : Option (List InitItem)}
    {tent : Bool} {s s' : Elab.St} {T : QType} (hi : s.funIdx c = none) (ho : s.objIdx c = none)
    (h : declareObj x c ty ini tent s = .ok (T, s')) :
    T = ty ∧ s' = { s with objs := s.objs.push (gobj c ty ini tent s.unit
      (s.links.any fun l => l.2.1 == c && l.2.2)) } := by
  unfold declareObj at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, ho, hi] at h
  esimp h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The composite type of a type and that type with the size of the array
that it leaves out (§6.2.7p3). -/
theorem compositeTy_sized {t T : CType} (h : T = t ∨ ∃ e N, t = .array e 0 ∧ T = .array e N) :
    compositeTy t T = if isIncompleteArray t then T else t := by
  rcases h with rfl | ⟨e, N, rfl, rfl⟩
  · simp [compositeTy_self]
  · simp [compositeTy, compositeTy_self, isIncompleteArray]

/-- The composite type of types that are compatible in the fragment
(§6.2.7p3): only the size of the array may differ. -/
theorem compositeTy_lcompat {t u : CType} (h : lcompat t u = true) :
    compositeTy t u = if isIncompleteArray t then u else t := by
  unfold lcompat at h
  split at h
  · rename_i e n e' n'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases n with
    | zero => simp [compositeTy, compositeTy_self, isIncompleteArray]
    | succ n => simp [compositeTy, compositeTy_self, isIncompleteArray]
  · simp only [decide_eq_true_eq] at h
    subst h
    simp [compositeTy_self]

/-- A declaration of an object declared before in the translation unit
(§6.2.2p2): its declarations have compatible types (§6.7p4), at most
one has an initializer (§6.9p5), and the object has the composite type
(§6.2.7p3), the initializer, and is tentatively defined if a
declaration is a tentative definition (§6.9.2p2). -/
theorem declareObj_gen {x : String} {c : Ident} {ty : QType} {ini : Option (List InitItem)}
    {tent : Bool} {s s' : Elab.St} {T : QType} {i : Nat} {o : GlobalObj} (hi : s.funIdx c = none)
    (ho : s.objIdx c = some i) (hoi : s.objs[i]! = o)
    (hcm : compositeTy o.ty.ty ty.ty = if isIncompleteArray o.ty.ty then ty.ty else o.ty.ty)
    (h : declareObj x c ty ini tent s = .ok (T, s')) :
    (o.init.isSome && ini.isSome) = false ∧
    T = (if isIncompleteArray o.ty.ty then ty else o.ty) ∧
      s' = { s with
        objs := s.objs.set! i { o with ty := T, init := ini.or o.init,
                                       tentative := o.tentative || tent } } := by
  unfold declareObj at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, ho, hi, hoi] at h
  esimp h
  split at h
  · simp [StateT.bind, StateT.get, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  · rename_i hc
    split at h
    · rename_i hd
      simp [StateT.bind, StateT.get, StateT.lift, bind, Except.bind, pure, Except.pure] at h
    · rename_i hd
      simp only [StateT.bind, StateT.set, StateT.pure, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hcv : o.ty.const = ty.const ∧ o.ty.volatile = ty.volatile := by
        revert hc
        cases o.ty.const <;> cases ty.const <;> cases o.ty.volatile <;> cases ty.volatile <;> simp
      have hq : { o.ty with ty := compositeTy o.ty.ty ty.ty } = if isIncompleteArray o.ty.ty then ty else o.ty := by
        rw [hcm]; split
        · show QType.mk ty.ty o.ty.const o.ty.volatile = ty
          rw [hcv.1, hcv.2]
        · rfl
      refine ⟨by simpa using hd, hq, by simp [Array.set!_eq_setIfInBounds, hq]⟩

/-- A declaration with a declarator elaborates its declaration
specifiers (§6.7p1). -/
theorem elabDecl_specs {specs : List Ast.Spec} {d : Ast.InitDeclarator} {ds : List Ast.InitDeclarator}
    {s s' : Elab.St} {out : List Stmt} (h : elabDecl (.decl specs (d :: ds)) s = .ok (out, s')) :
    ∃ info s1, elabSpecs fuel specs s = .ok (info, s1) := by
  unfold elabDecl elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, -⟩ := bind_ok.1 h
  exact ⟨info, s1, h1⟩

/-- The type that the name of a structure or union type names, after qualifiers
or not (`SuPre`, §6.7.3). -/
theorem lbase_suRefP {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {u : Bool} {x : String} {c : String} {pre : List Ast.Spec}
    (hp : SuPre pre) (h : st x = some ((if u then .union else .struct), c)) :
    lbase st td (pre ++ [.suRef u x]) = some (.composite (if u then .union else .struct) c, preQual pre) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [preQual, Qual.or, lbase, primSpecs, suSpecs, qualSpecs, qualOf, h]

/-- A storage-class specifier other than `_Thread_local` and the
definition of a structure or union type elaborate the definition
(§6.7.1, §6.7.2.1). -/
theorem elabSpecs_storSu_ok {n : Nat} {k : String} (hk : (k == "_Thread_local") = false) {u : Bool}
    {tag : Option String} {members : List Ast.StructDecl} {s s' : Elab.St} {info : SpecInfo}
    {pre : List Ast.Spec} (hp : SuPre pre)
    (h : elabSpecs (n + 1) (.storage k :: (pre ++ [.su u tag members])) s = .ok (info, s')) :
    ∃ t s2, elabStruct n u tag members s = .ok (t, s2) := by
  rcases hp with rfl | hp
  rotate_left
  · rw [elabSpecs] at h
    rcases h2 : elabStruct n u tag members s with _ | ⟨t, s2⟩
    · have hk' : k ≠ "_Thread_local" := by simpa using hk
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [hk', StateT.bind, bind, Except.bind, pure, StateT.pure, Except.pure, h2] at h
    · exact ⟨t, s2, rfl⟩
  rw [List.nil_append] at h
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [List.forIn_cons] at h
  simp only [bind, StateT.bind, Except.bind] at h
  simp only [hk, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_none, Bool.false_and, Bool.or_false, pure, StateT.pure, Except.pure] at h
  simp only [List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨a, s1, h1, -⟩ := stbind_ok hv
    obtain ⟨t, s2, h2, -⟩ := stbind_ok h1
    exact ⟨t, s2, h2⟩

/-- A storage-class specifier other than `_Thread_local` and the
definition of a structure or union type give the type the definition
gives, with the storage-class specifier (§6.7.1, §6.7.2.3p6). -/
theorem elabSpecs_storSu {n : Nat} {k : String} (hk : (k == "_Thread_local") = false) {u : Bool}
    {tag : Option String} {members : List Ast.StructDecl}
    {s s' s2 : Elab.St} {info : SpecInfo} {kd : CompositeKind} {c : String}
    (hs : elabStruct n u tag members s = .ok (.composite kd c, s2))
    {pre : List Ast.Spec} (hp : SuPre pre)
    (h : elabSpecs (n + 1) (.storage k :: (pre ++ [.su u tag members])) s = .ok (info, s')) :
    s' = s2 ∧ info = { ty := { ty := .composite kd c, const := (preQual pre).const, volatile := (preQual pre).volatile }, storage := some k } := by
  rcases hp with rfl | hp
  rotate_left
  · rw [elabSpecs] at h
    have hk' : k ≠ "_Thread_local" := by simpa using hk
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [hk', StateT.bind, bind, Except.bind, pure, StateT.pure, Except.pure, hs, PrimCount.total] at h <;>
      exact ⟨h.2.symm, h.1.symm⟩
  rw [List.nil_append] at h
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [List.forIn_cons] at h
  simp only [bind, StateT.bind, Except.bind] at h
  simp only [hk, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_none, Bool.false_and, Bool.or_false, pure, StateT.pure, Except.pure] at h
  simp only [List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  simp only [StateT.bind, hs, pure, StateT.pure, Except.pure, bind, Except.bind] at h
  simp [StateT.pure, pure, Except.pure, PrimCount.total] at h
  exact ⟨h.2.symm, h.1.symm⟩

/-! ## A declaration with `static` in a block -/

/-- The name of an object with static storage duration of a block has a
`.` (`dotted`), as no object of a function has. -/
theorem dotted_statName (x : String) (n : Nat) : dotted (statName x n) = true := by
  simp [dotted, statName]

theorem isGlobalName_statName (s : Elab.St) (x : String) (n : Nat) :
    s.isGlobalName (statName x n) = true := by
  simp [Elab.St.isGlobalName, dotted_statName]

theorem newStat_ok {x : String} {s s' : Elab.St} {c : Ident} (h : newStat x s = .ok (c, s')) :
    c = statName x s.tagCount ∧ s' = { s with tagCount := s.tagCount + 1 } ∧
      s.objs.any (·.name == c) = false ∧ s.funSigs.any (·.name == c) = false := by
  unfold newStat at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.pure, set, MonadStateOf.set, StateT.set] at h
  split at h
  · exact absurd h err_bind_ok
  · rename_i hc
    simp only [StateT.bind, Except.bind, bind, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    exact ⟨rfl, rfl, hc.1, hc.2⟩

/-- The state in which the elaborator elaborates the initializer of an
object with static storage duration that a block declares with the
identifier `x` (§6.2.1p7): the object, tentatively defined, is the last
of the program, and in scope. -/
def statMid (s : Elab.St) (x : String) (t : CType) (c : Qual) (ib : Option String) : Elab.St :=
  { s with
    tagCount := s.tagCount + 1
    objs := s.objs.push (gobj (statName x s.tagCount) ⟨t, c.const, c.volatile⟩ none true s.unit
      (s.links.any fun l => l.2.1 == statName x s.tagCount && l.2.2))
    ids := bindIds s.ids x (.var (statName x s.tagCount) ⟨t, c.const, c.volatile⟩ true)
    inlBad := ib }

/-- What the alignment specifiers of a declaration that ask for the
alignment `a` do to the object `n` of the unit (`setAl`, §6.7.5p6). -/
def alignAs (n : Ident) (a : Nat) : E Unit := modify fun s =>
  { s with objs := s.objs.map fun o =>
      if (o.name == n && o.unit == s.unit) = true then { o with align := max o.align a } else o }

theorem alignAs_ok {n : Ident} {a : Nat} {s s' : Elab.St} {u : Unit} (h : alignAs n a s = .ok (u, s')) :
    s' = setAl n a s := by
  simp only [alignAs, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

set_option maxHeartbeats 800000 in
/-- A declaration of an object of the fragment in a block with `static`
(§6.2.4p3), whose specifiers give the type of the declaration without it
(`hsp`): no core statement; the object of the program that `newStat`
names, with the items of its constant initializer (`staticInit`,
§6.7.9p4), if any, in which its identifier is in scope (§6.2.1p7), with the
alignment `a` that the alignment specifiers ask for (§6.7.5p6). -/
theorem elabDecl_blockStat {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs specs' : List Ast.Spec}
    {ds : List Ast.InitDeclarator} {x : String} {t : CType} {c : Qual} {init : Option Ast.Init}
    {s0 s s' : Elab.St} {out : List Stmt} {a : Nat} {al : Bool}
    (hia : SizeOk sz s)
    (hd : ldecl sz st td (.decl specs' ds) = some (x, t, c, init))
    (hsp : ∀ info s1, elabSpecs fuel specs s0 = .ok (info, s1) → s1 = s ∧
      ∀ ps t0 c0, lbaseP st td specs' ps = some (t0, c0) →
        info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := some "static",
                 align := a, alignas := al })
    (ht : TagsOk st s) (htd : TdOk td s.ids)
    (hl : 2 ≤ s0.ids.length) (hft : isFunc t = false)
    (h : elabDecl (.decl specs ds) s0 = .ok (out, s')) :
    out = [] ∧ s.objs.any (·.name == statName x s.tagCount) = false ∧
      s.funSigs.any (·.name == statName x s.tagCount) = false ∧
    ∃ ib s2, s' = setAl (statName x s.tagCount) a s2 ∧ match init with
    | none => s2 = statMid s x t c ib
    | some i => ∃ i0 items ty' s9 T2 s10, unbraceAt t i0 = i ∧
        staticInit { ty := t, const := c.const, volatile := c.volatile } i0 (statMid s x t c ib) = .ok ((items, ty'), s9) ∧
        declareObj x (statName x s.tagCount) { ty := ty', const := c.const, volatile := c.volatile } (some items) false s9 =
          .ok (T2, s10) ∧
        s2 = { s10 with ids := bindIds s10.ids x (.var (statName x s.tagCount) T2 true) } := by
  obtain ⟨specs0, dr, i0, he0, hi, hdr⟩ := ldecl_some hd
  obtain ⟨ps0, t0, c0, hb, hD⟩ := ldeclr_elab hdr
  simp only [Ast.Decl.decl.injEq] at he0
  obtain ⟨rfl, rfl⟩ := he0
  obtain ⟨info, s1, h1, h⟩ := elabDecl_run hl (List.cons_ne_nil _ _) h
  obtain ⟨rfl, hinfo⟩ := hsp info s1 h1
  obtain rfl := hinfo ps0 t0 c0 hb
  rw [if_neg (by cases al <;> simp [show ¬("static" = "auto") by decide])] at h
  unfold elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    Bool.not_true, beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st', s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := hD s1 hia ht htd _ _ _ h5
  cases al
  case' true =>
    simp only [hft, Bool.false_eq_true, ↓reduceIte, Bool.or_self,
      show (some "static" == some "typedef") = false by decide,
      show (some "static" == some "register") = false by decide] at h4
    obtain ⟨u0, s50, h50, h4⟩ := stbind_ok h4
    cases checkAlignas_st h50
  all_goals
  simp only [hft, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, Bool.or_self,
    show ¬("static" = "typedef") by decide, show ¬("static" = "extern") by decide] at h4
  obtain ⟨u, s6, h6, h4⟩ := stbind_ok h4
  cases checkFree_ok h6
  obtain ⟨cn, s7, h7, h4⟩ := stbind_ok h4
  obtain ⟨rfl, rfl, hno, hnf⟩ := newStat_ok h7
  obtain ⟨T, s8, h8, h4⟩ := stbind_ok h4
  have hfi : ({ s5 with tagCount := s5.tagCount + 1 } : Elab.St).funIdx (statName x s5.tagCount) = none := by
    simp only [Elab.St.funIdx, Array.findIdx?_eq_none_iff]
    intro g hg
    have := (Array.any_eq_false.1 hnf)
    obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.1 hg
    simp [this i hi']
  have hoi : ({ s5 with tagCount := s5.tagCount + 1 } : Elab.St).objIdx (statName x s5.tagCount) = none := by
    simp only [Elab.St.objIdx, Array.findIdx?_eq_none_iff]
    intro g hg
    have := (Array.any_eq_false.1 hno)
    obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.1 hg
    simp [this i hi']
  obtain ⟨rfl, rfl⟩ := declareObj_new hfi hoi h8
  obtain ⟨u2, s11, h11, h4⟩ := stbind_ok h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
  obtain ⟨-, hs11⟩ := h11
  have hB : s11 = statMid s5 x t c s5.inlBad := by
    rw [← hs11]
    rcases hids : s5.ids with _ | ⟨f, fs⟩ <;> simp only [bindIds, statMid, hids] <;> rfl
  subst hB
  subst hi
  clear hd h1 h3 h5 h6 h7 h8 hsp hdr hb hD hinfo
  -- what an inline definition may not have (§6.7.4p3)
  have hib : ∃ ib, (match i0 with
      | some i => StateT.bind (staticInit { ty := t, const := c.const, volatile := c.volatile } i) fun r =>
          StateT.bind (declareObj x (statName x s5.tagCount) { ty := r.2, const := c.const, volatile := c.volatile } (some r.1) false)
            fun T => StateT.bind (bindId x (.var (statName x s5.tagCount) T true)) fun _ =>
              StateT.bind (alignAs (statName x s5.tagCount) a) fun _ => StateT.pure (ForInStep.yield [])
      | none => if isIncompleteArray t = true then
            StateT.bind (err s!"the object '{x}' has the incomplete type {t} (C17 6.7p7)" : E Unit) fun _ =>
              StateT.bind (alignAs (statName x s5.tagCount) a) fun _ => StateT.pure (ForInStep.yield [])
          else StateT.bind (alignAs (statName x s5.tagCount) a) fun _ => StateT.pure (ForInStep.yield []) :
        E (ForInStep (List Stmt))) (statMid s5 x t c ib) = .ok (st', s4) := by
    split at h4
    · obtain ⟨u3, s12, h12, h4⟩ := stbind_ok h4
      simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq] at h12
      obtain ⟨-, rfl⟩ := h12
      exact ⟨_, h4⟩
    · exact ⟨_, h4⟩
  clear h4
  obtain ⟨ib, h4⟩ := hib
  cases i0 with
  | none =>
    simp only at h4
    split at h4
    · exact absurd h4 err_bind_ok
    obtain ⟨u3, s12, h12, h4⟩ := stbind_ok h4
    obtain rfl := alignAs_ok h12
    simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    simp only [pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hno, hnf, ib, _, rfl, rfl⟩
  | some i1 =>
    simp only at h4
    obtain ⟨⟨items, ty'⟩, s9, h9, h4⟩ := stbind_ok h4
    obtain ⟨T2, s13, h13, h4⟩ := stbind_ok h4
    obtain ⟨u4, s14, h14, h4⟩ := stbind_ok h4
    simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h14
    obtain ⟨-, rfl⟩ := h14
    obtain ⟨u3, s12, h12, h4⟩ := stbind_ok h4
    obtain rfl := alignAs_ok h12
    simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    simp only [pure] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, hno, hnf, ib, _, ?_, i1, items, ty', s9, T2, s13, rfl, h9, h13, rfl⟩
    rcases hids : s13.ids with _ | ⟨f, fs⟩ <;> simp only [bindIds, setAl]

/-- The agreement of scopes after a declaration of an object with static
storage duration in a block: its identifier denotes the object of the
program at `p`, as its core name does (§6.2.1p4, §6.2.4p3). -/
theorem PAgrees.bindStat {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} {s : Elab.St}
    (h : PAgrees dm σ s ctx env) {x : String} {t : CType} {c : Qual} {core : Ident} {p : Pointer}
    (hg : s.isGlobalName core = true) (hp : ctx.globals.lookup core = some p) :
    PAgrees dm (σ.bind x (.obj t c p))
      { s with ids := bindIds s.ids x (.var core ⟨t, c.const, c.volatile⟩ true) } ctx env := by
  have hb : (σ.bind x (.obj t c p)).ids = fun y => if y = x then some (.obj t c p) else σ.ids y := rfl
  refine ⟨h.dm, h.guard, fun y t' c' p' hy => ?_, fun y v hy => ?_, h.tenv, h.ctenv, h.dev, h.pos,
    h.bits, h.bitsOk, h.bitsIn, h.flex, h.quals, h.ret, fun y t' c' p' hy => ?_, ?_, h.stag, h.lay,
    fun y g r ps v hy => ?_, h.cnt, h.comps, h.impl, h.complete, h.qdef,
    h.tdef.bind h.scope x _ _ (fun _ _ e => by cases e), h.sigs, h.envg, h.stat, h.fst, h.file⟩
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte, Option.some.injEq, PDen.obj.injEq] at hy ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact ⟨core, _, _, rfl, rfl, rfl, rfl, by rw [h.envg core hg, hp]; rfl⟩
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.obj y t' c' p' hy
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.enum y v hy
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte]
      exact ⟨core, _, _, rfl, .inr hg⟩
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.taken y t' c' p' hy
  · cases hs : s.ids with
    | nil => exact absurd hs h.scope
    | cons f fs => simp [bindIds]
  · simp only [findSome_bindIds h.scope]
    rw [hb] at hy
    by_cases hyx : y = x
    · simp [hyx] at hy
    · simp only [hyx, ↓reduceIte] at hy ⊢
      exact h.fn y g r ps v hy

/-- An identifier declared twice denotes what it is declared last. -/
theorem PEnv.bind_bind (σ : PEnv) (x : String) (a b : PDen) : (σ.bind x a).bind x b = σ.bind x b := by
  simp only [PEnv.bind]
  congr 1
  funext y
  split <;> rfl

section
variable {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- The names of the objects of the program stay those of its objects
when one with a name that has a `.` is added. -/
theorem isGlobalName_push {s s' : Elab.St} {g : GlobalObj} (ho : s'.objs = s.objs.push g)
    (hf : s'.funSigs = s.funSigs) (hg : dotted g.name = true) (c : Ident) :
    s'.isGlobalName c = s.isGlobalName c := by
  simp only [Elab.St.isGlobalName, ho, hf, Array.any_push]
  by_cases e : g.name = c
  · subst e; simp [hg]
  · rw [show (g.name == c) = false by simpa using e, Bool.or_false]

/-- The types of the objects of file scope stay when one with a name that has
a `.` is added. -/
theorem fileTy_push {s s' : Elab.St} {g : GlobalObj} (ho : s'.objs = s.objs.push g)
    (hu : s'.unit = s.unit) (hg : dotted g.name = true) : fileTy s' = fileTy s := by
  funext c
  unfold fileTy
  split
  · rfl
  · rename_i hc
    have : (g.name == c) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hc hg
    rw [ho, hu, Array.find?_push, this]
    simp

/-- An alignment changes no type. -/
theorem fileTy_setAl (x : Ident) (a : Nat) (s : Elab.St) : fileTy (setAl x a s) = fileTy s := by
  funext c
  unfold fileTy
  split
  · rfl
  · simp only [setAl, Array.find?_map, Option.map_map]
    rw [show ((fun o : GlobalObj => o.name == c && o.unit == s.unit) ∘ fun o =>
        if (o.name == x && o.unit == s.unit) = true then { o with align := max o.align a } else o) =
        fun o => o.name == c && o.unit == s.unit from funext fun o => by
      simp only [Function.comp]; split <;> rfl]
    congr 1
    funext o
    simp only [Function.comp]; split <;> rfl

theorem TyAg.nextStat {s s' : Elab.St} (h : TyAg σ s) (h1 : s'.tenv = s.tenv) (h2 : s'.flex = s.flex)
    (h3 : s'.memberQuals = s.memberQuals) (h4 : s'.dm = s.dm) (h5 : s'.tagCount = s.tagCount + 1)
    (h6 : s'.composites = s.composites) (h7 : s'.bitFields = s.bitFields) : TyAg σ.nextStat s' :=
  ⟨h1.trans h.tenv, h.pos, h7.trans h.bits, h.bitsOk, h.bitsIn, h.flex.congr h2 rfl rfl rfl,
    fun k tag f => by rw [h3]; exact h.quals k tag f, by rw [h4]; exact h.lay,
    by rw [h5, h.cnt]; rfl, by rw [h4, h6]; exact h.comps, by rw [h6]; exact h.impl,
    by rw [h4]; exact h.complete, h.qdef⟩

/-- The scopes agree where the elaborator elaborates the initializer of
an object with static storage duration of a block (`statMid`). -/
theorem PAgrees.statMid {s : Elab.St} (h : PAgrees dm σ s ctx env) {x : String} {t : CType}
    {c : Qual} {ib : Option String} {p : Pointer}
    (hp : ctx.globals.lookup (statName x σ.ntag) = some p) :
    PAgrees dm (σ.nextStat.bind x (.obj t c p)) (Front.Sem.statMid s x t c ib) ctx env := by
  have hgl := fun c' => isGlobalName_push (s := s) (s' := Front.Sem.statMid s x t c ib)
    (g := gobj (statName x s.tagCount) ⟨t, c.const, c.volatile⟩ none true s.unit
      (s.links.any fun l => l.2.1 == statName x s.tagCount && l.2.2)) rfl rfl (dotted_statName _ _) c'
  have h1 : PAgrees dm σ.nextStat { Front.Sem.statMid s x t c ib with ids := s.ids } ctx env :=
    h.retype rfl rfl rfl rfl (TExt.refl _) h.ctenv rfl rfl rfl rfl rfl hgl h.stag
      (h.tyAg.nextStat rfl rfl rfl rfl rfl rfl rfl)
      (hft := fileTy_push (s := s) rfl rfl (dotted_statName _ _))
  have h2 := h1.bindStat (x := x) (t := t) (c := c) (core := statName x s.tagCount) (p := p)
    (isGlobalName_statName _ _ _) (by rw [h.cnt]; exact hp)
  exact h2

end

/-- The constant initializer of a block's object keeps what the
elaboration of an expression keeps (`staticInit_state`). -/
theorem PKeeps.refs {s s1 : Elab.St} {refs : List Ident} (k : PKeeps s s1) :
    PKeeps s { s1 with refs := refs } :=
  ⟨k.ids, k.dm, k.blocks, k.guard, k.tenv, k.flex, k.memberQuals, k.swk, k.ret, k.used, k.glob,
    k.tags, k.prog⟩

section
variable {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- The type of an object that its initializer completes is its declared
type if that is complete (§6.7.9p22). -/
theorem ldim_complete {ec : String → Option Int} {E : TypeEnv} {B : LBits} {t : CType}
    {i : Option Ast.Init} (h : isIncompleteArray t = false) : ldim dm ec E B t i = t := by
  cases i with
  | none => rfl
  | some i =>
    cases t with
    | array e n =>
      cases n with
      | zero => simp [isIncompleteArray] at h
      | succ n => rfl
    | _ => rfl

/-- What `lstatTy` reads, and what the elaborator makes of the
specifiers: the types agree after them, and the elaborator has the type
they give, with `static`. -/
theorem statSpecs_ok (hs : PSane dm) {d d' : Ast.Decl} {σ2 : PEnv} {s s' : Elab.St}
    {out : List Stmt} {r : String × CType × Qual × Option Ast.Init}
    (h2 : lstatTy dm σ d = some (σ2, d')) (h3 : ldecl (lsizeT dm σ2) σ2.stags σ2.tds d' = some r)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s) (hl2 : 2 ≤ s.ids.length)
    (hct : TExt σ2.tags ctx.tenv) (heq : elabDecl d s = .ok (out, s')) :
    ∃ specs specs' ds S al, d = .decl (.storage "static" :: specs) ds ∧ d' = .decl specs' ds ∧
      (∀ info s1, elabSpecs fuel (.storage "static" :: specs) s = .ok (info, s1) → s1 = S ∧
        ∀ ps t0 c0, lbaseP σ2.stags σ2.tds specs' ps = some (t0, c0) →
          info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := some "static",
                   align := lstatAl dm σ d, alignas := al }) ∧
      HereAg σ2 S ∧ IKeeps σ σ2 s S ∧ S.ids = s.ids ∧ S.blocks = s.blocks ∧ S.used = s.used ∧
      (∀ c, S.isGlobalName c = s.isGlobalName c) ∧ S.switches = s.switches ∧ S.objs = s.objs ∧
      ∀ env', PAgrees dm σ s ctx env' → PAgrees dm σ2 S ctx env' := by
  obtain ⟨specsA, ds, al, specs, rfl, hal, hcase⟩ := lstatTy_some h2
  -- the elaborator's specifiers are those without the alignment specifiers
  have hAl : ∀ {info s1}, elabSpecs fuel (.storage "static" :: specsA) s = .ok (info, s1) →
      ∃ info', elabSpecs fuel (.storage "static" :: specs) s = .ok (info', s1) ∧
        info = { info' with align := lstatAl dm σ (.decl (.storage "static" :: specsA) ds),
                            alignas := al.isSome } := by
    intro info s1 h1
    have := elabSpecs_lalign (sizeOk_lsizeT hs.sane ha.sz) ha.stag ha.tdef ha.dm ha.tenv
      (lalign_static hal) h1
    simpa only [lstatAl, hal, Option.bind_some] using this
  rcases hcase with ⟨rfl, rfl⟩ | ⟨pre, u, o, members, hpre, rfl, hdb, rfl⟩
  · refine ⟨specsA, specs, ds, s, al.isSome, rfl, rfl, fun info s1 h1 => ?_, hh, (PKeeps.refl _).ikeeps ha.tyAg,
      rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun _ h => h⟩
    obtain ⟨x, t, c, i⟩ := r
    obtain ⟨ps, ⟨t0, c0⟩, hb⟩ := ldecl_lbaseP h3
    obtain ⟨info', h1', rfl⟩ := hAl h1
    obtain ⟨rfl, rfl⟩ := elabSpecs_stor (by decide) hb ha.stag ha.tdef h1'
    refine ⟨rfl, fun ps' t0' c0' hb' => ?_⟩
    obtain ⟨-, e⟩ := elabSpecs_stor (k := "static") (by decide) hb' ha.stag ha.tdef h1'
    rw [e]
  · obtain ⟨x, t, c, i⟩ := r
    obtain ⟨specs0, dr, i0, he0, -, -⟩ := ldecl_some h3
    simp only [Ast.Decl.decl.injEq] at he0
    obtain ⟨-, rfl⟩ := he0
    obtain ⟨infoA, s1, h1A⟩ := elabDecl_specs heq
    obtain ⟨info, h1, -⟩ := hAl h1A
    rw [show fuel = 99998 + 1 + 1 from rfl] at h1
    obtain ⟨t', S, hS⟩ := elabSpecs_storSu_ok (by decide) hpre h1
    obtain ⟨c1, rfl, hst1, hx1, hh1, k1, hi1, hb1, hu1, hg1, hsw1, hob1, hA⟩ :=
      elabStruct_block hs ha hh hl2 hdb hct hS
    refine ⟨_, _, _, S, al.isSome, rfl, rfl, fun infoB s2 h2B => ?_, hh1, k1, hi1, hb1, hu1, hg1, hsw1, hob1, hA⟩
    obtain ⟨info', h2', rfl⟩ := hAl h2B
    rw [show fuel = 99998 + 1 + 1 from rfl] at h2'
    obtain ⟨rfl, rfl⟩ := elabSpecs_storSu (by decide) hS hpre h2'
    exact ⟨rfl, fun _ t0 c0 hb => by
      simp only [lbaseP, lbase_suRefP hpre hst1, restrictFn_comp, Bool.false_eq_true, ↓reduceIte] at hb; cases hb; rfl⟩

theorem set_push {α : Type} (a : Array α) (x y : α) : (a.push x).set! a.size y = a.push y := by
  apply Array.ext'
  simp [Array.set!_eq_setIfInBounds]

/-- The state of the elaborator after the declaration of an object with
static storage duration in a block (`elabDecl_blockStat`): what the
declaration keeps, the agreement of scopes, and the object it declares,
which is what the surface semantics gives (`lstatObj`). -/
theorem statDecl_state (hs : PSane dm) (hc : ctx.dm = dm) {σ2 : PEnv} {S s2 : Elab.St} {x : String}
    {t T : CType} {c : Qual} {i : Option Ast.Init} {p : Pointer} {ib : Option String}
    (ha : PAgrees dm σ2 S ctx env) (hT : ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i = T)
    (hsp : σ2.stats (statName x σ2.ntag) = some p) (hot : objTy σ2.tags T = true)
    (hio : ∀ i', i = some i' → linitSOk dm (σ2.nextStat.bind x (.obj t c p)) T i' = true ∧
      lstaticOk σ2.tags T i' = true)
    (hno : S.objs.any (·.name == statName x S.tagCount) = false)
    (hnf : S.funSigs.any (·.name == statName x S.tagCount) = false)
    (hs2 : match i with
      | none => s2 = statMid S x t c ib
      | some i => ∃ i0 items ty' s9 T2 s10, unbraceAt t i0 = i ∧
          staticInit { ty := t, const := c.const, volatile := c.volatile } i0 (statMid S x t c ib) = .ok ((items, ty'), s9) ∧
          declareObj x (statName x S.tagCount) { ty := ty', const := c.const, volatile := c.volatile } (some items) false s9 =
            .ok (T2, s10) ∧
          s2 = { s10 with ids := bindIds s10.ids x (.var (statName x S.tagCount) T2 true) }) :
    IKeeps σ2 (σ2.nextStat.bind x (.obj T c p)) S s2 ∧
      (∀ env', PAgrees dm σ2 S ctx env' → PAgrees dm (σ2.nextStat.bind x (.obj T c p)) s2 ctx env') ∧
      s2.tags = S.tags ∧ s2.blocks = S.blocks ∧ s2.ids.length = S.ids.length ∧
      ∀ nm, ∃ g, s2.objs = S.objs.push g ∧ StatAt dm ctx S.unit (lstatObj dm nm σ2 x t c i 0) g := by
  have hcn : S.tagCount = σ2.ntag := ha.cnt
  have hpg : ctx.globals.lookup (statName x σ2.ntag) = some p := ha.stat _ _ hsp
  obtain ⟨f, fs, hids⟩ : ∃ f fs, S.ids = f :: fs := by
    cases hi : S.ids with
    | nil => exact absurd hi ha.scope
    | cons f fs => exact ⟨f, fs, rfl⟩
  have hgl := fun c' => isGlobalName_push (s := S) (s' := statMid S x t c ib)
    (g := gobj (statName x S.tagCount) ⟨t, c.const, c.volatile⟩ none true S.unit
      (S.links.any fun l => l.2.1 == statName x S.tagCount && l.2.2)) rfl rfl (dotted_statName _ _) c'
  have hM := fun env' (h : PAgrees dm σ2 S ctx env') =>
    h.statMid (x := x) (t := t) (c := c) (ib := ib) hpg
  have haM := hM env ha
  have kM : IKeeps σ2 (σ2.nextStat.bind x (.obj t c p)) S (statMid S x t c ib) :=
    ⟨by simp [statMid, bindIds, hids], by simp [statMid, bindIds, hids], rfl, rfl, rfl, rfl,
      fun _ h => h, fun c' h => (hgl c').trans h, rfl, rfl, by
        have := funext hgl
        simp only [progOf']
        rw [show (statMid S x t c ib).isGlobalName = S.isGlobalName from this,
          fileTy_push (s := S) (s' := statMid S x t c ib) rfl rfl (dotted_statName _ _)]; rfl,
      haM.tyAg, TExt.refl _, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩⟩
  cases i with
  | none =>
    simp only at hs2
    subst hs2
    obtain rfl : t = T := hT
    refine ⟨kM, hM, rfl, rfl, kM.len, fun nm => ⟨_, rfl, ?_⟩⟩
    exact ⟨by rw [hcn]; rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | some i =>
    obtain ⟨i0, items, ty', s9, T2, s10, rfl, h9, h10, rfl⟩ := hs2
    obtain ⟨hio1, hst⟩ := hio _ rfl
    have hTd : ldim dm (σ2.nextStat.bind x (.obj t c p)).ecs σ2.tags σ2.bits t
        (some (unbraceAt t i0)) = T := by
      rw [PEnv.bind_obj_ecs]; exact hT
    obtain ⟨rfl, s1, refs, k, rfl⟩ := staticInit_state hs hc haM hTd hot hio1 hst h9
    have k9 := k.refs (refs := refs)
    generalize hs9 : ({ s1 with refs := refs } : Elab.St) = s9 at *
    clear hs9
    have hobj : s9.objs = (statMid S x t c ib).objs := k9.objs
    have hun : s9.unit = S.unit := k9.unit
    have hfi : s9.funIdx (statName x S.tagCount) = none := by
      simp only [Elab.St.funIdx, Array.findIdx?_eq_none_iff,
        show s9.funSigs = S.funSigs from congrArg (·.2.1) k9.prog]
      intro g hg
      have := (Array.any_eq_false.1 hnf)
      obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.1 hg
      simp [this i hi']
    have hoi : s9.objIdx (statName x S.tagCount) = some S.objs.size := by
      simp only [Elab.St.objIdx, hobj, hun, statMid, Array.findIdx?_push]
      rw [Array.findIdx?_eq_none_iff.2]
      · simp [gobj]
      · intro g hg
        have := (Array.any_eq_false.1 hno)
        obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.1 hg
        simp [this i hi']
    obtain ⟨-, hT2, rfl⟩ := declareObj_gen hfi hoi (o := gobj (statName x S.tagCount) ⟨t, c.const, c.volatile⟩ none
      true S.unit (S.links.any fun l => l.2.1 == statName x S.tagCount && l.2.2))
      (by rw [hobj]; simp [statMid]) (by subst hT; have h := compositeTy_sized (ldim_cases (dm := dm) (σ2.ecsIn x) σ2.tags σ2.bits t (some (unbraceAt t i0))); exact h) h10
    have hT2' : T2 = ⟨ty', c.const, c.volatile⟩ := by
      rw [hT2]
      show (if isIncompleteArray t = true then _ else _) = _
      split
      · rfl
      rename_i hin
      rw [← hT, ldim_complete (by simpa using hin)]
      rfl
    clear hT2
    subst hT2'
    have hset : ∀ g, s9.objs.set! S.objs.size g = S.objs.push g := fun g => by
      rw [hobj]; exact set_push _ _ _
    simp only [hset]
    have hgl10 : ∀ g : GlobalObj, g.name = statName x S.tagCount → ∀ c',
        ({ s9 with objs := S.objs.push g } : Elab.St).isGlobalName c' = s9.isGlobalName c' := by
      intro g hg c'
      simp only [Elab.St.isGlobalName]
      rw [show s9.objs = S.objs.push _ from hobj, Array.any_push, Array.any_push, hg]
      rfl
    have hft9 : ∀ g : GlobalObj, dotted g.name = true →
        fileTy { s9 with objs := S.objs.push g } = fileTy s9 := fun g hg =>
      (fileTy_push (s := { s9 with objs := S.objs }) (s' := { s9 with objs := S.objs.push g }) rfl rfl hg).trans
        (fileTy_push (s := { s9 with objs := S.objs }) hobj rfl (dotted_statName x S.tagCount)).symm
    have hA : ∀ env', PAgrees dm σ2 S ctx env' → PAgrees dm (σ2.nextStat.bind x (.obj ty' c p))
        { s9 with
          objs := S.objs.push { gobj (statName x S.tagCount) ⟨t, c.const, c.volatile⟩ none true S.unit
              (S.links.any fun l => l.2.1 == statName x S.tagCount && l.2.2) with
            ty := ⟨ty', c.const, c.volatile⟩, init := (some items).or none, tentative := true || false }
          ids := bindIds s9.ids x (.var (statName x S.tagCount) ⟨ty', c.const, c.volatile⟩ true) } ctx env' := by
      intro env' h'
      have h2 := ((hM env' h').keep k9).same (s' := { s9 with
          objs := S.objs.push { gobj (statName x S.tagCount) ⟨t, c.const, c.volatile⟩ none true S.unit
              (S.links.any fun l => l.2.1 == statName x S.tagCount && l.2.2) with
            ty := ⟨ty', c.const, c.volatile⟩, init := (some items).or none, tentative := true || false } })
        rfl rfl rfl rfl rfl rfl rfl rfl (hgl10 _ rfl) rfl rfl rfl rfl
        (hft := hft9 _ (dotted_statName x S.tagCount))
      have h3 := h2.bindStat (x := x) (t := ty') (c := c) (core := statName x S.tagCount) (p := p)
        (isGlobalName_statName _ _ _) (by rw [hcn]; exact hpg)
      rwa [PEnv.bind_bind] at h3
    have ha3 := hA env ha
    have hi9 : s9.ids = bindIds S.ids x (.var (statName x S.tagCount) ⟨t, c.const, c.volatile⟩ true) := k9.ids
    refine ⟨(kM.trans (k9.ikeeps haM.tyAg)).trans ⟨by simp [bindIds, hi9, hids], by simp [bindIds, hi9, hids],
        rfl, rfl, rfl, rfl, fun _ h => h, fun c' h => (hgl10 _ rfl c').trans h, rfl, rfl, by
        have := funext (hgl10 { gobj (statName x S.tagCount) ⟨t, c.const, c.volatile⟩ none true S.unit
              (S.links.any fun l => l.2.1 == statName x S.tagCount && l.2.2) with
            ty := ⟨ty', c.const, c.volatile⟩, init := (some items).or none, tentative := true || false } rfl)
        simp only [progOf']
        refine Prod.ext this (congrArg (fun g : Ident → Option QType => (s9.funSigs, s9.funs, s9.funUnits,
          s9.links, s9.unit, s9.multi, s9.tagNext, g)) ?_)
        exact hft9 _ (dotted_statName x S.tagCount),
        ha3.tyAg, TExt.refl _, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩⟩,
      hA, k9.tags, k9.blocks, by simp [bindIds, hi9, hids], fun nm => ⟨_, rfl, ?_⟩⟩
    refine ⟨by rw [hcn]; rfl, ?_, rfl, rfl, rfl, .inr ⟨t, _, i0, _, _, _, env, items, rfl, rfl, rfl,
      ?_, h9, ?_⟩⟩
    · simp only [lstatObj, hT]
    · simp only [lstatObj]
      rw [PEnv.bind_obj_ecs]; rfl
    · simp only [lstatObj, hsp, Option.getD_some]
      exact haM

/-- What `statDecl_state` says holds after the object gets the alignment `a`
that its declaration asks for (§6.7.5p6). -/
theorem statDecl_al {σ2 σ3 : PEnv} {S s2 : Elab.St} {n : Ident} {a : Nat}
    (hk : IKeeps σ2 σ3 S s2)
    (hA : ∀ env', PAgrees dm σ2 S ctx env' → PAgrees dm σ3 s2 ctx env')
    (ha : PAgrees dm σ2 S ctx env) :
    IKeeps σ2 σ3 S (setAl n a s2) ∧
      ∀ env', PAgrees dm σ2 S ctx env' → PAgrees dm σ3 (setAl n a s2) ctx env' := by
  have h1 : ∀ env', PAgrees dm σ2 S ctx env' → PAgrees dm σ3 (setAl n a s2) ctx env' := fun env' h =>
    (hA env' h).same rfl rfl rfl rfl rfl rfl rfl rfl (setAl_isGlobalName n a s2) rfl rfl rfl rfl
      (hft := fileTy_setAl n a s2)
  refine ⟨⟨hk.ids, hk.len, hk.dm, hk.guard, hk.swk, hk.ret, hk.used,
    fun c h => (setAl_isGlobalName n a s2 c).trans (hk.glob c h), hk.tags, hk.tlen, ?_, (h1 env ha).tyAg,
    hk.ext, hk.undot⟩, h1⟩
  rw [← hk.prog]
  simp only [progOf', show (setAl n a s2).isGlobalName = s2.isGlobalName from
    funext (setAl_isGlobalName n a s2), fileTy_setAl]
  rfl

/-- The object that a block declares, with the alignment `a` that its
declaration asks for. -/
theorem statAt_al {S s2 : Elab.St} {g : GlobalObj} {a : Nat} {n : Ident} {nm : String → Option String}
    {σ2 : PEnv} {x : String} {t : CType} {c : Qual} {i : Option Ast.Init}
    (ho : s2.objs = S.objs.push g) (hu : s2.unit = S.unit) (hn : n = statName x σ2.ntag)
    (hno : S.objs.any (·.name == n) = false)
    (hg : StatAt dm ctx S.unit (lstatObj dm nm σ2 x t c i 0) g) :
    (setAl n a s2).objs = S.objs.push { g with align := a } ∧
      StatAt dm ctx S.unit (lstatObj dm nm σ2 x t c i a) { g with align := a } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  refine ⟨?_, h1, h2, h3, rfl, h5, h6⟩
  have hgn : (g.name == n && g.unit == s2.unit) = true := by
    rw [h1, h3, hu, hn]; simp [lstatObj]
  have hga : max g.align a = a := by rw [h4]; simp [lstatObj]
  simp only [setAl, ho, Array.map_push, hgn, ↓reduceIte, hga]
  congr 1
  conv => rhs; rw [← Array.map_id S.objs]
  apply Array.map_congr_left
  intro o hm
  have := Array.any_eq_false.1 hno
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hm
  simp [this j hj]

/-- `statDecl_state` for a declaration whose alignment specifiers ask for the
alignment `a` (§6.7.5p6). -/
theorem statDecl_stateA (hs : PSane dm) (hc : ctx.dm = dm) {σ2 : PEnv} {S s2 : Elab.St} {x : String}
    {t T : CType} {c : Qual} {i : Option Ast.Init} {p : Pointer} {ib : Option String} {a : Nat}
    (ha : PAgrees dm σ2 S ctx env) (hT : ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i = T)
    (hsp : σ2.stats (statName x σ2.ntag) = some p) (hot : objTy σ2.tags T = true)
    (hio : ∀ i', i = some i' → linitSOk dm (σ2.nextStat.bind x (.obj t c p)) T i' = true ∧
      lstaticOk σ2.tags T i' = true)
    (hno : S.objs.any (·.name == statName x S.tagCount) = false)
    (hnf : S.funSigs.any (·.name == statName x S.tagCount) = false)
    (hs2 : match i with
      | none => s2 = statMid S x t c ib
      | some i => ∃ i0 items ty' s9 T2 s10, unbraceAt t i0 = i ∧
          staticInit { ty := t, const := c.const, volatile := c.volatile } i0 (statMid S x t c ib) = .ok ((items, ty'), s9) ∧
          declareObj x (statName x S.tagCount) { ty := ty', const := c.const, volatile := c.volatile } (some items) false s9 =
            .ok (T2, s10) ∧
          s2 = { s10 with ids := bindIds s10.ids x (.var (statName x S.tagCount) T2 true) }) :
    IKeeps σ2 (σ2.nextStat.bind x (.obj T c p)) S (setAl (statName x S.tagCount) a s2) ∧
      (∀ env', PAgrees dm σ2 S ctx env' →
        PAgrees dm (σ2.nextStat.bind x (.obj T c p)) (setAl (statName x S.tagCount) a s2) ctx env') ∧
      (setAl (statName x S.tagCount) a s2).tags = S.tags ∧
      (setAl (statName x S.tagCount) a s2).blocks = S.blocks ∧
      (setAl (statName x S.tagCount) a s2).ids.length = S.ids.length ∧
      ∀ nm, ∃ g, (setAl (statName x S.tagCount) a s2).objs = S.objs.push g ∧
        StatAt dm ctx S.unit (lstatObj dm nm σ2 x t c i a) g := by
  obtain ⟨k2, hA2, ht2, hbl2, hle2, hg2⟩ := statDecl_state (ib := ib) hs hc ha hT hsp hot hio hno hnf hs2
  obtain ⟨k3, hA3⟩ := statDecl_al (n := statName x S.tagCount) (a := a) k2 hA2 ha
  refine ⟨k3, hA3, ht2, hbl2, hle2, fun nm => ?_⟩
  obtain ⟨g, hg, hga⟩ := hg2 nm
  exact ⟨_, statAt_al hg (congrArg (·.2.2.2.2.2.1) k2.prog) (by rw [ha.cnt]) hno hga⟩

/-- A declaration of an object with static storage duration in a block
(§6.2.4p3), then the block items `rest`, which the elaborator elaborates
with `q`: the elaborator declares the object that the surface semantics
gives (`lstatObj`), and binds the identifier to it. -/
theorem itemsC_stat (hs : PSane dm) (hc : ctx.dm = dm) {l : Nat} {d : Ast.Decl} {σ1 : PEnv}
    {rest : List Ast.BlockItem} {s s2 s3 : Elab.St} {out cr : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))}
    (hst : lstatItem dm σ d = some σ1)
    (hok : litemsOk dm σ (.decl l d :: rest) = true)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l d :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl d s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l d :: rest) s (out ++ cr) s3 B bs := by
  obtain ⟨σ2, x, t, c, i, p, h1, hsp, hdo, hio, rfl⟩ := lstatItem_some hst
  obtain ⟨d', h2, h3⟩ := lstatDecl_some h1
  have hST : (tagsI dm σ (.decl l d :: rest)).Sim (tagsI dm (σ2.nextStat.bind x
      (.obj (ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i) c p)) rest) :=
    tagsI_sim (scopeD_stat_sim hst) rest
  rw [hST.tags] at htx
  obtain ⟨specs, specs', ds, S, alf, rfl, rfl, hspec, hh2, k1, hi1, hb1, hu1, hg1, hsw1, hob1, hA⟩ :=
    statSpecs_ok hs h2 h3 ha hh hl2 ((tagsI_ext (σ2.nextStat.bind x _) rest).trans htx) heq
  generalize hT : ldim dm (σ2.ecsIn x) σ2.tags σ2.bits t i = T at *
  have hnl : ldecl (lsizeT dm σ) σ.stags σ.tds (.decl (.storage "static" :: specs) ds) = none :=
    ldecl_storage _ _ _ _ _ _
  have hltd : ltdefDecl dm σ (.decl (.storage "static" :: specs) ds) = none := by
    simp [ltdefDecl, ltdef]
  have hti : ltagItem dm σ (.decl (.storage "static" :: specs) ds) = none := ltagItem_storage ..
  have hle : lenumDecl dm σ (.decl (.storage "static" :: specs) ds) = none := rfl
  have hok' : litemsOk dm (σ2.nextStat.bind x (.obj T c p)) rest = true := by
    have h0 := hok
    simp only [litemsOk] at h0
    simpa [hnl, hti, hle, hltd, hst] using h0
  have hot : objTy σ2.tags T = true := by
    simp only [ldeclOk, Bool.and_eq_true] at hdo; exact hdo.1.2
  have hbT : blockTys dm σ (.decl l (.decl (.storage "static" :: specs) ds) :: rest) =
      blockTys dm (σ2.nextStat.bind x (.obj T c p)) rest := by
    simp only [blockTys, hnl, hti, hle, hltd, h1, hT]
    exact blockTys_sim (σ2.nextStat.bind_sim x T c default p) rest
  have ha2 := hA env ha
  have hft : isFunc t = false := by
    by_cases hin : isIncompleteArray t = true
    · cases t <;> simp_all [isIncompleteArray, isFunc]
    · rw [ldim_complete (by simpa using hin)] at hT
      rw [hT]; exact objTy_isFunc hot
  obtain ⟨rfl, hno, hnf, ib, s2, rfl, hs2⟩ := elabDecl_blockStat (sizeOk_lsizeT hs.sane ha2.sz) h3 hspec ha2.stag ha2.tdef
    hl2 hft heq
  obtain ⟨k2, hA2, ht2, hbl2, hle2, hg2⟩ := statDecl_stateA (ib := ib) hs hc ha2 hT hsp hot
    hio hno hnf (by cases i <;> exact hs2)
  generalize setAl _ _ s2 = s2' at *
  clear hs2
  clear s2
  rename Elab.St => s2
  have htx' : TExt (tagsI dm (σ2.nextStat.bind x (.obj T c p)) rest).tags ctx.tenv := htx
  obtain ⟨k3, hw3, D, hb3, hD, hn, hfr, hu, hag⟩ :=
    hq _ env _ cr s3 B hok' (hA2 env ha2) (hh2.congr ht2 rfl rfl) htx'
      (by rw [hbl2, hb1]; exact hB) (by rw [hle2, hi1]; exact hl2) heq2
  have k3' := k3.congr (τ1 := σ2.nextStat) (τ2 := tagsI dm σ (.decl l (.decl (.storage "static" :: specs) ds) :: rest))
    rfl rfl hST.tags hST.cq hST.ntag hST.bits hST.flex
  have k2' : IKeeps σ2 σ2.nextStat S s2 := k2.congr rfl rfl rfl rfl rfl rfl rfl
  have k12 := k1.trans k2'
  refine ⟨k12.trans k3', fun nm => ?_, D, hb3, by rw [hbT]; exact hD, hn,
    fun c' hc' => ?_, hu, fun env' ps ha' hpe => ?_⟩
  · obtain ⟨g, hgo, hga⟩ := hg2 nm
    obtain ⟨gs, e3, r3⟩ := hw3 (nmBind nm x (some (statName x σ2.ntag)))
    have hu2 : s2.unit = S.unit := congrArg (·.2.2.2.2.2.1) k2.prog
    have hu1' : S.unit = s.unit := congrArg (·.2.2.2.2.2.1) k1.prog
    refine ⟨g :: gs, by rw [e3, hgo, hob1]; simp, ?_⟩
    have e : statsI dm σ nm (.decl l (.decl (.storage "static" :: specs) ds) :: rest) =
        lstatObj dm nm σ2 x t c i (lstatAl dm σ (.decl (.storage "static" :: specs) ds)) :: statsI dm (σ2.nextStat.bind x (.obj T c p))
          (nmBind nm x (some (statName x σ2.ntag))) rest := by
      simp only [statsI, hnl, hti, hle, hltd, h1, hT, hsp, Option.getD_some]
    show StatsR dm ctx s.unit (statsI dm σ nm _) _
    rw [e]
    rw [hu2, hu1'] at r3
    rw [hu1'] at hga
    exact ⟨hga, r3⟩
  · obtain ⟨a, b⟩ := hfr c' hc'
    refine ⟨fun h => a (k12.used _ h), ?_⟩
    cases hg : s.isGlobalName c'
    · rfl
    · rw [k12.glob _ hg] at b; cases b
  · simp only [List.nil_append]
    exact agreeL_items_stat hst ((hag env' ps (hA2 env' (hA env' ha')) hpe).retop k12.topK)

end

end safecc.Front.Sem
