-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabFunDef

/-!
# The elaborator on declarations of functions

A declaration of a function of the fragment that is not a definition
(`lprotoDecl`, §6.7.6.3) declares the function with the type its
declarator gives (`elabDeclarator_proto`); at file scope, the elaborator
records the linkage of the identifier (§6.2.2p5) and a declaration of
the function, and binds the identifier to it (`elabDecl_proto`). A
declaration of a function that has an earlier declaration of the same
type is a declaration of the same function (`linkName_old`,
`declareFun_old`, §6.2.2p5, §6.2.7p2).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

/-! ## The declarator -/

theorem lprotoParam_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {p : Ast.Param}
    {t : CType} (h : lprotoParam st td p = some t) :
    ∃ specs ptrs d t0 c0, p = .mk specs (.mk ptrs d) ∧
      lbaseP st td specs ptrs = some (t0, c0) ∧ ptrs.all (·.all (· == "const")) = true ∧
      (((d = .none ∨ ∃ x, d = .ident x) ∧ ladjust (ptrDecl (t0, c0) ptrs) = some t) ∨
        ∃ d' sz, d = .array d' [] sz ∧ (d' = .none ∨ ∃ x, d' = .ident x) ∧
          scalarTy (ptrDecl (t0, c0) ptrs).1 = true ∧ protoSize sz = true ∧
          t = .pointer { const := (ptrDecl (t0, c0) ptrs).2 } (ptrDecl (t0, c0) ptrs).1) := by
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
    (hd : d = .none ∨ ∃ x, d = .ident x) (hq : ptrs.all (·.all (· == "const")) = true) :
    stripCount (.mk ptrs d) = .mk ptrs d := by
  rcases hd with rfl | ⟨x, rfl⟩
  · unfold stripCount
    simp only [bareDecl]
    split
    · rename_i q rest _ heq
      have hq' : q.all (· == "const") = true :=
        List.all_eq_true.1 hq q (List.mem_reverse.1 (by rw [heq]; exact List.mem_cons_self ..))
      have hf : q.filter (fun k => (Ast.countedBy? k).isNone) = q := by
        rw [List.filter_eq_self]
        intro a ha
        have : a = "const" := by simpa using List.all_eq_true.1 hq' a ha
        subst this; decide
      rw [hf, ← heq, List.reverse_reverse]
    · rfl
  · exact stripCount_const hq

/-- The declarator of a parameter of the fragment, named or not, with
pointer declarators whose qualifiers are `const` (§6.7.6.1). -/
theorem elabDeclarator_bare {n : Nat} {base : QType} {ptrs : List (List String)}
    {d : Ast.DirectDecl} {s s' : Elab.St} {di : DeclInfo} (hd : d = .none ∨ ∃ x, d = .ident x)
    (hq : ptrs.all (·.all (· == "const")) = true)
    (h : elabDeclarator n base (.mk ptrs d) s = .ok (di, s')) :
    s' = s ∧ di.ty = ptrs.foldl ptrQ base := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ] at h
  · cases n with
    | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
    | succ n =>
      dsimp only at h
      rw [elabDirect.eq_def] at h
      rcases hd with rfl | ⟨x, rfl⟩ <;>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h <;>
        exact ⟨h.2.symm, by rw [← h.1]⟩
  · intro q hq' b s
    have hc : q.all (· == "const") = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := allConst_contains hc (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, allConst_countOf hc, Option.isSome_none]
    rfl

/-- The elaborator on the array declarator of a parameter of a function
declaration of the fragment, named or not, of elements of an integer or
pointer type, of a size that is none or an integer constant greater than
zero (§6.7.6.2): an array of them. -/
theorem elabDeclarator_parrP {n : Nat} {t0 : CType} {c0 : Bool} {ptrs : List (List String)}
    {d : Ast.DirectDecl} {sz : Option Ast.Expr} {s s' : Elab.St} {di : DeclInfo}
    (hd : d = .none ∨ ∃ x, d = .ident x)
    (hq : ptrs.all (·.all (· == "const")) = true) (hsz : protoSize sz = true)
    (h : elabDeclarator n { ty := t0, const := c0 } (.mk ptrs (.array d [] sz)) s =
      .ok (di, s')) :
    s' = s ∧ ∃ len : Nat, di.ty =
      { ty := .array (ptrDecl (t0, c0) ptrs).1 len, const := (ptrDecl (t0, c0) ptrs).2 } := by
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : q.all (· == "const") = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := allConst_contains hc (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, allConst_countOf hc, Option.isSome_none]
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
    exact ⟨h4.2.symm, len, by rw [← h4.1]⟩

/-- The elaborator on the parameter declarations of a function
declaration of the fragment (§6.7.6.3p7): the types of the parameters. -/
theorem elabParams_proto {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (hsh : TdShape td) :
    ∀ (ps : List Ast.Param) (L : List CType) (n : Nat) (s s' : Elab.St)
      (r : List (Option String × QType)),
    ps.mapM (lprotoParam st td) = some L → TagsOk st s → TdOk td s.ids → elabParams n ps s = .ok (r, s') →
    s' = s ∧ r.map (·.2) = L.map fun t => { ty := t }
  | [], L, n, s, s', r, hm, _, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    cases n with
    | zero => rw [elabParams] at h; exact absurd h err_ok
    | succ n =>
      simp only [elabParams, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.symm, by simp [← h.1]⟩
  | p :: ps, L, n, s, s', r, hm, ht, htd, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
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
      obtain ⟨rfl, len, hdi⟩ := elabDeclarator_parrP hd' hq hsz h2
      obtain ⟨r', s3, h3, h5⟩ := stbind_ok h4
      obtain ⟨rfl, hr'⟩ := elabParams_proto hsh ps L' n _ s3 r' hL' ht htd h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine ⟨rfl, ?_⟩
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
      obtain ⟨rfl, hdi⟩ := elabDeclarator_bare (by simp) hq h2
      obtain ⟨r', s3, h3, h5⟩ := stbind_ok h4
      obtain ⟨rfl, hr'⟩ := elabParams_proto hsh ps L' n _ s3 r' hL' ht htd h3
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      refine ⟨rfl, ?_⟩
      simp only [List.map_cons, hr', List.cons.injEq, and_true]
      rw [hdi, ptrQ_fold _ _ _ hq]
      exact ladjust_adjust hc (lbaseP_shape hsh hb)

theorem lprotoParam_baseTy {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (hsh : TdShape td) :
    ∀ {ps : List Ast.Param} {L : List CType}, ps.mapM (lprotoParam st td) = some L →
      (∀ t ∈ L, baseTy t = true) ∧ ∀ p ∈ ps, ∃ specs d, p = .mk specs d ∧ specs ≠ [] ∧
        ∃ ptrs, d.1 = ptrs ∧ ptrs.all (·.all (· == "const")) = true
  | [], L, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | p :: ps, L, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, hp, L', hL', rfl⟩ := h
    obtain ⟨ht, hs⟩ := lprotoParam_baseTy hsh hL'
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
    {td : String → Option (CType × Bool)} (hsh : TdShape td) {pps : List Ast.Param}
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
    {td : String → Option (CType × Bool)} (hsh : TdShape td) {pps : List Ast.Param}
    {tys : List CType} {n : Nat} {s s' : Elab.St}
    {r : List (Option String × QType)} (hps : lprotoParams st td pps = some tys) (ht : TagsOk st s)
    (htd : TdOk td s.ids)
    (h : inScope (elabParams n pps) s = .ok (r, s')) :
    s' = s ∧ ((r = [(none, { ty := .void })] ∧ tys = []) ∨
      r.map (·.2) = tys.map fun t => { ty := t }) := by
  unfold inScope at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, StateT.pure, Except.pure] at h
  obtain ⟨⟨r1, s1⟩, h1, h⟩ := bind_ok.1 h
  have ht' : TagsOk st { s with ids := [] :: s.ids, tags := [] :: s.tags } :=
    fun tg k c h' => ht tg k c h'
  have key : s1 = { s with ids := [] :: s.ids, tags := [] :: s.tags } ∧
      ((r1 = [(none, { ty := .void })] ∧ tys = []) ∨
        r1.map (·.2) = tys.map fun t => { ty := t }) := by
    unfold lprotoParams at hps
    split at hps
    · cases hps
    · cases hps
      obtain ⟨e1, e2⟩ := elabParams_void h1
      exact ⟨e1, .inl ⟨e2, rfl⟩⟩
    · obtain ⟨e1, e2⟩ := elabParams_proto hsh _ _ _ _ _ _ hps ht' htd.push h1
      exact ⟨e1, .inr e2⟩
  obtain ⟨rfl, hr⟩ := key
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, hr⟩

theorem lprotoDecl_some {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} {specs : List Ast.Spec}
    {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    (h : lprotoDecl st td specs d = some (x, ret, tys)) :
    ∃ ptrs pps t0, d = .mk ptrs (.func (.ident x) pps false) ∧ RetSpecs st td specs t0 ptrs ∧
      ptrs.all (·.isEmpty) = true ∧ lprotoParams st td pps = some tys ∧
      ret = (ptrDecl (t0, false) ptrs).1 := by
  unfold lprotoDecl at h
  split at h
  · rename_i ptrs x' pps
    rcases hb : lbaseP st td specs ptrs with _ | ⟨t0, _ | _⟩ <;> rw [hb] at h <;> dsimp only at h
    · split at h
      · rename_i hp
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
        obtain ⟨⟨hv, rfl⟩, -⟩ := hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨[], pps, .void, rfl, .inr ⟨hv, rfl, rfl⟩, rfl, hps, rfl⟩
      · cases h
    · split at h
      · rename_i hp
        simp only [Bool.and_eq_true] at hp
        obtain ⟨ps, hps, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨ptrs, pps, t0, rfl, .inl ⟨hb, hp.1.2⟩, hp.1.1, hps, rfl⟩
      · cases h
    · cases h
  · cases h

/-- The elaborator on the declarator of a function declaration of the
fragment (§6.7.6.3): the identifier and the function type with a
prototype, with no `__counted_by`. -/
theorem elabDeclarator_proto {st : String → Option (CompositeKind × String)}
    {specs : List Ast.Spec} {ptrs : List (List String)} {x : String} {pps : List Ast.Param}
    {t0 : CType} {tys : List CType} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Bool)} (hsh : TdShape td)
    (hb : RetSpecs st td specs t0 ptrs) (hpt : ptrs.all (·.isEmpty) = true)
    (hps : lprotoParams st td pps = some tys) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabDeclarator n { ty := t0, const := false } (.mk ptrs (.func (.ident x) pps false)) s =
      .ok (di, s')) :
    s' = s ∧ di.name = some x ∧
      di.ty = { ty := .function (ptrDecl (t0, false) ptrs).1 tys false } ∧ di.counts = [] := by
  have hq := allEmpty_const hpt
  obtain ⟨hid, hne, hnc, hbase⟩ := lprotoParams_props hsh hps
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : q.all (· == "const") = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := allConst_contains hc (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, allConst_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hbt : (baseTy (ptrDecl (t0, false) ptrs).1 || (ptrDecl (t0, false) ptrs).1 == .void) = true := by
    rcases hb with ⟨hb, hr⟩ | ⟨-, rfl, rfl⟩
    · rcases lbaseP_shape hsh hb with h | ⟨e, n, h⟩
      · simp [h]
      · rw [h] at hr; cases hr
    · simp [ptrDecl]
  have hf : isFunc (ptrDecl (t0, false) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, false) ptrs).1 <;> simp [baseTy, isFunc]
  simp only [hf, hid, hne, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
  generalize (ptrDecl (t0, false) ptrs).1 = r at h hbt ⊢
  cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true,
    reduceCtorEq, beq_iff_eq] at hbt <;> dsimp only at h <;>
  · rcases h1 : inScope (elabParams n pps) s with _ | ⟨r, s1⟩
    · simp only [bind, StateT.bind, h1, Except.bind] at h; cases h
    obtain ⟨rfl, hr⟩ := inScope_proto hsh hps ht htd h1
    simp only [bind, StateT.bind, h1, Except.bind] at h
    have hv : ((r.map (·.2)).any fun t => t.ty == CType.void) = false ∨
        (r = [(none, { ty := .void })] ∧ tys = []) := by
      rcases hr with h' | h'
      · exact .inr h'
      · refine .inl ?_
        rw [h', List.any_eq_false]
        intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        have := hbase t ht
        revert this; cases t <;> simp [baseTy]
    cases n with
    | zero =>
      unfold inScope at h1
      simp [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, elabParams, err, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h1
    | succ n =>
    split at h
    · have hp0 : tys = [] := by
        rcases hr with ⟨-, h'⟩ | h'
        · exact h'
        · rcases tys with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at h'
          have := hbase a (by simp)
          simp_all [baseTy]
      subst hp0
      simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, elabDirect,
        Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        paramCounts_none hnc, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rename_i hn'
      have hr' : r.map (·.2) = tys.map fun t => { ty := t } := by
        rcases hr with ⟨rfl, -⟩ | h'
        · exact (hn' rfl).elim
        · exact h'
      have hv' : (r.any fun x => x.snd.ty == CType.void) = false := by
        rcases hv with hv | ⟨rfl, -⟩
        · rw [List.any_map] at hv; exact hv
        · exact (hn' rfl).elim
      have hty : r.map (·.2.ty) = tys := by
        have := congrArg (List.map (·.ty)) hr'
        simpa [Function.comp_def] using this
      simp only [hv', Bool.false_eq_true, ↓reduceIte, elabDirect,
        Parse.isJustName, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure,
        paramCounts_none hnc, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by simp [hty], rfl⟩

/-- The elaborator on the declarator of a pointer to a function, `T (*x)(
params )` (§6.7.6.1, §6.7.6.3): the identifier and the pointer to the
function type with a prototype. -/
theorem elabDeclarator_fnPtr {st : String → Option (CompositeKind × String)}
    {specs : List Ast.Spec} {ptrs : List (List String)} {x : String} {pps : List Ast.Param}
    {t0 : CType} {tys : List CType} {n : Nat} {s s' : Elab.St} {di : DeclInfo}
    {td : String → Option (CType × Bool)} (hsh : TdShape td)
    (hb : RetSpecs st td specs t0 ptrs) (hpt : ptrs.all (·.isEmpty) = true)
    (hps : lprotoParams st td pps = some tys) (ht : TagsOk st s) (htd : TdOk td s.ids)
    (h : elabDeclarator n { ty := t0, const := false } (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false)) s =
      .ok (di, s')) :
    s' = s ∧ di.name = some x ∧
      di.ty = { ty := .pointer {} (.function (ptrDecl (t0, false) ptrs).1 tys false) } := by
  have hq := allEmpty_const hpt
  obtain ⟨hid, hne, hnc, hbase⟩ := lprotoParams_props hsh hps
  cases n with
  | zero => rw [elabDeclarator] at h; exact absurd h err_ok
  | succ n =>
  rw [elabDeclarator] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [forIn_yield _ _ ptrQ (fun q hq' b s => by
    have hc : q.all (· == "const") = true := List.all_eq_true.1 hq q hq'
    have ha : q.contains "_Atomic" = false := allConst_contains hc (by decide)
    simp only [ha, Bool.false_eq_true, ↓reduceIte, allConst_countOf hc, Option.isSome_none]
    rfl)] at h
  rw [ptrQ_fold _ _ _ hq] at h
  cases n with
  | zero => dsimp only at h; rw [elabDirect.eq_def] at h; exact absurd h err_ok
  | succ n =>
  dsimp only at h
  rw [elabDirect.eq_def] at h
  dsimp only at h
  have hbt : (baseTy (ptrDecl (t0, false) ptrs).1 || (ptrDecl (t0, false) ptrs).1 == .void) = true := by
    rcases hb with ⟨hb, hr⟩ | ⟨-, rfl, rfl⟩
    · rcases lbaseP_shape hsh hb with h | ⟨e, n, h⟩
      · simp [h]
      · rw [h] at hr; cases hr
    · simp [ptrDecl]
  have hf : isFunc (ptrDecl (t0, false) ptrs).1 = false := by
    revert hbt; cases (ptrDecl (t0, false) ptrs).1 <;> simp [baseTy, isFunc]
  simp only [hf, hid, hne, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
  generalize (ptrDecl (t0, false) ptrs).1 = r at h hbt ⊢
  cases r <;> simp only [baseTy, Bool.false_or, beq_self_eq_true,
    reduceCtorEq, beq_iff_eq] at hbt <;> dsimp only at h <;>
  · rcases h1 : inScope (elabParams n pps) s with _ | ⟨r, s1⟩
    · simp only [bind, StateT.bind, h1, Except.bind] at h; cases h
    obtain ⟨rfl, hr⟩ := inScope_proto hsh hps ht htd h1
    simp only [bind, StateT.bind, h1, Except.bind] at h
    have hv : ((r.map (·.2)).any fun t => t.ty == CType.void) = false ∨
        (r = [(none, { ty := .void })] ∧ tys = []) := by
      rcases hr with h' | h'
      · exact .inr h'
      · refine .inl ?_
        rw [h', List.any_eq_false]
        intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        have := hbase t ht
        revert this; cases t <;> simp [baseTy]
    cases n with
    | zero =>
      unfold inScope at h1
      simp [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, elabParams, err, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h1
    | succ n =>
    split at h
    · have hp0 : tys = [] := by
        rcases hr with ⟨-, h'⟩ | h'
        · exact h'
        · rcases tys with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at h'
          have := hbase a (by simp)
          simp_all [baseTy]
      subst hp0
      simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind,
        Except.bind, Parse.isJustName] at h
      rw [elabDirect] at h
      split at h
      · cases h
      rename_i v h2
      obtain ⟨e1, e2⟩ := elabDeclarator_ptrs (by decide) h2
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e1, by rw [e2], by rw [e2]; simp [ptrQ]⟩
    · rename_i hn'
      have hr' : r.map (·.2) = tys.map fun t => { ty := t } := by
        rcases hr with ⟨rfl, -⟩ | h'
        · exact (hn' rfl).elim
        · exact h'
      have hv' : (r.any fun x => x.snd.ty == CType.void) = false := by
        rcases hv with hv | ⟨rfl, -⟩
        · rw [List.any_map] at hv; exact hv
        · exact (hn' rfl).elim
      have hty : r.map (·.2.ty) = tys := by
        have := congrArg (List.map (·.ty)) hr'
        simpa [Function.comp_def] using this
      simp only [hv', Bool.false_eq_true, ↓reduceIte, bind, StateT.bind, Except.bind,
        Parse.isJustName] at h
      rw [elabDirect] at h
      split at h
      · cases h
      rename_i v h2
      obtain ⟨e1, e2⟩ := elabDeclarator_ptrs (by decide) h2
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e1, by rw [e2], by rw [e2]; simp [ptrQ, hty]⟩

/-! ## The declaration -/

/-- The elaborator on a parameter declaration of a pointer to a
function, `T (*x)(params)`, of the fragment (`lparam`, §6.7.6.1,
§6.7.6.3p8): the identifier and the pointer to the function type
(`adjustParam` keeps a pointer), and the state kept. -/
theorem fnPtrElab_ok : FnPtrElab := by
  intro st td specs ptrs x pps r tys rest n s s' res hsh ht htd hl h
  obtain ⟨ptrs', pps', t0, he, hb, hpt, hps, rfl⟩ := lprotoDecl_some hl
  simp only [Ast.Declarator.mk.injEq, Ast.DirectDecl.func.injEq, and_true] at he
  obtain ⟨rfl, -, rfl⟩ := he
  rw [elabParams] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := elabSpecs_ret hb ht htd h1
  simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
  have hsq : stripArrayQuals (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false)) =
      (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false), []) := by
    simp [stripArrayQuals, stripDirectQuals]
  have hsc : stripCount (.mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false)) =
      .mk ptrs (.func (.paren (.mk [[]] (.ident x))) pps false) := by
    simp [stripCount, bareDecl]
  simp only [hsq, hsc, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Ast.countOf,
    List.findSome?_nil, Option.isSome_none, List.isEmpty_nil] at h
  obtain ⟨⟨di, s2⟩, h2, h⟩ := bind_ok.1 h
  obtain ⟨rfl, hn, hty⟩ := elabDeclarator_fnPtr hsh hb hpt hps ht htd h2
  obtain ⟨⟨r', s3⟩, h3, h⟩ := bind_ok.1 h
  obtain ⟨rfl, hn', hty'⟩ := elabDeclarator_fnPtr hsh hb hpt hps ht htd h3
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨r4, s4⟩, h4, h⟩ := bind_ok.1 h
  rw [h3] at h4
  simp only [Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  dsimp only at h
  split at h
  · cases h
  rename_i v hv
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨v.1, hv, by simp [hn', hty', adjustParam]⟩

/-- The elaborator on a declaration of a function of the fragment at file
scope that is not a definition (§6.7.6.3, §6.9): it records the linkage
of the identifier (`linkName`, §6.2.2p5) and the declaration of the
function (`declareFun`, as `hln` and `hdf` say), and binds the
identifier to the function (§6.2.1p4). -/
theorem elabDecl_proto {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Bool)} (hsh : TdShape td) {specs : List Ast.Spec}
    {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType} {s s' : Elab.St}
    {out : List Stmt} {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hd : lprotoDecl st td (lnoStatic specs) d = some (x, ret, tys)) (ht : TagsOk st s)
    (htd : TdOk td s.ids) (hone : s.ids.length ≤ 1)
    (hln : ∀ c s2, linkName x (lstg specs) true s = .ok (c, s2) → c = x ∧ s2 = { s with links := lk })
    (hdf : ∀ T s3, declareFun x x (.function ret tys false) false none true false false []
      { s with links := lk } = .ok (T, s3) →
      T = .function ret tys false ∧ s3 = { s with links := lk, funSigs := sigs })
    (h : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    s' = { s with links := lk, funSigs := sigs,
                  ids := bindIds s.ids x (.func x (.function ret tys false)) } := by
  obtain ⟨ptrs, pps, t0, rfl, hb, hpt, hps, rfl⟩ := lprotoDecl_some hd
  unfold elabDecl elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl, hstg⟩ := elabSpecs_retS hb ht htd h1
  generalize lstg specs = stg at hstg hln h
  have hf : decide (s1.ids.length ≤ 1) = true := by simpa using hone
  rcases hstg with rfl | rfl
  all_goals
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, bne_self_eq_false,
      reduceCtorEq, Bool.false_and, Bool.and_false, Bool.not_true,
      beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
    simp only [bind, StateT.bind, Except.bind] at h
    obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
    simp only [StateT.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨⟨st', s4⟩, h4, h⟩ := bind_ok.1 h3
    obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
    obtain ⟨rfl, hn, hty, hc⟩ := elabDeclarator_proto hsh hb hpt hps ht htd h5
    dsimp only at h4
    simp only [hn, hty, hc, isFunc, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq, String.reduceEq] at h4
    first
      | rw [show ((none : Option String) == some "extern") = false from rfl] at h4
      | rw [show ((some "static" : Option String) == some "extern") = false from rfl] at h4
    obtain ⟨u, s6, h6, h4⟩ := stbind_ok h4
    cases checkFree_ok h6
    obtain ⟨c, s7, h7, h4⟩ := stbind_ok h4
    obtain ⟨rfl, rfl⟩ := hln _ _ h7
    obtain ⟨T, s8, h8, h4⟩ := stbind_ok h4
    obtain ⟨rfl, rfl⟩ := hdf _ _ h8
    obtain ⟨u2, s9, h9, h4⟩ := stbind_ok h4
    simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h9
    obtain ⟨-, rfl⟩ := h9
    simp only [StateT.pure] at h4
    obtain ⟨rfl, rfl⟩ := h4
    simp only [pure] at h
    obtain ⟨-, rfl⟩ := h
    rcases s5.ids with _ | ⟨f, fs⟩ <;> rfl

/-! ## Linkage and declarations of functions -/

/-- The linkage of the identifier of a declaration of a function, when a
declaration of it is visible: that linkage, if the elaborator accepts
the declaration (§6.2.2p7), and the same core name (§6.2.2p3–p5). -/
theorem linkName_old {x : String} {s s' : Elab.St} {c : Ident} {T : CType} {stg : Option String}
    {b : Bool} (hl : s.links.lookup x = some (x, b))
    (hb : s.ids.findSome? (·.lookup x) = some (.func x T))
    (h : linkName x stg true s = .ok (c, s')) : c = x ∧ s' = s := by
  unfold linkName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, hl, hb] at h
  esimp h
  split at h
  · simp [StateT.bind, StateT.get, StateT.lift, bind, Except.bind, pure, Except.pure] at h
  · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- The declaration of a function with a prototype that is not a
definition (§6.7.6.3), without a function specifier, at file scope. -/
def protoSig (c : Ident) (ty : CType) (u : Nat) (internal : Bool) : FunSig :=
  { name := c, ty := ty, defined := false, unit := u, internal := internal, inlineOnly := false }

/-- The first declaration of a function in a translation unit, which is
not a definition (§6.7.6.3): a new declaration of the unit. -/
theorem declareFun_proto {x : String} {c : Ident} {ty : CType} {s s' : Elab.St} {t : CType}
    (hi : s.funIdx c = none) (ho : s.objIdx c = none)
    (h : declareFun x c ty false none true false false [] s = .ok (t, s')) :
    t = ty ∧ s' = { s with funSigs := s.funSigs.push (protoSig c ty s.unit
      (s.links.any fun l => l.2.1 == c && l.2.2)) } := by
  unfold declareFun at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, ho, hi] at h
  esimp h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- A declaration of a function `f` after another, or its definition
(`dfn`): the type `ty`, and whether the function is defined (§6.9.1). -/
def updSig (f : FunSig) (ty : CType) (dfn : Bool) : FunSig :=
  { f with ty := ty, defined := f.defined || dfn, inlineOnly := false }

/-- A declaration of a function, or its definition (`dfn`), after an
earlier declaration in the translation unit of the same type with a
prototype (§6.2.7p2, p3): the type stays, and the earlier declaration
records whether the function is defined. -/
theorem declareFun_old {x : String} {c : Ident} {ty : CType} {dfn : Bool} {s s' : Elab.St}
    {t : CType} {i : Nat} (ho : s.objIdx c = none) (hi : s.funIdx c = some i)
    (hty : s.funSigs[i]!.ty = ty) (hp : isNoProto ty = false)
    (h : declareFun x c ty dfn none true false false [] s = .ok (t, s')) :
    t = ty ∧ s' = { s with funSigs := s.funSigs.set! i (updSig s.funSigs[i]! ty dfn) } := by
  unfold declareFun at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, ho, hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  rcases iteS_ok' h with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h err_bind_ok
  rcases iteS_ok h with h | h
  · exact absurd h err_bind_ok
  esimp h
  obtain ⟨rfl, rfl⟩ := h
  simp only [hty, hp, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, rfl⟩

end safecc.Front.Sem
