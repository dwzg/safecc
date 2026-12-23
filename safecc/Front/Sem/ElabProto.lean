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

/-! ## The declaration -/

/-- The elaborator on a parameter declaration of a pointer to a
function, `T (*x)(params)`, of the fragment (`lparam`, §6.7.6.1,
§6.7.6.3p8): the identifier and the pointer to the function type
(`adjustParam` keeps a pointer), and the state kept. -/
theorem fnPtrElab_ok : FnPtrElab := by
  intro st td specs ptrs x pps r tys rest n s s' res hsh ht htd hl h
  obtain ⟨ptrs', pps', t0, c0, he, hb, hpt, hps, rfl⟩ := lprotoDecl_some hl
  simp only [Ast.Declarator.mk.injEq, Ast.DirectDecl.func.injEq, and_true] at he
  obtain ⟨rfl, -, rfl⟩ := he
  rw [elabParams] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, sg, rfl, hsg⟩ := elabSpecs_reg hb.lbaseP ht htd h1
  simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_self] at h
  replace h := regMatch hsg h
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

/-- The elaborator on the declarator of a declaration of a function of the
fragment (`ProtoAs`): the identifier and the function type, from the type
the specifiers name. -/
theorem ProtoAs.elab {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {d : Ast.Declarator}
    {x : String} {r : CType} {tys : List CType} (h : ProtoAs st td specs d x r tys) :
    ∃ ps t0 c0, Sem.lbaseP st td (lnoStatic specs) ps = some (t0, c0) ∧
      ∀ n s di s', TagsOk st s → TdOk td s.ids →
        elabDeclarator n { ty := t0, const := c0.const, volatile := c0.volatile } d s = .ok (di, s') →
        s' = s ∧ di.name = some x ∧ di.ty = { ty := .function r tys false } ∧ di.counts = [] := by
  rcases h with h | ⟨rfl, hb⟩ | h
  · obtain ⟨ptrs, pps, t0, c0, rfl, hb, hpt, hps, rfl⟩ := lprotoDecl_some h
    obtain ⟨ps, hb'⟩ := hb.lbaseP
    exact ⟨ps, t0, c0, hb', fun n s di s' ht htd h1 => elabDeclarator_proto htd.shape (hb.baseTy htd.shape) hpt hps ht htd h1⟩
  · refine ⟨[], _, _, hb, fun n s di s' _ _ h1 => ?_⟩
    obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect (ptrs := []) (sizeOk_lit s) rfl rfl h1
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨ptrs, q, qs, pps, pps', ft, rfl, hf, hqs, hps, rfl⟩ := lprotoFn_some h
    obtain ⟨ps, t0, c0, hb, hD, hbt⟩ := elabDeclarator_retFn (q := q) (qs := qs)
      (dd := .func (.ident x) pps false) hf
    refine ⟨ps, t0, c0, hb, fun n s di s' ht htd h1 => ?_⟩
    obtain ⟨n', h2⟩ := hD n s di s' ht htd h1
    exact elabDeclarator_proto htd.shape hbt hqs hps ht htd h2

/-- The elaborator on a declaration of a function of the fragment at file
scope that is not a definition (§6.7.6.3, §6.9): it records the linkage
of the identifier (`linkName`, §6.2.2p5) and the declaration of the
function (`declareFun`, as `hln` and `hdf` say), and binds the
identifier to the function (§6.2.1p4). -/
theorem elabDecl_proto {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} (hsh : TdShape td) {specs : List Ast.Spec}
    {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType} {s s' : Elab.St}
    {out : List Stmt} {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hd : ProtoAs st td specs d x ret tys) (ht : TagsOk st s)
    (htd : TdOk td s.ids) (hone : s.ids.length ≤ 1)
    (hln : ∀ c s2, linkName x (lstg specs) true s = .ok (c, s2) → c = x ∧ s2 = { s with links := lk })
    (hdf : ∀ T s3, declareFun x x (.function ret tys false) false none true false false []
      { s with links := lk } = .ok (T, s3) →
      T = .function ret tys false ∧ s3 = { s with links := lk, funSigs := sigs })
    (h : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    s' = { s with links := lk, funSigs := sigs,
                  ids := bindIds s.ids x (.func x (.function ret tys false)) } := by
  obtain ⟨ps0, t0, c0, hb0, hD⟩ := hd.elab
  unfold elabDecl elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl, hstg⟩ := elabSpecs_retS hb0 ht htd h1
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
    obtain ⟨rfl, hn, hty, hc⟩ := hD _ _ _ _ ht htd h5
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
