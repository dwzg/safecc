-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabBStat

/-!
# The elaborator on declarations with `extern` in blocks

A declaration of an object with `extern` in a block (§6.2.2p4), which a
declaration at file scope before the function declares with the same type, gives
no core statement: the elaborator finds the object by its linkage
(`Elab.linkName`), also where an inner declaration hides it, and binds the
identifier to it, as the surface semantics does (`lextItem`, `itemsC_extern`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel}


/-! ## Declarations in a block with `extern` (§6.2.2p4) -/

/-- A declaration of an object with linkage in a block, whose core name is the
one it had (`linkName`), keeps the linkages. -/
theorem linkName_extB {x : String} {b : Bool} {s s' : Elab.St} {c : Ident}
    (hl : s.links.lookup x = some (x, b)) (h : linkName x (some "extern") false s = .ok (c, s')) :
    c = x ∧ s' = s := by
  unfold linkName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, hl] at h
  rcases iteS_ok h with h | h
  · exact absurd h err_bind_ok
  · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- Declaring an object again as what it is changes nothing (§6.2.7p3). -/
theorem declareObj_again {x : String} {c : Ident} {ty T : QType} {s s' : Elab.St} (hd : dotted c = false)
    (ho : fileTy s c = some ty) (hcm : compositeTy ty.ty ty.ty = ty.ty)
    (h : declareObj x c ty none false s = .ok (T, s')) : T = ty ∧ s' = s := by
  obtain ⟨i, hi, hlt, hty⟩ := (fileTy_objIdx hd).1 ho
  have hf : s.funIdx c = none := by
    cases hf : s.funIdx c with
    | none => rfl
    | some j =>
      unfold declareObj at h
      simp [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
        Except.pure, hf, err, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
  have hb : s.objs[i]! = s.objs[i] := getElem!_pos ..
  obtain ⟨-, rfl, rfl⟩ := declareObj_gen (o := s.objs[i]) hf hi hb (by rw [hty, hcm]; split <;> rfl) h
  have hT : (if isIncompleteArray s.objs[i].ty.ty then ty else s.objs[i].ty) = ty := by
    rw [hty]; split <;> rfl
  refine ⟨hT, ?_⟩
  rw [hT]
  rw [← hty]
  have h9 : s.objs.set! i s.objs[i] = s.objs := by
    rw [Array.set!_eq_setIfInBounds]
    ext j h1 h2
    · simp
    · rw [Array.getElem_setIfInBounds (by simpa using h1)]
      split
      · rename_i e; subst e; rfl
      · rfl
  simp only [Option.none_or, Bool.or_false]
  exact congrArg (fun o => { s with objs := o }) h9

/-- `declareObj_again` for a declaration in a block (`declareInner`): the size of
an array that a declaration at file scope says is the size (§6.2.7p4). -/
theorem declareInner_again {x : String} {c : Ident} {ty T : QType} {s s' : Elab.St} (hd : dotted c = false)
    (ho : fileTy s c = some ty) (hcm : compositeTy ty.ty ty.ty = ty.ty)
    (h : declareInner x c ty s = .ok (T, s')) : T = ty ∧ s' = s := by
  obtain ⟨i, hi, hlt, hty⟩ := (fileTy_objIdx hd).1 ho
  have hb : s.objs[i]! = s.objs[i] := getElem!_pos ..
  unfold declareInner at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, hi, Option.map_some, hb] at h
  obtain ⟨ty, q1, q2⟩ := ty
  have hdo := declareObj_again hd ho hcm (T := T) (s' := s') (x := x)
  cases ty with
  | array e n =>
    cases n with
    | zero => exact hdo h
    | succ n =>
      have hin : isIncompleteArray s.objs[i].ty.ty = false := by rw [hty]; rfl
      simp only [Option.any_some, hin, Bool.not_false, ↓reduceIte] at h
      exact hdo h
  | _ => exact hdo h

set_option maxHeartbeats 800000 in
/-- A declaration of an object of the fragment in a block with `extern`
(§6.2.2p4), which a declaration at file scope before the function declares with
the same type: no core statement, and its identifier denotes the object of the
program. The state notes no more than that. -/
theorem elabDecl_blockExt {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {specs : List Ast.Spec} {ds : List Ast.InitDeclarator}
    {x : String} {t : CType} {c : Qual} {b : Bool} {s s' : Elab.St} {out : List Stmt}
    (hia : SizeOk sz s) (hd : ldecl sz st td (.decl specs ds) = some (x, t, c, none))
    (ht : TagsOk st s) (htd : TdOk td s.ids) (hl : 2 ≤ s.ids.length) (hft : isFunc t = false)
    (hin : isIncompleteArray t = false) (hlk : s.links.lookup x = some (x, b)) (hx : dotted x = false)
    (ho : fileTy s x = some { ty := t, const := c.const, volatile := c.volatile })
    (h : elabDecl (.decl (.storage "extern" :: specs) ds) s = .ok (out, s')) :
    out = [] ∧ ∃ th, s' = { s with
      ids := bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true),
      threads := th } := by
  obtain ⟨specs0, dr, i0, he0, hi, hdr⟩ := ldecl_some hd
  obtain ⟨ps0, t0, c0, hb, hD⟩ := ldeclr_elab hdr
  simp only [Ast.Decl.decl.injEq] at he0
  obtain ⟨rfl, rfl⟩ := he0
  obtain rfl : i0 = none := by cases i0 <;> simp_all
  unfold elabDecl elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := elabSpecs_stor (by decide) hb ht htd h1
  have hf : decide (s1.ids.length ≤ 1) = false := by simp; omega
  simp only [hf, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and,
    Bool.not_true, beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st', s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := hD s1 hia ht htd _ _ _ h5
  simp only [hft, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, Bool.or_self,
    Option.isSome_none, show ¬("extern" = "typedef") by decide] at h4
  obtain ⟨cn, s6, h6, h4⟩ := stbind_ok h4
  obtain ⟨rfl, rfl⟩ := linkName_extB hlk h6
  obtain ⟨u1, s7, h7, h4⟩ := stbind_ok h4
  cases checkFree_ok h7
  obtain ⟨u2, s8, h8, h4⟩ := stbind_ok h4
  have hth : ∃ th, s8 = { s6 with threads := th } := by
    simp only [StateT.get, StateT.bind, bind, Except.bind, pure, Except.pure] at h8
    rcases hlt : s6.threads.lookup cn with _ | tl <;> simp only [hlt] at h8
    · cases h8; exact ⟨_, rfl⟩
    · rcases iteS_ok h8 with h8 | h8
      · exact absurd h8 err_ok
      · cases h8; exact ⟨_, rfl⟩
  obtain ⟨th, rfl⟩ := hth
  obtain ⟨vis, s9, h9, h4⟩ := stbind_ok h4
  have e9 : s9 = { s6 with threads := th } := by
    simp only [lookupId, bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
      pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h9
    exact h9.2.symm
  subst e9
  obtain ⟨T, s10, h10, h4⟩ := stbind_ok h4
  obtain ⟨rfl, rfl⟩ := declareInner_again (s := { s6 with threads := th }) hx
    ho
    (by have h := compositeTy_sized (t := t) (T := t) (.inl rfl); rw [h]; split <;> rfl) h10
  simp only [hin, Bool.false_eq_true, ↓reduceIte] at h4
  obtain ⟨u3, s11, h11, h4⟩ := stbind_ok h4
  simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
  obtain ⟨-, hs11⟩ := h11
  have hB : s11 = { s6 with
      ids := bindIds s6.ids cn (.var cn { ty := t, const := c.const, volatile := c.volatile } true)
      threads := th } := by
    rw [← hs11]
    rcases hids : s6.ids with _ | ⟨f, fs⟩ <;> simp only [bindIds] <;> rfl
  subst hB
  obtain ⟨u4, s12, h12, h4⟩ := stbind_ok h4
  have e12 := alignAs_ok (n := cn) (a := 0) h12
  rw [setAl_zero] at e12
  subst e12
  simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, th, rfl⟩

section
variable {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env}

/-- An object of the fragment has a complete type (§6.7p7). -/
theorem ldeclOk_complete {x : String} {t : CType} (h : ldeclOk dm σ x t = true) :
    isFunc t = false ∧ isIncompleteArray t = false := by
  simp only [ldeclOk, Bool.and_eq_true] at h
  refine ⟨objTy_isFunc h.1.2, ?_⟩
  have h1 := h.1.2
  cases t with
  | array e n => cases n <;> simp_all [objTy, isIncompleteArray]
  | _ => rfl

/-- A declaration of an object with `extern` in a block (§6.2.2p4), then the block
items `rest`, which the elaborator elaborates with `q`: the elaborator binds the
identifier to the object of file scope that the surface semantics gives
(`PEnv.file`). -/
theorem itemsC_extern (hs : PSane dm) {l : Nat} {d : Ast.Decl} {σ1 : PEnv}
    {rest : List Ast.BlockItem} {s s2 s3 : Elab.St} {out cr : List Stmt}
    {B : List (Ident × CType)} {bs : List (List (Ident × CType))}
    (hst : lextItem dm σ d = some σ1)
    (hok : litemsOk dm σ (.decl l d :: rest) = true)
    (ha : PAgrees dm σ s ctx env) (hh : HereAg σ s)
    (htx : TExt (tagsI dm σ (.decl l d :: rest)).tags ctx.tenv)
    (hB : s.blocks = B :: bs) (hl2 : 2 ≤ s.ids.length)
    (heq : elabDecl d s = .ok (out, s2)) {q : E (List Stmt)}
    (hq : ItemsH dm ctx rest q bs) (heq2 : q s2 = .ok (cr, s3)) :
    ItemsC dm ctx σ (.decl l d :: rest) s (out ++ cr) s3 B bs := by
  obtain ⟨x, t, c, p, h1, hfl, hdo, hxd, rfl⟩ := lextItem_some hst
  have h1' := h1
  obtain ⟨specs, ds, rfl, h2⟩ := lextDecl_some h1
  have hok' : litemsOk dm (σ.bind x (.obj t c p)) rest = true := by
    have h0 := hok
    simp only [litemsOk] at h0
    simpa [ldecl_storage, ltagItem_storage, lenumDecl, ltdefDecl, ltdef, lstatItem_ext, hst] using h0
  have hS : (scopeD dm σ (.decl (.storage "extern" :: specs) ds)).Sim (σ.bind x (.obj t c p)) :=
    scopeD_extern_sim hst
  have hST : (tagsI dm σ (.decl l (.decl (.storage "extern" :: specs) ds) :: rest)).Sim
      (tagsI dm (σ.bind x (.obj t c p)) rest) := tagsI_sim hS rest
  rw [hST.tags] at htx
  have hbT : blockTys dm σ (.decl l (.decl (.storage "extern" :: specs) ds) :: rest) =
      blockTys dm (σ.bind x (.obj t c p)) rest := by
    simp only [blockTys, ldecl_storage, ltagItem_storage, lenumDecl, ltdefDecl, ltdef, lstatDecl, lstatTy,
      Option.map_none, h1']
    exact blockTys_sim (σ.bind_sim x t c default p) rest
  obtain ⟨⟨b, hlk⟩, hgl, hty, hp⟩ := ha.file x t c p hfl
  obtain ⟨hft, hin⟩ := ldeclOk_complete hdo
  obtain ⟨rfl, th, rfl⟩ := elabDecl_blockExt (sizeOk_lsizeT hs.sane ha.sz) h2 ha.stag ha.tdef hl2 hft hin
    hlk hxd (hty hxd) heq
  have hA : ∀ env', PAgrees dm σ s ctx env' → PAgrees dm (σ.bind x (.obj t c p))
      { s with
        ids := bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true)
        threads := th } ctx env' := fun env' h' =>
    (h'.bindStat (x := x) (t := t) (c := c) (core := x) hgl hp).same rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨g, gs, hg⟩ : ∃ g gs, s.ids = g :: gs := by
    cases e : s.ids with
    | nil => exact absurd e ha.scope
    | cons g gs => exact ⟨g, gs, rfl⟩
  have hI1 : (bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true)).drop 1 =
      s.ids.drop 1 := by simp [bindIds, hg]
  have hI2 : (bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true)).length =
      s.ids.length := by simp [bindIds, hg]
  have ha2 := hA env ha
  obtain ⟨k2, hw2, D, hb3, hD, hn, hfr, hu, hag⟩ :=
    hq _ env _ cr s3 B hok' ha2 (hh.congr rfl rfl rfl) htx hB (by simp only [hI2]; exact hl2) heq2
  have k1 : IKeeps σ (σ.bind x (.obj t c p)) s
      { s with
        ids := bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true)
        threads := th } :=
    ⟨hI1, hI2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, rfl, rfl, rfl, ha2.tyAg,
      TExt.refl _, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Iff.rfl⟩⟩
  refine ⟨?_, fun nm => ?_, D, hb3, by rw [hbT]; exact hD, hn, hfr, hu,
    fun env' ps ha' hpe => ?_⟩
  · exact (k1.trans k2).congr rfl rfl hST.tags hST.cq hST.ntag hST.bits hST.flex
  · simp only [statsI, ldecl_storage, ltagItem_storage, lenumDecl, ltdefDecl, ltdef, lstatDecl, lstatTy,
      Option.map_none, h1', hfl, Option.map_some, Option.getD_some]
    exact (hw2.after rfl rfl) (nmBind nm x (some x))
  · simp only [List.nil_append]
    exact agreeL_items_ext hst (hag env' ps (hA env' ha') hpe)

end

end safecc.Front.Sem
