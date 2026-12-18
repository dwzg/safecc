-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabProto
import safecc.Front.Sem.ElabTag
import safecc.Front.Sem.ElabFun

/-!
# The elaborator on declarations of objects at file scope

What the elaborator does with a declaration of an object with static
storage duration at file scope (§6.9.2) of the fragment, without a
storage-class specifier or with `extern` (§6.7.1): it gives the
identifier its linkage (`linkName`, §6.2.2p4, p5), declares the object
(`declareObj`), the first time or again (§6.2.2p2), with the composite
type of its declarations (§6.2.7p3, p4), binds the identifier, and
elaborates its initializer, if any, in the scope of the identifier
(§6.2.1p7, `staticInit`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel}

/-- The linkage of the identifier of a declaration of an object at file
scope, without a storage-class specifier or with `extern`, that no
declaration before it declares: external, and its core name is the
identifier (§6.2.2p4, p5). -/
theorem linkName_newO {x : String} {s s' : Elab.St} {c : Ident} {stg : Option String}
    (hstg : stg = none ∨ stg = some "extern")
    (hl : s.links.lookup x = none) (hm : s.multi = false)
    (h : linkName x stg false s = .ok (c, s')) :
    c = x ∧ s' = { s with links := (x, x, false) :: s.links } := by
  unfold linkName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, hl] at h
  rcases hstg with rfl | rfl <;> esimp h <;> simp only [hm] at h <;>
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    cases s
    subst hm
    rfl

/-- The linkage of the identifier of a declaration of an object at file
scope, without a storage-class specifier or with `extern`, declared
before as an object with external linkage: the same, and the core name
of the object (§6.2.2p4, p5). -/
theorem linkName_oldO {x : String} {s s' : Elab.St} {c : Ident} {q : QType} {stg : Option String}
    (hstg : stg = none ∨ stg = some "extern")
    (hl : s.links.lookup x = some (x, false))
    (hb : s.ids.findSome? (·.lookup x) = some (.var x q true))
    (h : linkName x stg false s = .ok (c, s')) : c = x ∧ s' = s := by
  unfold linkName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, hl, hb] at h
  rcases hstg with rfl | rfl <;> esimp h <;> exact ⟨h.1.symm, h.2.symm⟩

/-- A declaration of an object declared before in the translation unit
(§6.2.2p2): its declarations have compatible types (§6.7p4), at most
one has an initializer (§6.9p5), and the object has the composite type
(§6.2.7p3), the initializer, and is tentatively defined if a
declaration is a tentative definition (§6.9.2p2). -/
theorem declareObj_gen {x : String} {c : Ident} {ty : QType} {ini : Option (List InitItem)}
    {tent : Bool} {s s' : Elab.St} {T : QType} {i : Nat} {o : GlobalObj} (hi : s.funIdx c = none)
    (ho : s.objIdx c = some i) (hoi : s.objs[i]! = o)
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
      refine ⟨by simpa using hd, rfl, by simp [Array.set!_eq_setIfInBounds]⟩

/-- The declaration specifiers `extern` and specifiers of the fragment
give the type of those, with the storage-class specifier `extern`, and
nothing else (§6.7.1, §6.7.2p2, §6.7.3). -/
theorem elabSpecs_extern {st : String → Option (CompositeKind × String)} {specs : List Ast.Spec}
    {ptrs : List (List String)} {t0 : CType} {c0 : Bool} {n : Nat} {s s' : Elab.St}
    {info : SpecInfo} (hb : lbaseP st specs ptrs = some (t0, c0))
    (hst : ∀ tg k c, st tg = some (k, c) →
      s.tags.findSome? (·.lookup tg) = some { isEnum := false, kind := k, core := c })
    (h : elabSpecs n (.storage "extern" :: specs) s = .ok (info, s')) :
    s' = s ∧ info = { ty := { ty := t0, const := c0 }, storage := some "extern" } := by
  cases n with
  | zero => rw [elabSpecs] at h; exact absurd h err_ok
  | succ n =>
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [List.forIn_cons] at h
  simp only [bind, StateT.bind, Except.bind] at h
  have e1 : ("extern" == "_Thread_local") = false := by decide
  simp only [e1, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_and, Bool.or_false,
    pure, StateT.pure, Except.pure] at h
  rcases lbaseP_cases hb with hb | ⟨-, hp, -, rfl⟩
  · rcases lbase_cases hb with ⟨ks, k, hp, hk, rfl⟩ | ⟨u, tag, k, core, hsu, htg, hk, rfl⟩
    · rw [forIn_yield _ _ specStep] at h
      · rw [specStep_fold specs _ _ _ hp] at h
        obtain ⟨ht, hz⟩ := primKind_type hk
        simp [ht, hz, pure, StateT.pure, Except.pure] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · intro x hx b s
        obtain ⟨k, rfl⟩ | rfl := primSpecs_mem hp hx <;> rfl
    · have ht := hst _ _ _ htg
      rw [suSpecs_loop (q := { ty := .composite k core }) (fun b => rfl) (fun b hb' => ?_) specs c0
        hsu _ rfl] at h
      · simp [pure, StateT.pure, Except.pure, PrimCount.total] at h
        exact ⟨h.2.symm, h.1.symm⟩
      · subst hk
        simp [hb', lookupTag, ht, get, getThe, MonadStateOf.get, StateT.get, bind,
          StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  · rw [forIn_yield _ _ specStep] at h
    · rw [specStep_fold specs _ _ _ hp] at h
      have ht : (({} : PrimCount).add "void").type = .ok .void := rfl
      have hz : (({} : PrimCount).add "void").total ≠ 0 := by decide
      simp [ht, hz, pure, StateT.pure, Except.pure] at h
      exact ⟨h.2.symm, h.1.symm⟩
    · intro x hx b s
      obtain ⟨k, rfl⟩ | rfl := primSpecs_mem hp hx <;> rfl

/-- A declaration of an object of the fragment at file scope, without a
storage-class specifier or with `extern` (§6.7.1), whose identifier gets
the linkage `hln` says (§6.2.2p4, p5): the object is declared, and the
identifier denotes it, with the type `declareObj` gives, the composite
of the types of its declarations (§6.2.7p4); with an initializer, the
object is in scope in it (§6.2.1p7), and the constant initializer
(`staticInit`, §6.7.9p4) defines it (§6.9.2p1). -/
theorem elabDecl_fileObj {ec : String → Option Int} {st : String → Option (CompositeKind × String)}
    {specs specs' : List Ast.Spec} {ds : List Ast.InitDeclarator}
    {x : String} {t : CType} {c : Bool} {init : Option Ast.Init} {s0 s s' : Elab.St}
    {out : List Stmt} {stg : Option String} {lk : List (String × Ident × Bool)}
    (hs : Sane dm) (hia : IceAgrees dm (PEnv.ofEcs ec) s)
    (hd : ldecl dm ec st (.decl specs' ds) = some (x, t, c, init))
    (hstg : stg = none ∨ stg = some "extern")
    (hsp : ∀ info s1, elabSpecs fuel specs s0 = .ok (info, s1) → s1 = s ∧
      ∀ ps t0 c0, lbaseP st specs' ps = some (t0, c0) →
        info = { ty := { ty := t0, const := c0 }, storage := stg })
    (hone0 : s0.ids.length ≤ 1) (hft : isFunc t = false)
    (hln : ∀ cn s1, linkName x stg false s = .ok (cn, s1) → cn = x ∧ s1 = { s with links := lk })
    (h : elabDecl (.decl specs ds) s0 = .ok (out, s')) :
    ∃ th, match init with
    | none => ∃ T s6, declareObj x x { ty := t, const := c } none (stg != some "extern")
          { s with links := lk, threads := th } = .ok (T, s6) ∧
        s' = { s6 with ids := bindIds s6.ids x (.var x T true) }
    | some i => ∃ T1 s6 i0 items ty' s9 T2 s10,
        declareObj x x { ty := t, const := c } none false
          { s with links := lk, threads := th } = .ok (T1, s6) ∧
        unbraceAt t i0 = i ∧
        staticInit { ty := t, const := c } i0 { s6 with ids := bindIds s6.ids x (.var x T1 true) } =
          .ok ((items, ty'), s9) ∧
        declareObj x x { ty := ty', const := c } (some items) false s9 = .ok (T2, s10) ∧
        s' = { s10 with ids := bindIds s10.ids x (.var x T2 true) } := by
  obtain ⟨specs0, ptrs, dd, t0, c0, i0, he0, hi, hb, hq, hdd, hc⟩ := ldecl_some hd
  simp only [Ast.Decl.decl.injEq] at he0
  obtain ⟨rfl, rfl⟩ := he0
  unfold elabDecl elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  simp only [StateT.bind] at h
  obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨rfl, hinfo⟩ := hsp info s1 h1
  obtain rfl := hinfo ptrs t0 c0 hb
  have hf : decide (s0.ids.length ≤ 1) = true := by simpa using hone0
  have hT : ¬ stg = some "typedef" := by rcases hstg with rfl | rfl <;> decide
  have hAR : (stg == some "auto" || stg == some "register") = false := by
    rcases hstg with rfl | rfl <;> decide
  simp only [hf, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and,
    Bool.not_true, beq_iff_eq, List.forIn_cons, List.forIn_nil] at h
  simp only [bind, StateT.bind, Except.bind] at h
  obtain ⟨⟨out', s3⟩, h3, h⟩ := bind_ok.1 h
  simp only [StateT.pure] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨⟨st', s4⟩, h4, h⟩ := bind_ok.1 h3
  obtain ⟨⟨di, s5⟩, h5, h4⟩ := bind_ok.1 h4
  obtain ⟨rfl, rfl⟩ := elabDeclarator_ldirect (sizeOk_lsize hs hia) hq
    (by rw [ptrQ_fold _ _ _ hq]; exact hdd) h5
  rw [ptrQ_fold _ _ _ hq] at h4
  simp only [hc, hft, hT, hAR, Bool.false_eq_true, ↓reduceIte, Bool.or_self] at h4
  obtain ⟨u, s6, h6, h4⟩ := stbind_ok h4
  cases checkFree_ok h6
  obtain ⟨cn, s7, h7, h4⟩ := stbind_ok h4
  obtain ⟨hcx, rfl⟩ := hln _ _ h7
  subst cn
  obtain ⟨u, s8, h8, h4⟩ := stbind_ok h4
  obtain ⟨th, rfl⟩ : ∃ th, s8 = { s5 with links := lk, threads := th } := by
    obtain ⟨g, s9, hg, h8⟩ := stbind_ok h8
    simp only [StateT.get, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    rcases hlk : List.lookup x s5.threads with _ | tl <;> simp only [hlk] at h8
    · simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h8
      exact ⟨_, h8.2.symm⟩
    · split at h8
      · exact absurd h8 err_ok
      · simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h8
        exact ⟨_, h8.2.symm⟩
  refine ⟨th, ?_⟩
  have hal : ∀ (os : Array GlobalObj) (u : Nat), os.map (fun o =>
      if (o.name == x && o.unit == u) = true then
        { name := o.name, ty := o.ty, init := o.init, tentative := o.tentative,
          align := max o.align 0, unit := o.unit, internal := o.internal, cty := o.cty }
      else o) = os := by
    intro os u
    conv => rhs; rw [← Array.map_id os]
    congr 1
    funext o
    split <;> simp
  cases i0 with
  | none =>
    subst hi
    obtain ⟨T, s10, h10, h4⟩ := stbind_ok h4
    refine ⟨T, s10, h10, ?_⟩
    obtain ⟨u2, s11, h11, h4⟩ := stbind_ok h4
    simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
    obtain ⟨-, rfl⟩ := h11
    obtain ⟨u3, s12, h12, h4⟩ := stbind_ok h4
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h12
    obtain ⟨-, rfl⟩ := h12
    simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    simp only [pure] at h
    obtain ⟨-, rfl⟩ := h
    rcases hids : s10.ids with _ | ⟨f, fs⟩ <;> simp only [bindIds, hal]
  | some i1 =>
    subst hi
    simp only at h4
    obtain ⟨T1, s10, h10, h4⟩ := stbind_ok h4
    obtain ⟨u2, s11, h11, h4⟩ := stbind_ok h4
    simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
    obtain ⟨-, hs11⟩ := h11
    have hB : s11 = { s10 with ids := bindIds s10.ids x (.var x T1 true) } := by
      rw [← hs11]
      rcases hids : s10.ids with _ | ⟨f, fs⟩ <;> simp only [bindIds]
    subst hB
    obtain ⟨⟨items, ty'⟩, s9, h9, h4⟩ := stbind_ok h4
    obtain ⟨T2, s13, h13, h4⟩ := stbind_ok h4
    refine ⟨T1, s10, i1, items, ty', s9, T2, s13, h10, rfl, h9, h13, ?_⟩
    obtain ⟨u4, s14, h14, h4⟩ := stbind_ok h4
    simp only [bindId, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h14
    obtain ⟨-, rfl⟩ := h14
    obtain ⟨u3, s12, h12, h4⟩ := stbind_ok h4
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at h12
    obtain ⟨-, rfl⟩ := h12
    simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    simp only [pure] at h
    obtain ⟨-, rfl⟩ := h
    rcases hids : s13.ids with _ | ⟨f, fs⟩ <;> simp only [bindIds, hal]

end safecc.Front.Sem
