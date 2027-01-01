-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.LStats
import safecc.Front.Sem.ElabProto
import safecc.Front.Sem.ElabTag
import safecc.Front.Sem.ElabFun
import safecc.Front.Sem.ElabObjDecl
import safecc.Front.Elab.Link

/-!
# The elaborator proved on translation units

A translation unit of function definitions and declarations of
functions of the fragment (`lunit`: §6.9p1, §6.9.1, §6.7.6.3, each
definition in the scope of the declarations before it and of itself,
§6.2.1p4, and each declared function defined once, with one type,
§6.2.2p5, §6.2.7p2), of objects with static storage duration (§6.9.2)
and of structure and union types (§6.7.2.1), each in scope after its
definition (§6.2.1p4, p7), is elaborated to a program of one core function for each definition, in
order, the objects, and the structure and union types, which start-up
defines into the type environment of the declarations (`FileTags`),
which extends that of each function (`TExt`),
and whose entry point is `main` if `main` is defined as `int main(void)`
(§5.1.2.2.1). Each core function
computes its definition (`elabUnit_funs`): wherever its parameters are,
its body agrees with the body of the definition in the environment of
the function (`LFun.env`), if the calls of the functions of the unit
compute what `call'` says.

The proof follows the elaborator through the unit (`unit_loop`). After
each external declaration the state holds the core functions of the
definitions so far, a declaration of each function declared so far, with
external linkage (§6.2.2p5) and defined if a definition came before
(`LinkSigs`), and binds each identifier at file scope to its core
function, of the same name (`UInv`); the elaboration of the body keeps what the elaborator has of
the program (`progOf`). The end of the unit (`closeUnit_ok`) and the
program (`link_okG`, translation phase 8, §5.1.1.2) then keep every
function.
-/

namespace safecc.Front.Sem

open safecc.C safecc.Front.Elab

variable {dm : DataModel}

/-- What the program takes of the declarations of a function (§6.2.7p2,
§6.9p5, §5.1.2.2.1): its core name, its type, whether it is defined,
the types of the parameters of a definition without a prototype, the
translation unit, whether it has internal linkage, and whether its
definition is an inline definition (§6.7.4p7). -/
def sigKey (g : FunSig) : Ident × CType × Bool × Option (List CType) × Nat × Bool × Bool :=
  (g.name, g.ty, g.defined, g.old, g.unit, g.internal, g.inlineOnly)

/-- The linkage of the identifier of an external declaration without a
storage-class specifier, of a function (`b`) or an object, in a program
of one translation unit, that no declaration before it declares:
external, and its core name is the identifier (§6.2.2p5). -/
theorem linkName_new {x : String} {s s' : Elab.St} {c : Ident} {b : Bool}
    (hl : s.links.lookup x = none) (hm : s.multi = false)
    (h : linkName x none b s = .ok (c, s')) :
    c = x ∧ s' = { s with links := (x, x, false) :: s.links } := by
  unfold linkName at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, hl] at h
  esimp h
  simp only [hm] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  cases s
  subst hm
  rfl

/-- The linkage of the identifier of a function definition, `static`
or not (`lstg`, §6.7.1), that no declaration before it declares, in a
program of one translation unit: internal with `static`, external
otherwise (§6.2.2p3, p5), and its core name is the identifier. -/
theorem linkName_newS {x : String} {s s' : Elab.St} {c : Ident} {specs : List Ast.Spec}
    (hl : s.links.lookup x = none) (hm : s.multi = false)
    (h : linkName x (lstg specs) true s = .ok (c, s')) :
    c = x ∧ s' = { s with links := (x, x, lstg specs == some "static") :: s.links } := by
  rcases lnoStatic_cases specs with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h ⊢
  · unfold linkName at h
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, hl] at h
    esimp h
    simp only [hm] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    cases s
    subst hm
    rfl
  · exact linkName_new hl hm h

/-- The declarations of a function that a definition with a prototype
is the first of (§6.9.1): its core name `c`, its type `ty`, its
translation unit `u`, and whether it has internal linkage. -/
def defSig (c : Ident) (ty : CType) (u : Nat) (internal : Bool) : FunSig :=
  { name := c, ty := ty, defined := true, unit := u, internal := internal, inlineOnly := false }

/-- Arrays of functions with the same keys have the same names. -/
theorem sigKey_any {a b : Array FunSig} (h : a.toList.map sigKey = b.toList.map sigKey) (n : Ident) :
    a.any (·.name == n) = b.any (·.name == n) := by
  have := congrArg (fun l => l.any (·.1 == n)) h
  simpa [List.any_map, Function.comp_def, sigKey, Array.any_toList] using this

theorem map_modify_sigKey (a : Array FunSig) (i : Nat) (f : FunSig → FunSig)
    (hf : ∀ g, sigKey (f g) = sigKey g) : (a.modify i f).toList.map sigKey = a.toList.map sigKey := by
  rw [Array.toList_modify]
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_modify]
    split
    · rw [hf]
    · rfl

/-- The parameters of a function, at no object yet, are in scope in its body
as `lfunOk` reads it. -/
theorem bindParams_lfunIn (cs : List (String × Qual)) (σ : PEnv) (ret : CType) (l : List (String × CType)) :
    (bindParams cs { σ with ret := ret, file := σ.fileObjs } l (l.map fun _ => default)).enter = lfunIn σ ret l cs := by
  unfold lfunIn
  suffices h : ∀ (l : List (String × CType)) (τ : PEnv),
      (bindParams cs τ l (l.map fun _ => default)).enter =
        l.foldl (fun σ xt => σ.bind xt.1 (.obj xt.2 (pqual cs xt.1) default)) τ.enter from h l _
  intro l
  induction l with
  | nil => intro τ; rfl
  | cons a l ih => intro τ; exact ih (τ.bind a.1 _)

set_option maxHeartbeats 2400000 in
theorem elabFun_state (hs : PSane dm) {specs : List Ast.Spec} {d : Ast.Declarator}
    {body : List Ast.BlockItem} {s0 s1 : Elab.St} {σ0 : PEnv} {x : String} {ret : CType}
    {params : List (String × CType)} {cs : List (String × Qual)} (g : String) {v : Bool}
    (hv0 : v = true → lnoProto d = true)
    (hd : lfunDecl dm σ0.ecs σ0.stags σ0.tds (lnoStatic specs) (lvoidPars d) = some (x, ret, params, cs))
    (hok : lfunOk dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) ret params cs body = true)
    (ht : TagsOk σ0.stags s0) (htd : TdOk σ0.tds s0.ids) (hsh : TdShape σ0.tds) {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hln : ∀ c s', linkName x (lstg specs) true s0 = .ok (c, s') → c = x ∧ s' = { s0 with links := lk })
    (hdf : ∀ cs T s', declareFun x x (.function ret (params.map (·.2)) (lnoProto d)) true
      (if lnoProto d then some [] else none) true false false cs
      { s0 with links := lk } = .ok (T, s') →
      T = .function ret (params.map (·.2)) v ∧ ∃ sg : Array FunSig,
        s' = { s0 with links := lk, funSigs := sg } ∧ sg.toList.map sigKey = sigs.toList.map sigKey)
    (hfs : ∀ n, s0.funSigs.any (·.name == n) = true → sigs.any (·.name == n) = true)
    (he : elabFun specs d [] body s0 = .ok ((), s1))
    {ctx : Ctx Stmt} {call' : String → List SV → Mem → Except Err (Option SV × Mem)} {p : Pointer}
    (hc : ctx.dm = dm) (ha : PAgrees dm { σ0 with call := call' } s0 ctx [])
    (hfo : FileObjs σ0 s0) (hlk : ∀ y, y ≠ x → lk.lookup y = s0.links.lookup y)
    (htb : TExt (tagsF dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) params cs body).tags ctx.tenv)
    (hcp : ctx.funPtrs.lookup x = some p) (hxg : x = g)
    (hcall : CallOk s0.dm ctx (coreFunType ret (params.map (·.2)) false) p ret (params.map (·.2))
      (call' g)) :
    ∃ fd : FunDef, fd.name = x ∧ s1.funs = s0.funs.push fd ∧ s1.funUnits = s0.funUnits.push s0.unit ∧
      s1.funSigs.toList.map sigKey = sigs.toList.map sigKey ∧
      s1.links = lk ∧ NewsN dm ctx (fun nm => statsI dm (lfunIn { σ0.bind x (.fn g ret (params.map (·.2)) v) with
        call := call' } ret params cs) nm body) s0 s1 ∧
      s1.unit = s0.unit ∧ s1.multi = s0.multi ∧ s1.dm = s0.dm ∧
      s1.guard = s0.guard ∧ s1.tags = s0.tags ∧
      s1.ids = bindIds s0.ids x (.func x (.function ret (params.map (·.2)) v)) ∧
      s1.tagNext = s0.tagNext ∧
      TyAg (tagsF dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) params cs body) s1 ∧
      ∀ y, '.' ∉ y.toList →
        (∀ k, (tagsF dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) params cs body).tags.find? k y =
          σ0.tags.find? k y) ∧
        (∀ k f, s1.memberQuals.lookup (k, y, f) = s0.memberQuals.lookup (k, y, f)) ∧
        (∀ k f, (tagsF dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) params cs body).cq k y f =
          σ0.cq k y f) ∧
        (y ∈ s1.coreTags ↔ y ∈ s0.coreTags) := by
  have hndp : (params.map (·.1)).Nodup := by
    simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1.1.2
  obtain ⟨hnp0, hid, ps0, t0, c0, hb0, hD⟩ := lfunDecl_elabV hsh hs.sane fnPtrElab_ok hd hndp
  generalize lnoProto d = v0 at hv0 hnp0 hD hdf
  unfold elabFun at he
  simp only [bind, StateT.bind, Except.bind] at he
  obtain ⟨⟨info, sa⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨rfl, rfl, hstg⟩ := elabSpecs_retS hb0 ht htd h1
  generalize lstg specs = stg at hstg he hln
  rcases hstg with rfl | rfl
  all_goals
    simp only [hid] at he
    esimp he
    obtain ⟨⟨di, sb⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨rfl, cnt, rfl⟩ := hD _ _ _ _ ha.ice.ofEcs ht htd h2
    have hsc : lretTy σ0.tags ret = true := by
      simp only [lfunOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
    have key : ∃ (sg : Array FunSig) (ps : List (Ident × CType)) (u9 : List Ident)
        (i9 : List (List (String × Binding)))
        (r9 : List Ident) (cn : List (Ident × Ident × IntKind)) (css : List Stmt) (sQ : Elab.St) (fd : FunDef)
        (sigs' : Array FunSig), sg.toList.map sigKey = sigs.toList.map sigKey ∧
        ParamsRun cs params (FunSt sb x x lk sg ret (params.map (·.2)) v body) ps
          { FunSt sb x x lk sg ret (params.map (·.2)) v body with
            used := u9, ids := i9, registers := r9 } ∧
        elabItems fuel body { FunSt sb x x lk sg ret (params.map (·.2)) v body with
            used := u9, ids := i9, registers := r9, counts := cn } = .ok (css, sQ) ∧ fd.name = x ∧
        s1.funs = sQ.funs.push fd ∧ s1.funUnits = sQ.funUnits.push sQ.unit ∧ s1.funSigs = sigs' ∧
        sigs'.toList.map sigKey = sQ.funSigs.toList.map sigKey ∧ s1.links = sQ.links ∧
        s1.objs = sQ.objs ∧ s1.composites = sQ.composites ∧ s1.unit = sQ.unit ∧
        s1.multi = sQ.multi ∧ s1.dm = sQ.dm ∧ s1.guard = sQ.guard ∧ s1.tenv = sQ.tenv ∧
        s1.flex = sQ.flex ∧ s1.memberQuals = sQ.memberQuals ∧ s1.tags = sQ.tags.tail ∧
        s1.ids = sQ.ids.tail ∧ s1.coreTags = sQ.coreTags ∧ s1.tagNext = sQ.tagNext ∧
        s1.tagCount = sQ.tagCount ∧ s1.bitFields = sQ.bitFields := by
      clear hD hd
      cases ret <;> simp only [lretTy, reduceCtorEq] at hsc <;> esimp he <;>
      · try rw [isComplete_scalar rfl] at he
        try rw [isComplete_scalar (show scalarTy (.float _) = true from hsc)] at he
        try rw [isComplete_objTy hs ha.pos hsc ha.dm ha.tenv] at he
        try esimp he
        cases v0 with
        | true =>
          obtain rfl := hnp0 rfl
          simp only [List.map_nil, show ∀ r, isNoProto (.function r [] true) = true from fun _ => rfl, ↓reduceIte] at he
          esimp he
          obtain ⟨⟨u, sc⟩, h3, he⟩ := bind_ok.1 he
          cases checkFree_ok h3
          obtain ⟨⟨c, sd⟩, h4, he⟩ := bind_ok.1 he
          obtain ⟨hcx, rfl⟩ := hln _ _ h4
          subst c
          rcases iteS_ok he with he | he
          rotate_left
          · simp [StateT.bind, StateT.get, StateT.lift, bind, Except.bind, pure, Except.pure] at he
          simp only [show hasBlock [] false = false from rfl, Bool.false_eq_true, ↓reduceIte] at he
          esimp he
          obtain ⟨⟨T, se⟩, h5, he⟩ := bind_ok.1 he
          dsimp only at h5 he
          obtain ⟨rfl, sg, rfl, hsg⟩ := hdf _ _ _ h5
          simp only [bindId_eq] at he
          obtain ⟨⟨⟨r6, sc6⟩, sF⟩, h6, he⟩ := bind_ok.1 he
          obtain ⟨⟨u8, sG⟩, -, he⟩ := bind_ok.1 he
          simp only [Except.ok.injEq, Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          replace h6 := withScope_in h6
          unfold inScope at h6
          esimp h6
          obtain ⟨⟨r7, sQ⟩, h7, h6⟩ := bind_ok.1 h6
          obtain ⟨⟨css, sQ'⟩, h9, h7⟩ := bind_ok.1 h7
          simp only [Except.ok.injEq, Prod.mk.injEq] at h7
          obtain ⟨rfl, rfl⟩ := h7
          esimp h6
          obtain ⟨rfl, rfl⟩ := h6
          refine ⟨sg, [], itemsExterns body, [] :: bindIds sb.ids x (.func x (.function _ [] v)), [], _, css, sQ', _, _,
            hsg, rfl, h9, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          split
          · exact map_modify_sigKey _ _ _ fun _ => rfl
          · rfl
        | false =>
        simp only [show ∀ r, isNoProto (.function r (params.map (·.2)) false) = false from fun r => by simp [isNoProto],
          Bool.false_eq_true, ↓reduceIte] at he
        try esimp he
        obtain ⟨⟨u, sc⟩, h3, he⟩ := bind_ok.1 he
        cases checkFree_ok h3
        obtain ⟨⟨c, sd⟩, h4, he⟩ := bind_ok.1 he
        obtain ⟨hcx, rfl⟩ := hln _ _ h4
        subst c
        have hhb0 : hasBlock (params.map (·.2)) false = false := by
          simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          simp [hasBlock]; omega
        have hnp : ∀ r, isNoProto (.function r (params.map (·.2)) false) = false := fun r => by simp [isNoProto]
        have h8n : ¬ 8 < params.length := by
          simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          omega
        simp only [hnp, List.length_map, h8n, hhb0, Bool.false_eq_true, and_false, decide_false, Bool.and_false, false_or,
          ↓reduceIte] at he
        -- no `__counted_by` where the function has an ellipsis
        rcases iteS_ok he with he | he
        · simp [StateT.bind, StateT.get, StateT.lift, bind, Except.bind, pure, Except.pure] at he
        esimp he
        obtain ⟨⟨T, se⟩, h5, he⟩ := bind_ok.1 he
        dsimp only at h5 he
        obtain ⟨rfl, sg, rfl, hsg⟩ := hdf _ _ _ h5
        simp only [bindId_eq] at he
        obtain ⟨⟨⟨r6, sc6⟩, sF⟩, h6, he⟩ := bind_ok.1 he
        obtain ⟨⟨u8, sG⟩, -, he⟩ := bind_ok.1 he
        simp only [Except.ok.injEq, Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        replace h6 := withScope_in h6
        unfold inScope at h6
        simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet] at h6
        obtain ⟨⟨r7, sQ⟩, h7, h6⟩ := bind_ok.1 h6
        obtain ⟨⟨r8, sP⟩, h8, h7⟩ := bind_ok.1 h7
        have hsc' : ∀ a ∈ params, objTy σ0.tags a.2 = true := fun a ha =>
          lfunOk_objTy hok a.2 (List.mem_map_of_mem ha)
        have hlen : params.length ≤ 8 := by
          simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          exact hok.1.1.1.2
        obtain ⟨ps, rfl, hpr⟩ := forIn_params (cs := cs) (k := params.length) (D := dm) (T := σ0.tags) params
            (fun a hma acc s r s' hk hsd hst h => by
          simp only [StateT.bind, isComplete_objTy hs ha.pos (hsc' a hma) hsd hst] at h
          esimp h
          obtain ⟨⟨u, s2⟩, h2, h⟩ := bind_ok.1 h
          cases checkFree_ok h2
          obtain ⟨⟨c, s3⟩, h3, h⟩ := bind_ok.1 h
          obtain ⟨rfl, hfr⟩ := localName_ok h3
          simp only [bindId_eq] at h
          have hrp : regParams (params.map (·.2)) false = params.length := by
            simp [regParams, hlen]
          simp only [hrp, hk, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff] at hfr
          have hu : c ∉ s.used := by simpa using hfr.1
          rcases iteS_ok h with h | h <;> esimp h <;> obtain ⟨rfl, rfl⟩ := h <;>
            exact ⟨c, _, rfl, hu, hfr.2, rfl⟩) [] _ _ _ (by simp) (by exact ha.dm) (by exact ha.tenv) h8
        obtain ⟨u9, i9, r9, rfl⟩ := hpr.frame
        esimp h7
        obtain ⟨⟨css, sQ'⟩, h9, h7⟩ := bind_ok.1 h7
        simp only [Except.ok.injEq, Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        esimp h6
        obtain ⟨rfl, rfl⟩ := h6
        refine ⟨sg, ps, u9, i9, r9, _, css, sQ', _, _, hsg, hpr, h9, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        split
        · exact map_modify_sigKey _ _ _ fun _ => rfl
        · rfl
    obtain ⟨sg, ps, u9, i9, r9, cn, css, sQ, fd, sigs', hsg, hpr, h9, e0, e1, e2, e3, e4, e5, e6, e7, e9, e10, e11,
      e12, e13, e14, e15, e16, e17, e18, e19, e20, e21⟩ := key
    obtain ⟨hty, hnd, hfr, htl, hlen'⟩ := hpr.props (List.cons_ne_nil _ _)
    have hok0' := hok
    simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, hokb⟩ := hok
    have ha0 := funSt_pagrees (x := x) (lk := lk) (body := body) ha hfo
      (fun n hn => by rw [sigKey_any hsg]; exact hfs n hn) hlk
      (by simpa using hlen) (fun h => by rw [hnp0 (hv0 h)]; rfl) hcp hxg hcall
    have hl2 : 2 ≤ i9.length := by
      rw [hlen']
      show 2 ≤ (bindIds sb.ids x _).length + 1
      cases sb.ids <;> simp [bindIds]
    have hq0 : (params.map fun _ => (default : Pointer)).length = params.length := by simp
    have ha1 := ((hpr.pagrees (ha0.fresh hfr _) (benv_new ps _ [] hnd
      (by rw [hq0, ← List.length_map (f := (·.2)), ← hty, List.length_map]))).enter).counts cn
    have hok1 : litemsOk dm (bindParams cs { σ0.bind x (.fn g ret (params.map (·.2)) v) with
        ret := ret, call := call', file := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fileObjs } params
        (params.map fun _ => default)).enter body = true := by
      rw [bindParams_enter, ← bindParams_withTy]
      exact litemsOk_params call' hq0 hokb
    have hTI := tagsI_params (dm := dm) (cs := cs)
      (sg := (σ0.bind x (.fn g ret (params.map (·.2)) v)).sigs) (fst := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fst) (pf := (σ0.bind x (.fn g ret (params.map (·.2)) v)).pf) (fl := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fileObjs) (σ0.bind x (.fn g ret (params.map (·.2)) v))
      ret call' params (params.map fun _ => default) body hq0
    have ht1 : TExt (tagsI dm (bindParams cs { σ0.bind x (.fn g ret
        (params.map (·.2)) v) with ret := ret, call := call', file := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fileObjs } params
        (params.map fun _ => default)).enter body).tags ctx.tenv := by
      exact (hTI.tags ▸ htb :)
    have hh : HereAg (bindParams cs { σ0.bind x (.fn g ret (params.map (·.2)) v) with
        ret := ret, call := call', file := (σ0.bind x (.fn g ret (params.map (·.2)) v)).fileObjs } params (params.map fun _ => default)).enter
        { FunSt sb x x lk sg ret (params.map (·.2)) v body with
            used := u9, ids := i9, registers := r9, counts := cn } :=
      ⟨fun tg => by simp [FunSt], fun tg h => (by cases h), by simp [FunSt]⟩
    obtain ⟨k, hw, -⟩ := (lstmtClaim hs hc fuel _ _).2 body _ css sQ [] [] hok1 ha1 hh ht1 rfl hl2 h9
    have kp := k.prog
    simp only [progOf', FunSt, Prod.mk.injEq] at kp
    obtain ⟨p1, p2, p3, p4, p5, p7, p8, p9, -⟩ := kp
    have kty : TyAg (tagsF dm (σ0.bind x (.fn g ret (params.map (·.2)) v)) params cs body) s1 :=
      (k.ty.of e13 e14 e15 e11 e20 e7 e21).peq hTI.tags.symm hTI.cq.symm hTI.ntag.symm
        hTI.bits.symm hTI.flex.symm
    refine ⟨fd, e0, by rw [e1, p3], by rw [e2, p4, p7], by rw [e3, e4, p2, ← hsg], by rw [e5, p5], (hw.after rfl rfl).before e6 |>.congr fun nm => by
        rw [← bindParams_lfunIn]; rfl,
      by rw [e9, p7], by rw [e10, p8], by rw [e11, k.dm]; rfl,
      by rw [e12, k.guard]; rfl, ?_, ?_, by rw [e19, p9], kty, fun y hy => ?_⟩
    · rw [e16, ← List.drop_one, k.tags, List.drop_one]; rfl
    · rw [e17, ← List.drop_one, k.ids, List.drop_one, htl]
      rfl
    · obtain ⟨u1, u2, u3, u4⟩ := k.undot y hy
      simp only [hTI.tags, hTI.cq, PEnv.enter_tags, PEnv.enter_cq, bindParams_tags,
        bindParams_cq] at u1 u3
      exact ⟨u1, fun k' f => by rw [e15]; exact u2 k' f, u3, by rw [e18]; exact u4⟩

/-! ## Objects with static storage duration (§6.9.2) -/

/-- An object with static storage duration of the translation unit `u`
with external linkage (§6.2.2p5), or internal if `b` (§6.2.2p3),
declared once (§6.9.2), of the type `t`, with the qualifiers `c`
(§6.7.3). -/
def newObj (x : Ident) (t : CType) (c : Qual) (init : Option (List InitItem)) (tent : Bool)
    (u : Nat) (b : Bool := false) : GlobalObj :=
  { name := x, ty := { ty := t, const := c.const, volatile := c.volatile }, init := init, tentative := tent, unit := u,
    internal := b }

/-- The storage-class specifier of a declaration of an object at file
scope of the fragment (§6.7.1): `extern` if `ext`, `static` if `st`,
none otherwise. -/
def ostg (ext st : Bool) : Option String :=
  if ext then some "extern" else if st then some "static" else none

/-- The state in which the elaborator elaborates the initializer of an
object `x` of type `t`, with the qualifiers `c`, at file scope
(§6.2.1p7): `x` has external linkage, or internal if `b` (§6.2.2p3), is
declared as an object without an initializer, and is in scope. -/
def objMid (s : Elab.St) (x : String) (t : CType) (c : Qual) (th : List (Ident × Bool))
    (b : Bool := false) : Elab.St :=
  { s with links := (x, x, b) :: s.links, threads := th,
           objs := s.objs.push (newObj x t c none false s.unit b),
           ids := bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true) }

/-- The state after the declaration of an object `x` of type `t`,
with the qualifiers `c`, at file scope without an initializer: a
tentative definition if `tent` (§6.9.2p2), a declaration with `extern`
otherwise (§6.9.2p1); with internal linkage if `b` (§6.2.2p3). -/
def objTent (s : Elab.St) (x : String) (t : CType) (c : Qual) (th : List (Ident × Bool))
    (tent : Bool) (b : Bool := false) : Elab.St :=
  { s with links := (x, x, b) :: s.links, threads := th,
           objs := s.objs.push (newObj x t c none tent s.unit b),
           ids := bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true) }

/-- The state after the declaration of an object `x` of type `t`,
with the qualifiers `c`, at file scope with an initializer, whose items
are `items` and after which the state is `s9`: a definition (§6.9.2p1),
with internal linkage if `b` (§6.2.2p3). -/
def objDef (s s9 : Elab.St) (x : String) (t : CType) (c : Qual) (items : List InitItem)
    (b : Bool := false) : Elab.St :=
  { s9 with objs := s.objs.push (newObj x t c (some items) false s.unit b),
            ids := bindIds s9.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true) }

/-- A declaration of an object of the fragment at file scope, without a
storage-class specifier or with `extern` if `ext` (§6.7.1),
with the qualifiers `c` (§6.7.3), of an identifier no declaration before
it declares (§6.9.2): the identifier gets external linkage and its own
core name (§6.2.2p4, p5), and the object is declared. Without an
initializer, the declaration is a tentative definition (§6.9.2p2), or
none with `extern`; with one, the object is in scope in it (§6.2.1p7),
and the constant initializer (`staticInit`, §6.7.9p4) defines it
(§6.9.2p1). The alignment specifiers ask for the alignment `a` (`setAl`,
§6.7.5p6). `hsi` says what the initializer keeps of the state. -/
theorem elabDecl_fileG {sz : Ast.Expr → Option Int} {sts : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)}
    {specs specs' : List Ast.Spec} {ds : List Ast.InitDeclarator}
    {x : String} {t : CType} {c : Qual} {init : Option Ast.Init} {s0 s s' : Elab.St}
    {out : List Stmt} {ext st : Bool} {a : Nat} {al : Bool} (hia : SizeOk sz s)
    (hd : ldecl sz sts td (.decl specs' ds) = some (x, t, c, init))
    (hsp : ∀ info s1, elabSpecs fuel specs s0 = .ok (info, s1) → s1 = s ∧
      ∀ ps t0 c0, lbaseP sts td specs' ps = some (t0, c0) →
        info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := ostg ext st,
                 align := a, alignas := al })
    (hst : st = true → ext = false) (ht : TagsOk sts s) (htd : TdOk td s.ids)
    (hone0 : s0.ids.length ≤ 1) (hft : isFunc t = false)
    (hl : s.links.lookup x = none) (hm : s.multi = false) (hfi : s.funIdx x = none)
    (ho : s.objIdx x = none) (hint : s.links.any (fun l => l.2.1 == x && l.2.2) = false)
    (hsi : ∀ th i0 r s9, init = some (unbraceAt t i0) →
      staticInit { ty := t, const := c.const, volatile := c.volatile } i0 (objMid s x t c th st) = .ok (r, s9) →
      s9.objs = (objMid s x t c th st).objs ∧ s9.funSigs = s.funSigs ∧ s9.unit = s.unit ∧
        compositeTy t r.2 = if isIncompleteArray t then r.2 else t)
    (h : elabDecl (.decl specs ds) s0 = .ok (out, s')) :
    ∃ th s2, s' = setAl x a s2 ∧ match init with
    | none => s2 = objTent s x t c th (!ext) st
    | some i => ∃ i0 items ty' s9, unbraceAt t i0 = i ∧
        staticInit { ty := t, const := c.const, volatile := c.volatile } i0 (objMid s x t c th st) = .ok ((items, ty'), s9) ∧
        s2 = objDef s s9 x (if isIncompleteArray t then ty' else t) c items st := by
  have hstg : ostg ext st = none ∨ ostg ext st = some "extern" ∨ ostg ext st = some "static" := by
    unfold ostg; cases ext <;> cases st <;> simp
  have hss : (ostg ext st == some "static") = st := by
    unfold ostg; cases ext <;> cases st <;> simp_all
  obtain ⟨th, s2, hs2, hth⟩ := elabDecl_fileObjA hia hd hstg hsp ht htd hone0 hft
    (fun cn s1 h1 => by have := linkName_newO hstg hl hm h1; rw [hss] at this; exact this) h
  refine ⟨th, s2, hs2, ?_⟩
  clear hs2 h
  have hint' : ((x, x, st) :: s.links).any (fun l => l.2.1 == x && l.2.2) = st := by
    simp only [List.any_cons, beq_self_eq_true, Bool.true_and]; rw [hint]; simp
  have hfi5 : ({ s with links := (x, x, st) :: s.links, threads := th } : Elab.St).funIdx x =
      none := hfi
  have ho5 : ({ s with links := (x, x, st) :: s.links, threads := th } : Elab.St).objIdx x =
      none := ho
  cases init with
  | none =>
    obtain ⟨T, s6, h6, rfl⟩ := hth
    obtain ⟨rfl, rfl⟩ := declareObj_new hfi5 ho5 h6
    have he : (ostg ext st != some "extern") = !ext := by
      unfold ostg; cases ext <;> cases st <;> rfl
    simp only [objTent, newObj, gobj, hint', he]
  | some i =>
    obtain ⟨T1, s6, i0, items, ty', s9, T2, s10, h6, hu, h9, h10, rfl⟩ := hth
    obtain ⟨rfl, rfl⟩ := declareObj_new hfi5 ho5 h6
    have hB : ({ ({ s with links := (x, x, st) :: s.links, threads := th } : Elab.St) with
        objs := s.objs.push (gobj x { ty := t, const := c.const, volatile := c.volatile } none false s.unit
          (((x, x, st) :: s.links).any fun l => l.2.1 == x && l.2.2)),
        ids := bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true) } : Elab.St) =
        objMid s x t c th st := by
      simp only [objMid, newObj, gobj, hint']
    simp only [hB] at h9
    refine ⟨i0, items, ty', s9, hu, h9, ?_⟩
    obtain ⟨e1, e2, e3, e4⟩ := hsi th i0 _ s9 (by rw [hu]) h9
    have hoi : s9.objIdx x = some s.objs.size := by
      unfold Elab.St.objIdx
      rw [e1, e3]
      unfold Elab.St.objIdx at ho
      simp only [objMid, newObj]
      rw [Array.findIdx?_push, ho]
      simp
    obtain ⟨-, hT, rfl⟩ := declareObj_gen (o := newObj x t c none false s.unit st)
      (ty := { ty := ty', const := c.const, volatile := c.volatile })
      (by unfold Elab.St.funIdx at hfi ⊢; rw [e2, e3]; exact hfi) hoi
      (by rw [e1]; simp [objMid]) e4 h10
    have hT' : T2 = { ty := (if isIncompleteArray t then ty' else t), const := c.const, volatile := c.volatile } := by
      rw [hT]; by_cases hit : isIncompleteArray t <;> simp [newObj, hit]
    subst hT'
    have hset : ∀ g : GlobalObj, g = newObj x (if isIncompleteArray t then ty' else t) c
        (some items) false s.unit st →
        (objMid s x t c th st).objs.set! s.objs.size g =
        s.objs.push (newObj x (if isIncompleteArray t then ty' else t) c (some items) false
          s.unit st) := by
      intro g hg
      subst hg
      simp only [objMid, Array.set!_eq_setIfInBounds]
      apply Array.ext_getElem?
      intro n
      by_cases hn : n = s.objs.size
      · subst hn; simp [newObj]
      · simp [Array.getElem?_push, hn, Ne.symm hn]
    rw [e1, hset _ (by simp [newObj])]
    rfl

/-! ## The function definitions of a translation unit -/

/-- The calls of the functions `FS` compute what `call'` says: each is a
core function with a prototype, at a pointer `ctx` gives its name
(§6.5.2.2p5, p10, §6.9.1p11). -/
def CallsAt (dm : DataModel) (FS : List (String × LFun)) (ctx : Ctx Stmt)
    (call' : String → List SV → Mem → Except Err (Option SV × Mem)) : Prop :=
  ∀ g f, FS.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p ∧
    CallOk dm ctx (Elab.coreFunType f.ret f.tys false) p f.ret f.tys (call' g)

/-- The types of the functions `FS` (§6.9.1p2, §6.7.6.3p1), as
`LProg.sigs` has them for a program of those functions. -/
def sigsOf (FS : List (String × LFun)) (g : String) : Option (CType × List CType) :=
  (FS.lookup g).map fun f => (f.ret, f.tys)

/-- The types `sigsOf FS` are those of functions of `FS` (§6.5.2.2p9). -/
theorem sigsOf_sigs (FS : List (String × LFun))
    (call' : String → List SV → Mem → Except Err (Option SV × Mem)) :
    ∀ g r ps, sigsOf FS g = some (r, ps) → ∀ vs m ov m', call' g vs m = .ok (ov, m') →
      ∃ f, FS.lookup g = some f ∧ f.ret = r ∧ f.tys = ps := by
  intro g r ps hg _ _ _ _ _
  obtain ⟨f, hf, e⟩ := Option.map_eq_some_iff.1 hg
  simp only [Prod.mk.injEq] at e
  exact ⟨f, hf, e.1, e.2⟩

/-- The objects `OS` with static storage duration are at the pointers
`ptrs` that the core program's objects of their names are at (§6.2.4p3,
§6.9.2). -/
def GlobalsAt (ptrs : String → Pointer) (OS : List LObj) (ctx : Ctx Stmt) : Prop :=
  ∀ o ∈ OS, ctx.globals.lookup o.name = some (ptrs o.name)

/-- The core function `fd` computes the function definition `f` of the
program `FS` with the objects `OS` at `ptrs` (§6.9.1): its return and
parameter types are those of `f`, its parameters are distinct, and
wherever the parameters are its body agrees with the body of `f` in the
environment of the function, where the calls compute what `call'` says,
if the types are those of the program, of which the structure and union
types the body declares in its blocks are (§6.2.1p4, §6.7.2.3p5). -/
def FunOk (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) (fd : FunDef) (f : LFun) : Prop :=
  fd.ret = f.ret ∧ fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
    ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
      ctx.dm = dm → TExt (tagsF dm f.σ f.params f.quals f.body).tags ctx.tenv → GlobalsAt ptrs OS ctx →
      CallsAt dm FS ctx call' →
      ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
        AgreeL dm (f.env (sigsOf FS) call' qs st pf) .int ctx (benv fd.params qs []) fd.body
          (.compound f.body)

/-- The core functions `fds` are, in order, those of the function
definitions `fs` of the program `FS` (§6.9.1), with their names. -/
def FunsR (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) : List FunDef → List (String × LFun) → Prop
  | [], [] => True
  | fd :: fds, (y, f) :: fs => fd.name = y ∧ FunOk dm ptrs FS OS fd f ∧ FunsR dm ptrs FS OS fds fs
  | _, _ => False

section
variable {ptrs : String → Pointer} {OS : List LObj}

theorem FunsR.snoc {FS : List (String × LFun)} {fd : FunDef} {y : String} {f : LFun} :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm ptrs FS OS fds fs → fd.name = y →
      FunOk dm ptrs FS OS fd f → FunsR dm ptrs FS OS (fds ++ [fd]) (fs ++ [(y, f)])
  | [], [], _, h1, h2 => ⟨h1, h2, trivial⟩
  | _ :: _, (_, _) :: _, h, h1, h2 => ⟨h.1, h.2.1, FunsR.snoc h.2.2 h1 h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem FunsR.names {FS : List (String × LFun)} :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm ptrs FS OS fds fs →
      fds.map (·.name) = fs.map (·.1)
  | [], [], _ => rfl
  | _ :: _, (_, _) :: _, h => by simp [h.1, FunsR.names h.2.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FunsR.mem {FS : List (String × LFun)} :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm ptrs FS OS fds fs →
      ∀ fd ∈ fds, ∃ f, (fd.name, f) ∈ fs ∧ FunOk dm ptrs FS OS fd f
  | [], [], _, _, h => by cases h
  | fd' :: _, (y, f) :: _, h, fd, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨f, by rw [h.1]; exact List.mem_cons_self .., h.2.1⟩
    · obtain ⟨f', h1, h2⟩ := FunsR.mem h.2.2 fd hm
      exact ⟨f', List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

end

/-- In a list whose keys are distinct, a key finds its entry. -/
theorem lookup_of_mem {β : Type} :
    ∀ {l : List (String × β)} {a : String} {b : β}, (l.map (·.1)).Nodup → (a, b) ∈ l →
      l.lookup a = some b
  | [], _, _, _, h => by cases h
  | (a', b') :: l, a, b, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hm with he | hm'
    · cases he; simp [List.lookup]
    · have hne : a ≠ a' := by
        rintro rfl
        exact hn.1 (List.mem_map.2 ⟨(a, b), hm', rfl⟩)
      simp only [List.lookup, beq_false_of_ne hne]
      exact lookup_of_mem hn.2 hm'

theorem lookup_mem {β : Type} :
    ∀ {l : List (String × β)} {a : String} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (a', b') :: l, a, b, h => by
    by_cases he : a = a'
    · subst he
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
    · simp only [List.lookup, beq_false_of_ne he] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-- A key that a list of pairs looks up is one of its keys. -/
theorem lookup_mem_keys {α β : Type} [BEq α] [LawfulBEq α] {x : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup x = some b → x ∈ l.map (·.1)
  | [], h => by simp at h
  | (k, v) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hb; simp only [beq_iff_eq] at hb; simp [hb]
    · simp [lookup_mem_keys h]

theorem lookup_map_const {β γ : Type} (c : γ) :
    ∀ (l : List (String × β)) (a : String), (l.map fun yf => (yf.1, c)).lookup a = (l.lookup a).map fun _ => c
  | [], _ => rfl
  | (a', b') :: l, a => by
    by_cases he : a = a'
    · subst he; simp [List.lookup]
    · simp only [List.map_cons, List.lookup, beq_false_of_ne he]
      exact lookup_map_const c l a

/-- The function definitions of the fragment do not depend on the return
type of the identifiers in scope: `return` converts to the return type
of the function (§6.8.6.4p3). -/
theorem lfunOk_ret (σ : PEnv) (a ret : CType) (params : List (String × CType)) (cs : List (String × Qual))
    (body : List Ast.BlockItem) :
    lfunOk dm { σ with ret := a } ret params cs body = lfunOk dm σ ret params cs body := rfl

/-- What the program takes of the declarations of a function (`sigKey`,
§6.2.7p2, §6.9p5). -/
abbrev Key := Ident × CType × Bool × Option (List CType) × Nat × Bool × Bool

/-- What the elaborator has of the declarations of a function of the
translation unit, with the identifiers `σ` at file scope and after the
function definitions `pre`: a function of the unit with external
linkage (§6.2.2p5), of the type the identifier has
(§6.2.7p2), with a prototype, or without one and without parameters, as is that of a definition with an empty
list, and defined if and only if `pre` defines it (§6.9.1). -/
def KeyOk (σ : PEnv) (pre : List (String × LFun)) : Key → Prop
  | (n, ty, dfd, old, u, _, inl) => (old = none ∨ old = some []) ∧ u = 0 ∧ inl = false ∧
      (∃ r ps v, σ.ids n = some (.fn n r ps v) ∧ ty = .function r ps v ∧ (old ≠ none → ps = [])) ∧
      (dfd = true ↔ n ∈ pre.map (·.1))

theorem KeyOk.bind {σ : PEnv} {pre pre' : List (String × LFun)} {x : String} {dd : PDen}
    {k : Key} (h : KeyOk σ pre k) (hx : k.1 ≠ x)
    (hp : k.1 ∈ pre.map (·.1) ↔ k.1 ∈ pre'.map (·.1)) : KeyOk (σ.bind x dd) pre' k := by
  obtain ⟨n, ty, dfd, old, u, int, inl⟩ := k
  obtain ⟨h1, h2, h4, ⟨r, ps, v, h5, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h4, ⟨r, ps, v, ?_, h6⟩, h7.trans hp⟩
  simp only [PEnv.bind, hx, ↓reduceIte]
  exact h5

theorem KeyOk.isSome {σ : PEnv} {pre : List (String × LFun)} {k : Key} (h : KeyOk σ pre k) :
    (σ.ids k.1).isSome = true := by
  obtain ⟨n, ty, dfd, old, u, int, inl⟩ := k
  obtain ⟨-, -, -, ⟨r, ps, v, h5, -⟩, -⟩ := h
  simp [h5]

/-- The identifiers with linkage of the translation unit and the
declarations of its functions (§6.2.2, §6.7.6.3), with the identifiers
`σ` at file scope and after the function definitions `pre`: each
identifier declared at file scope has external linkage and the same
core name, and each function one declaration of the unit, with the key
`KeyOk` says. -/
structure LinkSigs (σ : PEnv) (pre : List (String × LFun)) (lk : List (String × Ident × Bool))
    (ks : List Key) (hid : List String) : Prop where
  /-- Each identifier with linkage is in scope, or is that of an object
  the translation unit does not define, among `hid` (`lextObj`). -/
  links : ∀ l ∈ lk, l.2.1 = l.1 ∧ ((σ.ids l.1).isSome ∨ l.1 ∈ hid)
  /-- An identifier in scope at file scope that is not an enumeration
  constant or a typedef name has linkage (§6.2.2p4, p5, p6). -/
  linked : ∀ y, (σ.ids y).isSome → (∀ v, σ.ids y ≠ some (.enumC v)) →
    (∀ t c, σ.ids y ≠ some (.tdef t c)) → (lk.lookup y).isSome
  keys : ∀ k ∈ ks, KeyOk σ pre k
  nodup : (ks.map (·.1)).Nodup
  keyOf : ∀ y g r ps v, σ.ids y = some (.fn g r ps v) → y ∈ ks.map (·.1)

theorem bind_isSome {σ : PEnv} {x y : String} {dd : PDen} (h : (σ.ids y).isSome = true) :
    ((σ.bind x dd).ids y).isSome = true := by
  simp only [PEnv.bind]
  split
  · rfl
  · exact h

/-- A new identifier `x` declared at file scope as a function with
external linkage (§6.2.2p5): a new link, and a new declaration. -/
theorem LinkSigs.fresh {σ : PEnv} {pre pre' : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid : List String} {x : String} {ret : CType}
    {tys : List CType} {dfn b v : Bool} {old : Option (List CType)} (h : LinkSigs σ pre lk ks hid) (hx : σ.ids x = none)
    (ho : (old = none ∨ old = some []) ∧ (old ≠ none → tys = []))
    (hd : dfn = true ↔ x ∈ pre'.map (·.1))
    (hp : ∀ y, y ≠ x → (y ∈ pre.map (·.1) ↔ y ∈ pre'.map (·.1))) :
    LinkSigs (σ.bind x (.fn x ret tys v)) pre' ((x, x, b) :: lk)
      (ks ++ [(x, .function ret tys v, dfn, old, 0, b, false)]) hid := by
  have hne : ∀ k ∈ ks, k.1 ≠ x := fun k hk he => by
    have := (h.keys k hk).isSome
    rw [he, hx] at this
    cases this
  refine ⟨fun l hl => ?_, fun y hy => ?_, fun k hk => ?_, ?_, fun y g r ps v hy => ?_⟩
  · rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨rfl, by simp [PEnv.bind]⟩
    · obtain ⟨h2, h3⟩ := h.links l hl
      exact ⟨h2, h3.imp_left bind_isSome⟩
  · by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · intro hy' hy''
      simp only [PEnv.bind, hyx, ↓reduceIte] at hy hy' hy''
      simp only [List.lookup, beq_false_of_ne hyx]
      exact h.linked y hy hy' hy''
  · rcases List.mem_append.1 hk with hk | hk
    · exact (h.keys k hk).bind (hne k hk) (hp _ (hne k hk))
    · simp only [List.mem_singleton] at hk
      subst hk
      exact ⟨ho.1, rfl, rfl, ⟨ret, tys, v, by simp [PEnv.bind], rfl, ho.2⟩, hd⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    exact hne k hk
  · by_cases hyx : y = x
    · subst hyx; simp
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      rw [List.map_append]
      exact List.mem_append_left _ (h.keyOf y g r ps v hy)

/-- A new identifier `x` declared at file scope as an object with
external linkage (§6.2.2p5, §6.9.2): a new link. -/
theorem LinkSigs.obj {σ : PEnv} {pre : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid : List String} {x : String} {t : CType} {c : Qual}
    {p : Pointer} {b : Bool} (h : LinkSigs σ pre lk ks hid) (hx : σ.ids x = none) :
    LinkSigs (σ.bind x (.obj t c p)) pre ((x, x, b) :: lk) ks hid := by
  have hne : ∀ k ∈ ks, k.1 ≠ x := fun k hk he => by
    have := (h.keys k hk).isSome
    rw [he, hx] at this
    cases this
  refine ⟨fun l hl => ?_, fun y hy => ?_, fun k hk => (h.keys k hk).bind (hne k hk) Iff.rfl,
    h.nodup, fun y g r ps v hy => ?_⟩
  · rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨rfl, by simp [PEnv.bind]⟩
    · obtain ⟨h2, h3⟩ := h.links l hl
      exact ⟨h2, h3.imp_left bind_isSome⟩
  · by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · intro hy' hy''
      simp only [PEnv.bind, hyx, ↓reduceIte] at hy hy' hy''
      simp only [List.lookup, beq_false_of_ne hyx]
      exact h.linked y hy hy' hy''
  · by_cases hyx : y = x
    · subst hyx; simp [PEnv.bind] at hy
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      exact h.keyOf y g r ps v hy

/-- An identifier `x` declared at file scope as an object, declared
again as the object (§6.2.2p2): the links stay. -/
theorem LinkSigs.reobj {σ : PEnv} {pre : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid : List String} {x : String} {t T0 : CType} {c c0 : Qual}
    {p p0 : Pointer} (h : LinkSigs σ pre lk ks hid) (hx : σ.ids x = some (.obj T0 c0 p0)) :
    LinkSigs (σ.bind x (.obj t c p)) pre lk ks hid := by
  have hne : ∀ k ∈ ks, k.1 ≠ x := fun k hk he => by
    obtain ⟨n, ty, dfd, old, u, int, inl⟩ := k
    obtain ⟨-, -, -, ⟨r, ps, v, h5, -⟩, -⟩ := h.keys _ hk
    simp only at he
    subst he
    rw [hx] at h5
    cases h5
  refine ⟨fun l hl => ?_, fun y hy => ?_, fun k hk => (h.keys k hk).bind (hne k hk) Iff.rfl,
    h.nodup, fun y g r ps v hy => ?_⟩
  · obtain ⟨h2, h3⟩ := h.links l hl
    exact ⟨h2, h3.imp_left bind_isSome⟩
  · by_cases hyx : y = x
    · subst hyx; intro _ _
      exact h.linked y (by simp [hx]) (fun v e => by simp [hx] at e) (fun t c e => by simp [hx] at e)
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      intro hy' hy''
      simp only [PEnv.bind, hyx, ↓reduceIte] at hy' hy''
      exact h.linked y hy hy' hy''
  · by_cases hyx : y = x
    · subst hyx; simp [PEnv.bind] at hy
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      exact h.keyOf y g r ps v hy

/-- More identifiers of objects the translation unit does not define keep
the links. -/
theorem LinkSigs.mono {σ : PEnv} {pre : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid hid' : List String}
    (h : LinkSigs σ pre lk ks hid) (hm : ∀ y ∈ hid, y ∈ hid') : LinkSigs σ pre lk ks hid' :=
  ⟨fun l hl => by
    obtain ⟨h2, h3⟩ := h.links l hl
    exact ⟨h2, h3.imp_right (hm _)⟩, h.linked, h.keys, h.nodup, h.keyOf⟩

/-- A new identifier `x` declared at file scope with `extern` as an object
the translation unit does not define (`lextObj`, §6.2.2p4, p5): a new
link, of an identifier not in scope. -/
theorem LinkSigs.hide {σ : PEnv} {pre : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid : List String} {x : String}
    (h : LinkSigs σ pre lk ks hid) :
    LinkSigs σ pre ((x, x, false) :: lk) ks (hid ++ [x]) := by
  refine ⟨fun l hl => ?_, fun y hy hy' hy'' => ?_, h.keys, h.nodup, h.keyOf⟩
  · rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨rfl, .inr (by simp)⟩
    · obtain ⟨h2, h3⟩ := h.links l hl
      exact ⟨h2, h3.imp_right (fun h => List.mem_append_left _ h)⟩
  · by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · simp only [List.lookup, beq_false_of_ne hyx]
      exact h.linked y hy hy' hy''

theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: l, hn, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (hn.1 (by rw [he]; exact List.mem_map_of_mem hb')).elim
    · exact (hn.1 (by rw [← he]; exact List.mem_map_of_mem ha')).elim
    · exact nodup_map_inj hn.2 ha' hb' he

theorem map_set_same {α β : Type} {f : α → β} {l : List α} {i : Nat} {a : α} (hi : i < l.length)
    (ha : f a = f l[i]) : (l.set i a).map f = l.map f := by
  rw [List.map_set, ha]
  have : f l[i] = (l.map f)[i]'(by simpa using hi) := by simp
  rw [this, List.set_getElem_self]

/-- An identifier `x` declared again at file scope as the same function
(§6.2.2p5, §6.2.7p2): its declaration becomes `k'`. -/
theorem LinkSigs.old {σ : PEnv} {pre pre' : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid : List String} {x : String} {ret : CType}
    {tys : List CType} {w v : Bool} {i : Nat} {k' : Key} (h : LinkSigs σ pre lk ks hid)
    (hx : σ.ids x = some (.fn x ret tys w)) (hi : i < ks.length) (hki : ks[i].1 = x) (hk' : k'.1 = x)
    (hok : KeyOk (σ.bind x (.fn x ret tys v)) pre' k')
    (hp : ∀ y, y ≠ x → (y ∈ pre.map (·.1) ↔ y ∈ pre'.map (·.1))) :
    LinkSigs (σ.bind x (.fn x ret tys v)) pre' lk (ks.set i k') hid := by
  have hnm : (ks.set i k').map (·.1) = ks.map (·.1) := map_set_same hi (by rw [hk', hki])
  have hσ : ∀ y, ((σ.bind x (.fn x ret tys v)).ids y).isSome = true → (σ.ids y).isSome = true := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simpa [PEnv.bind, hyx] using hy
  have hσf : ∀ y g r ps v', (σ.bind x (.fn x ret tys v)).ids y = some (.fn g r ps v') →
      ∃ g r ps v, σ.ids y = some (.fn g r ps v) := by
    intro y g r ps v hy
    by_cases hyx : y = x
    · subst hyx; exact ⟨_, _, _, _, hx⟩
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      exact ⟨_, _, _, _, hy⟩
  have hσe : ∀ y, (∀ k, (σ.bind x (.fn x ret tys v)).ids y ≠ some (.enumC k)) →
      ∀ v, σ.ids y ≠ some (.enumC v) := by
    intro y hy v hv
    by_cases hyx : y = x
    · subst hyx; rw [hx] at hv; cases hv
    · exact hy v (by simpa [PEnv.bind, hyx] using hv)
  have hσt : ∀ y, (∀ t c, (σ.bind x (.fn x ret tys v)).ids y ≠ some (.tdef t c)) →
      ∀ t c, σ.ids y ≠ some (.tdef t c) := by
    intro y hy t c hv
    by_cases hyx : y = x
    · subst hyx; rw [hx] at hv; cases hv
    · exact hy t c (by simpa [PEnv.bind, hyx] using hv)
  refine ⟨fun l hl => ?_, fun y hy hy' hy'' => h.linked y (hσ y hy) (hσe y hy') (hσt y hy''),
    fun k hk => ?_, by rw [hnm]; exact h.nodup,
    fun y g r ps _ hy => by
      obtain ⟨g', r', ps', v', hy'⟩ := hσf y g r ps _ hy
      rw [hnm]; exact h.keyOf y g' r' ps' v' hy'⟩
  · obtain ⟨h2, h3⟩ := h.links l hl
    exact ⟨h2, h3.imp_left bind_isSome⟩
  · by_cases hkx : k.1 = x
    · have hm : k' ∈ ks.set i k' := List.mem_set (by simpa using hi) k'
      have hn : ((ks.set i k').map (·.1)).Nodup := by rw [hnm]; exact h.nodup
      rw [nodup_map_inj hn hk hm (hkx.trans hk'.symm)]
      exact hok
    · rcases List.mem_or_eq_of_mem_set hk with hk | rfl
      · exact (h.keys k hk).bind hkx (hp _ hkx)
      · exact absurd hk' hkx

/-- The meaning of the calls in the scope of the identifiers at file
scope, outside a function: no call returns (`PEnv.call`). -/
def noCall : String → List SV → Mem → Except Err (Option SV × Mem) := ({ ids := fun _ => none } : PEnv).call

/-- The identifiers `σ` in scope at file scope agree with the
elaborator's state `s`, of a translation unit of the program `FS` whose
objects are `OS`, at `ptrs`: the structure and union types in scope
agree (`FileTags`); each identifier is a function of `FS`, of its type, which the elaborator
binds to the core function of its name, or an object of `OS` at its
pointer, which the elaborator binds to the object of the program of its
name, of its type and qualification (§6.2.1p4, §6.2.2p5, §6.7.3); and
no call returns. -/
structure UScope (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) (σ : PEnv) (s : Elab.St) : Prop where
  edm : s.dm = dm
  guard : s.guard = false
  ft : FileTags dm σ s
  scope : s.ids ≠ []
  dcall : σ.call = noCall
  dfst : σ.fst = fun _ _ => none
  /-- The declarations of a unit see no devices: a run brings them (`LFun.env`). -/
  dpf : σ.pf = {}
  /-- At file scope no object of a block is in scope (§6.2.1p4). -/
  nostat : ∀ y, σ.stats y = none
  /-- Nor is one of the scope of a function's body (`PEnv.file`). -/
  nofile : ∀ y, σ.file y = none
  den : ∀ y d, σ.ids y = some d → (∃ r ps v, d = .fn y r ps v ∧ (ps.length ≤ 8 ∧ (v = true → ps = [])) ∧
      ∃ f, FS.lookup y = some f ∧ f.ret = r ∧ f.tys = ps) ∨
    (∃ t c, d = .obj t c (ptrs y) ∧ y ∈ OS.map (·.name)) ∨ (∃ v, d = .enumC v) ∨
    (∃ t c, d = .tdef t c)
  ids : ∀ y r ps v, σ.ids y = some (.fn y r ps v) →
    s.ids.findSome? (·.lookup y) = some (.func y (.function r ps v))
  oids : ∀ y t c p, σ.ids y = some (.obj t c p) →
    s.ids.findSome? (·.lookup y) = some (.var y { ty := t, const := c.const, volatile := c.volatile } true) ∧
      s.objs.any (·.name == y) = true
  /-- The enumeration constants in scope are those the elaborator binds
  (§6.7.2.2p3). -/
  enum : ∀ y v, σ.ids y = some (.enumC v) → s.ids.findSome? (·.lookup y) = some (.enumConst v)
  /-- The typedef names in scope are those the elaborator binds, to the
  types they name (§6.7.8p3). -/
  tdef : TdOk σ.tds s.ids
  /-- The typedef names in scope name object and function types of the fragment
  (§6.7.8p3, `ltdef`). -/
  tdobj : ∀ y t c, σ.ids y = some (.tdef t c) → tdTy σ.tags t c = true

section
variable {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj}

/-- The elaborator's state agrees with a scope at file scope on the types
of expressions (`SzScope`). -/
theorem UScope.sz {σ : PEnv} {s : Elab.St} (h : UScope dm ptrs FS OS σ s) : SzScope dm σ s :=
  ⟨⟨h.edm, h.enum, h.ft.tagsOk⟩, h.tdef,
    ⟨by rw [h.edm]; exact h.ft.comps, h.ft.tenv, h.ft.bits, h.ft.bitsOk, h.ft.flex, h.ft.quals⟩,
    h.guard, fun x t c p hx => ⟨x, _, true, (h.oids x t c p hx).1, rfl, rfl, rfl⟩⟩

/-- The typedef names in scope name integer, structure, union, pointer
or array types (`UScope.tdobj`). -/
theorem UScope.tdShape {σ : PEnv} {s : Elab.St} (h : UScope dm ptrs FS OS σ s) : TdShape σ.tds := by
  intro y t c hy
  simp only [PEnv.tds] at hy
  split at hy
  · rename_i t' c' he
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact tdTy_shape (h.tdobj y _ _ he)
  · cases hy

/-- An identifier declared as no typedef name keeps the typedef names in
scope naming object types of the fragment. -/
theorem tdobj_bindNon {σ : PEnv}
    (h : ∀ y t c, σ.ids y = some (.tdef t c) → tdTy σ.tags t c = true) (x : String) (d : PDen)
    (hd : ∀ t c, d ≠ .tdef t c) :
    ∀ y t c, (σ.bind x d).ids y = some (.tdef t c) → tdTy (σ.bind x d).tags t c = true := by
  intro y t c hy
  simp only [PEnv.bind] at hy ⊢
  split at hy
  · cases hy; exact absurd rfl (hd t c)
  · exact h y t c hy

theorem UScope.storeOk {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt} (h : UScope dm ptrs FS OS σ s) :
    StoreOk ctx σ.fst := by rw [h.dfst]; exact storeOk_none

theorem UScope.devOk {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt} (h : UScope dm ptrs FS OS σ s) :
    DevOk σ.pf ctx.platform := by rw [h.dpf]; exact DevOk.none _

/-- The identifiers in scope agree with the elaborator's scopes, with
the calls computing what `call'` says, and the functions of the types
`sg` of which a call returns among those of `FS`. -/
theorem UScope.pagrees {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt}
    {call' : String → List SV → Mem → Except Err (Option SV × Mem)} (h : UScope dm ptrs FS OS σ s)
    (ht : TExt σ.tags ctx.tenv) (hcs : CallsAt dm FS ctx call') (hg : GlobalsAt ptrs OS ctx)
    (sg : String → Option (CType × List CType))
    (hsg : ∀ g r ps, sg g = some (r, ps) → ∀ vs m ov m', call' g vs m = .ok (ov, m') →
      ∃ f, FS.lookup g = some f ∧ f.ret = r ∧ f.tys = ps)
    (st : FpStore) (hst : StoreOk ctx st) (pf : Platform) (hpf : DevOk pf ctx.platform) :
    PAgrees dm { σ with ret := s.ret, call := call', sigs := sg, fst := st, pf := pf } s ctx [] := by
  refine ⟨h.edm, h.guard, fun y t c p hy => ?_, fun y v hy => ?_,
    h.ft.tenv, ht, hpf, h.ft.pos, h.ft.bits, h.ft.bitsOk, h.ft.bitsIn,
    h.ft.flex, h.ft.quals, rfl,
    fun y t c p hy => ?_, h.scope, h.ft.tagsOk, fun tag ci h' => ?_,
    fun y g r ps v hy => ?_, h.ft.cnt, by rw [h.edm]; exact h.ft.comps, h.ft.impl,
    by rw [h.edm]; exact h.ft.complete, h.ft.qdef, h.tdef, fun g r ps hgs vs m ov m' hc => by
      obtain ⟨f, hf, rfl, rfl⟩ := hsg g r ps hgs vs m ov m' hc
      obtain ⟨p, hp1, hp2⟩ := hcs g f hf
      exact ⟨p, hp1, by rw [h.edm]; exact hp2⟩,
    fun _ _ => rfl, fun y p hy => (by rw [show σ.stats y = none from h.nostat y] at hy; cases hy), hst,
    fun y t c p hy => (by rw [show σ.file y = none from h.nofile y] at hy; cases hy)⟩
  · change σ.ids y = some (.obj t c p) at hy
    have ho := (h.oids y t c p hy).1
    rcases h.den y _ hy with ⟨r, ps, _, he, -⟩ | ⟨t', c', he, hm⟩ | ⟨v, he⟩ | ⟨_, _, he⟩
    · cases he
    · cases he
      obtain ⟨o, hoo, rfl⟩ := List.mem_map.1 hm
      refine ⟨o.name, { ty := t, const := c.const, volatile := c.volatile }, true, ho, rfl, rfl, rfl, ?_⟩
      simpa using hg o hoo
    · cases he
    · cases he
  · exact h.enum y v hy
  · change σ.ids y = some (.obj t c p) at hy
    exact ⟨y, _, true, (h.oids y t c p hy).1,
      .inr (by simp [Elab.St.isGlobalName, (h.oids y t c p hy).2])⟩
  · rw [h.edm]; exact h.ft.lay tag ci h'
  · change σ.ids y = some (.fn g r ps v) at hy
    rcases h.den y _ hy with ⟨r', ps', v', he, hl, f, hf, hr, hp⟩ | ⟨t', c', he, -⟩ | ⟨v, he⟩ |
      ⟨_, _, he⟩
    · cases he
      obtain ⟨p, hp1, hp2⟩ := hcs y f hf
      refine ⟨p, h.ids y r ps v hy, hl, hp1, ?_⟩
      rw [h.edm, ← hr, ← hp]
      exact hp2
    · cases he
    · cases he
    · cases he

/-- Where no call returns, the calls compute what a core function does
(`CallOk`), whatever it does. -/
theorem noCall_callsAt {ctx : Ctx Stmt}
    (hp : ∀ g f, FS.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p) :
    CallsAt dm FS ctx noCall := fun g f hf => by
  obtain ⟨p, hp⟩ := hp g f hf
  exact ⟨p, hp, fun _ _ _ _ _ _ h => by cases h⟩

end

/-- The constant initializer of the object `o` with static storage
duration (§6.7.9p4) gives the items `items`: they are those
`staticInit` gives for an initializer of the object, of the declared
type `t` that the initializer completes to the type of the object
(`ldim`, §6.7.9p22), of which `o.init` is the initializer without the
braces of a scalar (§6.7.9p11), in a
state of the elaborator whose scopes agree with the identifiers in
scope in the initializer (§6.2.1p7), wherever the objects `OS` and the
functions `FS` of the program are; in a block, in a core environment
`env` that has the objects of the function (`PAgrees.envg`). -/
def StaticAt (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) (o : LObj) (items : List InitItem) : Prop :=
  o.init.isSome = true ∧
  ∀ ctx : Ctx Stmt, ctx.dm = dm → ctx.tenv = o.σ.tags → GlobalsAt ptrs OS ctx →
    (∀ g f, FS.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p) →
    ∃ t i i0 s ty' s' env, o.init = some i ∧ unbraceAt t i0 = i ∧
      ldim dm o.σ.ecs o.σ.tags o.σ.bits t (some i) = o.ty ∧
      staticInit { ty := t, const := o.const, volatile := o.volatile } i0 s = .ok ((items, ty'), s') ∧
      PAgrees dm { o.σ with ret := s.ret } s ctx env

/-- What the elaborator has of the object `o` with static storage
duration of the translation unit (§6.9.2), defined so far if `d`: an
object of its name, type and qualification (§6.7.3), of the unit, with
external linkage (§6.2.2p5), or with internal linkage (§6.2.2p3) and
then of a complete type (§6.9.2p3), of the alignment that its declaration
asks for (§6.7.5p6); with an
initializer or a tentative definition if and only if it is defined so far
(§6.9.2p1, p2); without an initializer, or with the items of its
constant initializer (§6.9.2p1, `StaticAt`), of a complete type
(§6.7.9p22). -/
def ObjOk (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) (g : GlobalObj) (p : LObj × Bool) : Prop :=
  g.name = p.1.name ∧ g.ty = { ty := p.1.ty, const := p.1.const, volatile := p.1.volatile } ∧ g.unit = 0 ∧
    (g.internal = false ∨ lincomplete p.1.ty = false) ∧ g.align = p.1.align ∧
    (g.init.isSome || g.tentative) = p.2 ∧
    ((p.1.init = none ∧ g.init = none) ∨
      (lincomplete p.1.ty = false ∧ ∃ items, g.init = some items ∧ StaticAt dm ptrs FS OS p.1 items))

/-- The objects `gs` of the elaborator are, in order, those of `os`
(`ObjOk`). -/
def ObjsR (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) : List GlobalObj → List (LObj × Bool) → Prop
  | [], [] => True
  | g :: gs, o :: os => ObjOk dm ptrs FS OS g o ∧ ObjsR dm ptrs FS OS gs os
  | _, _ => False

section
variable {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj}

theorem ObjsR.snoc {g : GlobalObj} {o : LObj × Bool} :
    ∀ {gs : List GlobalObj} {os : List (LObj × Bool)}, ObjsR dm ptrs FS OS gs os →
      ObjOk dm ptrs FS OS g o → ObjsR dm ptrs FS OS (gs ++ [g]) (os ++ [o])
  | [], [], _, h1 => ⟨h1, trivial⟩
  | _ :: _, _ :: _, h, h1 => ⟨h.1, ObjsR.snoc h.2 h1⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem ObjsR.names :
    ∀ {gs : List GlobalObj} {os : List (LObj × Bool)}, ObjsR dm ptrs FS OS gs os →
      gs.map (·.name) = os.map (·.1.name)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.1.1, ObjsR.names h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem ObjsR.mem :
    ∀ {gs : List GlobalObj} {os : List (LObj × Bool)}, ObjsR dm ptrs FS OS gs os →
      ∀ g ∈ gs, ∃ o ∈ os, ObjOk dm ptrs FS OS g o
  | [], [], _, _, h => by cases h
  | g' :: _, o :: _, h, g, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨o, List.mem_cons_self .., h.1⟩
    · obtain ⟨o', h1, h2⟩ := ObjsR.mem h.2 g hm
      exact ⟨o', List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

end

/-- The elaborator's state after the external declarations before the
next one, with the function definitions `pre` and the objects `opre`
among them, of the program of the functions `FS` and the objects `OS`,
at `ptrs`, with the identifiers `σ` at file scope (§6.2.1p4): the scopes
agree (`UScope`); one translation unit, at file scope; each function
in scope is declared with external
linkage (§6.2.2p5), and defined if `pre` defines it (§6.9.1,
`LinkSigs`); the core functions are, in order, those of the definitions
`pre`; and the objects of the program are, in order, those of `opre`
(`ObjsR`), each in scope. The functions of `pre` and the objects of
`opre` are in the scope of some of the structure and union types of
`σ`, those defined before them (§6.2.1p4, p7). -/
structure UInv (dm : DataModel) (ptrs : String → Pointer) (FS pre : List (String × LFun))
    (OS : List LObj) (opre : List (LObj × Bool)) (σ : PEnv) (s : Elab.St) : Prop extends
    UScope dm ptrs FS OS σ s where
  multi : s.multi = false
  unit : s.unit = 0
  one : s.ids.length ≤ 1
  ls : LinkSigs σ pre s.links (s.funSigs.toList.map sigKey) (opre.map (·.1.name))
  bound : ∀ y ∈ pre.map (·.1), ∃ r ps v, σ.ids y = some (.fn y r ps v)
  funs : FunsR dm ptrs FS OS s.funs.toList pre
  units : s.funUnits.toList = pre.map fun _ => 0
  objs : ObjsR dm ptrs FS OS s.objs.toList opre
  /-- The objects are in scope, or are objects the translation unit does
  not define (`lextObj`), whose identifiers denote no object or function. -/
  obound : ∀ o ∈ opre, σ.ids o.1.name = some (.obj o.1.ty o.1.qual (ptrs o.1.name)) ∨
    ((∀ t c p, σ.ids o.1.name ≠ some (.obj t c p)) ∧
      (∀ g r ps v, σ.ids o.1.name ≠ some (.fn g r ps v)) )
  ftags : ∀ yf ∈ pre, TExt (tagsF dm yf.2.σ yf.2.params yf.2.quals yf.2.body).tags σ.tags ∧
    ∀ ci ∈ yf.2.σ.tags, 0 < ci.size
  otags : ∀ o ∈ opre, TExt o.1.σ.tags σ.tags
  /-- The objects have distinct identifiers (§6.2.2p2). -/
  onodup : (opre.map (·.1.name)).Nodup

section
variable {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj} {E : TypeEnv}

/-- A context of the structure and union types `E` where each function
of `FS` is at a pointer, for calls that never return (§6.5.2.2), and
each object of `OS` at its pointer: with it the elaborator's state after
a definition is known whatever the calls compute. -/
def dummyCtx (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) (E : TypeEnv) : Ctx Stmt :=
  { dm := dm, tenv := E, globals := OS.map fun o => (o.name, ptrs o.name),
    funPtrs := FS.map fun yf => (yf.1, default), funcs := [], mainName := "main" }

theorem lookup_map_self (f : String → Pointer) :
    ∀ (l : List String) (y : String), y ∈ l → (l.map fun x => (x, f x)).lookup y = some (f y)
  | [], _, h => by cases h
  | a :: l, y, h => by
    by_cases hy : y = a
    · subst hy; simp []
    · simp only [List.map_cons, List.lookup, beq_false_of_ne hy]
      exact lookup_map_self f l y (by simpa [hy] using h)

theorem dummy_globals : GlobalsAt ptrs OS (dummyCtx dm ptrs FS OS E) := fun o ho => by
  have := lookup_map_self ptrs (OS.map (·.name)) o.name (List.mem_map_of_mem ho)
  simpa [dummyCtx, List.map_map, Function.comp_def] using this

theorem dummy_ptrs : ∀ g f, FS.lookup g = some f →
    ∃ p, (dummyCtx dm ptrs FS OS E).funPtrs.lookup g = some p := fun g f hf => by
  refine ⟨default, ?_⟩
  show (FS.map fun yf => (yf.1, (default : Pointer))).lookup g = some default
  rw [lookup_map_const, hf]
  rfl

theorem dummy_callsAt :
    CallsAt dm FS (dummyCtx dm ptrs FS OS E) fun _ _ _ => .error .unseq := by
  intro g f hf
  obtain ⟨p, hp⟩ := dummy_ptrs (dm := dm) (ptrs := ptrs) (OS := OS) (E := E) g f hf
  exact ⟨p, hp, fun _ _ _ _ _ _ h => by cases h⟩

theorem constFree_ret (σ : PEnv) (r : CType) {n : Nat} {t : CType} :
    constFree { σ with ret := r } n t = constFree σ n t := by
  induction n generalizing t <;> simp [constFree, *]

theorem castCl_ret (σ : PEnv) (r : CType) : castCl { σ with ret := r } = castCl σ := rfl

theorem callCl_ret (σ : PEnv) (r : CType) : callCl { σ with ret := r } = callCl σ := rfl

theorem vcallB_ret (σ : PEnv) (r : CType) : vcallB { σ with ret := r } = vcallB σ := rfl

theorem nullConst_ret (σ : PEnv) (r : CType) (e : Ast.Expr) :
    nullConst dm { σ with ret := r } e = nullConst dm σ e :=
  nullConst_congr dm σ (σ' := { σ with ret := r }) (fun _ => rfl) rfl e

theorem voidNull_ret (σ : PEnv) (r : CType) (e : Ast.Expr) :
    voidNull dm { σ with ret := r } e = voidNull dm σ e :=
  voidNull_congr dm σ (σ' := { σ with ret := r }) (fun _ => rfl) rfl e

/-- The type of an expression does not depend on the return type of the
function it is in (§6.5). -/
theorem bfOf_ret (σ : PEnv) (r : CType) : bfOf dm { σ with ret := r } = bfOf dm σ := rfl
theorem member_ret (σ : PEnv) (r : CType) : ({ σ with ret := r } : PEnv).member? = σ.member? :=
  member_congr rfl rfl rfl rfl
theorem rvMem_ret (σ : PEnv) (r : CType) : rvMem dm { σ with ret := r } = rvMem dm σ :=
  rvMem_congr dm (member_ret σ r) rfl
theorem rvCl_ret (σ : PEnv) (r : CType) : rvCl dm { σ with ret := r } = rvCl dm σ :=
  rvCl_congr dm (member_ret σ r) rfl (bfOf_congr rfl rfl rfl)
theorem rvBit_ret (σ : PEnv) (r : CType) : rvBit dm { σ with ret := r } = rvBit dm σ :=
  rvBit_congr dm rfl (bfOf_congr rfl rfl rfl)
theorem flexOf_ret (σ : PEnv) (r : CType) : ({ σ with ret := r } : PEnv).flexOf? = σ.flexOf? := rfl

theorem flexAddr_ret (σ : PEnv) (r : CType) : flexAddr dm { σ with ret := r } = flexAddr dm σ := rfl

theorem aggVal_ret (σ : PEnv) (r : CType) : aggVal dm { σ with ret := r } = aggVal dm σ :=
  aggVal_congr dm rfl
theorem trailOk_ret (σ : PEnv) (r : CType) : trailOk dm { σ with ret := r } = trailOk dm σ := trailOk_congr rfl
theorem tds_ret (σ : PEnv) (r : CType) : PEnv.tds { σ with ret := r } = σ.tds := rfl
theorem lvWay_withRet (σ : PEnv) (r : CType) : lvWay { σ with ret := r } = lvWay σ := lvWay_congr rfl
theorem bfTo_withRet (σ : PEnv) (r : CType) : bfTo { σ with ret := r } = bfTo σ := bfTo_congr rfl fun _ => rfl
theorem placeFor_withRet (σ : PEnv) (r : CType) : placeFor { σ with ret := r } = placeFor σ := rfl

theorem volPlace_withRet (σ : PEnv) (r : CType) : volPlace { σ with ret := r } = volPlace σ := rfl
theorem nfId_withRet (σ : PEnv) (r : CType) : nfId { σ with ret := r } = nfId σ := rfl
theorem fasgOk_withRet (σ : PEnv) (r : CType) : fasgOk { σ with ret := r } = fasgOk σ := fasgOk_congr rfl
theorem widePtr_withRet (σ : PEnv) (r : CType) : widePtr { σ with ret := r } = widePtr σ := rfl
theorem placePtr_withRet (σ : PEnv) (r : CType) : placePtr { σ with ret := r } = placePtr σ := rfl

theorem stashPtr_withRet (σ : PEnv) (r : CType) : stashPtr { σ with ret := r } = stashPtr σ := rfl

theorem scratchPtr_withRet (σ : PEnv) (r : CType) : scratchPtr { σ with ret := r } = scratchPtr σ := rfl

theorem bfAsg_ret (σ : PEnv) (r : CType) : bfAsg dm { σ with ret := r } = bfAsg dm σ := bfAsg_congr rfl

theorem bfAsgA_ret (σ : PEnv) (r : CType) : bfAsgA dm { σ with ret := r } = bfAsgA dm σ := rfl

theorem unitPtr_withRet (σ : PEnv) (r : CType) : unitPtr { σ with ret := r } = unitPtr σ := rfl

theorem bfOfV_withRet (σ : PEnv) (r : CType) : bfOfV dm { σ with ret := r } = bfOfV dm σ := bfOfV_congr rfl rfl rfl

theorem bfLhs_ret (σ : PEnv) (r : CType) : bfLhs dm { σ with ret := r } = bfLhs dm σ := bfLhs_congr rfl rfl rfl

theorem qty_lit_ret (σ : PEnv) (r : CType) {specs : List Ast.Spec} {d : Ast.Declarator}
    {items : List Ast.InitItem} {b : Bool} (ih : (∃ t c p, d.name?.bind σ.ids = some (.obj t c p)) →
      qtyTab dm { σ with ret := r } items = qtyTab dm σ items) :
    qty dm { σ with ret := r } (.compound (.mk specs d) items b) =
      qty dm σ (.compound (.mk specs d) items b) :=
  qty_lit_congr (σ := σ) (σ' := { σ with ret := r }) (fun _ => rfl) rfl rfl rfl
    (fun e => nullConst_ret σ r e) (fun e => voidNull_ret σ r e) ih

theorem fnDes_ret (σ : PEnv) (r : CType) : fnDes { σ with ret := r } = fnDes σ :=
  fnDes_congr σ fun _ => rfl

theorem genOk_ret (σ : PEnv) (r : CType) : genOk { σ with ret := r } = genOk σ := rfl
theorem genIx_ret (σ : PEnv) (r : CType) : genIx { σ with ret := r } = genIx σ := rfl

set_option maxHeartbeats 1000000 in
theorem qty_ret (σ : PEnv) (r : CType) (e : Ast.Expr) : qty dm { σ with ret := r } e = qty dm σ e := by
  induction e using qty.induct (dm := dm) (σ := σ)
    (motive_2 := fun as => qtyGen dm { σ with ret := r } as = qtyGen dm σ as)
    (motive_3 := fun as => qtyTrail dm { σ with ret := r } as = qtyTrail dm σ as)
    (motive_4 := fun items => qtyTab dm { σ with ret := r } items = qtyTab dm σ items)
    (motive_5 := fun e => bfLV dm { σ with ret := r } e = bfLV dm σ e)
    (motive_6 := fun e => volIn dm { σ with ret := r } e = volIn dm σ e)
    (motive_7 := fun e => bfL dm { σ with ret := r } e = bfL dm σ e)
    (motive_8 := fun o as ts => qtyArgs dm { σ with ret := r } o as ts = qtyArgs dm σ o as ts)
    (motive_9 := fun as => qtyProm dm { σ with ret := r } as = qtyProm dm σ as) <;>
    first
    | (rw [bfL, bfL]; simp_all [bfLhs_ret, placePtr_withRet]; done)
    | (rw [bfL.eq_def, bfL.eq_def]; split <;> simp_all; done)
    | (rw [bfLV, bfLV]; simp_all [bfOfV_withRet, placePtr_withRet]; done)
    | (rw [bfLV.eq_def, bfLV.eq_def]; split <;> simp_all; done)
    | (rw [qtyTrail, qtyTrail]; done)
    | (rw [qtyProm, qtyProm]; done)
    | (rw [qtyProm, qtyProm]; simp_all; done)
    | (rw [qtyTrail, qtyTrail]; simp_all [trailOk_ret]; done)
    | (rw [volIn, volIn]; simp_all [tds_ret, bfOfV_withRet]; done)
    | (rename_i ih; simp only [volIn, ih]; rename_i h0 h1 h2; simp only [h0, h1, h2, ↓reduceIte]; done)
    | (rename_i h ih1 ih2; simp only [volIn, ih1, ih2]; simp [h]; done)
    | (rw [volIn.eq_def, volIn.eq_def]; split <;> simp_all; done)
    -- a generic selection
    | (simp only [qty, genOk_ret, genIx_ret, *]; done)
    -- a compound literal
    | (apply qty_lit_ret; first | exact fun _ => by assumption | exact fun ⟨t, c, p, h⟩ => by simp_all)
    | (rw [qtyGen, qtyGen]; simp_all; done)
    | (rw [qtyTab, qtyTab]; simp_all; done)
    | (rw [qty, qty]; simp_all [castCl_ret, constFree_ret, nullConst_ret, callCl_ret,
        voidNull_ret, bfOf_ret, bfOfV_withRet, unitPtr_withRet, bfAsg_ret, bfAsgA_ret, scratchPtr_withRet, placePtr_withRet, placeFor_withRet, volPlace_withRet, stashPtr_withRet, widePtr_withRet, member_ret, flexOf_ret, rvMem_ret, rvCl_ret, fnDes_ret,
        tds_ret, lvWay_withRet, fasgOk_withRet, bfTo_withRet]; done)
    -- an assignment to a bit-field, one of two kinds (`bfL`, `bfLV`)
    | (simp only [qty, bfAsgA_ret, bfAsg_ret, bfTo_withRet, unitPtr_withRet, ↓reduceIte, *]; done)
    | (rename_i hop _ _ hX hC i3 i2 i1
       simp only [qty, bfAsgA_ret, bfAsg_ret, bfTo_withRet, unitPtr_withRet, hop, i1, i2, i3, hX, ↓reduceIte]
       simp only [hC]; done)
    -- the comma operator, whose left operand is a void expression
    | (rw [qty_comma, qty_comma]; (try simp only [discOk_voidArg_cast]); simp_all [discOk,
        vcallOk_callId, vcallOk_not, voidArg_not, qty_callId, castCl_ret, callCl_ret,
        vcallB_ret]; done)
    -- not by `rfl`, which would have to unfold `qty` in both environments: an
    -- independent checker (scripts/check-independent.sh) runs over its limits
    | (rw [qty, qty]; done)
    | (rw [volIn, volIn]; done)
    | (rw [qtyGen, qtyGen]; done)
    | (rw [qtyTab, qtyTab]; done)
    | (rw [qtyArgs, qtyArgs]; done)
    | (simp only [qtyArgs]; simp_all [nullConst_ret, voidNull_ret]; done)
    | (rw [qtyArgs.eq_def, qtyArgs.eq_def]; split <;> simp_all [nullConst_ret, voidNull_ret]; done)
    | (rename_i as ts _ _; cases as <;> cases ts <;> simp_all [qtyArgs]; done)
    | (rw [qty.eq_def, qty.eq_def]; try (split <;> simp_all)
       -- the catch-all case, against a comma whose left operand is a cast of a call
       all_goals try (rename_i h; exact (h _ _ _ _ rfl rfl rfl rfl).elim)
       -- and against a compound literal
       all_goals try (rename_i h; exact absurd (((h _ _ _).1 rfl rfl rfl).symm.trans
         ((h _ _ _).2 rfl rfl rfl)) (by decide)))

theorem linitSOk_ret (σ : PEnv) (r : CType) {t : CType} {i : Ast.Init} :
    linitSOk dm { σ with ret := r } t i = linitSOk dm σ t i := by
  have e : linitOk dm { σ with ret := r } = linitOk dm σ := by
    funext t e; simp [linitOk, qty_ret, nullConst_ret, voidNull_ret]
  have e2 : lok dm { σ with ret := r } = lok dm σ := by
    funext t e'; simp only [lok, e]
  cases i with
  | expr e' => simp only [linitSOk, e, qty_ret]
  | list items b => simp only [linitSOk, e2, qty_ret]; rfl

/-- The constant initializer of an object, elaborated in a state whose
scopes agree with the identifiers in scope there (§6.2.1p7), keeps what
the elaboration of an expression keeps. -/
theorem UScope.static (hs : PSane dm) {σ : PEnv} {s : Elab.St} (h : UScope dm ptrs FS OS σ s)
    {t T : CType} {c : Qual} {i0 : Ast.Init} (hT : ldim dm σ.ecs σ.tags σ.bits t (some (unbraceAt t i0)) = T)
    (hot : objTy σ.tags T = true)
    (hio : linitSOk dm σ T (unbraceAt t i0) = true) (hst : lstaticOk σ.tags T (unbraceAt t i0) = true)
    {items : List InitItem} {ty' : CType}
    {s' : Elab.St} (he : staticInit { ty := t, const := c.const, volatile := c.volatile } i0 s = .ok ((items, ty'), s')) :
    ty' = T ∧ ∃ s1 refs, PKeeps s s1 ∧ s' = { s1 with refs := refs } := by
  have ha := h.pagrees (ctx := dummyCtx dm ptrs FS OS σ.tags) (call' := noCall) (TExt.refl _)
    (noCall_callsAt dummy_ptrs) dummy_globals σ.sigs
      (fun _ _ _ _ _ _ _ _ h => by cases h) σ.fst h.storeOk σ.pf h.devOk
  exact staticInit_state (σ := { σ with ret := s.ret, call := noCall }) hs rfl ha hT hot
    ((linitSOk_call (dm := dm) { σ with ret := s.ret } noCall σ.sigs σ.fst σ.pf).trans
      ((linitSOk_ret σ s.ret).trans hio)) hst he

/-- The scopes of a state agree as `UScope` says: the constant
initializer elaborated there has what `StaticAt` asks. -/
theorem UScope.staticAt {σ : PEnv} {s : Elab.St} (h : UScope dm ptrs FS OS σ s) {o : LObj}
    (hσ : o.σ = σ) {t : CType} {i : Ast.Init} (hi : o.init = some i) {i0 : Ast.Init}
    (hu : unbraceAt t i0 = i) (hT : ldim dm o.σ.ecs o.σ.tags o.σ.bits t (some i) = o.ty)
    {items : List InitItem} {ty' : CType} {s' : Elab.St}
    (he : staticInit { ty := t, const := o.const, volatile := o.volatile } i0 s = .ok ((items, ty'), s')) :
    StaticAt dm ptrs FS OS o items := by
  refine ⟨by rw [hi]; rfl, fun ctx _ ht hg hp => ⟨t, i, i0, s, ty', s', [], hi, hu, hT, he, ?_⟩⟩
  have := h.pagrees (by rw [← hσ, ← ht]; exact TExt.refl _) (noCall_callsAt hp) hg σ.sigs
    (fun _ _ _ _ _ _ _ _ h => by cases h) σ.fst h.storeOk σ.pf h.devOk
  rw [hσ]
  rwa [← h.dcall] at this

end

/-- The elaborator's state at the next external declaration. -/
theorem UInv.line {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj} {opre : List (LObj × Bool)}
    {σ : PEnv} {s : Elab.St} (l : Nat) (h : UInv dm ptrs FS pre OS opre σ s) :
    UInv dm ptrs FS pre OS opre σ { s with line := l } :=
  ⟨⟨h.edm, h.guard, h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h.scope, h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, h.den,
    h.ids, h.oids, h.enum, h.tdef, h.tdobj⟩, h.multi, h.unit, h.one, h.ls, h.bound, h.funs, h.units,
    h.objs, h.obound, h.ftags, h.otags, h.onodup⟩

/-- No object of the translation unit has the identifier `x` that denotes
no object, if `x` denotes a function or is no identifier of an object the
unit does not define. -/
theorem UInv.ne_of {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj}
    {opre : List (LObj × Bool)} {σ : PEnv} {s : Elab.St} {x : String}
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : ∀ t c p, σ.ids x ≠ some (.obj t c p))
    (hk : (∃ g r ps v, σ.ids x = some (.fn g r ps v)) ∨ lknown opre x = false) :
    ∀ o ∈ opre, o.1.name ≠ x := fun o ho he => by
  rcases h.obound o ho with ht | ⟨-, ht⟩
  · rw [he] at ht; exact hx _ _ _ ht
  · rcases hk with ⟨g, r, ps, _, hk⟩ | hk
    · rw [he] at ht; exact ht g r ps _ hk
    · have := lknown_of ho
      rw [he, hk] at this
      cases this

/-- The objects of the translation unit keep their identifiers' meanings
when an identifier none of them has is declared. -/
theorem UInv.obound_bind {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj}
    {opre : List (LObj × Bool)} {σ : PEnv} {s : Elab.St} {x : String} {d : PDen}
    (h : UInv dm ptrs FS pre OS opre σ s) (hne : ∀ o ∈ opre, o.1.name ≠ x) :
    ∀ o ∈ opre, (σ.bind x d).ids o.1.name = some (.obj o.1.ty o.1.qual (ptrs o.1.name)) ∨
      ((∀ t c p, (σ.bind x d).ids o.1.name ≠ some (.obj t c p)) ∧
        (∀ g r ps v, (σ.bind x d).ids o.1.name ≠ some (.fn g r ps v)) ) :=
  fun o ho => by simp only [PEnv.bind, hne o ho, ↓reduceIte]; exact h.obound o ho

/-- The objects of the translation unit keep their identifiers' meanings
when an identifier that denotes no object is declared as neither an
object nor a function. -/
theorem UInv.obound_bindNon {ptrs : String → Pointer} {FS pre : List (String × LFun)}
    {OS : List LObj} {opre : List (LObj × Bool)} {σ : PEnv} {s : Elab.St} {x : String}
    {d : PDen} (h : UInv dm ptrs FS pre OS opre σ s) (hx : ∀ t c p, σ.ids x ≠ some (.obj t c p))
    (hd1 : ∀ t c p, d ≠ .obj t c p) (hd2 : ∀ g r ps v, d ≠ .fn g r ps v) :
    ∀ o ∈ opre, (σ.bind x d).ids o.1.name = some (.obj o.1.ty o.1.qual (ptrs o.1.name)) ∨
      ((∀ t c p, (σ.bind x d).ids o.1.name ≠ some (.obj t c p)) ∧
        (∀ g r ps v, (σ.bind x d).ids o.1.name ≠ some (.fn g r ps v)) ) := fun o ho => by
  by_cases e : o.1.name = x
  · rcases h.obound o ho with ht | -
    · rw [e] at ht; exact absurd ht (hx _ _ _)
    · right
      simp only [PEnv.bind, e, ↓reduceIte]
      exact ⟨fun t c p h => hd1 t c p (Option.some.inj h), fun g r ps _ h => hd2 _ _ _ _ (Option.some.inj h)⟩
  · simp only [PEnv.bind, e, ↓reduceIte]; exact h.obound o ho

/-- The function definition of the identifier `x` with the return type
`ret`, the parameters `params` and the body `body`, in the scope `σ` and
of itself (§6.2.1p4, §6.9.1), without a prototype when `v`, whose frame takes `fr` (§5.2.4.1), whose
parameters have the qualifiers `cs` and `rs` are declared with `register`,
and whose blocks declare the objects `lfunStats` with static storage
duration, at `ptrs` (§6.2.4p3). -/
def LFun.ofDef (dm : DataModel) (ptrs : String → Pointer) (σ : PEnv) (x : String) (ret : CType)
    (params : List (String × CType)) (v : Bool) (body : List Ast.BlockItem) (fr : Nat) (cs : List (String × Qual)) (rs : List String) :
    LFun :=
  { σ := (σ.bind x (.fn x ret (params.map (·.2)) v)).withStats ptrs
      (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body)
    ret := ret, params := params, body := body, frame := fr, quals := cs, regs := rs }

/-- The objects of the program keep their core names as the functions'
declarations change, if their core names stay. -/
theorem any_name_sigKey {a b : Array FunSig} (h : a.toList.map sigKey = b.toList.map sigKey)
    (n : Ident) : a.any (·.name == n) = b.any (·.name == n) := by
  have hm : a.toList.map (·.name) = b.toList.map (·.name) := by
    have := congrArg (List.map (·.1)) h
    simpa [List.map_map, Function.comp_def, sigKey] using this
  rw [← Array.any_toList, ← Array.any_toList]
  have e : ∀ l : List FunSig, l.any (·.name == n) = (l.map (·.name)).any (· == n) := by
    intro l; simp [List.any_map, Function.comp_def]
  rw [e, e, hm]

theorem LinkSigs.ids {σ σ' : PEnv} {pre : List (String × LFun)} {lk : List (String × Ident × Bool)}
    {ks : List Key} {hid : List String} (h : LinkSigs σ pre lk ks hid) (he : σ'.ids = σ.ids) :
    LinkSigs σ' pre lk ks hid := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun l hl => by rw [he]; exact h1 l hl,
    fun y hy hy' hy'' => h2 y (by rw [← he]; exact hy) (by rw [← he]; exact hy')
      (by rw [← he]; exact hy''),
    fun k hk => ?_, h4, fun y g r ps v hy => h5 y g r ps v (by rw [← he]; exact hy)⟩
  obtain ⟨n, ty, dfd, old, u, int, inl⟩ := k
  obtain ⟨e1, e2, e4, ⟨r, ps, v, e5, e6⟩, e7⟩ := h3 _ hk
  exact ⟨e1, e2, e4, ⟨r, ps, v, by rw [he]; exact e5, e6⟩, e7⟩

theorem ObjsR.append {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj} :
    ∀ {gs gs' : List GlobalObj} {os os' : List (LObj × Bool)}, ObjsR dm ptrs FS OS gs os →
      ObjsR dm ptrs FS OS gs' os' → ObjsR dm ptrs FS OS (gs ++ gs') (os ++ os')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

/-- Where no call returns, the agreement of scopes does not depend on the
types of the core program but for those in scope. -/
theorem PAgrees.retenv {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt} {env : C.Env} {E : TypeEnv}
    (h : PAgrees dm σ s { ctx with tenv := E } env) (hc : σ.call = noCall)
    (hf : σ.fst = fun _ _ => none) (ht : TExt σ.tags ctx.tenv) : PAgrees dm σ s ctx env :=
  { h with
    ctenv := ht
    fst := by rw [hf]; exact storeOk_none
    fn := fun x g r ps v hx => by
      obtain ⟨p, h1, h2, h3, -⟩ := h.fn x g r ps v hx
      exact ⟨p, h1, h2, h3, fun _ _ _ _ _ _ e => by rw [hc] at e; cases e⟩
    sigs := fun g r ps hg vs m ov m' e => by rw [hc] at e; cases e }

/-- The objects with static storage duration that the blocks of a function
declare (`StatsR`), wherever the objects and functions of the program
are, are objects of the unit (`ObjsR`), defined, each in its scope
without the pointers of `PEnv.stats`, which no constant expression
names. -/
theorem statsR_objsR {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj}
    {E : TypeEnv} : ∀ {os : List LObj} {gs : List GlobalObj},
    (∀ ctx : Ctx Stmt, ctx.dm = dm → TExt E ctx.tenv → GlobalsAt ptrs OS ctx →
      (∀ g f, FS.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p) → StatsR dm ctx 0 os gs) →
    (∀ o ∈ os, lincomplete o.ty = false ∧ (o.σ.call = noCall ∧ o.σ.fst = fun _ _ => none) ∧ TExt o.σ.tags E) →
    ObjsR dm ptrs FS OS gs ((os.map (·.setStats fun _ => none)).map (·, true))
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ =>
    (h (dummyCtx dm ptrs FS OS E) rfl (TExt.refl _) dummy_globals dummy_ptrs).elim
  | o :: os, g :: gs, h, hf => by
    obtain ⟨hinc, hcl, hte⟩ := hf o (List.mem_cons_self ..)
    refine ⟨?_, statsR_objsR (fun ctx h1 h2 h3 h4 => (h ctx h1 h2 h3 h4).2)
      fun o ho => hf o (List.mem_cons_of_mem _ ho)⟩
    obtain ⟨⟨h1, h2, h3, h4, h6, h7⟩, -⟩ :=
      h (dummyCtx dm ptrs FS OS E) rfl (TExt.refl _) dummy_globals dummy_ptrs
    refine ⟨h1, h2, h3, .inr hinc, h4, by simp [h6], ?_⟩
    rcases h7 with h7 | ⟨t, i, i0, s, ty', s', env, items, hg, hi, -⟩
    · exact .inl h7
    · refine .inr ⟨hinc, items, hg, by simp [LObj.setStats, hi], fun ctx hc ht hG hp => ?_⟩
      obtain ⟨⟨-, -, -, -, -, h7'⟩, -⟩ := h { ctx with tenv := E } hc (TExt.refl _) hG hp
      rcases h7' with ⟨h7', -⟩ | ⟨t, i, i0, s, ty', s', env, items', hg', hi', hu, hT, hst, hpa⟩
      · rw [hi] at h7'; cases h7'
      · rw [hg] at hg'
        cases hg'
        have hpa' := hpa.retenv hcl.1 hcl.2 (by rw [ht]; exact TExt.refl _)
        refine ⟨t, i, i0, s, ty', s', env, hi', hu, hT, hst, ?_⟩
        have hr : o.σ.ret = s.ret := hpa'.ret.symm
        have e : ({ (o.setStats fun _ => none).σ with ret := s.ret } : PEnv) =
            { o.σ with stats := fun _ => none } := by rw [← hr]; rfl
        rw [e]
        exact { hpa' with stat := fun _ _ h => by cases h }

section
variable {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj}
  {opre : List (LObj × Bool)}

theorem ObjsR.get :
    ∀ {gs : List GlobalObj} {os : List (LObj × Bool)}, ObjsR dm ptrs FS OS gs os →
      ∀ i (hi : i < gs.length), ∃ ho : i < os.length, ObjOk dm ptrs FS OS gs[i] os[i]
  | [], [], _, _, hi => absurd hi (by simp)
  | _ :: _, _ :: _, h, 0, _ => ⟨by simp, h.1⟩
  | _ :: _, _ :: _, h, i + 1, hi => by
    obtain ⟨ho, hk⟩ := ObjsR.get h.2 i (by simpa using hi)
    exact ⟨by simpa using ho, hk⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- What the state has of an identifier `x` declared before as an
object (§6.2.2p2): its linkage, no function of its name, and the
declaration of the object, which `opre` has at the same place. -/
theorem UInv.declaredObj {σ : PEnv} {s : Elab.St} {x : String} {T0 : CType} {c : Qual}
    {p0 : Pointer} (h : UInv dm ptrs FS pre OS opre σ s) (hx : σ.ids x = some (.obj T0 c p0)) :
    (∃ b, s.links.lookup x = some (x, b)) ∧ s.funIdx x = none ∧
      s.ids.findSome? (·.lookup x) = some (.var x { ty := T0, const := c.const, volatile := c.volatile } true) ∧
      ∃ i, s.objIdx x = some i ∧ ∃ (hi : i < s.objs.size) (ho : i < opre.length),
        s.objs[i].name = x ∧ opre[i].1.name = x ∧ ObjOk dm ptrs FS OS s.objs[i] opre[i] ∧
        (∀ j (hj : j < opre.length), j ≠ i → opre[j].1.name ≠ x) := by
  have hsx : (σ.ids x).isSome = true := by simp [hx]
  obtain ⟨hids, hany⟩ := h.oids x T0 c p0 hx
  refine ⟨?_, ?_, hids, ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
      (h.ls.linked x hsx (fun v e => by rw [hx] at e; cases e) (fun t c e => by rw [hx] at e; cases e))
    obtain ⟨h2, -⟩ := h.ls.links _ (lookup_mem hv)
    obtain ⟨cx, ix⟩ := v
    simp only at h2
    subst h2
    exact ⟨ix, hv⟩
  · unfold Elab.St.funIdx
    rw [Array.findIdx?_eq_none_iff]
    intro g hg
    have hk : sigKey g ∈ s.funSigs.toList.map sigKey :=
      List.mem_map_of_mem (Array.mem_toList_iff.2 hg)
    have hko := h.ls.keys _ hk
    have hne : g.name ≠ x := by
      intro hgx
      obtain ⟨-, -, -, ⟨r, ps, v, h5, -⟩, -⟩ := hko
      change σ.ids g.name = _ at h5
      rw [hgx, hx] at h5
      cases h5
    simp [hne]
  · have hsome : (s.objIdx x).isSome = true := by
      unfold Elab.St.objIdx
      rw [Array.findIdx?_isSome]
      simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany ⊢
      obtain ⟨k, hk, hkx⟩ := hany
      refine ⟨k, hk, hkx, ?_⟩
      obtain ⟨_, hok⟩ := h.objs.get k (by simpa using hk)
      have := hok.2.2.1
      simp only [Array.getElem_toList] at this
      rw [this, h.unit]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hsome
    have hi' := hi
    unfold Elab.St.objIdx at hi'
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi'
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨ho, hok⟩ := h.objs.get i (by simpa using hlt)
    simp only [Array.getElem_toList] at hok
    have hon : opre[i].1.name = x := by rw [← hok.1]; exact hp.1
    refine ⟨i, hi, hlt, ho, hp.1, hon, hok, fun j hj hji hjx => hji ?_⟩
    have hn := h.onodup
    have hj' : j < (opre.map (·.1.name)).length := by simpa using hj
    have ho' : i < (opre.map (·.1.name)).length := by simpa using ho
    exact (List.Nodup.getElem_inj hn (hi := hj') (hj := ho')).1 (by simp [hjx, hon])

/-- The objects in scope at file scope are objects of the program (`FileObjs`). -/
theorem UInv.fileObjs {σ : PEnv} {s : Elab.St} (h : UInv dm ptrs FS pre OS opre σ s) (r : CType) :
    FileObjs { σ with ret := r } s := fun y t c p hy => by
  obtain ⟨hl, -, hid, i, hi, hlt, ho, -, hon, hok, -⟩ := h.declaredObj hy
  refine ⟨hid, by simp [Elab.St.isGlobalName, (h.oids y t c p hy).2], hl, fun hd => ?_⟩
  refine (fileTy_objIdx hd).2 ⟨i, hi, hlt, ?_⟩
  rcases h.obound _ (List.getElem_mem ho) with h1 | ⟨h1, -⟩
  · rw [hon, show σ.ids y = _ from hy] at h1
    cases h1
    exact hok.2.1
  · exact absurd (by rw [hon]; exact hy) (h1 t c p)

end

/-- The elaborator on the next function definition of the translation
unit (§6.9.1), whose linkage and declaration are as `hln` and `hdf` say:
its core function computes it, and the state after it is that after the
definitions before it and it, with its identifier in scope (§6.2.1p4). -/
theorem UInv.stepGen (hs : PSane dm) {ptrs : String → Pointer} {FS pre : List (String × LFun)}
    {OS : List LObj} {opre : List (LObj × Bool)} {σ : PEnv} {s s1 : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {body : List Ast.BlockItem} {x : String}
    {ret : CType} {params : List (String × CType)} {cs : List (String × Qual)} {rs : List String} {v : Bool} (fr : Nat) (h : UInv dm ptrs FS pre OS opre σ s)
    (hv0 : v = true → lnoProto d = true)
    (hd : lfunDecl dm σ.ecs σ.stags σ.tds (lnoStatic specs) (lvoidPars d) = some (x, ret, params, cs))
    (hxo : ∀ t c p, σ.ids x ≠ some (.obj t c p))
    (hxk : (∃ g r ps v, σ.ids x = some (.fn g r ps v)) ∨ lknown opre x = false)
    (hok : lfunOk dm ((σ.bind x (.fn x ret (params.map (·.2)) v)).withStats ptrs
      (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body)) ret params cs body = true)
    (hBs : lstatsOk dm (σ.bind x (.fn x ret (params.map (·.2)) v)) opre (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body) = true)
    (hBO : ∀ o ∈ lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body, o.name ∈ OS.map (·.name))
    (hF : FS.lookup x = some (LFun.ofDef dm ptrs σ x ret params v body fr cs rs))
    {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hlk : ∀ y, y ≠ x → lk.lookup y = s.links.lookup y)
    (hln : ∀ c s', linkName x (lstg specs) true s = .ok (c, s') → c = x ∧ s' = { s with links := lk })
    (hdf : ∀ cs T s', declareFun x x (.function ret (params.map (·.2)) (lnoProto d)) true
      (if lnoProto d then some [] else none) true false false cs
      { s with links := lk } = .ok (T, s') →
      T = .function ret (params.map (·.2)) v ∧ ∃ sg : Array FunSig,
        s' = { s with links := lk, funSigs := sg } ∧ sg.toList.map sigKey = sigs.toList.map sigKey)
    (hfs : ∀ n, s.funSigs.any (·.name == n) = true → sigs.any (·.name == n) = true)
    (hls : LinkSigs (σ.bind x (.fn x ret (params.map (·.2)) v))
      (pre ++ [(x, LFun.ofDef dm ptrs σ x ret params v body fr cs rs)]) lk (sigs.toList.map sigKey)
      (opre.map (·.1.name)))
    (he : elabFun specs d [] body s = .ok ((), s1)) :
    UInv dm ptrs FS (pre ++ [(x, LFun.ofDef dm ptrs σ x ret params v body fr cs rs)]) OS
      (opre ++ (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body).map (·, true))
      (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body) s1 := by
  generalize hBd : lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body = B at *
  let σw : PEnv := σ.withStats ptrs B
  -- the scopes agree with the objects of the blocks at their pointers
  have hPA : ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem))
      (sg : String → Option (CType × List CType)) (st : FpStore), StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → TExt σ.tags ctx.tenv → CallsAt dm FS ctx call' →
      GlobalsAt ptrs OS ctx → (∀ g r ps, sg g = some (r, ps) → ∀ vs m ov m', call' g vs m = .ok (ov, m') →
        ∃ f, FS.lookup g = some f ∧ f.ret = r ∧ f.tys = ps) →
      PAgrees dm { σw with ret := s.ret, call := call', sigs := sg, fst := st, pf := pf } s ctx [] := by
    intro ctx call' sg st hst pf hpf h1 h2 h3 h4
    have h5 := h.pagrees h1 h2 h3 sg h4 st hst pf hpf
    refine { h5 with stat := fun y p hy => ?_ }
    simp only [σw, PEnv.withStats] at hy
    split at hy
    · rename_i hm
      cases hy
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hm
      obtain ⟨o', ho', e⟩ := List.mem_map.1 (hBO o ho)
      rw [← e]; exact h3 o' ho'
    · cases hy
  have hBf : ∀ o ∈ B, (o.σ.call, o.σ.fst) = (σ.call, σ.fst) ∧
      TExt o.σ.tags (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body).tags := by
    rw [← hBd]; exact lfunStats_facts
  obtain ⟨hBk, hBn⟩ := lstatsOk_some hBs
  have ht : TagsOk ({ σw with ret := s.ret } : PEnv).stags s := h.ft.tagsOk
  have hfo : FileObjs { σw with ret := s.ret } s := h.fileObjs s.ret
  have hB : tagsF dm (({ σw with ret := s.ret } : PEnv).bind x (.fn x ret (params.map (·.2)) v))
      params cs body = (({ σw with ret := s.ret } : PEnv).bind x (.fn x ret (params.map (·.2)) v)).withTy
        (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body) :=
    tagsF_sim ((show ({ σw with ret := s.ret } : PEnv).Sim σ from ⟨fun _ => rfl, rfl⟩).bind x rfl)
      params cs body
  have hxB : TExt σ.tags (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body).tags :=
    tagsF_ext (dm := dm) (σ.bind x (.fn x ret (params.map fun p : String × CType => p.2) v)) params cs body
  obtain ⟨p0, hp0, hcall0⟩ := dummy_callsAt (dm := dm) (ptrs := ptrs) (FS := FS) (OS := OS)
    (E := (tagsF dm (σ.bind x (.fn x ret (params.map fun p : String × CType => p.2) v)) params cs body).tags) x _ hF
  have hST := fun (ctx : Ctx Stmt) (hc : ctx.dm = dm) call' ha0 p =>
    elabFun_state (σ0 := { σw with ret := s.ret }) hs x hv0 hd hok ht h.tdef h.tdShape hln hdf hfs he
      (ctx := ctx) (call' := call') (p := p) hc ha0 hfo hlk
  obtain ⟨fd, e0, e1, e2, e3, e4, e5, e7, e8, e9, e10, e11, e12, e13, kty, kun⟩ :=
    hST (dummyCtx dm ptrs FS OS (tagsF dm (σ.bind x (.fn x ret (params.map fun p : String × CType => p.2) v)) params cs body).tags) rfl _ (hPA _ _ σ.sigs σ.fst h.storeOk σ.pf h.devOk hxB dummy_callsAt dummy_globals
        (fun _ _ _ _ _ _ _ _ h => by cases h)) p0
      (by rw [hB]; exact TExt.refl _) hp0 rfl
      (by rw [h.edm]; exact hcall0)
  rw [hB] at kty kun
  obtain ⟨c, fd', hb, hn, hr, hps, hnd, hall⟩ :=
    elabFun_ok (σ0 := { σw with ret := s.ret }) hs fnPtrElab_ok x fr hv0 hd hok ht h.tdef h.tdShape h.edm
      (h.pagrees (ctx := dummyCtx dm ptrs FS OS σ.tags) (call' := noCall) (TExt.refl _)
        (noCall_callsAt dummy_ptrs) dummy_globals σ.sigs
      (fun _ _ _ _ _ _ _ _ h => by cases h) σ.fst h.storeOk σ.pf h.devOk).ice.ofEcs
      (h.pagrees (ctx := dummyCtx dm ptrs FS OS σ.tags) (call' := noCall) (TExt.refl _)
        (noCall_callsAt dummy_ptrs) dummy_globals σ.sigs
      (fun _ _ _ _ _ _ _ _ h => by cases h) σ.fst h.storeOk σ.pf h.devOk).tenv
      (h.pagrees (ctx := dummyCtx dm ptrs FS OS σ.tags) (call' := noCall) (TExt.refl _)
        (noCall_callsAt dummy_ptrs) dummy_globals σ.sigs
      (fun _ _ _ _ _ _ _ _ h => by cases h) σ.fst h.storeOk σ.pf h.devOk).pos
      (fun c s' cn T s'' h4 h5 => by obtain ⟨rfl, rfl⟩ := hln c s' h4; exact (hdf cn T s'' h5).1) he
  rw [e1, Array.back?_push] at hb
  cases hb
  have hcx : c = x := hn.symm.trans e0
  have hfun : FunOk dm ptrs FS OS fd (LFun.ofDef dm ptrs σ x ret params v body fr cs rs) :=
    ⟨hr, hps, hnd, fun ctx call' hc ht' hg hcs st hst pf hpf qs hq => by
      have hte : (tagsF dm (LFun.ofDef dm ptrs σ x ret params v body fr cs rs).σ params cs body).tags =
          (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body).tags := by
        simp only [LFun.ofDef, PEnv.withStats]
        rw [tagsF_sim (stats_sim _ _) params cs body]; rfl
      replace ht' := hte ▸ (show TExt (tagsF dm (LFun.ofDef dm ptrs σ x ret params v body fr cs rs).σ params
        cs body).tags ctx.tenv from ht')
      obtain ⟨p, hp1, hp2⟩ := hcs x _ hF
      rw [show (LFun.ofDef dm ptrs σ x ret params v body fr cs rs) = LFun.mk (σw.bind x (.fn x ret
        (params.map (·.2)) v)) ret params body fr cs rs by simp only [LFun.ofDef, hBd]; rfl]
      exact ((hall ctx call' (sigsOf FS) st pf p hc (hPA ctx call' (sigsOf FS) st hst pf hpf (hxB.trans ht') hcs hg (sigsOf_sigs FS call')) hfo
        (by rw [hB]; exact ht') (by rw [hcx]; exact hp1) hcx
        (by rw [h.edm]; exact hp2)).2 qs hq)⟩
  have hpe : v = true → params = [] := fun e => by
    have hnd : (params.map (·.1)).Nodup := by
      simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.2
    exact (lfunDecl_elabV h.tdShape hs.sane fnPtrElab_ok hd hnd).1 (hv0 e)
  have hlen : (params.map (·.2)).length ≤ 8 := by
    simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simpa using hok.1.1.1.2
  have hgl : ∀ y, s.objs.any (·.name == y) = true → s1.objs.any (·.name == y) = true := by
    intro y hy
    obtain ⟨gs, e, -⟩ := e5 fun _ => none
    rw [← Array.any_toList] at hy ⊢
    rw [e, List.any_append, hy, Bool.true_or]
  -- the objects of the blocks, wherever the objects of the program are
  have hnews : ∃ gs, s1.objs.toList = s.objs.toList ++ gs ∧ ∀ ctx : Ctx Stmt, ctx.dm = dm →
      TExt (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body).tags ctx.tenv →
      GlobalsAt ptrs OS ctx → (∀ g f, FS.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p) →
      StatsR dm ctx 0 (statsI dm (lfunIn (σw.bind x (.fn x ret (params.map (·.2)) v)) ret params cs)
        (fun y => if y ∈ params.map (·.1) then none else some y) body) gs := by
    obtain ⟨gs, e, -⟩ := e5 fun y => if y ∈ params.map (·.1) then none else some y
    refine ⟨gs, e, fun ctx hc ht' hg hp => ?_⟩
    obtain ⟨p, hp1, hp2⟩ := noCall_callsAt (dm := dm) hp x _ hF
    obtain ⟨-, -, -, -, -, -, e5', -⟩ := hST ctx hc noCall (hPA ctx noCall σ.sigs σ.fst h.storeOk σ.pf h.devOk (hxB.trans ht')
        (noCall_callsAt hp) hg (fun _ _ _ _ _ _ _ _ h => by cases h)) p (by rw [hB]; exact ht') hp1 rfl
      (by rw [h.edm]; exact hp2)
    obtain ⟨gs', e', r'⟩ := e5' fun y => if y ∈ params.map (·.1) then none else some y
    rw [e] at e'
    obtain rfl := List.append_cancel_left e'
    rw [h.unit] at r'
    have ec : lfunIn { ({ σw with ret := s.ret } : PEnv).bind x (.fn x ret (params.map (·.2)) v) with
        call := noCall } ret params cs = lfunIn (σw.bind x (.fn x ret (params.map (·.2)) v)) ret params cs := by
      unfold lfunIn
      rw [← h.dcall]; rfl
    rwa [ec] at r'
  obtain ⟨gs, hgs, hSR⟩ := hnews
  have hBe : B = (statsI dm (lfunIn (σw.bind x (.fn x ret (params.map (·.2)) v)) ret params cs)
      (fun y => if y ∈ params.map (·.1) then none else some y) body).map (·.setStats fun _ => none) := by
    have := lfunStats_with (dm := dm) (ptrs := ptrs) (σ := σ.bind x (.fn x ret (params.map (·.2)) v))
      (ret := ret) (params := params) (cs := cs) (body := body)
    rw [hBd] at this
    exact this
  have hobjs : ObjsR dm ptrs FS OS gs (B.map (·, true)) := by
    rw [hBe]
    refine statsR_objsR (E := (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body).tags)
      (fun ctx h1 h2 h3 h4 => hSR ctx h1 h2 h3 h4) (fun o ho => ?_)
    have hm : o.setStats (fun _ => none) ∈ B := by rw [hBe]; exact List.mem_map_of_mem ho
    exact ⟨ldeclOk_lincomplete (hBk _ hm).1.1, ⟨(congrArg (·.1) (hBf _ hm).1).trans h.dcall, (congrArg (·.2) (hBf _ hm).1).trans h.dfst⟩, (hBf _ hm).2⟩
  have hft : FileTags dm (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body) s1 :=
    h.ft.block (kty.peq rfl rfl rfl rfl) (by rw [e9, h.edm]) hxB rfl e11 e13
      (fun y hy => kun y hy)
  refine ⟨⟨by rw [e9, h.edm], by rw [e10, h.guard], hft,
    by rw [e12]; cases s.ids <;> simp [bindIds],
    h.dcall, h.dfst, h.dpf, fun y => h.nostat y, fun y => h.nofile y, fun y dd hy => ?_, fun y r ps v hy => ?_, fun y t c p hy => ?_,
    fun y v hy => ?_,
    by
      rw [PEnv.tds_of_ids (tagsF_ids _ _ _ _ _)]
      exact h.tdef.bindNon x _ (fun _ _ e => by cases e)
        (fun y hyx => by rw [e12, findSome_bindIds h.scope]; simp [hyx]),
    fun y t c hy => by
      simp only [tagsF_ids, PEnv.bind] at hy
      split at hy
      · cases hy
      · exact tdTy_ext hxB (h.tdobj y t c hy)⟩,
    by rw [e8, h.multi], by rw [e7, h.unit],
    by have h1 := h.one; rw [e12]; revert h1; cases s.ids <;> simp [bindIds],
    by
      rw [e3, e4]
      exact (hls.mono fun y hy => by rw [List.map_append]; exact List.mem_append_left _ hy).ids
        (by rw [tagsF_ids]), ?_, ?_, ?_, by rw [hgs]; exact h.objs.append hobjs, fun o ho => ?_,
    fun yf hyf => ?_, fun o ho => ?_, lstatsOk_nodup hBs h.onodup⟩
  · simp only [tagsF_ids, PEnv.bind] at hy
    split at hy
    · rename_i hyx
      subst hyx
      cases hy
      exact .inl ⟨ret, _, _, rfl, ⟨hlen, fun e => by rw [hpe e]; rfl⟩, _, hF, rfl, rfl⟩
    · exact h.den y dd hy
  · rw [e12, findSome_bindIds h.scope]
    simp only [tagsF_ids, PEnv.bind] at hy
    split
    · rename_i hyx
      subst hyx
      simp only [↓reduceIte, Option.some.injEq, PDen.fn.injEq] at hy
      obtain ⟨-, rfl, rfl, rfl⟩ := hy
      rfl
    · rename_i hyx
      simp only [hyx, ↓reduceIte] at hy
      exact h.ids y r ps v hy
  · simp only [tagsF_ids, PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      rw [e12, findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact ⟨(h.oids y t c p hy).1, hgl y (h.oids y t c p hy).2⟩
  · rw [e12, findSome_bindIds h.scope]
    simp only [tagsF_ids, PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      simp only [hyx, ↓reduceIte]
      exact h.enum y v hy
  · intro y hy
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hy
    simp only [tagsF_ids]
    rcases hy with hy | rfl
    · obtain ⟨r, ps, v', hb⟩ := h.bound y hy
      by_cases hyx : y = x
      · subst hyx; exact ⟨ret, params.map (·.2), v, by simp [PEnv.bind]⟩
      · exact ⟨r, ps, v', by simp [PEnv.bind, hyx, hb]⟩
    · exact ⟨ret, params.map (·.2), v, by simp [PEnv.bind]⟩
  · rw [e1, Array.toList_push]
    exact h.funs.snoc e0 hfun
  · rw [e2, Array.toList_push, h.units, h.unit, List.map_append]
    rfl
  · rcases List.mem_append.1 ho with ho | ho
    · rw [tagsF_ids]; exact h.obound_bind (h.ne_of hxo hxk) o ho
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ho
      right
      rw [tagsF_ids]
      have := (hBk b hb).2.2
      exact ⟨fun _ _ _ h => (Option.some_ne_none _ (h.symm.trans this)),
        fun _ _ _ _ h => (Option.some_ne_none _ (h.symm.trans this))⟩
  · rcases List.mem_append.1 hyf with hyf | hyf
    · exact ⟨(h.ftags yf hyf).1.trans hxB, (h.ftags yf hyf).2⟩
    · rw [List.mem_singleton] at hyf
      subst hyf
      refine ⟨?_, h.ft.pos⟩
      simp only [LFun.ofDef, PEnv.withStats]
      rw [tagsF_sim (stats_sim _ _) params cs body]
      exact TExt.refl _
  · rcases List.mem_append.1 ho with ho | ho
    · exact (h.otags o ho).trans hxB
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ho
      exact (hBf b hb).2

theorem lookup_isSome_of_mem {β : Type} :
    ∀ {lk : List (String × β)} {l : String × β}, l ∈ lk → (lk.lookup l.1).isSome = true
  | a :: lk, l, hl => by
    simp only [List.lookup]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.1 hl with rfl | hl
      · simp at hne
      · exact lookup_isSome_of_mem hl

/-- No identifier with linkage has the core name of an identifier
without linkage yet. -/
theorem any_links {lk : List (String × Ident × Bool)} (h : ∀ l ∈ lk, l.2.1 = l.1) {c : Ident}
    (hc : lk.lookup c = none) : lk.any (fun l => l.2.1 == c && l.2.2) = false := by
  rw [List.any_eq_false]
  intro l hl
  have h1 := h l hl
  have h2 := lookup_isSome_of_mem hl
  intro e
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  rw [← h1, e.1, hc] at h2
  cases h2

theorem any_links_cons {lk : List (String × Ident × Bool)} (h : ∀ l ∈ lk, l.2.1 = l.1) {c : Ident}
    (hc : lk.lookup c = none) (b : Bool) : ((c, c, b) :: lk).any (fun l => l.2.1 == c && l.2.2) = b := by
  rw [List.any_cons, any_links h hc]
  simp

section
variable {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj} {opre : List (LObj × Bool)}

/-- No object of the elaborator's state has the core name of an
identifier that is not an object in scope. -/
theorem UInv.objIdx_none {σ : PEnv} {s : Elab.St} {x : String}
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : ∀ t c p, σ.ids x ≠ some (.obj t c p))
    (hk : (∃ g r ps v, σ.ids x = some (.fn g r ps v)) ∨ lknown opre x = false) :
    s.objIdx x = none := by
  unfold Elab.St.objIdx
  rw [Array.findIdx?_eq_none_iff]
  intro g hg
  obtain ⟨o, ho, hok⟩ := h.objs.mem g (Array.mem_toList_iff.2 hg)
  have : g.name ≠ x := by
    rw [hok.1]; intro he
    have hn := h.ne_of hx hk o ho
    exact hn he
  simp [this]

/-- What the state has of an identifier `x` that no declaration before
declares (§6.2.1p4): no linkage, and no declaration of a function or
object of its core name. -/
theorem UInv.fresh {σ : PEnv} {s : Elab.St} {x : String}
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : σ.ids x = none) (hk : lknown opre x = false) :
    s.links.lookup x = none ∧ s.funIdx x = none ∧ s.objIdx x = none ∧
      (∀ b, ((x, x, b) :: s.links).any (fun l => l.2.1 == x && l.2.2) = b) ∧
      x ∉ pre.map (·.1) := by
  have hlx : s.links.lookup x = none := by
    cases hlk : s.links.lookup x with
    | none => rfl
    | some v =>
      rcases (h.ls.links _ (lookup_mem hlk)).2 with h3 | h3
      · simp [hx] at h3
      · obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h3
        have := lknown_of hp
        rw [hpx, hk] at this
        cases this
  refine ⟨hlx, ?_, h.objIdx_none (by simp [hx]) (.inr hk),
    any_links_cons (fun l hl => (h.ls.links l hl).1) hlx,
    fun hm => by obtain ⟨r, ps, v', hb⟩ := h.bound x hm; rw [hx] at hb; cases hb⟩
  · unfold Elab.St.funIdx
    rw [Array.findIdx?_eq_none_iff]
    intro g hg
    have hk : sigKey g ∈ s.funSigs.toList.map sigKey :=
      List.mem_map_of_mem (Array.mem_toList_iff.2 hg)
    have hs := (h.ls.keys _ hk).isSome
    have hne : g.name ≠ x := by
      intro hgx
      change (σ.ids g.name).isSome = true at hs
      rw [hgx, hx] at hs
      cases hs
    simp [hne]

/-- What the state has of an identifier `x` declared before as a
function (§6.2.2p5): its linkage, its declaration, of its type, and its
binding. -/
theorem UInv.declared {σ : PEnv} {s : Elab.St} {x : String}
    {ret : CType} {tys : List CType} {v : Bool} (h : UInv dm ptrs FS pre OS opre σ s)
    (hx : σ.ids x = some (.fn x ret tys v)) :
    (∃ b, s.links.lookup x = some (x, b)) ∧ s.objIdx x = none ∧
      s.ids.findSome? (·.lookup x) = some (.func x (.function ret tys v)) ∧ (tys.length ≤ 8 ∧ (v = true → tys = [])) ∧
      ∃ i, s.funIdx x = some i ∧ ∃ hi : i < s.funSigs.size, s.funSigs[i]!.ty = .function ret tys v ∧
        s.funSigs[i].name = x ∧ s.funSigs[i]! = s.funSigs[i] ∧
        KeyOk σ pre (sigKey s.funSigs[i]) := by
  have hsx : (σ.ids x).isSome = true := by simp [hx]
  refine ⟨?_, h.objIdx_none (by simp [hx]) (.inl ⟨_, _, _, _, hx⟩), h.ids x ret tys v hx, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.ls.linked x hsx (by simp [hx]) (by simp [hx]))
    obtain ⟨h2, -⟩ := h.ls.links _ (lookup_mem hv)
    obtain ⟨c, i⟩ := v
    simp only at h2
    subst h2
    exact ⟨i, hv⟩
  · rcases h.den x _ hx with ⟨_, _, _, he, hl, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he⟩ | ⟨_, _, he⟩
    · cases he; exact hl
    all_goals cases he
  · have hm := h.ls.keyOf x _ _ _ _ hx
    rw [List.map_map] at hm
    obtain ⟨g, hg, hgx⟩ := List.mem_map.1 hm
    change g.name = x at hgx
    have hk := h.ls.keys _ (List.mem_map_of_mem hg)
    have hnd : (s.funSigs.toList.map (·.name)).Nodup := by
      have := h.ls.nodup
      rw [List.map_map] at this
      exact this
    obtain ⟨-, hu, -, ⟨r, ps, v', h5, h6⟩, -⟩ := hk
    change σ.ids g.name = some (.fn g.name r ps v') at h5
    replace h6 := h6.1
    change g.ty = .function r ps v' at h6
    rw [hgx, hx] at h5
    simp only [Option.some.injEq, PDen.fn.injEq, true_and] at h5
    obtain ⟨rfl, rfl, rfl⟩ := h5
    unfold Elab.St.funIdx
    have hs : (s.funSigs.findIdx? fun f => f.name == x && f.unit == s.unit).isSome := by
      rw [Array.findIdx?_isSome, Array.any_eq_true']
      refine ⟨g, Array.mem_toList_iff.1 hg, ?_⟩
      change g.unit = 0 at hu
      simp [hgx, hu, h.unit]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hgi : s.funSigs[i] = g :=
      nodup_map_inj hnd (Array.getElem_mem_toList hlt) hg (hp.1.trans hgx.symm)
    have e : s.funSigs[i]! = s.funSigs[i] := getElem!_pos s.funSigs i hlt
    refine ⟨i, hi, hlt, by rw [e, hgi, h6], by rw [hgi, hgx], e, ?_⟩
    rw [hgi]
    exact h.ls.keys _ (List.mem_map_of_mem hg)

end

theorem sigKey_set {a : Array FunSig} {i : Nat} {v : FunSig} :
    (a.set! i v).toList.map sigKey = (a.toList.map sigKey).set i (sigKey v) := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]

/-- The first declaration of a function, which defines it (§6.9.1): a new declaration of the translation unit. The
parameters declared with `__counted_by` (`cs`), which only the safe
profile reads, do not change the keys. -/
theorem declareFun_newC {x : String} {c : Ident} {ret : CType} {tys : List CType} {s s' : Elab.St}
    {t : CType} {v : Bool} {old : Option (List CType)} {cs : List (Nat × Nat)} (hi : s.funIdx c = none) (ho : s.objIdx c = none)
    (h : declareFun x c (.function ret tys v) true old true false false cs s = .ok (t, s')) :
    t = .function ret tys v ∧ ∃ sg : Array FunSig, s' = { s with funSigs := sg } ∧
      sg.toList.map sigKey = (s.funSigs.push { defSig c
      (.function ret tys v) s.unit (s.links.any fun l => l.2.1 == c && l.2.2) with old := old }).toList.map sigKey := by
  unfold declareFun at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, ho, hi] at h
  esimp h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, _, rfl, ?_⟩
  simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
  rfl

/-- `declareFun_old` with parameters declared with `__counted_by`
(`cs`), which only the safe profile reads: the keys are the same. -/
theorem declareFun_oldC {x : String} {c : Ident} {r : CType} {ps : List CType} {w v dfn : Bool} {old : Option (List CType)} {s s' : Elab.St}
    {t : CType} {i : Nat} {cs : List (Nat × Nat)} (ho : s.objIdx c = none) (hi : s.funIdx c = some i)
    (hty : s.funSigs[i]!.ty = .function r ps w) (hw : w = true → ps = [])
    (h : declareFun x c (.function r ps v) dfn old true false false cs s = .ok (t, s')) :
    t = .function r ps (w && v) ∧ ∃ sg : Array FunSig, s' = { s with funSigs := sg } ∧
      sg.toList.map sigKey = (s.funSigs.set! i (updSig s.funSigs[i]! (.function r ps (w && v)) dfn old)).toList.map sigKey := by
  unfold declareFun at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, ho, hi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  rcases iteS_ok' h with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h err_bind_ok
  rcases iteS_ok h with h | h
  · exact absurd h err_bind_ok
  rcases iteS_ok h with h | h
  · exact absurd h err_bind_ok
  esimp h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by rw [hty, compositeTy_fn hw], _, rfl, ?_⟩
  rw [sigKey_set, Array.toList_setIfInBounds, List.map_set]
  simp [sigKey, updSig, hty, compositeTy_fn hw]

section
variable {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj} {opre : List (LObj × Bool)}

/-- The elaborator on the definition of a function whose identifier no
declaration before declares (§6.9.1). -/
theorem UInv.step (hs : PSane dm) {σ : PEnv} {s s1 : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {body : List Ast.BlockItem} {x : String}
    {ret : CType} {params : List (String × CType)} {cs : List (String × Qual)} {rs : List String} {v : Bool} (fr : Nat) (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : lfunDecl dm σ.ecs σ.stags σ.tds (lnoStatic specs) (lvoidPars d) = some (x, ret, params, cs)) (hx : σ.ids x = none)
    (hk : lknown opre x = false) (hv : v = lnoProto d)
    (hok : lfunOk dm ((σ.bind x (.fn x ret (params.map (·.2)) v)).withStats ptrs
      (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body)) ret params cs body = true)
    (hBs : lstatsOk dm (σ.bind x (.fn x ret (params.map (·.2)) v)) opre (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body) = true)
    (hBO : ∀ o ∈ lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body, o.name ∈ OS.map (·.name))
    (hF : FS.lookup x = some (LFun.ofDef dm ptrs σ x ret params v body fr cs rs))
    (he : elabFun specs d [] body s = .ok ((), s1)) :
    UInv dm ptrs FS (pre ++ [(x, LFun.ofDef dm ptrs σ x ret params v body fr cs rs)]) OS
      (opre ++ (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body).map (·, true))
      (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body) s1 := by
  subst hv
  obtain ⟨hl, hfi, hob, hint, hpre⟩ := h.fresh hx hk
  refine h.stepGen hs fr (fun h => h) hd (by simp [hx]) (.inr hk) hok hBs hBO hF
    (fun y hy => by rw [List.lookup_cons, beq_eq_false_iff_ne.2 hy])
    (fun c s' h4 => linkName_newS hl h.multi h4)
    (fun cs T s' h5 => declareFun_newC (s := { s with links := (x, x, lstg specs == some "static") :: s.links })
      hfi hob h5)
    (fun n hn => by simp only [Array.any_push, hn, Bool.true_or]) ?_ he
  rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
  have e : sigKey { defSig x (.function ret (params.map (·.2)) (lnoProto d)) s.unit
      (((x, x, lstg specs == some "static") :: s.links).any fun l => l.2.1 == x && l.2.2) with
        old := if lnoProto d then some [] else none } =
      (x, .function ret (params.map (·.2)) (lnoProto d), true, if lnoProto d then some [] else none, 0, lstg specs == some "static", false) := by
    rw [hint, h.unit]; rfl
  rw [e]
  have hpe : lnoProto d = true → params = [] := fun e => by
    have hnd : (params.map (·.1)).Nodup := by
      simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.2
    exact (lfunDecl_elabV h.tdShape hs.sane fnPtrElab_ok hd hnd).1 e
  refine h.ls.fresh hx (by
    cases e : lnoProto d
    · simp
    · simp [hpe e]) (by simp) (fun y hy => ?_)
  simp [hy]

/-- The elaborator on the definition of a function declared before
(§6.9.1, §6.2.2p5). -/
theorem UInv.stepOld (hs : PSane dm) {σ : PEnv} {s s1 : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {body : List Ast.BlockItem} {x : String}
    {ret : CType} {params : List (String × CType)} {cs : List (String × Qual)} {rs : List String} {w v : Bool} (fr : Nat) (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : lfunDecl dm σ.ecs σ.stags σ.tds (lnoStatic specs) (lvoidPars d) = some (x, ret, params, cs))
    (hx : σ.ids x = some (.fn x ret (params.map (·.2)) w)) (hv : v = (w && lnoProto d))
    (hok : lfunOk dm ((σ.bind x (.fn x ret (params.map (·.2)) v)).withStats ptrs
      (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body)) ret params cs body = true)
    (hBs : lstatsOk dm (σ.bind x (.fn x ret (params.map (·.2)) v)) opre (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body) = true)
    (hBO : ∀ o ∈ lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body, o.name ∈ OS.map (·.name))
    (hF : FS.lookup x = some (LFun.ofDef dm ptrs σ x ret params v body fr cs rs))
    (he : elabFun specs d [] body s = .ok ((), s1)) :
    UInv dm ptrs FS (pre ++ [(x, LFun.ofDef dm ptrs σ x ret params v body fr cs rs)]) OS
      (opre ++ (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body).map (·, true))
      (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body) s1 := by
  obtain ⟨⟨_, hlk⟩, hob, hids, hw, i, hi, hlt, hty, hnm, e, hk⟩ := h.declared hx
  refine h.stepGen hs fr (fun h => (Bool.and_eq_true_iff.1 (hv ▸ h)).2) hd (by simp [hx]) (.inl ⟨_, _, _, _, hx⟩) hok hBs hBO hF (lk := s.links)
    (fun _ _ => rfl)
    (sigs := s.funSigs.set! i (updSig s.funSigs[i]! (.function ret (params.map (·.2)) v) true
      (if lnoProto d then some [] else none)))
    (fun c s' h4 => linkName_old hlk hids h4) (fun cs T s' h5 => hv ▸ declareFun_oldC hob hi hty hw.2 h5)
    (fun n hn => by
      rw [Array.set!_eq_setIfInBounds, any_setIfInBounds _ _ _ _ (fun _ => by rw [e]; rfl)]
      exact hn) ?_ he
  rw [sigKey_set]
  have hl : i < (s.funSigs.toList.map sigKey).length := by simpa using hlt
  refine h.ls.old hx hl (by simpa [sigKey] using hnm) (by simpa [sigKey, updSig, e] using hnm) ?_
    (fun y hy => by simp [hy])
  rw [e]
  obtain ⟨h1, h2, -, ⟨r0, ps0, v0, hr0, -, hro⟩, -⟩ := hk
  change σ.ids s.funSigs[i].name = some (.fn s.funSigs[i].name r0 ps0 v0) at hr0
  rw [hnm, hx] at hr0
  cases hr0
  have hpe : lnoProto d = true → params = [] := fun e => by
    have hnd : (params.map (·.1)).Nodup := by
      simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact hok.1.1.2
    exact (lfunDecl_elabV h.tdShape hs.sane fnPtrElab_ok hd hnd).1 e
  change s.funSigs[i].old = none ∨ s.funSigs[i].old = some [] at h1
  change s.funSigs[i].old ≠ none → _ at hro
  refine ⟨?_, h2, rfl, ⟨ret, _, v, ?_, rfl, ?_⟩, ?_⟩
  · show (updSig s.funSigs[i] _ true _).old = none ∨ (updSig s.funSigs[i] _ true _).old = some []
    rcases h1 with h1 | h1 <;> cases lnoProto d <;> simp [updSig, h1]
  · show (σ.bind x _).ids (updSig s.funSigs[i] _ true _).name = _
    simp [updSig, hnm, PEnv.bind]
  · show (updSig s.funSigs[i] _ true _).old ≠ none → _
    intro ho
    rcases h1 with h1 | h1
    · cases e : lnoProto d
      · simp [updSig, h1, e] at ho
      · simp [hpe e]
    · exact hro (by simp [h1])
  · simp [updSig, hnm]

/-- The elaborator on a declaration of a function that is not a
definition (§6.7.6.3), whose linkage and declaration are as `hln` and
`hdf` say: the identifier denotes the function (§6.2.1p4). -/
theorem UInv.declGen {σ : PEnv} {s s' : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    {v : Bool} {out : List Stmt} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ProtoAs σ.stags σ.tds specs d x ret tys)
    (hxo : ∀ t c p, σ.ids x ≠ some (.obj t c p))
    (hxk : (∃ g r ps v, σ.ids x = some (.fn g r ps v)) ∨ lknown opre x = false)
    (hv : v = true → tys = [])
    (hden : tys.length ≤ 8 ∧ ∃ f, FS.lookup x = some f ∧ f.ret = ret ∧ f.tys = tys)
    {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hln : ∀ c s2, linkName x (lstg specs) true s = .ok (c, s2) → c = x ∧ s2 = { s with links := lk })
    (hdf : ∀ T s3, declareFun x x (.function ret tys (lnoProto d)) false none true false false []
      { s with links := lk } = .ok (T, s3) →
      T = .function ret tys v ∧ s3 = { s with links := lk, funSigs := sigs })
    (hls : LinkSigs (σ.bind x (.fn x ret tys v)) pre lk (sigs.toList.map sigKey) (opre.map (·.1.name)))
    (he : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre (σ.bind x (.fn x ret tys v)) s' := by
  obtain rfl := elabDecl_proto h.tdShape hd h.ft.tagsOk h.tdef h.one hln hdf he
  refine ⟨⟨h.edm, h.guard, h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    by cases s.ids <;> simp [bindIds], h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, fun y dd hy => ?_, fun y r ps v hy => ?_,
    fun y t c p hy => ?_, fun y v hy => ?_,
    h.tdef.bindNon x _ (fun _ _ e => by cases e)
      (fun y hyx => by rw [findSome_bindIds h.scope]; simp [hyx]),
    tdobj_bindNon h.tdobj x _ (fun _ _ e => by cases e)⟩, h.multi, h.unit,
    by have h1 := h.one; revert h1; cases s.ids <;> simp [bindIds], hls, fun y hy => ?_,
    h.funs, h.units, h.objs, fun o ho => ?_, h.ftags, h.otags, h.onodup⟩
  · simp only [PEnv.bind] at hy
    split at hy
    · rename_i hyx
      subst hyx
      cases hy
      obtain ⟨hlen, f, hf, hr, ht⟩ := hden
      exact .inl ⟨ret, tys, v, rfl, ⟨hlen, hv⟩, f, hf, hr, ht⟩
    · exact h.den y dd hy
  · show (bindIds s.ids x _).findSome? _ = _
    rw [findSome_bindIds h.scope]
    simp only [PEnv.bind] at hy
    split
    · rename_i hyx
      subst hyx
      simp only [↓reduceIte, Option.some.injEq, PDen.fn.injEq] at hy
      obtain ⟨-, rfl, rfl, rfl⟩ := hy
      rfl
    · rename_i hyx
      simp only [hyx, ↓reduceIte] at hy
      exact h.ids y r ps v hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      show (bindIds s.ids x _).findSome? _ = _ ∧ _
      rw [findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact h.oids y t c p hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      show (bindIds s.ids x _).findSome? _ = _
      rw [findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact h.enum y v hy
  · obtain ⟨r, ps, v', hb⟩ := h.bound y hy
    by_cases hyx : y = x
    · subst hyx
      exact ⟨ret, tys, v, by simp [PEnv.bind]⟩
    · exact ⟨r, ps, v', by simp [PEnv.bind, hyx, hb]⟩
  · exact h.obound_bind (h.ne_of hxo hxk) o ho

/-- A scope that declares `x` as `dd` is the scope with `x` declared as
`dd` again. -/
theorem PEnv.bind_self {σ : PEnv} {x : String} {dd : PDen} (h : σ.ids x = some dd) :
    σ.bind x dd = σ := by
  unfold PEnv.bind
  have : (fun y => if y = x then some dd else σ.ids y) = σ.ids := by
    funext y
    split
    · subst_vars; exact h.symm
    · rfl
  rw [this]

/-- The elaborator on the first declaration of a function that is not a
definition (§6.7.6.3), `static` or not (`lstg`, §6.2.2p3), of a function
the unit defines later. -/
theorem UInv.decl {σ : PEnv} {s s' : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    {v : Bool} {out : List Stmt} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ProtoAs σ.stags σ.tds specs d x ret tys) (hx : σ.ids x = none)
    (hk : lknown opre x = false) (hv : v = lnoProto d)
    (hden : tys.length ≤ 8 ∧ ∃ f, FS.lookup x = some f ∧ f.ret = ret ∧ f.tys = tys)
    (he : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre (σ.bind x (.fn x ret tys v)) s' := by
  subst hv
  obtain ⟨hl, hfi, hob, hint, hpre⟩ := h.fresh hx hk
  refine h.declGen hd (by simp [hx]) (.inr hk) hd.elab.1 hden (fun c s2 h4 => linkName_newS hl h.multi h4)
    (fun T s3 h5 => declareFun_proto
      (s := { s with links := (x, x, lstg specs == some "static") :: s.links }) hfi hob h5)
    ?_ he
  rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
  have e : sigKey (protoSig x (.function ret tys (lnoProto d)) s.unit
      (((x, x, lstg specs == some "static") :: s.links).any fun l => l.2.1 == x && l.2.2)) =
      (x, .function ret tys (lnoProto d), false, none, 0, lstg specs == some "static", false) := by
    rw [hint, h.unit]; rfl
  rw [e]
  exact h.ls.fresh hx (by simp) (by simpa using hpre) (fun _ _ => Iff.rfl)

/-- The elaborator on a declaration of a function that is not a
definition, declared before as the same function (§6.2.2p5, §6.2.7p2): its type is the composite type
(§6.2.7p3, `lcompV`). -/
theorem UInv.redecl {σ : PEnv} {s s' : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    {w v : Bool} {out : List Stmt} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ProtoAs σ.stags σ.tds specs d x ret tys)
    (hx : σ.ids x = some (.fn x ret tys w)) (hv : v = (w && lnoProto d))
    (he : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre (σ.bind x (.fn x ret tys v)) s' := by
  obtain ⟨⟨_, hlk⟩, hob, hids, hw, i, hi, hlt, hty, hnm, e, hk⟩ := h.declared hx
  obtain hrp | ⟨t, c, hrp, -⟩ | ⟨v, hrp⟩ | ⟨t, c, hrp⟩ := h.den x _ hx
  · obtain ⟨r, ps, _, hrp, hlen, f, hf, hr, ht⟩ := hrp
    simp only [PDen.fn.injEq, true_and] at hrp
    obtain ⟨rfl, rfl, rfl⟩ := hrp
    refine h.declGen hd (by simp [hx]) (.inl ⟨_, _, _, _, hx⟩)
      (fun h => hw.2 (Bool.and_eq_true_iff.1 (hv ▸ h)).1) ⟨hlen.1, f, hf, hr, ht⟩ (lk := s.links)
      (sigs := s.funSigs.set! i (updSig s.funSigs[i]! (.function ret tys v) false none))
      (fun c s2 h4 => linkName_old hlk hids h4) (fun T s3 h5 => hv ▸ declareFun_old hob hi hty hw.2 h5)
      ?_ he
    rw [sigKey_set]
    have hl : i < (s.funSigs.toList.map sigKey).length := by simpa using hlt
    refine h.ls.old hx hl (by simpa [sigKey] using hnm) (by simpa [sigKey, updSig, e] using hnm) ?_
      (fun _ _ => Iff.rfl)
    rw [e] at hty ⊢
    obtain ⟨h1, h2, -, ⟨r0, ps0, v0, hr0, -, hro⟩, h6⟩ := hk
    change σ.ids s.funSigs[i].name = some (.fn s.funSigs[i].name r0 ps0 v0) at hr0
    rw [hnm, hx] at hr0
    cases hr0
    change s.funSigs[i].old = none ∨ s.funSigs[i].old = some [] at h1
    change s.funSigs[i].old ≠ none → _ at hro
    have ho : (updSig s.funSigs[i] (.function ret tys v) false none).old = s.funSigs[i].old := by
      simp [updSig]
    refine ⟨by rw [← ho] at h1; exact h1, h2, rfl, ⟨ret, _, v, ?_, rfl, by rw [← ho] at hro; exact hro⟩, ?_⟩
    · show (σ.bind x _).ids (updSig s.funSigs[i] _ false none).name = _
      simp [updSig, hnm, PEnv.bind]
    · simpa [sigKey, updSig, hnm] using h6
  · cases hrp
  · cases hrp
  · cases hrp

/-- The scopes agree after the declaration of a new identifier `x` as
an object of `OS` at file scope, which the elaborator binds to the
object of the program of its name (§6.2.1p4, p7, §6.2.2p5). -/
theorem UScope.bindObj {σ : PEnv} {s s' : Elab.St} {x : String} {t : CType} {c : Qual}
    (h : UScope dm ptrs FS OS σ s) (hO : x ∈ OS.map (·.name))
    (hdm : s'.dm = s.dm) (hg : s'.guard = s.guard) (hft : FileTags dm σ s') (hne : s'.ids ≠ [])
    (hids : ∀ y, s'.ids.findSome? (·.lookup y) =
      if y = x then some (.var x { ty := t, const := c.const, volatile := c.volatile } true) else s.ids.findSome? (·.lookup y))
    (hobj : ∀ y, s.objs.any (·.name == y) = true → s'.objs.any (·.name == y) = true)
    (hxo : s'.objs.any (·.name == x) = true) :
    UScope dm ptrs FS OS (σ.bind x (.obj t c (ptrs x))) s' := by
  refine ⟨by rw [hdm, h.edm], by rw [hg, h.guard], hft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hne, h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, fun y dd hy => ?_, fun y r ps v hy => ?_, fun y t' c' p hy => ?_,
    fun y v hy => ?_,
    h.tdef.bindNon x _ (fun _ _ e => by cases e) (fun y hyx => by rw [hids y]; simp [hyx]),
    tdobj_bindNon h.tdobj x _ (fun _ _ e => by cases e)⟩
  · simp only [PEnv.bind] at hy
    split at hy
    · rename_i hyx
      subst hyx
      cases hy
      exact .inr (.inl ⟨t, c, rfl, hO⟩)
    · exact h.den y dd hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      rw [hids]
      simp only [hyx, ↓reduceIte]
      exact h.ids y r ps v hy
  · simp only [PEnv.bind] at hy
    split at hy
    · rename_i hyx
      subst hyx
      cases hy
      rw [hids]
      exact ⟨by simp, hxo⟩
    · rename_i hyx
      rw [hids]
      simp only [hyx, ↓reduceIte]
      exact ⟨(h.oids y t' c' p hy).1, hobj y (h.oids y t' c' p hy).2⟩
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      rw [hids]
      simp only [hyx, ↓reduceIte]
      exact h.enum y v hy

/-- The scopes agree after the declaration of a new identifier `x` as an
object that the translation unit does not define (`lextObj`), which the
elaborator binds and the surface semantics leaves out of scope
(§6.9p5). -/
theorem UScope.hide {σ : PEnv} {s s' : Elab.St} {x : String} {t : CType} {c : Qual}
    (h : UScope dm ptrs FS OS σ s) (hx : σ.ids x = none)
    (hdm : s'.dm = s.dm) (hg : s'.guard = s.guard) (hft : FileTags dm σ s') (hne : s'.ids ≠ [])
    (hids : ∀ y, s'.ids.findSome? (·.lookup y) =
      if y = x then some (.var x { ty := t, const := c.const, volatile := c.volatile } true) else s.ids.findSome? (·.lookup y))
    (hobj : ∀ y, s.objs.any (·.name == y) = true → s'.objs.any (·.name == y) = true) :
    UScope dm ptrs FS OS σ s' := by
  have hne' : ∀ y d, σ.ids y = some d → y ≠ x := fun y d hy e => by rw [e, hx] at hy; cases hy
  refine ⟨by rw [hdm, h.edm], by rw [hg, h.guard], hft, hne, h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, h.den,
    fun y r ps v hy => ?_, fun y t' c' p hy => ?_, fun y v hy => ?_, fun y t' c' hy => ?_,
    h.tdobj⟩
  · rw [hids]; simp only [hne' y _ hy, ↓reduceIte]; exact h.ids y r ps v hy
  · rw [hids]; simp only [hne' y _ hy, ↓reduceIte]
    exact ⟨(h.oids y t' c' p hy).1, hobj y (h.oids y t' c' p hy).2⟩
  · rw [hids]; simp only [hne' y _ hy, ↓reduceIte]; exact h.enum y v hy
  · have hyx : y ≠ x := fun e => by
      rw [e] at hy
      simp [PEnv.tds, hx] at hy
    rw [hids]; simp only [hyx, ↓reduceIte]; exact h.tdef y t' c' hy

theorem any_push_name {a : Array GlobalObj} {g : GlobalObj} (y : String)
    (h : a.any (·.name == y) = true) : (a.push g).any (·.name == y) = true := by
  simp only [Array.any_push, h, Bool.true_or]

theorem bindIds_length {ids : List (List (String × Binding))} {x : String} {b : Binding}
    (h : ids.length ≤ 1) : (bindIds ids x b).length ≤ 1 := by
  revert h; cases ids <;> simp [bindIds]

theorem bindIds_ne {ids : List (List (String × Binding))} {x : String} {b : Binding} :
    bindIds ids x b ≠ [] := by
  cases ids <;> simp [bindIds]

theorem isIncompleteArray_eq (t : CType) : isIncompleteArray t = lincomplete t := by
  cases t with
  | array e n => cases n <;> rfl
  | _ => rfl

/-- The composite type after a declaration with an initializer: the
composite of the type before and the declared type, completed by the
initializer (§6.2.7p3, §6.7.9p22). -/
theorem lcomposite_init (T0 t T : CType)
    (hT : T = t ∨ ∃ e N, t = .array e 0 ∧ T = .array e N) :
    (if isIncompleteArray (lcomposite T0 t) then T else lcomposite T0 t) = lcomposite T0 T := by
  rw [isIncompleteArray_eq]
  rcases hT with rfl | ⟨e, N, rfl, rfl⟩
  · by_cases h0 : lincomplete T0 <;> simp [lcomposite, h0]
  · have ha : lincomplete (.array e 0) = true := rfl
    by_cases h0 : lincomplete T0
    · simp only [lcomposite, h0, ↓reduceIte, ha]
    · simp only [lcomposite, h0, ↓reduceIte, Bool.false_eq_true]

/-- A type that is compatible with an array whose size the initializer says is
compatible with the declared one (§6.7.6.2p6, §6.7.9p22). -/
theorem lcompat_unsized {T0 t T : CType} (h : lcompat T0 T = true) (hT : T = t ∨ ∃ e N, t = .array e 0 ∧ T = .array e N) :
    lcompat T0 t = true := by
  rcases hT with rfl | ⟨e, N, rfl, rfl⟩
  · exact h
  · cases T0 <;> simp_all [lcompat]

theorem lcompat_sized {T0 t T : CType} (h : lcompat T0 T = true) (hT : T = t ∨ ∃ e N, t = .array e 0 ∧ T = .array e N) :
    lcompat (lcomposite T0 t) T = true := by
  unfold lcomposite
  split
  · rcases hT with rfl | ⟨e, N, rfl, rfl⟩
    · cases T <;> simp [lcompat]
    · simp [lcompat]
  · exact h

/-- A declaration of the fragment declares no function (§6.7.6.3). -/
theorem ldecl_notFunc {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {d : Ast.Decl}
    {x : String} {t : CType} {c : Qual} {i : Option Ast.Init} {ids : List (List (String × Binding))}
    (htd : TdOk td ids) (h : ldecl sz st td d = some (x, t, c, i)) :
    isFunc t = false := by
  obtain ⟨specs, dr, i0, -, -, hdr⟩ := ldecl_some h
  exact ldeclr_notFunc hdr

theorem isFunc_lfill {E : TypeEnv} {t : CType} (h : objTy E (lfill t) = true) :
    isFunc t = false := by
  cases t with
  | array e n => rfl
  | _ => exact objTy_isFunc h

/-- The object `p` once a declaration of `x` asks for the alignment `al`
(§6.7.5p6), if it is `x`. -/
def alSet (x : String) (al : Nat) (p : LObj × Bool) : LObj × Bool :=
  if p.1.name = x then ({ p.1 with align := max p.1.align al }, p.2) else p

theorem alSet_name (x : String) (al : Nat) (p : LObj × Bool) : (alSet x al p).1.name = p.1.name := by
  unfold alSet; split <;> rfl

theorem alSet_lupd {x : String} {C : CType} {init : Option Ast.Init} {σ' : PEnv} {ext : Bool} {al : Nat}
    (p : LObj × Bool) : alSet x al (lupd x C init σ' ext 0 p) = lupd x C init σ' ext al p := by
  by_cases h : p.1.name = x <;> simp [alSet, lupd, h]

theorem ObjsR.setAl {x : String} {al : Nat} :
    ∀ {gs : List GlobalObj} {os : List (LObj × Bool)}, ObjsR dm ptrs FS OS gs os →
      ObjsR dm ptrs FS OS (gs.map fun g => if (g.name == x && g.unit == 0) = true then
        { g with align := max g.align al } else g) (os.map (alSet x al))
  | [], [], _ => trivial
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | g :: gs, p :: os, h => by
    obtain ⟨hk, h⟩ := h
    refine ⟨?_, ObjsR.setAl h⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hk
    by_cases hx : p.1.name = x
    · have h8 : (g.name == x && g.unit == 0) = true := by rw [h1, h3]; simpa using hx
      simp only [h8, ↓reduceIte, alSet, hx]
      exact ⟨h1.trans hx, h2, h3, h4, by show max g.align al = _; rw [h5], h6, h7⟩
    · have h8 : (g.name == x && g.unit == 0) = false := by rw [h1]; simp [hx]
      simp only [h8, Bool.false_eq_true, ↓reduceIte, alSet, hx]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The state after the object `x` gets the alignment `al` that a declaration of
it asks for (`setAl`, §6.7.5p6). -/
theorem UInv.setAlM {σ : PEnv} {s : Elab.St} (x : String) (al : Nat) (h : UInv dm ptrs FS pre OS opre σ s) :
    UInv dm ptrs FS pre OS (opre.map (alSet x al)) σ (Sem.setAl x al s) := by
  have hnm : (opre.map (alSet x al)).map (fun p => p.1.name) = opre.map (fun p => p.1.name) := by
    simp [List.map_map, Function.comp_def, alSet_name]
  have hany : ∀ y, s.objs.any (·.name == y) = true → (Sem.setAl x al s).objs.any (·.name == y) = true := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := Array.any_eq_true.1 hy
    refine Array.any_eq_true.2 ⟨i, by simpa [Sem.setAl] using hi, ?_⟩
    simp only [Sem.setAl, Array.getElem_map]
    split <;> exact hiy
  refine ⟨⟨h.edm, h.guard, h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h.scope,
      h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, h.den, h.ids, fun y t c p hy => ⟨(h.oids y t c p hy).1,
        hany y (h.oids y t c p hy).2⟩, h.enum, h.tdef, h.tdobj⟩,
    h.multi, h.unit, h.one, by rw [hnm]; exact h.ls, h.bound, h.funs, h.units, ?_, fun p hp => ?_, h.ftags,
    fun p hp => ?_, by rw [hnm]; exact h.onodup⟩
  · have := h.objs.setAl (x := x) (al := al)
    simp only [Sem.setAl, Array.toList_map, h.unit]
    exact this
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.obound q hq
    unfold alSet
    split <;> exact this
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h.otags q hq
    unfold alSet
    split <;> exact this

/-- `UInv.setAlM` for the last object declared, which asked for none before. -/
theorem UInv.setAl {σ : PEnv} {s : Elab.St} {x : String} {al : Nat} {o : LObj} {d : Bool}
    (h : UInv dm ptrs FS pre OS (opre ++ [(o, d)]) σ s) (hx : o.name = x) (ha : o.align = 0) :
    UInv dm ptrs FS pre OS (opre ++ [({ o with align := al }, d)]) σ (Sem.setAl x al s) := by
  have hne : ∀ p ∈ opre, p.1.name ≠ x := fun p hp => by
    have := h.onodup
    rw [List.map_append] at this
    have := (List.nodup_append.1 this).2.2 _ (List.mem_map_of_mem (f := fun p => p.1.name) hp) o.name
      (by simp)
    rwa [hx] at this
  have h1 := h.setAlM x al
  have h2 : opre.map (alSet x al) = opre := by
    conv => rhs; rw [← List.map_id opre]
    exact List.map_congr_left fun p hp => by simp [alSet, hne p hp]
  rw [List.map_append, h2] at h1
  simpa [alSet, hx, ha] using h1

/-- The elaborator on the declaration at file scope of an object with
static storage duration of the fragment (§6.9.2), with `extern` if
`ext` (§6.7.1), of an identifier no declaration before declares: the
identifier denotes the object (§6.2.1p4), which the elaborator declares,
as a tentative definition without an initializer (§6.9.2p2), or none
with `extern`, or a definition with the items of its constant
initializer (§6.9.2p1, §6.7.9p4). -/
theorem UInv.objG (hs : PSane dm) {σ : PEnv} {s0 s s' : Elab.St} {specs specs' : List Ast.Spec}
    {ds : List Ast.InitDeclarator} {x : String}
    {t : CType} {c : Qual} {init : Option Ast.Init} {ext st : Bool} {out : List Stmt} {al : Nat} {alf : Bool}
    (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ldecl (lsizeT dm σ) σ.stags σ.tds (.decl specs' ds) = some (x, t, c, init))
    (hsp : ∀ info s1, elabSpecs fuel specs s0 = .ok (info, s1) → s1 = s ∧
      ∀ ps t0 c0, lbaseP σ.stags σ.tds specs' ps = some (t0, c0) →
        info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := ostg ext st,
                 align := al, alignas := alf })
    (hext : ext = true → init = none)
    (hst : st = true → ext = false ∧ (init.isNone && lincomplete t) = false)
    (hone0 : s0.ids.length ≤ 1) (hx : σ.ids x = none) (hk : lknown opre x = false)
    (hok : ldeclOk dm σ x (if init.isSome then ldim dm (σ.ecsIn x) σ.tags σ.bits t init
      else lfill (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true)
    (hio : init.all (linitSOk dm (σ.bind x (.obj t c (ptrs x))) (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true)
    (hsto : init.all (lstaticOk σ.tags (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true)
    (hO : x ∈ OS.map (·.name)) (he : elabDecl (.decl specs ds) s0 = .ok (out, s')) :
    UInv dm ptrs FS pre OS
      (opre ++
        [({ name := x, ty := ldim dm (σ.ecsIn x) σ.tags σ.bits t init, init := init,
            σ := σ.bind x (.obj t c (ptrs x)), const := c.const, volatile := c.volatile,
            align := al }, !ext)])
      (σ.bind x (.obj (ldim dm (σ.ecsIn x) σ.tags σ.bits t init) c (ptrs x))) s' := by
  obtain ⟨hl, hfi, hob, -, hpre⟩ := h.fresh hx hk
  have hint0 : s.links.any (fun l => l.2.1 == x && l.2.2) = false :=
    any_links (fun l hl => (h.ls.links l hl).1) hl
  -- the type of the object: the declared type, completed by the initializer (§6.7.9p22)
  generalize hTd : ldim dm (σ.ecsIn x) σ.tags σ.bits t init = T at hok hio hsto ⊢
  have hft : isFunc t = false := by
    cases init with
    | none =>
      have hTt : T = t := hTd.symm
      subst hTt
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ldeclOk,
        Bool.and_eq_true] at hok
      exact isFunc_lfill hok.1.2
    | some i =>
      simp only [Option.isSome_some, ↓reduceIte, ldeclOk, Bool.and_eq_true] at hok
      rcases ldim_cases (σ.ecsIn x) σ.tags σ.bits t (some i) with h1 | ⟨e, N, rfl, -⟩
      · rw [hTd] at h1; subst h1; exact objTy_isFunc hok.1.2
      · rfl
  have hmid : ∀ th, UScope dm ptrs FS OS (σ.bind x (.obj t c (ptrs x))) (objMid s x t c th st) :=
    fun th => h.toUScope.bindObj hO rfl rfl (h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      bindIds_ne (fun y => findSome_bindIds h.scope x y _) (fun y hy => any_push_name y hy)
      (by simp [objMid, newObj])
  have hstat : ∀ th i0 items ty' s9, init = some (unbraceAt t i0) →
      staticInit { ty := t, const := c.const, volatile := c.volatile } i0 (objMid s x t c th st) = .ok ((items, ty'), s9) →
      ty' = T ∧ ∃ s1 refs, PKeeps (objMid s x t c th st) s1 ∧ s9 = { s1 with refs := refs } := by
    intro th i0 items ty' s9 hi h9
    have hio' : linitSOk dm (σ.bind x (.obj t c (ptrs x))) T (unbraceAt t i0) = true := by
      rw [hi] at hio; simpa using hio
    have hst' : lstaticOk σ.tags T (unbraceAt t i0) = true := by
      rw [hi] at hsto; simpa using hsto
    have hot : objTy σ.tags T = true := by
      rw [hi] at hok
      simp only [Option.isSome_some, ↓reduceIte, ldeclOk, Bool.and_eq_true] at hok
      exact hok.1.2
    rw [hi] at hTd
    exact (hmid th).static hs (by rw [PEnv.bind_obj_ecs]; exact hTd) hot hio' hst' h9
  have hsi : ∀ th i0 r s9, init = some (unbraceAt t i0) →
      staticInit { ty := t, const := c.const, volatile := c.volatile } i0 (objMid s x t c th st) = .ok (r, s9) →
      s9.objs = (objMid s x t c th st).objs ∧ s9.funSigs = s.funSigs ∧ s9.unit = s.unit ∧
        compositeTy t r.2 = if isIncompleteArray t then r.2 else t := by
    intro th i0 r s9 hi h9
    obtain ⟨hr2, s1, refs, k, rfl⟩ := hstat th i0 r.1 r.2 s9 hi h9
    have kp := k.prog
    simp only [progOf, Prod.mk.injEq] at kp
    exact ⟨kp.1, kp.2.1, kp.2.2.2.2.2.2.1, compositeTy_sized (by rw [hr2, ← hTd]; exact ldim_cases ..)⟩
  obtain ⟨th, s2, rfl, hth⟩ := elabDecl_fileG (sizeOk_lsizeT hs.sane h.toUScope.sz) hd hsp (fun e => (hst e).1)
    h.ft.tagsOk h.tdef hone0 hft hl h.multi hfi hob hint0
    hsi he
  refine UInv.setAl (o := { name := x, ty := T, init := init, σ := σ.bind x (.obj t c (ptrs x)),
                            const := c.const, volatile := c.volatile }) ?_ rfl rfl
  have hbound : ∀ y ∈ pre.map (·.1), ∃ r ps v, (σ.bind x (.obj T c (ptrs x))).ids y =
      some (.fn y r ps v) := fun y hy => by
    obtain ⟨r, ps, v', hb⟩ := h.bound y hy
    have hyx : y ≠ x := fun he => by rw [he, hx] at hb; cases hb
    exact ⟨r, ps, v', by simp [PEnv.bind, hyx, hb]⟩
  have hne : ∀ o ∈ opre, o.1.name ≠ x := fun o ho he => by
    have := lknown_of ho
    rw [he, hk] at this
    cases this
  have hobound : ∀ o ∈ opre ++ [(({ name := x, ty := T, init := init, σ := σ.bind x (.obj t c (ptrs x)), const := c.const, volatile := c.volatile } : LObj), !ext)],
      (σ.bind x (.obj T c (ptrs x))).ids o.1.name = some (.obj o.1.ty o.1.qual (ptrs o.1.name)) ∨
      ((∀ t1 c1 p1, (σ.bind x (.obj T c (ptrs x))).ids o.1.name ≠ some (.obj t1 c1 p1)) ∧
        (∀ g r ps v, (σ.bind x (.obj T c (ptrs x))).ids o.1.name ≠ some (.fn g r ps v)) ) :=
      fun o ho => by
    rcases List.mem_append.1 ho with ho | ho
    · exact h.obound_bind hne o ho
    · simp only [List.mem_singleton] at ho
      subst ho
      simp [PEnv.bind]
  have hotags : ∀ o ∈ opre ++ [(({ name := x, ty := T, init := init, σ := σ.bind x (.obj t c (ptrs x)), const := c.const, volatile := c.volatile } : LObj), !ext)],
      TExt o.1.σ.tags (σ.bind x (.obj T c (ptrs x))).tags := fun o ho => by
    rcases List.mem_append.1 ho with ho | ho
    · exact h.otags o ho
    · simp only [List.mem_singleton] at ho
      subst ho
      exact TExt.refl _
  have hnd : ((opre ++ [(({ name := x, ty := T, init := init, σ := σ.bind x (.obj t c (ptrs x)), const := c.const, volatile := c.volatile } : LObj), !ext)]).map
      (·.1.name)).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.2 ⟨h.onodup, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    exact hne o ho
  cases init with
  | none =>
    -- no initializer completes the type (§6.9.2p2)
    have hTt : T = t := hTd.symm
    subst hTt
    simp only at hth
    subst hth
    refine ⟨h.toUScope.bindObj hO rfl rfl (h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      bindIds_ne (fun y => findSome_bindIds h.scope x y _) (fun y hy => any_push_name y hy)
      (by simp [objTent, newObj]), h.multi, h.unit, bindIds_length h.one,
      (h.ls.mono (fun y hy => by simp only [List.map_append]; exact List.mem_append_left _ hy)).obj hx, hbound, h.funs, h.units, ?_, hobound, h.ftags, hotags, hnd⟩
    show ObjsR dm ptrs FS OS (s.objs.push (newObj x T c none (!ext) s.unit st)).toList _
    rw [Array.toList_push]
    refine h.objs.snoc ⟨rfl, rfl, h.unit, ?_, rfl, by simp [newObj], .inl ⟨rfl, rfl⟩⟩
    cases st
    · exact .inl rfl
    · exact .inr (by simpa using (hst rfl).2)
  | some i =>
    obtain ⟨i0, items, ty', s9, hu, h9, rfl⟩ := hth
    obtain ⟨hty', s1, refs, k, rfl⟩ := hstat th i0 items ty' _ (by rw [hu]) h9
    have hot : objTy σ.tags T = true := by
      simp only [Option.isSome_some, ↓reduceIte, ldeclOk, Bool.and_eq_true] at hok
      exact hok.1.2
    have hext' : ext = false := by
      cases ext
      · rfl
      · cases hext rfl
    subst hext'
    have hTT : (if isIncompleteArray t then ty' else t) = T := by
      clear hbound hobound hotags hmid hstat hsi h9 k hnd
      rcases ldim_cases (σ.ecsIn x) σ.tags σ.bits t (some i) with h1 | ⟨e, N, rfl, -⟩
      · rw [hTd] at h1
        subst h1
        rw [isIncompleteArray_eq, objTy_lincomplete hot]
        simp
      · rw [hty']
        rfl
    rw [hTT]
    have kp := k.prog
    simp only [progOf, objMid, Prod.mk.injEq] at kp
    obtain ⟨-, kfs, kfun, kfu, klk, kco, kun, kmu, ⟨kct, ktn⟩, kcn, kbf⟩ := kp
    have kids : s1.ids = bindIds s.ids x (.var x { ty := t, const := c.const, volatile := c.volatile } true) := k.ids
    refine ⟨h.toUScope.bindObj hO k.dm k.guard
      (h.ft.keep rfl rfl rfl k.tenv k.flex k.memberQuals k.tags kct ktn kco kcn rfl kbf rfl) bindIds_ne
      (fun y => ?_) (fun y hy => any_push_name y hy) (by simp [objDef, newObj]), by
        show s1.multi = false; rw [kmu, h.multi], by show s1.unit = 0; rw [kun, h.unit],
      bindIds_length (by rw [kids]; exact bindIds_length h.one), ?_, hbound,
      by show FunsR dm ptrs FS OS s1.funs.toList pre; rw [kfun]; exact h.funs,
      by show s1.funUnits.toList = _; rw [kfu]; exact h.units, ?_, hobound, h.ftags, hotags, hnd⟩
    · show (bindIds s1.ids x _).findSome? _ = _
      rw [kids, findSome_bindIds bindIds_ne, findSome_bindIds h.scope]
      by_cases hyx : y = x <;> simp [hyx]
    · show LinkSigs _ pre s1.links (s1.funSigs.toList.map sigKey) _
      rw [klk, kfs]
      exact (h.ls.mono (fun y hy => by simp only [List.map_append]; exact List.mem_append_left _ hy)).obj hx
    · show ObjsR dm ptrs FS OS (s.objs.push (newObj x T c (some items) false s.unit st)).toList _
      rw [Array.toList_push]
      refine h.objs.snoc ⟨rfl, rfl, h.unit, .inr (objTy_lincomplete hot), rfl, by simp [newObj],
        .inr ⟨objTy_lincomplete hot, items, rfl, ?_⟩⟩
      exact (hmid th).staticAt rfl rfl hu (by rw [PEnv.bind_obj_ecs]; exact hTd) h9

/-- The objects after the object `i`, of the identifier `x`, is declared
again: the others as they were. -/
theorem ObjsR.upd {x : String} {g' : GlobalObj} {f : LObj × Bool → LObj × Bool}
    (hf : ∀ p, p.1.name ≠ x → f p = p) :
    ∀ {gs : List GlobalObj} {os : List (LObj × Bool)} (i : Nat), ObjsR dm ptrs FS OS gs os →
      (∀ j (hj : j < os.length), j ≠ i → os[j].1.name ≠ x) →
      ∀ (hi : i < os.length), ObjOk dm ptrs FS OS g' (f os[i]) →
      ObjsR dm ptrs FS OS (gs.set i g') (os.map f)
  | [], [], _, _, _, hi, _ => absurd hi (by simp)
  | _ :: gs, o :: os, 0, h, hn, _, hg => by
    have : os.map f = os := by
      conv => rhs; rw [← List.map_id os]
      apply List.map_congr_left
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      exact hf _ (hn (j + 1) (by simpa using hj) (by omega))
    simp only [List.set_cons_zero, List.map_cons, this]
    exact ⟨hg, h.2⟩
  | _ :: gs, o :: os, i + 1, h, hn, hi, hg => by
    simp only [List.set_cons_succ, List.map_cons]
    refine ⟨by rw [hf o (hn 0 (by simp) (by omega))]; exact h.1, ?_⟩
    exact ObjsR.upd hf i h.2 (fun j hj hji => hn (j + 1) (by simpa using hj) (by omega))
      (by simpa using hi) hg
  | [], _ :: _, _, h, _, _, _ | _ :: _, [], _, h, _, _, _ => h.elim

/-- The state after a declaration of the object `x` again (§6.2.2p2):
the identifier denotes the object with the composite type `C` (§6.2.7p4),
which the elaborator records at its place `i`. -/
theorem UInv.reobj {σ : PEnv} {s s2 : Elab.St} {x : String} {T0 C : CType} {c : Qual}
    {i : Nat} {g' : GlobalObj} {f : LObj × Bool → LObj × Bool}
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : σ.ids x = some (.obj T0 c (ptrs x)))
    (hO : x ∈ OS.map (·.name))
    (hdm : s2.dm = s.dm) (hg : s2.guard = s.guard) (hft : FileTags dm σ s2)
    (hl : s2.links = s.links) (hfs : s2.funSigs = s.funSigs) (hfn : s2.funs = s.funs)
    (hfu : s2.funUnits = s.funUnits) (hmu : s2.multi = s.multi) (hun : s2.unit = s.unit)
    (hne2 : s2.ids ≠ []) (hlen2 : s2.ids.length ≤ 1)
    (hids : ∀ y, y ≠ x → s2.ids.findSome? (·.lookup y) = s.ids.findSome? (·.lookup y))
    (hi : i < s.objs.size) (hgi : s.objs[i].name = x)
    (hobjs : s2.objs = s.objs.set! i g') (hgn : g'.name = x)
    (hf : ∀ p, p.1.name ≠ x → f p = p) (hfn' : ∀ p, (f p).1.name = p.1.name)
    (hfx : ∀ p ∈ opre, p.1.name = x → (f p).1.ty = C ∧ (f p).1.qual = c ∧
      ((f p).1.σ.tags = σ.tags ∨ (f p).1.σ = p.1.σ))
    (hn : ∀ j (hj : j < opre.length), j ≠ i → opre[j].1.name ≠ x)
    (ho : i < opre.length) (hok : ObjOk dm ptrs FS OS g' (f opre[i])) :
    UInv dm ptrs FS pre OS (opre.map f) (σ.bind x (.obj C c (ptrs x)))
      { s2 with ids := bindIds s2.ids x (.var x { ty := C, const := c.const, volatile := c.volatile } true) } := by
  have hset : ∀ y, s.objs.any (·.name == y) = true → s2.objs.any (·.name == y) = true := by
    intro y hy
    rw [hobjs, Array.set!_eq_setIfInBounds]
    simp only [Array.any_eq_true, beq_iff_eq] at hy ⊢
    obtain ⟨k, hk, hky⟩ := hy
    refine ⟨k, by simpa using hk, ?_⟩
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i hik; subst hik; rw [hgn, ← hgi, hky]
    · exact hky
  have hxo : s2.objs.any (·.name == x) = true := hset x (by
    simp only [Array.any_eq_true, beq_iff_eq]; exact ⟨i, hi, hgi⟩)
  have hfx' : ∀ p ∈ opre, (f p).1.name = x → (f p).1.ty = C ∧ (f p).1.qual = c ∧
      ((f p).1.σ.tags = σ.tags ∨ (f p).1.σ = p.1.σ) := fun p hp hpx =>
    hfx p hp (by rw [← hfn']; exact hpx)
  refine ⟨h.toUScope.bindObj hO hdm hg
      (hft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) bindIds_ne
      (fun y => ?_) hset hxo, by rw [hmu]; exact h.multi, by rw [hun]; exact h.unit,
    bindIds_length hlen2, ?_,
    fun y hy => ?_, by rw [hfn]; exact h.funs, by rw [hfu]; exact h.units, ?_, fun p hp => ?_,
    h.ftags, fun p hp => ?_, ?_⟩
  · show (bindIds s2.ids x _).findSome? _ = _
    rw [findSome_bindIds hne2]
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ↓reduceIte]; exact hids y hyx
  · rw [hl, hfs]
    have : (opre.map f).map (·.1.name) = opre.map (·.1.name) := by
      rw [List.map_map]; congr 1; funext p; exact hfn' p
    rw [this]; exact h.ls.reobj hx
  · obtain ⟨r, ps, v', hb⟩ := h.bound y hy
    have hyx : y ≠ x := fun he => by rw [he, hx] at hb; cases hb
    exact ⟨r, ps, v', by simp [PEnv.bind, hyx, hb]⟩
  · show ObjsR dm ptrs FS OS s2.objs.toList _
    rw [hobjs, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
    exact h.objs.upd hf i hn ho hok
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    by_cases hqx : q.1.name = x
    · obtain ⟨h1, h2, -⟩ := hfx' q hq (by rw [hfn']; exact hqx)
      left
      rw [hfn', hqx, h1, h2]; simp [PEnv.bind]
    · rw [hf q hqx]
      simp only [PEnv.bind, hqx, ↓reduceIte]
      exact h.obound q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    by_cases hqx : q.1.name = x
    · rcases (hfx' q hq (by rw [hfn']; exact hqx)).2.2 with h3 | h3
      · rw [h3]; exact TExt.refl _
      · rw [h3]; exact h.otags q hq
    · rw [hf q hqx]; exact h.otags q hq
  · have : (opre.map f).map (·.1.name) = opre.map (·.1.name) := by
      rw [List.map_map]; congr 1; funext p; exact hfn' p
    rw [this]; exact h.onodup

theorem set!_set! {α : Type} (a : Array α) (i : Nat) (x y : α) :
    (a.set! i x).set! i y = a.set! i y := by
  simp only [Array.set!_eq_setIfInBounds]
  apply Array.ext_getElem?
  intro n
  simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  split <;> rfl

/-- The objects after one of them is declared again keep their names and
translation units, and so their places. -/
theorem objIdx_set {s s' : Elab.St} {i : Nat} {g : GlobalObj} (hu : s'.unit = s.unit)
    (hobjs : s'.objs = s.objs.set! i g) (hi : i < s.objs.size) (hn : g.name = s.objs[i].name)
    (hun : g.unit = s.objs[i].unit) (c : Ident) : s'.objIdx c = s.objIdx c := by
  unfold Elab.St.objIdx
  rw [hu, hobjs, Array.set!_eq_setIfInBounds]
  have e : ∀ (a : Array GlobalObj) (p : GlobalObj → Bool),
      a.findIdx? p = (a.toList.map p).findIdx? id := by
    intro a p
    rcases a with ⟨l⟩
    simp only [List.findIdx?_toArray, List.findIdx?_map]
    rfl
  rw [e, e s.objs, Array.toList_setIfInBounds,
    map_set_same (by simpa using hi) (by simp [hn, hun])]

theorem any_set_name {a : Array GlobalObj} {i : Nat} {g : GlobalObj} (hi : i < a.size)
    (hn : g.name = a[i].name) (y : String) (h : a.any (·.name == y) = true) :
    (a.set! i g).any (·.name == y) = true := by
  rw [Array.set!_eq_setIfInBounds]
  simp only [Array.any_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨k, hk, hky⟩ := h
  refine ⟨k, by simpa using hk, ?_⟩
  rw [Array.getElem_setIfInBounds]
  split
  · rename_i hik; subst hik; rw [hn, hky]
  · exact hky

/-- The object after a declaration of it again without an initializer
(§6.9.2p2): the elaborator's object is as before, but of the composite
type, tentatively defined if the declaration is a tentative definition. -/
theorem ObjOk.lupdNone {g g' : GlobalObj} {q : LObj × Bool} {x : String} {C : CType} {c : Qual}
    {σ' : PEnv} {ext : Bool} (hk : ObjOk dm ptrs FS OS g q) (hqx : q.1.name = x)
    (hc : q.1.qual = c) (hC : lincomplete q.1.ty = false → C = q.1.ty)
    (hm : g'.name = g.name ∧ g'.unit = g.unit ∧ g'.internal = g.internal ∧ g'.align = g.align)
    (hty : g'.ty = { ty := C, const := c.const, volatile := c.volatile }) (hgi : g'.init = g.init)
    (hgt : g'.tentative = (g.tentative || !ext)) :
    ObjOk dm ptrs FS OS g' (lupd x C none σ' ext 0 q) := by
  obtain ⟨h1, -, h3, h4, h5, h7, h8⟩ := hk
  obtain ⟨m1, m2, m3, m4⟩ := hm
  simp only [lupd, hqx, ↓reduceIte, Option.none_or, Option.isNone_none, Bool.true_and, Nat.max_zero]
  refine ⟨by rw [m1, h1, hqx], hty.trans (by subst hc; rfl), by rw [m2, h3], ?_, by rw [m4, h5],
    by rw [hgi, hgt, ← Bool.or_assoc, h7], ?_⟩
  · rw [m3]
    rcases h4 with h4 | h4
    · exact .inl h4
    · exact .inr (by rw [hC h4]; exact h4)
  rcases h8 with ⟨hp, hg⟩ | ⟨hlc, items, hg, hst⟩
  · exact .inl ⟨hp, by rw [hgi, hg]⟩
  · have hpi : q.1.init.isSome = true := hst.1
    refine .inr ⟨by rw [hC hlc]; exact hlc, items, by rw [hgi, hg], ?_⟩
    simp only [hpi, ↓reduceIte, hC hlc]
    exact hst

/-- The object after a declaration of it again with an initializer
(§6.9.2p1): the elaborator's object has the items of the constant
initializer, of the composite type. -/
theorem ObjOk.lupdSome {g g' : GlobalObj} {q : LObj × Bool} {x : String} {C : CType} {c : Qual}
    {σ' : PEnv} {i : Ast.Init} {items : List InitItem} (hk : ObjOk dm ptrs FS OS g q)
    (hqx : q.1.name = x) (hc : q.1.qual = c)
    (hm : g'.name = g.name ∧ g'.unit = g.unit ∧ g'.internal = g.internal ∧ g'.align = g.align)
    (hty : g'.ty = { ty := C, const := c.const, volatile := c.volatile }) (hgi : g'.init = some items) (hlc : lincomplete C = false)
    (hst : StaticAt dm ptrs FS OS { q.1 with ty := C, init := some i, σ := σ' } items) :
    ObjOk dm ptrs FS OS g' (lupd x C (some i) σ' false 0 q) := by
  obtain ⟨h1, -, h3, h4, h5, -, -⟩ := hk
  obtain ⟨m1, m2, m3, m4⟩ := hm
  simp only [lupd, hqx, ↓reduceIte, Option.some_or, Option.isNone_some, Bool.false_and, Nat.max_zero,
    Bool.false_eq_true, Bool.not_false, Bool.or_true]
  exact ⟨by rw [m1, h1, hqx], hty.trans (by subst hc; rfl), by rw [m2, h3], .inr hlc, by rw [m4, h5],
    by rw [hgi]; rfl, .inr ⟨hlc, items, hgi, hst⟩⟩

/-- The elaborator on a declaration at file scope of an object of the
fragment (§6.9.2), with `extern` if `ext` (§6.7.1), of an identifier a
declaration before declares as the object (§6.2.2p2): the declarations
declare the same object (§6.2.2p4, p5), whose type is the composite
type after it (§6.2.7p3, p4), and which the declaration defines if it
has an initializer (§6.9.2p1), with the items of its constant
initializer (§6.7.9p4), or tentatively defines without `extern`
(§6.9.2p2); at most one declaration has an initializer (§6.9p5). -/
theorem UInv.redeclG (hs : PSane dm) {σ : PEnv} {s0 s s' : Elab.St}
    {specs specs' : List Ast.Spec} {ds : List Ast.InitDeclarator} {x : String}
    {t T0 : CType} {c : Qual} {p0 : Pointer} {init : Option Ast.Init} {ext st : Bool}
    {out : List Stmt} {al : Nat} {alf : Bool} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ldecl (lsizeT dm σ) σ.stags σ.tds (.decl specs' ds) = some (x, t, c, init))
    (hsp : ∀ info s1, elabSpecs fuel specs s0 = .ok (info, s1) → s1 = s ∧
      ∀ ps t0 c0, lbaseP σ.stags σ.tds specs' ps = some (t0, c0) →
        info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := ostg ext st,
                 align := al, alignas := alf })
    (hext : ext = true → init = none) (hst : st = true → ext = false)
    (hone0 : s0.ids.length ≤ 1) (hx : σ.ids x = some (.obj T0 c p0))
    (hcp : lcompat T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init) = true)
    (hok : ldeclOk dm σ x (if init.isSome then ldim dm (σ.ecsIn x) σ.tags σ.bits t init
      else lfill (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init))) = true)
    (hio : init.all (linitSOk dm (σ.bind x (.obj (lcomposite T0 t) c (ptrs x)))
      (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true)
    (hsto : init.all (lstaticOk σ.tags (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) = true)
    (hone : init.isSome = true → ∀ p ∈ opre, p.1.name = x → p.1.init = none)
    (hO : x ∈ OS.map (·.name)) (he : elabDecl (.decl specs ds) s0 = .ok (out, s')) :
    UInv dm ptrs FS pre OS
      (opre.map (lupd x (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) init
        (σ.bind x (.obj (lcomposite T0 t) c (ptrs x))) ext al))
      (σ.bind x (.obj (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) c (ptrs x))) s' := by
  obtain ⟨⟨_, hl⟩, hfi, hids, i, hoi, hi, ho, hgn, hon, hoki, hn⟩ := h.declaredObj hx
  have hob : σ.ids opre[i].1.name = some (.obj opre[i].1.ty opre[i].1.qual (ptrs opre[i].1.name)) := by
    rcases h.obound _ (List.getElem_mem ho) with hob | ⟨hob, -⟩
    · exact hob
    · rw [hon] at hob; exact absurd hx (hob _ _ _)
  rw [hon, hx] at hob
  simp only [Option.some.injEq, PDen.obj.injEq] at hob
  obtain ⟨hT0, hc0, rfl⟩ := hob
  have hstg : ostg ext st = none ∨ ostg ext st = some "extern" ∨ ostg ext st = some "static" := by
    unfold ostg; cases ext <;> cases st <;> simp
  obtain ⟨th, s2, rfl, hth⟩ := elabDecl_fileObjA (sizeOk_lsizeT hs.sane h.toUScope.sz) hd hstg hsp
    h.ft.tagsOk h.tdef hone0 (ldecl_notFunc h.tdef hd)
    (lk := s.links) (fun cn s1 h1 => by
      obtain ⟨rfl, rfl⟩ := linkName_oldO hl hids h1
      exact ⟨rfl, rfl⟩) he
  have hal : opre.map (lupd x (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) init
        (σ.bind x (.obj (lcomposite T0 t) c (ptrs x))) ext al) =
      (opre.map (lupd x (lcomposite T0 (ldim dm (σ.ecsIn x) σ.tags σ.bits t init)) init
        (σ.bind x (.obj (lcomposite T0 t) c (ptrs x))) ext 0)).map (alSet x al) := by
    simp [List.map_map, Function.comp_def, alSet_lupd]
  rw [hal]
  refine UInv.setAlM x al ?_
  have hoi! : s.objs[i]! = s.objs[i] := by simp [hi]
  have hTe : (if isIncompleteArray s.objs[i].ty.ty then { ty := t, const := c.const, volatile := c.volatile } else s.objs[i].ty) =
      ({ ty := lcomposite T0 t, const := c.const, volatile := c.volatile } : QType) := by
    rw [hoki.2.1, ← hT0, show opre[i].1.const = c.const from by rw [hc0],
      show opre[i].1.volatile = c.volatile from by rw [hc0], isIncompleteArray_eq]
    unfold lcomposite
    split <;> rfl
  have hfx : ∀ (C : CType) (init : Option Ast.Init) (σ' : PEnv), σ'.tags = σ.tags →
      ∀ p ∈ opre, p.1.name = x → (lupd x C init σ' ext 0 p).1.ty = C ∧
        (lupd x C init σ' ext 0 p).1.qual = c ∧
        ((lupd x C init σ' ext 0 p).1.σ.tags = σ.tags ∨ (lupd x C init σ' ext 0 p).1.σ = p.1.σ) := by
    intro C init σ' hσ' p hp hpx
    have hb : σ.ids p.1.name = some (.obj p.1.ty p.1.qual (ptrs p.1.name)) := by
      rcases h.obound p hp with hb | ⟨hb, -⟩
      · exact hb
      · rw [hpx] at hb; exact absurd hx (hb _ _ _)
    rw [hpx, hx] at hb
    simp only [Option.some.injEq, PDen.obj.injEq] at hb
    simp only [lupd, hpx, ↓reduceIte]
    refine ⟨by trivial, hb.2.1.symm, ?_⟩
    split
    · exact .inr rfl
    · exact .inl hσ'
  have hf : ∀ (C : CType) (init : Option Ast.Init) (σ' : PEnv) (p : LObj × Bool), p.1.name ≠ x →
      lupd x C init σ' ext 0 p = p := fun C init σ' p hp => by simp [lupd, hp]
  have hgo : s.objs[i].name = x := hgn
  have hfi' : ({ s with links := s.links, threads := th } : Elab.St).funIdx x = none := hfi
  have hoi' : ({ s with links := s.links, threads := th } : Elab.St).objIdx x = some i := hoi
  have hoi!' : ({ s with links := s.links, threads := th } : Elab.St).objs[i]! = s.objs[i] := hoi!
  have hsz := ldim_cases (dm := dm) (σ.ecsIn x) σ.tags σ.bits t init
  generalize hTd : ldim dm (σ.ecsIn x) σ.tags σ.bits t init = T at hcp hok hio hsto hsz ⊢
  have hct : lcompat s.objs[i].ty.ty t = true := by
    rw [hoki.2.1, ← hT0]; exact lcompat_unsized hcp hsz
  cases init with
  | none =>
    have hTt : T = t := hTd.symm
    subst hTt
    obtain ⟨T', s6, h6, rfl⟩ := hth
    obtain ⟨-, hT', rfl⟩ := declareObj_gen hfi' hoi' hoi!' (compositeTy_lcompat hct) h6
    rw [hTe] at hT'
    subst hT'
    have he' : (ostg ext st != some "extern") = !ext := by
      unfold ostg; cases ext <;> cases st <;> rfl
    rw [he']
    refine h.reobj hx hO rfl rfl (h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl rfl rfl rfl rfl rfl h.scope h.one (fun y _ => rfl) hi hgn rfl (by exact hgo) (hf _ _ _)
      (lupd_name _ _ _ _ _ _) (hfx _ _ _ rfl) hn ho ?_
    refine hoki.lupdNone hon hc0.symm (fun hlc => ?_) ⟨rfl, rfl, rfl, rfl⟩ rfl
      Option.none_or rfl
    rw [← hT0]
    rw [← hT0] at hlc
    exact lcomposite_of hlc
  | some i' =>
    obtain ⟨T1, s6, i0, items, ty', s9, T2, s10, h6, hu, h9, h10, rfl⟩ := hth
    have hext' : ext = false := by
      cases ext
      · rfl
      · cases hext rfl
    subst hext'
    have hqi : opre[i].1.init = none := hone rfl _ (List.getElem_mem ho) hon
    have hgi : s.objs[i].init = none := by
      rcases hoki.2.2.2.2.2.2 with ⟨-, hg⟩ | ⟨-, items', -, hst⟩
      · exact hg
      · have hpi := hst.1
        rw [hqi] at hpi
        cases hpi
    obtain ⟨-, hT1, rfl⟩ := declareObj_gen hfi' hoi' hoi!' (compositeTy_lcompat hct) h6
    rw [hTe] at hT1
    subst hT1
    have hot : objTy σ.tags T = true := by
      simp only [Option.isSome_some, ↓reduceIte, ldeclOk, Bool.and_eq_true] at hok
      exact hok.1.2
    have hTc : lincomplete T = false := objTy_lincomplete hot
    have hCT : lcomposite T0 T = T := lcomposite_complete hcp hTc
    obtain ⟨g1, hg1⟩ : ∃ g1 : GlobalObj, g1 = { s.objs[i] with ty := { ty := lcomposite T0 t, const := c.const, volatile := c.volatile }, init := none.or s.objs[i].init, tentative := s.objs[i].tentative || false } := ⟨_, rfl⟩
    have h9' : staticInit { ty := t, const := c.const, volatile := c.volatile } i0
        { s with links := s.links, threads := th, objs := s.objs.set! i g1, ids := bindIds s.ids x (.var x { ty := lcomposite T0 t, const := c.const, volatile := c.volatile } true) } =
        .ok ((items, ty'), s9) := by subst hg1; exact h9
    clear h9
    have hM := h.toUScope.bindObj (t := lcomposite T0 t) (c := c)
      (s' := { s with links := s.links, threads := th, objs := s.objs.set! i g1, ids := bindIds s.ids x (.var x { ty := lcomposite T0 t, const := c.const, volatile := c.volatile } true) })
      hO rfl rfl
      (h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) bindIds_ne
      (fun y => findSome_bindIds h.scope x y _) (fun y hy => any_set_name hi (by rw [hg1]) y hy)
      (any_set_name hi (by rw [hg1]) x (by
        simp only [Array.any_eq_true, beq_iff_eq]; exact ⟨i, hi, hgn⟩))
    have hio' : linitSOk dm (σ.bind x (.obj (lcomposite T0 t) c (ptrs x))) T
        (unbraceAt t i0) = true := by
      rw [hu]; simpa using hio
    have hst' : lstaticOk σ.tags T (unbraceAt t i0) = true := by
      rw [hu]; simpa using hsto
    obtain ⟨hty, s1, refs, k, rfl⟩ := hM.static hs (by rw [hu, PEnv.bind_obj_ecs]; exact hTd) hot hio' hst' h9'
    subst ty'
    have kp := k.prog
    simp only [progOf, Prod.mk.injEq] at kp
    obtain ⟨kob, kfs, kfun, kfu, klk, kco, kun, kmu, ⟨kct, ktn⟩, kcn, kbf⟩ := kp
    have kids := k.ids
    have hoi9 : ({ s1 with refs := refs } : Elab.St).objIdx x = some i := by
      rw [← hoi]
      exact objIdx_set (by exact kun) kob hi (by rw [hg1]) (by rw [hg1]) x
    have hfi9 : ({ s1 with refs := refs } : Elab.St).funIdx x = none := by
      unfold Elab.St.funIdx at hfi ⊢
      rw [show s1.funSigs = s.funSigs from kfs, show s1.unit = s.unit from kun]
      exact hfi
    obtain ⟨-, hT2, rfl⟩ := declareObj_gen hfi9 hoi9 (by
      show s1.objs[i]! = g1
      rw [kob]
      simp [Array.set!_eq_setIfInBounds, hi]) (compositeTy_lcompat (by rw [hg1]; exact lcompat_sized hcp hsz)) h10
    have hT2' : T2 = { ty := lcomposite T0 T, const := c.const, volatile := c.volatile } := by
      rw [hT2]
      have := lcomposite_init T0 t T (by
        rcases ldim_cases (σ.ecsIn x) σ.tags σ.bits t (some i') with h1 | ⟨e, N, rfl, h2⟩
        · exact .inl (hTd ▸ h1)
        · exact .inr ⟨e, N, rfl, (hTd ▸ h2)⟩)
      rw [hg1, ← this]
      by_cases hc' : isIncompleteArray (lcomposite T0 t) = true <;> simp [hc']
    subst hT2'
    refine h.reobj hx hO k.dm k.guard
      (h.ft.keep rfl rfl rfl k.tenv k.flex k.memberQuals k.tags kct ktn kco kcn rfl kbf rfl)
      klk kfs kfun kfu kmu kun (by show s1.ids ≠ []; rw [kids]; exact bindIds_ne)
      (by show s1.ids.length ≤ 1; rw [kids]; exact bindIds_length h.one)
      (fun y hyx => by
        show s1.ids.findSome? _ = _
        rw [kids]
        show (bindIds s.ids x _).findSome? _ = _
        rw [findSome_bindIds h.scope]
        simp [hyx])
      hi hgn (by show (s1.objs.set! i _) = _; rw [kob, set!_set!]) (by rw [hg1]; exact hgo) (hf _ _ _)
      (lupd_name _ _ _ _ _ _) (hfx _ _ _ rfl) hn ho ?_
    refine hoki.lupdSome hon hc0.symm (by subst hg1; exact ⟨rfl, rfl, rfl, rfl⟩) rfl rfl
      (by rw [hCT]; exact hTc) ?_
    exact hM.staticAt rfl rfl hu (by rw [hCT]; dsimp only; rw [PEnv.bind_obj_ecs]; exact hTd) (by
      have e1 : opre[i].1.const = c.const := by rw [hc0]
      have e2 : opre[i].1.volatile = c.volatile := by rw [hc0]
      rw [e1, e2]; exact h9')

/-- The elaborator on a declaration at file scope of an object of the
fragment (`lobjDecl`, §6.9.2), with `extern` if `ext` (§6.7.1): the
first declaration of its identifier (`UInv.objG`), or another
declaration of the object (`UInv.redeclG`). -/
theorem UInv.lobj (hs : PSane dm) {σ σ2 : PEnv} {s0 s s' : Elab.St}
    {specs specs' : List Ast.Spec} {ds : List Ast.InitDeclarator} {x : String}
    {t : CType} {c : Qual} {init : Option Ast.Init} {ext st : Bool} {out : List Stmt}
    {os2 : List (LObj × Bool)} {al : Nat} {alf : Bool} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ldecl (lsizeT dm σ) σ.stags σ.tds (.decl specs' ds) = some (x, t, c, init))
    (hsp : ∀ info s1, elabSpecs fuel specs s0 = .ok (info, s1) → s1 = s ∧
      ∀ ps t0 c0, lbaseP σ.stags σ.tds specs' ps = some (t0, c0) →
        info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := ostg ext st,
                 align := al, alignas := alf })
    (hext : ext = true → init = none)
    (hst : st = true → ext = false ∧ (init.isNone && lincomplete t) = false) (hone0 : s0.ids.length ≤ 1)
    (hlo : lobjDecl dm ptrs σ opre x t c init ext al = some (σ2, os2))
    (hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name))
    (he : elabDecl (.decl specs ds) s0 = .ok (out, s')) :
    UInv dm ptrs FS pre OS os2 σ2 s' := by
  rcases lobjDecl_some hlo with ⟨hx, hok, hio, hsto, -, hk, rfl, rfl⟩ |
    ⟨T0, p0, hx, hcp, hok, hio, hsto, hone, rfl, rfl⟩
  · exact h.objG hs hd hsp hext hst hone0 hx hk hok hio hsto
      (hO _ (List.mem_append_right _ (List.mem_singleton_self _)) (by simp [PEnv.bind])) he
  · have hO' : x ∈ OS.map (·.name) := by
      rcases h.den x _ hx with ⟨_, _, _, he', -⟩ | ⟨_, _, -, hm⟩ | ⟨_, he'⟩ | ⟨_, _, he'⟩
      · cases he'
      · exact hm
      · cases he'
      · cases he'
    exact h.redeclG hs hd hsp hext (fun e => (hst e).1) hone0 hx hcp hok hio hsto hone hO' he

/-- What `lfileDecl` reads from a declaration: a declaration of the
fragment (`ldecl`), with `extern` first if it is declared with `extern`,
and then without an initializer (§6.7.1, §6.9.2). -/
theorem lfileDecl_some {sz : Ast.Expr → Option Int} {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {dcl : Ast.Decl}
    {x : String} {t : CType} {c : Qual} {init : Option Ast.Init} {ext : Bool}
    (h : lfileDecl sz st td dcl = some (x, t, c, init, ext)) :
    ∃ specs specs' ds, dcl = .decl specs ds ∧ ldecl sz st td (.decl specs' ds) = some (x, t, c, init) ∧
      ((ext = false ∧ specs = specs') ∨
        (ext = true ∧ specs = .storage "extern" :: specs' ∧ init = none) ∨
        (ext = false ∧ specs = .storage "static" :: specs' ∧
          (init.isNone && lincomplete t) = false)) := by
  unfold lfileDecl at h
  split at h
  · rename_i x' t' c' i' hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨sp, dr, i0, rfl, -⟩ := ldecl_some hd
    exact ⟨_, _, _, rfl, hd, .inl ⟨rfl, rfl⟩⟩
  · split at h
    · rename_i d' he
      split at h
      · rename_i x' t' c' hd
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        unfold lextern at he
        split at he
        · rename_i specs ds
          simp only [Option.some.injEq] at he
          subst he
          exact ⟨_, _, _, rfl, hd, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
        · cases he
      · cases h
    · split at h
      · rename_i d' he
        split at h
        · rename_i x' t' c' i' hd
          split at h
          · cases h
          · rename_i hn
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            unfold lstatic at he
            split at he
            · simp only [Option.some.injEq] at he
              subst he
              exact ⟨_, _, _, rfl, hd, .inr (.inr ⟨rfl, rfl, by simpa using hn⟩)⟩
            · cases he
        · cases h
      · cases h

/-- The elaborator on a declaration at file scope of an object of the
fragment, with or without `extern` (`lfileDecl`, `lobjDecl`, §6.9.2). -/
theorem UInv.fileObj (hs : PSane dm) {σ σ2 : PEnv} {s s' : Elab.St} {dcl : Ast.Decl}
    {x : String} {t : CType} {c : Qual} {init : Option Ast.Init} {ext : Bool} {out : List Stmt}
    {os2 : List (LObj × Bool)} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = some (x, t, c, init, ext))
    (hlo : lobjDecl dm ptrs σ opre x t c init ext = some (σ2, os2))
    (hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name))
    (he : elabDecl dcl s = .ok (out, s')) :
    UInv dm ptrs FS pre OS os2 σ2 s' := by
  obtain ⟨specs, specs', ds, rfl, hdl, hx⟩ := lfileDecl_some hd
  obtain ⟨ps0, ⟨t0, c0⟩, hb⟩ := ldecl_lbaseP hdl
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hn⟩
  · exact h.lobj (al := 0) (alf := false) (ext := false) (st := false) hs hdl (fun info s1 h1 => by
      obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb h.ft.tagsOk h.tdef h1
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩)
      (by intro h; cases h) (by intro h; cases h) h.one hlo hO he
  · exact h.lobj (al := 0) (alf := false) (st := false) hs hdl (fun info s1 h1 => by
      obtain ⟨rfl, rfl⟩ := elabSpecs_extern hb h.ft.tagsOk h.tdef h1
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩)
      (fun _ => rfl) (by intro h; cases h) h.one hlo hO he
  · exact h.lobj (al := 0) (alf := false) (ext := false) (st := true) hs hdl (fun info s1 h1 => by
      obtain ⟨rfl, rfl⟩ := elabSpecs_stor (k := "static") (by decide) hb h.ft.tagsOk h.tdef h1
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩)
      (by intro h; cases h) (fun _ => ⟨rfl, hn⟩) h.one hlo hO he

/-- The elaborator on a declaration at file scope of an object of the
fragment with alignment specifiers (`lalObj`, §6.7.5). -/
theorem UInv.alObj (hs : PSane dm) {σ σ2 : PEnv} {s s' : Elab.St} {specs ss : List Ast.Spec}
    {ds : List Ast.InitDeclarator} {al : Nat}
    {x : String} {t : CType} {c : Qual} {init : Option Ast.Init} {ext : Bool} {out : List Stmt}
    {os2 : List (LObj × Bool)} (h : UInv dm ptrs FS pre OS opre σ s)
    (hal : σ.oalign dm specs = some (some al, ss))
    (hd : lfileDecl (lsizeT dm σ) σ.stags σ.tds (.decl ss ds) = some (x, t, c, init, ext))
    (hlo : lobjDecl dm ptrs σ opre x t c init ext al = some (σ2, os2))
    (hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name))
    (he : elabDecl (.decl specs ds) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS os2 σ2 s' := by
  obtain ⟨specs1, specs', ds1, he1, hdl, hx'⟩ := lfileDecl_some hd
  cases he1
  obtain ⟨ps0, ⟨t0, c0⟩, hb⟩ := ldecl_lbaseP hdl
  have hsp : ∀ {info s1}, elabSpecs fuel specs s = .ok (info, s1) →
      ∃ info', elabSpecs fuel ss s = .ok (info', s1) ∧ info = { info' with align := al, alignas := true } :=
    fun h1 => elabSpecs_lalign (sizeOk_lsizeT hs.sane h.toUScope.sz) h.ft.tagsOk h.tdef h.edm h.ft.tenv
      hal h1
  rcases hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hn⟩
  · exact h.lobj (al := al) (alf := true) (ext := false) (st := false) hs hdl (fun info s1 h1 => by
      obtain ⟨info', h2, rfl⟩ := hsp h1
      obtain ⟨rfl, rfl⟩ := elabSpecs_lbaseP hb h.ft.tagsOk h.tdef h2
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩)
      (by intro h; cases h) (by intro h; cases h) h.one hlo hO he
  · exact h.lobj (al := al) (alf := true) (st := false) hs hdl (fun info s1 h1 => by
      obtain ⟨info', h2, rfl⟩ := hsp h1
      obtain ⟨rfl, rfl⟩ := elabSpecs_extern hb h.ft.tagsOk h.tdef h2
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩)
      (fun _ => rfl) (by intro h; cases h) h.one hlo hO he
  · exact h.lobj (al := al) (alf := true) (ext := false) (st := true) hs hdl (fun info s1 h1 => by
      obtain ⟨info', h2, rfl⟩ := hsp h1
      obtain ⟨rfl, rfl⟩ := elabSpecs_stor (k := "static") (by decide) hb h.ft.tagsOk h.tdef h2
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩)
      (by intro h; cases h) (fun _ => ⟨rfl, hn⟩) h.one hlo hO he

/-- The structure type of the tag `tag` in scope (§6.7.2.3p9). -/
theorem lbase_suRef {st : String → Option (CompositeKind × String)}
    {td : String → Option (CType × Qual)} {u : Bool} {tag c : String}
    (h : st tag = some ((if u then .union else .struct), c)) :
    lbase st td [.suRef u tag] = some (.composite (if u then .union else .struct) c, {}) := by
  simp [lbase, primSpecs, suSpecs, qualSpecs, qualOf, h]

/-- A declaration at file scope that defines a structure or union type
(§6.7.2.1), with a tag or with a declarator (§6.7p2), elaborates its
declaration specifiers, after which, without a declarator, it does
nothing more (§6.7.2.3p6). -/
theorem elabDecl_su {u : Bool} {tag : Option String} {members : List Ast.StructDecl}
    {ds : List Ast.InitDeclarator} {s s' : Elab.St} {out : List Stmt}
    (hx : tag.isSome = true ∨ ds ≠ [])
    (h : elabDecl (.decl [.su u tag members] ds) s = .ok (out, s')) :
    ∃ info s1, elabSpecs fuel [.su u tag members] s = .ok (info, s1) ∧
      (ds = [] → s' = s1) := by
  unfold elabDecl elabDeclarators at h
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.pure] at h
  rcases hx with hx | hx
  · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hx
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at h
    simp only [StateT.bind] at h
    obtain ⟨⟨info, s1⟩, h1, h⟩ := bind_ok.1 h
    refine ⟨info, s1, h1, fun hds => ?_⟩
    subst hds
    simp only [List.isEmpty_nil, Bool.true_and, List.forIn_nil] at h
    split at h
    · unfold elabAligned at h
      split at h
      · exact absurd h err_ok
      · cases h; rfl
    split at h
    · exact absurd h err_bind_ok
    · simp only [StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      exact h.2.symm
  · cases ds with
    | nil => exact absurd rfl hx
    | cons d ds =>
      simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      simp only [StateT.bind] at h
      obtain ⟨⟨info, s1⟩, h1, -⟩ := bind_ok.1 h
      exact ⟨info, s1, h1, fun hds => by cases hds⟩

/-- The elaborator on the definition of a structure or union type at file
scope (§6.7.2.1, §6.7.2.3p6), with a tag or without: the scopes agree
after it, with the tag, or `tagOf none`, in scope (§6.2.1p4); the
functions and objects before it are in the scope of the types before
it, which the types after it extend. -/
theorem UInv.tagDef (hs : PSane dm) {pre : List (String × LFun)} {σ σ1 : PEnv} {s s' : Elab.St}
    {n : Nat} {u : Bool}
    {tag : Option String} {members : List Ast.StructDecl} {t : CType}
    (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ldefineT dm σ u tag members = some σ1)
    (he : elabStruct (n + 1) u tag members s = .ok (t, s')) :
    ∃ c, t = .composite (if u then .union else .struct) c ∧
      σ1.stags (tagOf tag) = some ((if u then .union else .struct), c) ∧
      UInv dm ptrs FS pre OS opre σ1 s' := by
  obtain ⟨c, ht, hst, hF, hfr, hX, -, -⟩ := ldefine_elab hs n h.ft.toP h.edm h.one h.tdef
    (⟨h.edm, h.enum, h.ft.tagsOk⟩ : IceAgrees dm σ s).ofEcs (.inr ⟨rfl, hd⟩) he
  obtain ⟨hids, -, hcall, -⟩ := ldefineT_ids hd
  have hF' := hF.toF
  rw [hfr] at hF' ⊢
  refine ⟨c, ht, hst, ⟨⟨h.edm, h.guard, hF', h.scope, hcall.trans h.dcall, (ldefineT_fst hd).trans h.dfst, (ldefineT_pf hd).trans h.dpf, fun y => (congrFun (ldefineT_stats hd) y).trans (h.nostat y),
    fun y => (congrFun (ldefineT_file hd) y).trans (h.nofile y),
    fun y d hy => h.den y d (hids ▸ hy), fun y r ps v hy => h.ids y r ps v (hids ▸ hy),
    fun y t c p hy => h.oids y t c p (hids ▸ hy),
    fun y v hy => h.enum y v (hids ▸ hy), (PEnv.tds_of_ids hids) ▸ h.tdef,
    fun y t c hy => tdTy_ext hX (h.tdobj y t c (hids ▸ hy))⟩, h.multi,
    h.unit, h.one, h.ls.ids hids, fun y hy => hids ▸ h.bound y hy, h.funs, h.units, h.objs,
    fun o ho => hids ▸ h.obound o ho,
    fun yf hyf => ⟨(h.ftags yf hyf).1.trans hX, (h.ftags yf hyf).2⟩,
    fun o ho => (h.otags o ho).trans hX, h.onodup⟩⟩

end

/-- The fuel of the elaborator is enough for a definition of a structure
or union type. -/
theorem fuel_eq : fuel = 99998 + 1 + 1 := rfl

section
variable {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj} {opre : List (LObj × Bool)}

/-- The elaborator on a declaration at file scope that defines a
structure or union type and declares an object of it (§6.7.2.3p6,
§6.9.2): the type, then the object, as `UInv.tagDef` and `UInv.objG`
say. -/
theorem UInv.tagObj (hs : PSane dm) {pre : List (String × LFun)} {σ σ1 σ2 : PEnv} {s s' : Elab.St}
    {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}
    {pre' : List Ast.Spec} (hpre : SuPre pre')
    {ds : List Ast.InitDeclarator} {x : String} {t : CType} {c : Qual} {init : Option Ast.Init}
    {out : List Stmt} {os2 : List (LObj × Bool)} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ldefineT dm σ u tag members = some σ1)
    (hds : ds ≠ [])
    (hdl : ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl (pre' ++ [.suRef u (tagOf tag)]) ds) = some (x, t, c, init))
    (hlo : lobjDecl dm ptrs σ1 opre x t c init false = some (σ2, os2))
    (hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name))
    (he : elabDecl (.decl (pre' ++ [.su u tag members]) ds) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS os2 σ2 s' := by
  obtain ⟨d0, ds0, rfl⟩ := List.exists_cons_of_ne_nil hds
  obtain ⟨info, s1, h1⟩ := elabDecl_specs he
  rw [fuel_eq] at h1
  obtain ⟨t', S, hS⟩ := elabSpecs_su_okP hpre h1
  obtain ⟨c', rfl, hst1, hS1⟩ := h.tagDef hs hd hS
  refine hS1.lobj (al := 0) (alf := false) (ext := false) (st := false) hs hdl (fun info' s2 h2 => ?_)
    (by intro h; cases h) (by intro h; cases h) h.one hlo hO he
  rw [fuel_eq] at h2
  obtain ⟨rfl, rfl⟩ := elabSpecs_defP hpre hS h2
  exact ⟨rfl, fun _ t0 c0 hb => by simp only [lbaseP, lbase_suRefP hpre hst1, restrictFn_comp, Bool.false_eq_true, ↓reduceIte] at hb; cases hb; rfl⟩

end

section
variable {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj} {opre : List (LObj × Bool)}

/-- The elaborator on a declaration at file scope with `static` first
that defines a structure or union type and declares an object of it
(§6.7.1, §6.7.2.3p6, §6.9.2): the type, as `UInv.tagDef` says, then
the object, with internal linkage (§6.2.2p3), as `UInv.lobj` says. -/
theorem UInv.tagObjStatic (hs : PSane dm) {pre : List (String × LFun)} {σ σ1 σ2 : PEnv}
    {s s' : Elab.St} {u : Bool} {tag : Option String}
    {members : List Ast.StructDecl}
    {pre' : List Ast.Spec} (hpre : SuPre pre')
    {ds : List Ast.InitDeclarator} {x : String} {t : CType} {c : Qual} {init : Option Ast.Init}
    {out : List Stmt} {os2 : List (LObj × Bool)} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ldefineT dm σ u tag members = some σ1)
    (hds : ds ≠ [])
    (hdl : ldecl (lsizeT dm σ1) σ1.stags σ1.tds (.decl (pre' ++ [.suRef u (tagOf tag)]) ds) = some (x, t, c, init))
    (hn : (init.isNone && lincomplete t) = false)
    (hlo : lobjDecl dm ptrs σ1 opre x t c init false = some (σ2, os2))
    (hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name))
    (he : elabDecl (.decl (.storage "static" :: (pre' ++ [.su u tag members])) ds) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS os2 σ2 s' := by
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hds
  obtain ⟨info, s1, h1⟩ := elabDecl_specs he
  rw [fuel_eq] at h1
  obtain ⟨t', S, hS⟩ := elabSpecs_storSu_ok (by decide) hpre h1
  obtain ⟨c', rfl, hst1, hS1⟩ := h.tagDef hs hd hS
  refine hS1.lobj (al := 0) (alf := false) (ext := false) (st := true) hs hdl (fun info' s2 h2 => ?_)
    (by intro h; cases h) (fun _ => ⟨rfl, hn⟩) h.one hlo hO he
  rw [fuel_eq] at h2
  obtain ⟨rfl, rfl⟩ := elabSpecs_storSu (by decide) hS hpre h2
  exact ⟨rfl, fun _ t0 c0 hb => by simp only [lbaseP, lbase_suRefP hpre hst1, restrictFn_comp, Bool.false_eq_true, ↓reduceIte] at hb; cases hb; rfl⟩

end

/-- An identifier `x` declared at file scope as an enumeration constant
(§6.7.2.2p3), which has no linkage (§6.2.2p6). -/
theorem LinkSigs.enum {σ : PEnv} {pre : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid : List String} {x : String} {v : Int}
    (h : LinkSigs σ pre lk ks hid) (hx : σ.ids x = none) :
    LinkSigs (σ.bind x (.enumC v)) pre lk ks hid := by
  have hne : ∀ k ∈ ks, k.1 ≠ x := fun k hk he => by
    have := (h.keys k hk).isSome
    rw [he, hx] at this
    cases this
  refine ⟨fun l hl => ?_, fun y hy hy' hy'' => ?_, fun k hk => (h.keys k hk).bind (hne k hk) Iff.rfl,
    h.nodup, fun y g r ps v hy => ?_⟩
  · obtain ⟨h2, h3⟩ := h.links l hl
    exact ⟨h2, h3.imp_left bind_isSome⟩
  · by_cases hyx : y = x
    · subst hyx; exact absurd (by simp [PEnv.bind]) (hy' v)
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy hy' hy''
      exact h.linked y hy hy' hy''
  · by_cases hyx : y = x
    · subst hyx; simp [PEnv.bind] at hy
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      exact h.keyOf y g r ps v hy

/-- A new identifier `x` declared at file scope as a typedef name, which
has no linkage (§6.2.2p6): the links stay. -/
theorem LinkSigs.tdef {σ : PEnv} {pre : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {hid : List String} {x : String} {t : CType} {c : Qual}
    (h : LinkSigs σ pre lk ks hid) (hx : σ.ids x = none) :
    LinkSigs (σ.bind x (.tdef t c)) pre lk ks hid := by
  have hne : ∀ k ∈ ks, k.1 ≠ x := fun k hk he => by
    have := (h.keys k hk).isSome
    rw [he, hx] at this
    cases this
  refine ⟨fun l hl => ?_, fun y hy hy' hy'' => ?_, fun k hk => (h.keys k hk).bind (hne k hk) Iff.rfl,
    h.nodup, fun y g r ps v hy => ?_⟩
  · obtain ⟨h2, h3⟩ := h.links l hl
    exact ⟨h2, h3.imp_left bind_isSome⟩
  · by_cases hyx : y = x
    · subst hyx; exact absurd (by simp [PEnv.bind]) (hy'' t c)
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy hy' hy''
      exact h.linked y hy hy' hy''
  · by_cases hyx : y = x
    · subst hyx; simp [PEnv.bind] at hy
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      exact h.keyOf y g r ps v hy

section
variable {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj}
  {opre : List (LObj × Bool)}

/-- An identifier the elaborator does not declare at file scope is not
declared for the surface semantics either. -/
theorem UInv.none_of_here {σ : PEnv} {s : Elab.St} {x : String}
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : s.ids.head?.bind (·.lookup x) = none) :
    σ.ids x = none := by
  obtain ⟨f, hf⟩ : ∃ f, s.ids = [f] := by
    have h1 := h.one
    have h2 := h.scope
    cases e : s.ids with
    | nil => exact absurd e h2
    | cons f fs =>
      cases fs with
      | nil => exact ⟨f, rfl⟩
      | cons _ _ => rw [e] at h1; simp at h1
  have key : s.ids.findSome? (·.lookup x) = none := by
    rw [hf] at hx ⊢
    simp only [List.head?_cons, Option.bind_some] at hx
    simp only [List.findSome?, hx]
  rcases hd : σ.ids x with _ | d
  · rfl
  · rcases h.den x d hd with ⟨r, ps, v, rfl, -⟩ | ⟨t, c, rfl, -⟩ | ⟨v, rfl⟩ | ⟨t, c, rfl⟩
    · rw [h.ids x r ps v hd] at key; cases key
    · rw [(h.oids x t c _ hd).1] at key; cases key
    · rw [h.enum x v hd] at key; cases key
    · rw [(h.tdef x t c (by simp [PEnv.tds, hd])).1] at key; cases key

/-- The scopes agree after a new identifier `x` is declared at file scope
as an enumeration constant of the value `v` (§6.7.2.2p3, §6.2.1p4). -/
theorem UInv.bindEnum {σ : PEnv} {s : Elab.St} {x : String} (v : Int)
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : σ.ids x = none) :
    UInv dm ptrs FS pre OS opre (σ.bind x (.enumC v))
      { s with ids := bindIds s.ids x (.enumConst v) } := by
  refine ⟨⟨h.edm, h.guard, h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    by cases s.ids <;> simp [bindIds], h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, fun y dd hy => ?_, fun y r ps v hy => ?_,
    fun y t c p hy => ?_, fun y w hy => ?_,
    h.tdef.bindNon x _ (fun _ _ e => by cases e)
      (fun y hyx => by rw [findSome_bindIds h.scope]; simp [hyx]),
    tdobj_bindNon h.tdobj x _ (fun _ _ e => by cases e)⟩, h.multi, h.unit,
    by have h1 := h.one; revert h1; cases s.ids <;> simp [bindIds], h.ls.enum hx,
    fun y hy => ?_, h.funs, h.units, h.objs, fun o ho => ?_, h.ftags, h.otags, h.onodup⟩
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy; exact .inr (.inr (.inl ⟨v, rfl⟩))
    · exact h.den y dd hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      show (bindIds s.ids x _).findSome? _ = _
      rw [findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact h.ids y r ps v hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      show (bindIds s.ids x _).findSome? _ = _ ∧ _
      rw [findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact h.oids y t c p hy
  · show (bindIds s.ids x _).findSome? _ = _
    rw [findSome_bindIds h.scope]
    simp only [PEnv.bind] at hy
    split at hy
    · rename_i hyx
      cases hy
      simp [hyx]
    · rename_i hyx
      simp only [hyx, ↓reduceIte]
      exact h.enum y w hy
  · obtain ⟨r, ps, v', hb⟩ := h.bound y hy
    have hyx : y ≠ x := fun e => by rw [e, hx] at hb; cases hb
    exact ⟨r, ps, v', by simp [PEnv.bind, hyx, hb]⟩
  · exact h.obound_bindNon (by simp [hx]) (fun _ _ _ e => by cases e) (fun _ _ _ _ e => by cases e) o ho

/-- The scopes agree after a new identifier `x`, or a typedef name for
the type `t` (§6.7p3), is declared at file scope as a typedef name for
the type `t` (§6.7.8p3, §6.2.1p4). -/
theorem UInv.bindTdef {σ : PEnv} {s : Elab.St} {x : String} {t : CType} {c : Qual}
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : σ.ids x = none ∨ σ.ids x = some (.tdef t c))
    (hot : tdTy σ.tags t c = true) :
    UInv dm ptrs FS pre OS opre (σ.bind x (.tdef t c))
      { s with ids := bindIds s.ids x (.typedef { ty := t, const := c.const, volatile := c.volatile }) } := by
  refine ⟨⟨h.edm, h.guard, h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    by cases s.ids <;> simp [bindIds], h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, fun y dd hy => ?_, fun y r ps v hy => ?_,
    fun y t' c' p hy => ?_, fun y w hy => ?_,
    h.tdef.bind h.scope x _ _ (fun _ _ e => by cases e; exact ⟨rfl, tdTy_shape hot⟩),
    fun y t' c' hy => by
      simp only [PEnv.bind] at hy ⊢
      split at hy
      · cases hy; exact hot
      · exact h.tdobj y t' c' hy⟩, h.multi, h.unit,
    by have h1 := h.one; revert h1; cases s.ids <;> simp [bindIds],
    by rcases hx with hx | hx
       · exact h.ls.tdef hx
       · rw [PEnv.bind_self hx]; exact h.ls,
    fun y hy => ?_, h.funs, h.units, h.objs, fun o ho => ?_, h.ftags, h.otags, h.onodup⟩
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy; exact .inr (.inr (.inr ⟨t, c, rfl⟩))
    · exact h.den y dd hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      show (bindIds s.ids x _).findSome? _ = _
      rw [findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact h.ids y r ps v hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      show (bindIds s.ids x _).findSome? _ = _ ∧ _
      rw [findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact h.oids y t' c' p hy
  · simp only [PEnv.bind] at hy
    split at hy
    · cases hy
    · rename_i hyx
      show (bindIds s.ids x _).findSome? _ = _
      rw [findSome_bindIds h.scope]
      simp only [hyx, ↓reduceIte]
      exact h.enum y w hy
  · obtain ⟨r, ps, v', hb⟩ := h.bound y hy
    have hyx : y ≠ x := fun e => by rcases hx with hx | hx <;> rw [e, hx] at hb <;> cases hb
    exact ⟨r, ps, v', by simp [PEnv.bind, hyx, hb]⟩
  · exact h.obound_bindNon (by rcases hx with hx | hx <;> simp [hx]) (fun _ _ _ e => by cases e)
      (fun _ _ _ _ e => by cases e) o ho

/-- The elaborator on a typedef declaration at file scope (§6.7.8) of an
identifier no declaration before declares, or that is a typedef name for
the same type (§6.7p3): the scopes agree after it, with the identifier a
typedef name for the type it names (`ltdef`). -/
theorem UInv.tdefDecl (hs : PSane dm) {σ : PEnv} {s s' : Elab.St} {d : Ast.Decl} {x : String}
    {t : CType} {c : Qual} {out : List Stmt}
    (h : UInv dm ptrs FS pre OS opre σ s) (htd : ltdef dm σ d = some (x, t, c))
    (hx : σ.ids x = none ∨ σ.ids x = some (.tdef t c)) (he : elabDecl d s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre (σ.bind x (.tdef t c)) s' := by
  obtain ⟨specs, dr, rfl, hdr, hot⟩ := ltdef_some htd
  obtain ⟨ps0, t0, c0, hb, hD⟩ := ltdeclr_elab hdr
  obtain ⟨-, rfl⟩ := elabDecl_tdef
    (fun _ _ _ h1 => elabSpecs_stor (by decide) hb h.ft.tagsOk h.tdef h1)
    (hD s (sizeOk_lsizeT hs.sane h.toUScope.sz) h.ft.tagsOk h.tdef) he
  exact h.bindTdef hx hot

/-- The elaborator on a declaration at file scope of an object with
`extern` and without an initializer (§6.7.1, §6.9.2p1) of an identifier
no declaration before declares, which the translation unit does not
define (`lextObj`): the elaborator declares the object, with external
linkage and its own core name (§6.2.2p4, p5), as only declared, and
binds the identifier; the surface semantics leaves it out of scope
(§6.9p5). -/
theorem UInv.extObj (hs : PSane dm) {σ : PEnv} {s0 s s' : Elab.St} {specs specs' : List Ast.Spec}
    {ds : List Ast.InitDeclarator} {x : String} {t : CType} {c : Qual} {out : List Stmt}
    (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : ldecl (lsizeT dm σ) σ.stags σ.tds (.decl specs' ds) = some (x, t, c, none))
    (hsp : ∀ info s1, elabSpecs fuel specs s0 = .ok (info, s1) → s1 = s ∧
      ∀ ps t0 c0, lbaseP σ.stags σ.tds specs' ps = some (t0, c0) →
        info = { ty := { ty := t0, const := c0.const, volatile := c0.volatile }, storage := if true then some "extern" else none })
    (hone0 : s0.ids.length ≤ 1) (hx : σ.ids x = none) (hk : lknown opre x = false)
    (he : elabDecl (.decl specs ds) s0 = .ok (out, s')) :
    UInv dm ptrs FS pre OS (opre ++ [(lextObj σ x t c, false)]) σ s' := by
  obtain ⟨hl, hfi, hob, -, -⟩ := h.fresh hx hk
  have hint0 : s.links.any (fun l => l.2.1 == x && l.2.2) = false :=
    any_links (fun l hl => (h.ls.links l hl).1) hl
  obtain ⟨th, s2, hs2, hth⟩ := elabDecl_fileG (a := 0) (al := false) (ext := true) (st := false)
    (sizeOk_lsizeT hs.sane h.toUScope.sz) hd hsp (by intro h; cases h)
    h.ft.tagsOk h.tdef hone0 (ldecl_notFunc h.tdef hd) hl
    h.multi hfi hob hint0 (fun _ _ _ _ hi => by cases hi) he
  simp only at hth
  rw [setAl_zero] at hs2
  subst hs2
  subst hth
  have hne : ∀ o ∈ opre, o.1.name ≠ x := fun o ho he => by
    have := lknown_of ho
    rw [he, hk] at this
    cases this
  refine ⟨h.toUScope.hide hx rfl rfl (h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      bindIds_ne (fun y => findSome_bindIds h.scope x y _) (fun y hy => any_push_name y hy),
    h.multi, h.unit, bindIds_length h.one, ?_, h.bound, h.funs, h.units, ?_,
    fun o ho => ?_, h.ftags, fun o ho => ?_, ?_⟩
  · show LinkSigs σ pre ((x, x, false) :: s.links) _ _
    rw [List.map_append]
    exact h.ls.hide
  · show ObjsR dm ptrs FS OS (s.objs.push (newObj x t c none (!true) s.unit)).toList _
    rw [Array.toList_push]
    exact h.objs.snoc ⟨rfl, rfl, h.unit, .inl rfl, rfl, by simp [newObj], .inl ⟨rfl, rfl⟩⟩
  · rcases List.mem_append.1 ho with ho | ho
    · exact h.obound o ho
    · simp only [List.mem_singleton] at ho
      subst ho
      exact .inr ⟨by simp [lextObj, hx], by simp [lextObj, hx]⟩
  · rcases List.mem_append.1 ho with ho | ho
    · exact h.otags o ho
    · simp only [List.mem_singleton] at ho
      subst ho
      exact TExt.refl _
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨h.onodup, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    exact hne o ho

/-- The elaborator on a declaration at file scope of an object with
`extern` and without an initializer (`lfileDecl`) that the translation
unit does not define (`UInv.extObj`). -/
theorem UInv.extFile (hs : PSane dm) {σ : PEnv} {s s' : Elab.St} {dcl : Ast.Decl}
    {x : String} {t : CType} {c : Qual} {out : List Stmt} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = some (x, t, c, none, true))
    (hx : σ.ids x = none) (hk : lknown opre x = false)
    (he : elabDecl dcl s = .ok (out, s')) :
    UInv dm ptrs FS pre OS (opre ++ [(lextObj σ x t c, false)]) σ s' := by
  obtain ⟨specs, specs', ds, rfl, hdl, hx'⟩ := lfileDecl_some hd
  obtain ⟨ps0, ⟨t0, c0⟩, hb⟩ := ldecl_lbaseP hdl
  rcases hx' with ⟨h1, -⟩ | ⟨-, rfl, -⟩ | ⟨h1, -⟩
  · cases h1
  · exact h.extObj hs hdl (fun info s1 h1 => by
      obtain ⟨rfl, rfl⟩ := elabSpecs_extern hb h.ft.tagsOk h.tdef h1
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩) h.one hx hk he
  · cases h1

/-- The linkage of the identifier of a declaration with `extern` at file
scope of an object of the translation unit that is not in scope: the
identifier has external linkage, the same as a declaration before gave it,
and its core name is the identifier (§6.2.2p4, p5). -/
theorem linkName_extO {x : String} {s s' : Elab.St} {c : Ident}
    (hl : ∀ v, s.links.lookup x = some v → v.1 = x) (hm : s.multi = false)
    (h : linkName x (some "extern") false s = .ok (c, s')) :
    c = x ∧ s' = { s with links :=
      if (s.links.lookup x).isSome then s.links else (x, x, false) :: s.links } := by
  rcases e : s.links.lookup x with _ | v
  · obtain ⟨h1, h2⟩ := linkName_newO (.inr (.inl rfl)) e hm h
    exact ⟨h1, by simpa using h2⟩
  · obtain ⟨v1, v2⟩ := v
    have hv1 : v1 = x := hl _ e
    subst v1
    unfold linkName at h
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.pure, e] at h
    generalize s.ids.findSome? (·.lookup x) = b at h
    rcases b with _ | (_ | _ | ⟨c', q, _ | _⟩ | ⟨c', t⟩) <;> cases v2 <;>
    · esimp h
      try split at h
      all_goals first
        | exact absurd h err_ok
        | (obtain ⟨rfl, rfl⟩ := h; all_goals (refine ⟨rfl, ?_⟩; all_goals simp))

/-- The elaborator on a declaration at file scope of an object with
`extern` and without an initializer (`lfileDecl`) of an identifier out of
scope that names an object the translation unit does not define, of the
same type (`lextKnown`, `lextObj`): the elaborator declares the object
again (§6.2.2p4), which keeps it as it was, and binds the identifier
again; the surface semantics leaves it out of scope (§6.9p5). -/
theorem UInv.extAgain (hs : PSane dm) {σ : PEnv} {s s' : Elab.St} {dcl : Ast.Decl}
    {x : String} {t : CType} {c : Qual} {out : List Stmt} (h : UInv dm ptrs FS pre OS opre σ s)
    (hd : lfileDecl (lsizeT dm σ) σ.stags σ.tds dcl = some (x, t, c, none, true))
    (hx : σ.ids x = none) (hk : lextKnown opre x t c = true)
    (he : elabDecl dcl s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre σ s' := by
  obtain ⟨specs, specs', ds, rfl, hdl, hx'⟩ := lfileDecl_some hd
  obtain ⟨ps0, ⟨t0, c0⟩, hb⟩ := ldecl_lbaseP hdl
  obtain ⟨-, rfl, -⟩ : true = true ∧ specs = .storage "extern" :: specs' ∧ _ := by
    rcases hx' with ⟨h1, -⟩ | h2 | ⟨h1, -⟩
    · cases h1
    · exact h2
    · cases h1
  -- the object the unit does not define, of the same type
  obtain ⟨p, hp, hpk⟩ := List.any_eq_true.1 hk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpk
  obtain ⟨⟨⟨hpx, hpt⟩, hpq⟩, hpc⟩ := hpk
  have hxh : x ∈ opre.map (·.1.name) := hpx ▸ List.mem_map_of_mem hp
  -- its linkage
  have hl : ∀ v, s.links.lookup x = some v → v.1 = x := fun v hv => by
    obtain ⟨h2, -⟩ := h.ls.links _ (lookup_mem hv)
    obtain ⟨v1, v2⟩ := v
    simp only at h2
    exact h2
  have hfi : s.funIdx x = none := by
    unfold Elab.St.funIdx
    rw [Array.findIdx?_eq_none_iff]
    intro g hg
    have hk : sigKey g ∈ s.funSigs.toList.map sigKey :=
      List.mem_map_of_mem (Array.mem_toList_iff.2 hg)
    have hs := (h.ls.keys _ hk).isSome
    have hne : g.name ≠ x := by
      intro hgx
      change (σ.ids g.name).isSome = true at hs
      rw [hgx, hx] at hs
      cases hs
    simp [hne]
  -- the elaborator's object
  obtain ⟨i, hi⟩ : ∃ i, s.objIdx x = some i := by
    have hn : x ∈ s.objs.toList.map (·.name) := by rw [h.objs.names]; exact hxh
    obtain ⟨g, hg, hgx⟩ := List.mem_map.1 hn
    obtain ⟨q, -, hq⟩ := h.objs.mem g hg
    rcases e : s.objIdx x with _ | i
    · unfold Elab.St.objIdx at e
      rw [Array.findIdx?_eq_none_iff] at e
      have := e g (Array.mem_toList_iff.1 hg)
      simp [hgx, hq.2.2.1, h.unit] at this
    · exact ⟨i, rfl⟩
  obtain ⟨his, hio, -⟩ : ∃ his : i < s.objs.size,
      (s.objs[i].name == x && s.objs[i].unit == s.unit) = true ∧ True := by
    unfold Elab.St.objIdx at hi
    obtain ⟨his, hio, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
    exact ⟨his, hio, trivial⟩
  have hoi : s.objs[i]! = s.objs[i] := getElem!_pos s.objs i his
  have hgm : s.objs[i] ∈ s.objs.toList := Array.mem_toList_iff.2 (Array.getElem_mem his)
  obtain ⟨q, hq, hok⟩ := h.objs.mem _ hgm
  have hqp : q = p := by
    refine nodup_map_inj h.onodup hq hp ?_
    show q.1.name = p.1.name
    rw [← hok.1, hpx]
    simp only [Bool.and_eq_true, beq_iff_eq] at hio
    exact hio.1
  subst hqp
  obtain ⟨hn1, hty, -⟩ := hok
  -- the elaborator on the declaration
  obtain ⟨th, hth⟩ := elabDecl_fileObj (stg := some "extern")
    (sizeOk_lsizeT hs.sane h.toUScope.sz) hdl (.inr (.inl rfl)) (fun info s1 h1 => by
      obtain ⟨rfl, rfl⟩ := elabSpecs_extern hb h.ft.tagsOk h.tdef h1
      exact ⟨rfl, fun _ t1 c1 h' => by cases lbaseP_unique hb h'; rfl⟩) h.ft.tagsOk h.tdef h.one
    (ldecl_notFunc h.tdef hdl) (fun cn s1 h1 => linkName_extO hl h.multi h1) he
  obtain ⟨T, s6, h6, rfl⟩ := hth
  have hfi5 : ∀ lk : List (String × Ident × Bool),
      ({ s with links := lk, threads := th } : Elab.St).funIdx x = none := fun _ => hfi
  have ho5 : ∀ lk : List (String × Ident × Bool),
      ({ s with links := lk, threads := th } : Elab.St).objIdx x = some i := fun _ => hi
  have hoi5 : ∀ lk : List (String × Ident × Bool),
      ({ s with links := lk, threads := th } : Elab.St).objs[i]! = s.objs[i] := fun _ => hoi
  obtain ⟨-, hT, rfl⟩ := declareObj_gen (hfi5 _) (ho5 _) (hoi5 _) (by rw [hty, hpt, compositeTy_self]; simp) h6
  have hT' : T = { ty := t, const := c.const, volatile := c.volatile } := by
    rw [hT, hty, hpt, hpq, hpc]
    split <;> rfl
  subst hT'
  have hset : ∀ (o : GlobalObj) (b : Bool), b = false → o.ty = { ty := t, const := c.const, volatile := c.volatile } →
      o = s.objs[i] →
      s.objs.set! i { o with ty := { ty := t, const := c.const, volatile := c.volatile }, init := none.or o.init, tentative := o.tentative || b }
        = s.objs := by
    intro o b hb hoty ho
    subst hb
    have he : ({ o with ty := { ty := t, const := c.const, volatile := c.volatile }, init := none.or o.init, tentative := o.tentative || false }
        : GlobalObj) = o := by
      rw [← hoty]; cases o; simp
    rw [he, ho, Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left his]
    exact Array.set_getElem_self his
  have hoty : s.objs[i].ty = { ty := t, const := c.const, volatile := c.volatile } := by rw [hty, hpt, hpq, hpc]
  have hls : LinkSigs σ pre
      (if (s.links.lookup x).isSome then s.links else (x, x, false) :: s.links)
      (s.funSigs.toList.map sigKey) (opre.map (·.1.name)) := by
    split
    · exact h.ls
    · exact h.ls.hide.mono (fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · exact hy
        · rw [List.mem_singleton.1 hy]; exact hxh)
  refine ⟨h.toUScope.hide hx rfl rfl
      (h.ft.keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      bindIds_ne (fun y => findSome_bindIds h.scope x y _) (fun y hy => ?_),
    h.multi, h.unit, bindIds_length h.one, hls, h.bound, h.funs, h.units, ?_,
    h.obound, h.ftags, h.otags, h.onodup⟩
  · show (s.objs.set! i _).any _ = true
    rw [hset _ _ (by decide) hoty rfl]; exact hy
  · show ObjsR dm ptrs FS OS (s.objs.set! i _).toList opre
    rw [hset _ _ (by decide) hoty rfl]; exact h.objs

/-- The tag `o`, if any, of an enumeration at file scope, not declared
before there (§6.7.2.3p1), now declares the enumeration (§6.7.2.3p6):
the scopes agree after it. -/
theorem UInv.enumTag {σ : PEnv} {s : Elab.St} {o : Option String}
    (h : UInv dm ptrs FS pre OS opre σ s)
    (hx : ∀ x, o = some x → s.tags.head?.bind (·.lookup x) = none) :
    UInv dm ptrs FS pre OS opre (σ.enumTag o) (enumSt s o) := by
  cases o with
  | none => exact h
  | some x =>
  obtain ⟨f0, hf0, hl0⟩ := h.ft.scope
  have hx0 : f0.lookup x = none := by simpa [hf0] using hx x rfl
  have hst : σ.stags x = none := by
    rcases hl0 x with e | ⟨e, -⟩
    · rw [hx0] at e
      rcases e' : σ.stags x with _ | kc
      · rfl
      · rw [e'] at e; cases e
    · exact e
  have hσ : σ.enumTag (some x) = { σ with here := x :: σ.here } := by
    simp only [PEnv.enumTag]
    congr 1
    funext y
    by_cases e : y = x
    · subst e; simp [hst]
    · simp [e]
  have hS : enumSt s (some x) = { s with tags := [(x, enumInfo x) :: f0] } := by
    simp [enumSt, hf0]
  rw [hσ, hS]
  have ft := h.ft
  have ft' : FileTags dm { σ with here := x :: σ.here } { s with tags := [(x, enumInfo x) :: f0] } :=
    ⟨ft.tenv, ft.flex, ft.pos, ft.bits, ft.bitsOk, ft.bitsIn, ft.quals,
      ⟨_, rfl, fun y => by
        by_cases e : y = x
        · subst e; exact .inr ⟨hst, by simp⟩
        · have e' : (y == x) = false := by simpa using e
          simp only [List.lookup_cons, e']
          exact hl0 y⟩,
      ft.undef, ft.lay, ft.complete, ft.comps, ft.impl, ft.stagsIn, ft.cnt, ft.qdef⟩
  exact ⟨⟨h.edm, h.guard, ft', h.scope, h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, h.den, h.ids, h.oids, h.enum, h.tdef, h.tdobj⟩,
    h.multi, h.unit, h.one, h.ls.ids rfl, h.bound, h.funs, h.units, h.objs, h.obound, h.ftags,
    h.otags, h.onodup⟩

/-- A new tag at file scope, for a type that is not complete, is what
`structCore` makes for a definition of the tag (§6.7.2.3p6–p8). -/
theorem structCore_new {K : CompositeKind} {x c : String} {s s1 s2 : Elab.St}
    (hfile : s.ids.length ≤ 1) (hl : s.tags.head?.bind (·.lookup x) = none)
    (h1 : newCoreTag x K s = .ok (c, s1))
    (h2 : bindTag x { isEnum := false, kind := K, core := c } s1 = .ok ((), s2)) :
    structCore K (some x) s = .ok (c, s2) := by
  simp only [structCore, lookupTagHere, newTag, atFileScope, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind, hl, hfile, decide_true,
    ↓reduceIte, h1, h2]

/-- The scopes agree after a tag that no declaration before declares
declares a structure or union type that is not complete (`PEnv.fwdFile`,
§6.7.2.3p7, p8). -/
theorem UInv.openFwd {σ : PEnv} {s S0 : Elab.St} {K : CompositeKind} {x c : String}
    (h : UInv dm ptrs FS pre OS opre σ s) (hx : σ.stags x = none) (hdot : '.' ∉ x.toList)
    (hc : structCore K (some x) s = .ok (c, S0)) :
    c = x ∧ UInv dm ptrs FS pre OS opre (σ.openTag x K x) S0 := by
  obtain ⟨rfl, hfr, hF, hmq, hq, hcq, hf⟩ := h.ft.toP.openTag h.one hx hdot hc
  refine ⟨rfl, ?_⟩
  have hF' : FileTags dm (σ.openTag c K c) S0 := by
    refine ⟨hF.tenv, hF.flex, hF.pos, hF.bits, hF.bitsOk, hF.bitsIn, fun k tg f => ?_, hF.scope,
      hF.undef, hF.lay, hF.complete, hF.comps, hF.impl, fun y k c' hy => ?_, hF.cnt, hF.qdef⟩
    · by_cases e : tg = c
      · subst e
        rw [hmq, hq k f]
        exact congrArg (fun x : Qual => (x.const, x.volatile)) (hcq k f).symm
      · exact hF.quals k tg f (by simpa using e)
    · rcases hF.stagsIn y k c' hy with h1 | h1 | h1
      · exact .inl h1
      · have h1 := List.mem_singleton.1 h1
        simp only [Prod.mk.injEq] at h1
        obtain ⟨-, rfl⟩ := h1
        by_cases e : y = c'
        · subst e
          exact .inr ⟨rfl, hdot, hf, fun k' f => ⟨by rw [hmq]; exact hq k' f, hcq k' f⟩⟩
        · simp only [PEnv.openTag, e, ↓reduceIte] at hy
          rcases h.ft.stagsIn y k c' hy with h2 | ⟨h2, -⟩
          · exact .inl h2
          · exact absurd h2.symm e
      · exact .inr h1
  rw [hfr] at hF' ⊢
  exact ⟨⟨h.edm, h.guard, hF', h.scope, h.dcall, h.dfst, h.dpf, h.nostat, h.nofile, h.den, h.ids, h.oids, h.enum, h.tdef, h.tdobj⟩,
    h.multi, h.unit, h.one, h.ls.ids rfl, h.bound, h.funs, h.units, h.objs, h.obound, h.ftags,
    h.otags, h.onodup⟩

theorem fwdFile_new {σ σ1 : PEnv} {k : CompositeKind} {x : String}
    (h : σ.fwdFile k x = some σ1) :
    (σ.stags x = none ∧ '.' ∉ x.toList ∧ σ1 = σ.openTag x k x) ∨
      (∃ c, σ.stags x = some (k, c) ∧ σ1 = σ) := by
  unfold PEnv.fwdFile at h
  split at h
  · rename_i k' c hx
    split at h
    · rename_i hk; cases h; exact .inr ⟨c, by rw [hx, hk], rfl⟩
    · cases h
  · rename_i hx
    split at h
    · cases h
    · rename_i hd; cases h; exact .inl ⟨hx, by simpa using hd, rfl⟩

/-- The elaborator on `struct x;` or `union x;` at file scope
(§6.7.2.3p7): the scopes agree after it. -/
theorem UInv.fwdDecl {σ σ1 : PEnv} {s s' : Elab.St} {u : Bool} {x : String} {out : List Stmt}
    (h : UInv dm ptrs FS pre OS opre σ s)
    (hf : σ.fwdFile (if u then .union else .struct) x = some σ1)
    (he : elabDecl (.decl [.suRef u x] []) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre σ1 s' := by
  obtain ⟨f0, hf0, hl0⟩ := h.ft.scope
  unfold elabDecl at he
  simp only [bind, StateT.bind, Except.bind, atFileScope, get, getThe, MonadStateOf.get,
    StateT.get, pure, StateT.pure, Except.pure, lookupTagHere] at he
  simp only [h.one, decide_true, ↓reduceIte] at he
  rcases ht : s.tags.head?.bind (·.lookup x) with _ | ti
  · simp only [ht] at he
    obtain ⟨c, s1, h1, he⟩ := stbind_ok he
    obtain ⟨⟨⟩, s2, h2, he⟩ := stbind_ok he
    simp only [StateT.pure] at he
    obtain ⟨-, rfl⟩ := he
    rcases fwdFile_new hf with ⟨hx, hdot, rfl⟩ | ⟨c', hx, -⟩
    · exact (h.openFwd hx hdot (structCore_new h.one ht h1 h2)).2
    · have : f0.lookup x = none := by simpa [hf0] using ht
      rcases hl0 x with e | ⟨e, -⟩
      · rw [this, hx] at e; cases e
      · rw [hx] at e; cases e
  · simp only [ht] at he
    generalize (if u then CompositeKind.union else .struct) = K at hf he
    split at he
    · exact absurd he err_bind_ok
    · rename_i hk
      cases he
      rcases fwdFile_new hf with ⟨hx, -, -⟩ | ⟨-, -, rfl⟩
      · exfalso
        have hti : f0.lookup x = some ti := by simpa [hf0] using ht
        rcases hl0 x with e | ⟨-, e⟩
        · rw [hti, hx] at e; cases e
        · rw [hti] at e; cases e; simp [enumInfo] at hk
      · exact h

/-- The declaration specifiers `typedef struct x` with a tag `x` that no
declaration before declares: a new tag, of a type that is not complete
(§6.7.2.3p8). -/
theorem elabSpecs_tdefFwd {n : Nat} {u : Bool} {x : String} {s s' : Elab.St} {info : SpecInfo}
    {f0 : List (String × TagInfo)} (hf0 : s.tags = [f0]) (hfile : s.ids.length ≤ 1)
    (hl : ∀ ti, f0.lookup x = some ti → ti.isEnum = true)
    (h : elabSpecs (n + 1) [.storage "typedef", .suRef u x] s = .ok (info, s')) :
    ∃ c, structCore (if u then .union else .struct) (some x) s = .ok (c, s') ∧
      info = { ty := { ty := .composite (if u then .union else .struct) c }, storage := some "typedef" } := by
  rw [elabSpecs] at h
  simp only [bind, StateT.bind, Except.bind] at h
  rw [List.forIn_cons] at h
  simp only [bind, StateT.bind, Except.bind] at h
  simp only [show ("typedef" == "_Thread_local") = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.isSome_none, Bool.false_and, Bool.or_false, pure, StateT.pure, Except.pure] at h
  simp only [List.forIn_cons, List.forIn_nil, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] at h
  rcases ht : f0.lookup x with _ | ti
  · simp only [lookupTag, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind, hf0, List.findSome?_cons, List.findSome?_nil, ht, newTag,
      atFileScope, hfile, decide_true, ↓reduceIte] at h
    rcases h1 : newCoreTag x (if u then .union else .struct) s with _ | ⟨c, s1⟩ <;> rw [h1] at h
    · cases h
    dsimp only at h
    rcases h2 : bindTag x { isEnum := false, kind := if u then .union else .struct, core := c } s1 with
      _ | ⟨⟨⟩, s2⟩ <;> rw [h2] at h
    · cases h
    simp [StateT.pure, pure, Except.pure, PrimCount.total] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c, structCore_new hfile (by simp [hf0, ht]) h1 h2, rfl⟩
  · have := hl ti ht
    simp [lookupTag, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind, hf0, ht, this, err, throw, throwThe,
      MonadExceptOf.throw, StateT.lift] at h

/-- The elaborator on a typedef declaration at file scope whose
specifiers define a structure or union type, or declare its tag (`ltagTdef`): the type, as
`UInv.tagDef` says, then the typedef name, as `UInv.tdefDecl` says
(§6.7.8p3, §6.7.2.3p6). -/
theorem UInv.tagTdef (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St} {d : Ast.Decl} {x : String}
    {t : CType} {c : Qual} {out : List Stmt}
    (h : UInv dm ptrs FS pre OS opre σ s) (htd : ltagTdef dm σ d = some (σ1, x, t, c))
    (hx : σ1.ids x = none) (he : elabDecl d s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre (σ1.bind x (.tdef t c)) s' := by
  unfold ltagTdef at htd
  split at htd
  · -- a tag that is not declared before (§6.7.2.3p8)
    rename_i u y d0
    split at htd
    rotate_left
    · cases htd
    rename_i σ1' hst hfw
    obtain ⟨r, hr, he'⟩ := Option.map_eq_some_iff.1 htd
    cases he'
    obtain ⟨-, hdot, rfl⟩ := (fwdFile_new hfw).resolve_right
      (fun ⟨_, e, _⟩ => by rw [hst] at e; cases e)
    obtain ⟨f0, hf0, hl0⟩ := h.ft.scope
    have hl : ∀ ti, f0.lookup y = some ti → ti.isEnum = true := fun ti hti => by
      rcases hl0 y with e | ⟨-, e⟩
      · rw [hti, hst] at e; cases e
      · rw [hti] at e; cases e; rfl
    obtain ⟨info, S, hS⟩ := elabDecl_specs he
    rw [fuel_eq] at hS
    obtain ⟨c', hsc, rfl⟩ := elabSpecs_tdefFwd hf0 h.one hl hS
    obtain ⟨rfl, hU⟩ := h.openFwd hst hdot hsc
    obtain ⟨specs, dr, he0, hdr, hot⟩ := ltdef_some hr
    simp only [Ast.Decl.decl.injEq, List.cons.injEq, and_true, true_and] at he0
    obtain ⟨rfl, rfl⟩ := he0
    obtain ⟨ps0, t0, c0, hb, hD⟩ := ltdeclr_elab hdr
    have hst1 : (σ.openTag c' (if u then .union else .struct) c').stags c' =
        some ((if u then .union else .struct), c') := by simp [PEnv.openTag]
    simp only [lbaseP, lbase_suRef hst1, restrictFn_comp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨-, rfl⟩ := elabDecl_tdefAt (s0 := S)
      (fun info' s1 h1 => by
        rw [fuel_eq, hS] at h1
        cases h1
        exact ⟨rfl, rfl⟩)
      (hD S (sizeOk_lsizeT hs.sane hU.toUScope.sz) hU.ft.tagsOk
        hU.tdef) he
    exact hU.bindTdef (.inl hx) hot
  rotate_left
  · cases htd
  split at htd
  rotate_left
  · cases htd
  rename_i u tag members hsu
  obtain ⟨rfl, hpre⟩ := lsuDef_some hsu
  split at htd
  rotate_left
  · cases htd
  rename_i σ1' hd
  obtain ⟨r, hr, he'⟩ := Option.map_eq_some_iff.1 htd
  cases he'
  obtain ⟨info, S1, hS1⟩ := elabDecl_specs he
  rw [fuel_eq] at hS1
  obtain ⟨t', S, hS2⟩ := elabSpecs_storSu_ok (by decide) hpre hS1
  obtain ⟨c', rfl, hst1, hU⟩ := h.tagDef hs hd hS2
  obtain ⟨specs, dr, he0, hdr, hot⟩ := ltdef_some hr
  simp only [Ast.Decl.decl.injEq, List.cons.injEq, and_true, true_and] at he0
  obtain ⟨rfl, rfl⟩ := he0
  obtain ⟨ps0, t0, c0, hb, hD⟩ := ltdeclr_elab hdr
  simp only [lbaseP, lbase_suRefP hpre hst1, restrictFn_comp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨-, rfl⟩ := elabDecl_tdefAt (s0 := S)
    (fun info' s1 h1 => by
      rw [fuel_eq] at h1
      exact elabSpecs_storSu (by decide) hS2 hpre h1)
    (hD S (sizeOk_lsizeT hs.sane hU.toUScope.sz) hU.ft.tagsOk
      hU.tdef) he
  exact hU.bindTdef (.inl hx) hot

/-- The elaborator on a declaration of enumeration constants at file
scope (§6.7.2.2), with a tag or without: the scopes agree after it, with
the enumerators declared as their constants (`lenumerators`). -/
theorem UInv.enumDecl (hs : PSane dm) {σ σ1 : PEnv} {s s' : Elab.St} {o : Option String}
    {items : List Ast.Enumerator} {c : Bool} {out : List Stmt}
    (h : UInv dm ptrs FS pre OS opre σ s) (hl : lenumerators dm (σ.enumTag o) items 0 = some σ1)
    (he : elabDecl (.decl [.enum o items c] []) s = .ok (out, s')) :
    UInv dm ptrs FS pre OS opre σ1 s' := by
  obtain ⟨-, hx, h2⟩ := elabDecl_enum he
  exact elabEnumerators_inv hs.sane (UInv dm ptrs FS pre OS opre)
    (fun _ _ h => h.toUScope.sz)
    (fun _ _ _ v h hx => h.bindEnum v (h.none_of_here hx)) 99999 items 0 _ σ1 _ s'
    (h.enumTag hx) hl h2

/-- The elaborator on a declaration at file scope that defines an
enumeration type and declares an object of it (`lenumObj`, §6.7.2.2,
§6.7.2.3p6, §6.9.2): the enumeration constants, as `UInv.enumDecl`
says, then the object, of the type `int` (§6.7.2.2p4), as `UInv.lobj`
says. -/
theorem UInv.enumObj (hs : PSane dm) {σ σ1 σ2 : PEnv} {s s' : Elab.St} {dcl : Ast.Decl}
    {x : String} {t : CType} {c : Qual} {init : Option Ast.Init} {out : List Stmt}
    {os2 : List (LObj × Bool)} (h : UInv dm ptrs FS pre OS opre σ s)
    (heo : lenumObj dm σ dcl = some (σ1, (x, t, c, init)))
    (hlo : lobjDecl dm ptrs σ1 opre x t c init false = some (σ2, os2))
    (hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name))
    (he : elabDecl dcl s = .ok (out, s')) :
    UInv dm ptrs FS pre OS os2 σ2 s' := by
  obtain ⟨o, items, c0, d, rfl, hen, -, hdl⟩ := lenumObj_some heo
  have hl : lenumerators dm (σ.enumTag o) items 0 = some σ1 := hen
  obtain ⟨info, S, hS⟩ := elabDecl_specs he
  rw [show fuel = 99999 + 1 from rfl] at hS
  obtain ⟨hx, h2, hinfo⟩ := elabSpecs_enum hS
  have hE : UInv dm ptrs FS pre OS opre σ1 S :=
    elabEnumerators_inv hs.sane (UInv dm ptrs FS pre OS opre)
      (fun _ _ h => h.toUScope.sz)
      (fun _ _ _ v h hx => h.bindEnum v (h.none_of_here hx)) 99999 items 0 _ σ1 _ S
      (h.enumTag hx) hl h2
  refine hE.lobj (al := 0) (alf := false) (ext := false) (st := false) (specs' := [.prim "int"]) hs hdl
    (fun info' s1 h1 => ?_) (by intro h; cases h) (by intro h; cases h) h.one hlo hO he
  rw [show fuel = 99999 + 1 from rfl, hS] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  refine ⟨rfl, fun ps t0 c1 hb => ?_⟩
  cases ps <;>
  · simp [lbaseP, lbase, primSpecs, primKind, kindSpellings, List.isPerm, restrictFn, funTy] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hinfo]; rfl

end

/-- The elaborator on the external declarations of a translation unit of
the fragment (§6.9p1), one after the other: after them, the core
functions are those of all the definitions, and the objects of the
program those of all the declarations of objects, each defined
(§6.9.2p2), with its type after the unit (`lfill`). -/
theorem unit_loop (hs : PSane dm) {ptrs : String → Pointer} {FS : List (String × LFun)}
    {OS : List LObj} {frame : String → Nat}
    (hnd : (FS.map (·.1)).Nodup) {f : Ast.ExtDecl → PUnit → E (ForInStep PUnit)}
    (hf : ∀ l specs d kr body u s r s', f (.fn l specs d kr body) u s = .ok (r, s') →
      r = .yield PUnit.unit ∧ elabFun specs d kr body { s with line := l } = .ok ((), s'))
    (hg : ∀ l dc u s r s', f (.decl l dc) u s = .ok (r, s') →
      r = .yield PUnit.unit ∧ ∃ out, elabDecl dc { s with line := l } = .ok (out, s')) :
    ∀ (tu : Ast.TransUnit) (σ : PEnv) (s : Elab.St) (pre fsr : List (String × LFun))
      (opre : List (LObj × Bool)) (s' : Elab.St),
      UInv dm ptrs FS pre OS opre σ s → lunitA dm frame ptrs σ opre tu = some (fsr, OS) →
      pre ++ fsr = FS →
      forIn tu PUnit.unit f s = .ok (PUnit.unit, s') →
      ∃ σ' acc, UInv dm ptrs FS FS OS acc σ' s' ∧
        OS = (acc.filter (·.2)).map fun p => { p.1 with ty := lfill p.1.ty }
  | [], σ, s, pre, fsr, opre, s', h, hu, hp, he => by
    obtain ⟨rfl, -, hOS⟩ := lunitA_nil hu
    simp only [List.append_nil] at hp
    subst hp
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
    rw [← he.2]
    exact ⟨σ, opre, h, hOS⟩
  | .decl l dcl :: rest, σ, s, pre, fsr, opre, s', h, hu, hp, he => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at he
    obtain ⟨⟨r, s2⟩, h2, hr⟩ := bind_ok.1 he
    obtain ⟨rfl, out, h3⟩ := hg l _ _ s r s2 h2
    clear he
    rcases lunitA_decl hu with
      ⟨x, ret, tys, v, hpd, hv, ⟨hx, hk, h1, f', hf', hr', hps⟩ | ⟨⟨w, hx'⟩, h1⟩⟩ |
      ⟨σ1, x, t, c, init, ext, σ2, os2, hld, hlo, h1⟩ | ⟨σ1, -, -, htd, h1⟩ |
      ⟨σ1, -, -, -, hen, -, -, h1⟩ | ⟨x, t, c, -, -, -, -, htd, hx, h1⟩ |
      ⟨σ1, x, t, c, -, -, -, -, -, htt, hx, h1⟩ |
      ⟨σ1, x, t, c, init, σ2, os2, htt, -, hx, h1⟩ |
      ⟨x, t, c, -, hfd, hx, hk, -, h1⟩ | ⟨x, t, c, -, hfd, hx, hk, h1⟩ | ⟨hla, h1⟩ |
      ⟨specs, ds, al, ss, x, t, c, init, ext, σ2, os2, rfl, hal, hfd, hlo, h1⟩
    · obtain ⟨specs, d, x', r', tys', he', rfl, hd⟩ := lprotoOf_some hpd
      cases he'
      have hF : FS.lookup x = some f' :=
        lookup_of_mem hnd (by rw [← hp]; exact List.mem_append_right _ (lookup_mem hf'))
      have hlen : tys.length ≤ 8 := by
        obtain ⟨-, hok⟩ := lunitA_mem h1 x f' hf'
        simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [← hps]
        simpa using hok.1.1.1.2
      have h4 := (h.line l).decl hd hx hk (by simpa [lcompV, hx, lnoProtoD] using hv) ⟨hlen, f', hF, hr', hps⟩ h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · obtain ⟨specs, d, x', r', tys', he', rfl, hd⟩ := lprotoOf_some hpd
      cases he'
      have h4 := (h.line l).redecl hd hx' (by simpa [lcompV, hx', lnoProtoD] using hv) h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · have hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name) :=
        fun p hp' hb => lunitA_objSub h1 p hp' hb
      rcases hld.2 with ⟨hdl, rfl⟩ | ⟨-, hext, htd⟩
      · have h4 := (h.line l).fileObj hs hdl hlo hO h3
        exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
      · simp only at hext
        subst hext
        rcases ltagDecl_some htd with ⟨_, _, _, hr0, _⟩ |
          ⟨u, tag, members, ds, pr, hpr, hdt, ⟨rfl, ⟨-, -, -, hr0⟩ | ⟨hds, r', hr0, hdl⟩⟩ |
            ⟨rfl, hds, r', hr0, hdl, hn⟩⟩
        · cases hr0
        · cases hr0
        · simp only [Option.some.injEq] at hr0
          subst hr0
          have h4 := (h.line l).tagObj hs hpr hdt hds hdl hlo hO h3
          exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
        · simp only [Option.some.injEq] at hr0
          subst hr0
          have h4 := (h.line l).tagObjStatic hs hpr hdt hds hdl hn hlo hO h3
          exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · rcases ltagDecl_some htd with ⟨u, x, rfl, -, hfw⟩ |
        ⟨u, tag, members, ds, pr, hpr, hdt, ⟨rfl, ⟨rfl, rfl, htg, -⟩ | ⟨hne, r', hr0, -⟩⟩ |
          ⟨rfl, -, r', hr0, -⟩⟩
      · exact unit_loop hs hnd hf hg rest _ _ _ fsr _ s' ((h.line l).fwdDecl hfw h3) h1 hp hr
      · obtain ⟨info, S1, hS1, hS⟩ := elabDecl_su (.inl htg) h3
        rw [fuel_eq] at hS1
        obtain ⟨t', S, hS2⟩ := elabSpecs_su_ok hS1
        obtain ⟨c', rfl, -, h4⟩ := (h.line l).tagDef hs hdt hS2
        obtain ⟨rfl, -⟩ := elabSpecs_def hS2 hS1
        rw [hS rfl] at hr
        exact unit_loop hs hnd hf hg rest _ _ _ fsr _ s' h4 h1 hp hr
      · cases hr0
      · cases hr0
    · obtain ⟨o, items, c, rfl, hen'⟩ := lenumDecl_some hen
      have h4 := (h.line l).enumDecl hs hen' h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · have h4 := (h.line l).tdefDecl hs htd (hx.imp_left And.left) h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · have h4 := (h.line l).tagTdef hs htt hx.1 h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · have hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name) :=
        fun p hp' hb => lunitA_objSub h1 p hp' hb
      have h4 := (h.line l).enumObj hs htt hx hO h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · have h4 := (h.line l).extFile hs hfd hx hk h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · have h4 := (h.line l).extAgain hs hfd hx hk h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
    · -- a static assertion that holds (§6.7.10) leaves the state as it is
      obtain ⟨e, msg, k, v, rfl, hi, -⟩ := lassertOk_some hla
      have h4 := h.line l
      obtain ⟨rfl, -⟩ := elabDecl_assert hs.sane h4.toUScope.sz hi h3
      exact unit_loop hs hnd hf hg rest _ _ _ fsr _ s' h4 h1 hp hr
    · -- an object with alignment specifiers (§6.7.5)
      have hO : ∀ p ∈ os2, (σ2.ids p.1.name).isSome = true → p.1.name ∈ OS.map (·.name) :=
        fun p hp' hb => lunitA_objSub h1 p hp' hb
      have h4 := (h.line l).alObj hs hal hfd hlo hO h3
      exact unit_loop hs hnd hf hg rest _ s2 _ fsr _ s' h4 h1 hp hr
  | .fn l specs d kr body :: rest, σ, s, pre, fsr, opre, s', h, hu, hp, he => by
    obtain ⟨rfl, x, ret, params, cs, fs', v, hv, hd, hc, hok, -, h1, -, rfl, hBs⟩ := lunitA_fn hu
    have hBO : ∀ o ∈ lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body, o.name ∈ OS.map (·.name) := fun o ho =>
      lunitA_defSub h1 (o, true) (List.mem_append_right _ (List.mem_map_of_mem ho)) rfl
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at he
    obtain ⟨⟨r, s2⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨rfl, h3⟩ := hf l specs d [] body _ s r s2 h2
    have hF : FS.lookup x = some (LFun.ofDef dm ptrs σ x ret params v body (frame x) cs (lregs d)) :=
      lookup_of_mem hnd (by rw [← hp]; exact List.mem_append_right _ (List.mem_cons_self ..))
    have h4 : UInv dm ptrs FS (pre ++ [(x, LFun.ofDef dm ptrs σ x ret params v body (frame x) cs (lregs d))]) OS
        (opre ++ (lfunStats dm ptrs (σ.bind x (.fn x ret (params.map (·.2)) v)) ret params cs body).map (·, true))
        (tagsF dm (σ.bind x (.fn x ret (params.map (·.2)) v)) params cs body) s2 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true']
        at hc
      rcases hc with ⟨hx, hk⟩ | hdc
      · exact (h.line l).step hs (frame x) hd hx hk (by simpa [lcompV, hx] using hv) hok hBs hBO hF h3
      · obtain ⟨w, hx'⟩ := ldeclared_some hdc
        exact (h.line l).stepOld hs (frame x) hd hx' (by simpa [lcompV, hx'] using hv) hok hBs hBO hF h3
    exact unit_loop hs hnd hf hg rest _ s2 _ fs' _ s' h4 h1
      (by rw [← hp, List.append_assoc]; rfl) he

/-! ## The end of the translation unit and the program -/

/-- The end of a translation unit (§6.2.1p4): what it asks of the
functions the unit declares holds, and the next unit has a new file
scope. -/
theorem closeUnit_ok {s s' : Elab.St} {u : Unit} (h : closeUnit s = .ok (u, s')) :
    s' = { s with line := 0, fname := "", ids := [[]], tags := [[]], links := [],
                  unit := s.unit + 1 } := by
  unfold closeUnit at h
  simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, get, getThe, MonadStateOf.get, StateT.get] at h
  obtain ⟨⟨r, s2⟩, -, h⟩ := bind_ok.1 h
  simp only [set, MonadStateOf.set, StateT.set] at h
  cases h
  rfl

theorem forIn_except_yield {α β ε : Type} (l : List α) (f : α → β → Except ε (ForInStep β))
    (g : β → α → β) (h : ∀ a ∈ l, ∀ b, f a b = .ok (.yield (g b a))) :
    ∀ b, forIn l b f = .ok (l.foldl g b) := by
  induction l with
  | nil => intro b; rfl
  | cons a l ih =>
    intro b
    rw [List.forIn_cons, h a (List.mem_cons_self ..) b]
    exact ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) (g b a)

/-- A loop of the elaborator's monad that runs to its end without an
error yields what `g` yields, if each step yields that or fails. -/
theorem forIn_except_yieldE {α β ε : Type} (l : List α) (f : α → β → Except ε (ForInStep β))
    (g : β → α → β) (h : ∀ a ∈ l, ∀ b, f a b = .ok (.yield (g b a)) ∨ ∃ e, f a b = .error e) :
    ∀ b r, forIn l b f = .ok r → r = l.foldl g b := by
  induction l with
  | nil => intro b r hr; cases hr; rfl
  | cons a l ih =>
    intro b r hr
    rw [List.forIn_cons] at hr
    rcases h a (List.mem_cons_self ..) b with e | ⟨e, he⟩
    · rw [e] at hr
      exact ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) (g b a) r hr
    · rw [he] at hr; cases hr

theorem foldl_pushIf_toList {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ (l : List α) (acc : Array β),
      (l.foldl (fun b a => if p a = true then b.push (f a) else b) acc).toList =
        acc.toList ++ (l.filter p).map f
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_pushIf_toList p f l]
    by_cases h : p a = true
    · simp [h]
    · simp [h]

theorem filterMap_all {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, p a = true) →
      l.filterMap (fun a => if p a = true then some (f a) else none) = l.map f
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..), ↓reduceIte, List.map_cons,
      filterMap_all p f l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem foldl_push_toList {α β : Type} (f : α → β) :
    ∀ (l : List α) (acc : Array β), (l.foldl (fun b a => b.push (f a)) acc).toList =
      acc.toList ++ l.map f
  | [], acc => by simp
  | a :: l, acc => by simp []

/-- The object of the program that an object of the elaborator's state
defines (§6.9.2): of its name and type, aligned as its declarations ask
(§6.7.5p6), read-only if `const`, with its
initializer, none for a tentative definition (§6.9.2p2). -/
def globalOf (o : GlobalObj) : GlobalVar :=
  { name := o.name, ty := o.ty.ty, readOnly := o.ty.const, init := o.init.getD [], align := o.align }

/-- The object the core program has for the arguments of `main`
(§5.1.2.2.1p2): an array of one `char *`, zero-filled, so a null pointer
(§6.7.9p10). -/
def argvG : GlobalVar := { name := ".argv", ty := argvTy }

/-- The type of `int main(int, char **)` (§5.1.2.2.1p1). -/
def mainArgsTy : CType := .function (.int .int) [.int .int, argvParamTy] false

/-- The call of `main` the start-up makes, with `argc` 0 and `argv` the
array `.argv` (§5.1.2.2.1p2). -/
def startCall : Expr := .call mainArgsTy (.funcAddr "main") [.intConst .int 0, .decay (.var ".argv")]

/-- The entry point of a program whose `main` has parameters: it returns
what the call `startCall` returns (§5.1.2.2.3). -/
def startFun : FunDef :=
  { name := ".start", ret := .int .int, params := [], body := Stmt.return (some startCall) }

/-- `main`, which returns 0 when it reaches its closing `}` (§5.1.2.2.3),
and the other functions as they are. -/
def withRet0 (fd : FunDef) : FunDef :=
  if fd.name == "main" then { fd with body := .seq fd.body (Stmt.return (some (.intConst .int 0))) }
  else fd

theorem completeTentative_align (o : GlobalObj) : (completeTentative o).align = o.align := by
  unfold completeTentative
  split
  · split <;> rfl
  · rfl

/-- The program of one translation unit of function definitions and
objects with static storage duration (translation phase 8, §5.1.1.2):
each function is defined in it, once, by an external definition
(§6.9p5); `main` is defined as `int main(void)` or `int main(int, char
**)` (§5.1.2.2.1p1); each object defined is defined once, with a
complete type (§6.9.2p2, p3); and no tag of a structure or union type is
one the elaborator makes for itself (`implTag`). The program has the
structure and union types of the unit, in order. Without parameters, it
has the core functions of the definitions and the objects defined, in
order, and not those only declared, which the unit does not use
(§6.9p5); its entry point is `main`; with, it also has the
object `argvG` after the others, `main` returns 0 at its end
(`withRet0`, §5.1.2.2.3), and its entry point is the function
`startFun`, after the others. -/
theorem link_okG {s : Elab.St} {prog : Program} (hm : s.multi = false)
    (hc : ∀ d ∈ s.composites.toList, implTag d.tag = false)
    (hob : ∀ o ∈ s.objs.toList, (o.init.isSome || o.tentative) = true →
      (sizeAlign s.dm s.tenv (completeTentative o).ty.ty).isSome = true)
    (hsig : ∀ g ∈ s.funSigs.toList, g.defined = true ∧ g.inlineOnly = false ∧ (g.old = none ∨ g.old = some []))
    (hmain : ∀ g ∈ s.funSigs.toList, g.name = "main" →
      ∃ r, (∃ v, g.ty = .function r [] v) ∨ g.ty = .function r [.int .int, argvParamTy] false)
    (hfu : ∀ x ∈ s.funs.toList.zip s.funUnits.toList, ∃ g ∈ s.funSigs.toList,
      g.name = x.1.name ∧ g.unit = x.2)
    (hlen : s.funs.size ≤ s.funUnits.size)
    (he : link s = .ok prog) :
    prog.composites = s.composites.toList ∧
      ∃ g ∈ s.funSigs.toList, g.name = "main" ∧ g.internal = false ∧
        (((∃ v, g.ty = .function (.int .int) [] v) ∧
          prog.globals = (s.objs.toList.filter (fun o => o.init.isSome || o.tentative)).map
            (fun o => globalOf (completeTentative o)) ∧
          prog.main = "main" ∧ prog.funs = s.funs.toList) ∨
         (g.ty = mainArgsTy ∧
          prog.globals = (s.objs.toList.filter (fun o => o.init.isSome || o.tentative)).map
            (fun o => globalOf (completeTentative o)) ++ [argvG] ∧
          prog.main = ".start" ∧ prog.funs = s.funs.toList.map withRet0 ++ [startFun])) := by
  unfold link at he
  simp only [hm, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at he
  rw [forIn_except_yield _ _ (fun b f => (f.name, f.unit) :: b) (fun g hg b => by
    obtain ⟨h1, h2, -⟩ := hsig g hg
    simp [h1, h2, pure, Except.pure])] at he
  simp only at he
  have hfc : ∀ d ∈ s.composites.toList, renameTag (fun t => t) d.tag = d.tag := fun d hd => by
    have := hc d hd
    simp only [implTag, Bool.or_eq_false_iff] at this
    simp [renameTag, this.1]
  have hk : ∀ g ∈ s.funSigs.toList,
      (s.funSigs.toList.foldl (fun b f => (f.name, f.unit) :: b) []).contains (g.name, g.unit) =
        true := by
    have : ∀ (l : List FunSig) (b : List (Ident × Nat)) (g : FunSig), (g ∈ l ∨ (g.name, g.unit) ∈ b) →
        (g.name, g.unit) ∈ l.foldl (fun b f => (f.name, f.unit) :: b) b := by
      intro l
      induction l with
      | nil => intro b g h; simpa using h
      | cons a l ih =>
        intro b g h
        apply ih
        rcases h with h | h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr (List.mem_cons_self ..)
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
    intro g hg
    simpa using this _ [] g (.inl hg)
  have hfuns : (s.funs.toList.zip s.funUnits.toList).filterMap (fun x =>
      if (s.funSigs.toList.foldl (fun b f => (f.name, f.unit) :: b) []).contains (x.1.name, x.2) = true
      then some x.1 else none) = s.funs.toList := by
    rw [filterMap_all _ Prod.fst _ (fun x hx => by
      obtain ⟨g, hg, h1, h2⟩ := hfu x hx
      rw [← h1, ← h2]
      exact hk g hg)]
    exact List.map_fst_zip (by simpa using hlen)
  rw [hfuns] at he
  generalize hM : List.filter (fun f => f.name == "main" && !f.internal) s.funSigs.toList = M at he
  cases M with
  | nil => simp [throw, throwThe, MonadExceptOf.throw] at he
  | cons f rest =>
    have hf : f ∈ s.funSigs.toList ∧ f.name = "main" ∧ f.internal = false := by
      have : f ∈ List.filter (fun f => f.name == "main" && !f.internal) s.funSigs.toList := by
        rw [hM]; exact List.mem_cons_self ..
      simpa using this
    obtain ⟨hf1, hf2, hf3⟩ := hf
    obtain ⟨-, -, hold⟩ := hsig f hf1
    obtain ⟨r, hr⟩ := hmain f hf1 hf2
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hk f hf1] at he
    rcases hr with ⟨v, hr⟩ | hr
    · -- a definition without a prototype has the type of its parameters, of which there are none
      rcases hold with hold | hold <;> cases v
      case inl.true =>
        have h1 : (CType.function r [] true == .function (.int .int) [] false) = false := by simp
        have h2 : (CType.function r [] true ==
            .function (.int .int) [.int .int, .pointer {} (.pointer {} (.int .char))] false) = false := by simp
        simp only [hold, hr, h1, h2] at he
        simp [throw, throwThe, MonadExceptOf.throw] at he
      all_goals
        simp only [hold, hr, show isNoProto (.function r [] true) = true from rfl,
          show isNoProto (.function r [] false) = false from rfl, Bool.false_eq_true, ↓reduceIte] at he
        by_cases hr0 : r = .int .int
        · subst hr0
          simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Bool.not_false] at he
          split at he
          · cases he
          split at he
          · cases he
          rename_i gl hgl
          have hG := forIn_except_yieldE _ _
            (fun (b : Array GlobalVar) (o : GlobalObj) => if (o.init.isSome || o.tentative) = true then
              b.push (globalOf (completeTentative o)) else b) (fun o ho b => by
              by_cases hd : (o.init.isSome || o.tentative) = true
              · have h3 := hob o ho hd
                have h2 := completeTentative_align o
                have h3' : sizeAlign s.dm s.tenv (completeTentative o).ty.ty ≠ none := by
                  intro h0; rw [h0] at h3; cases h3
                left
                simp [hd, h2, h3', pure, Except.pure, List.filter, globalOf]
              · simp only [Bool.not_eq_true] at hd
                cases hr : s.refs.contains o.name
                · left; simp [hd, pure, Except.pure, List.filter]
                · right
                  simp [hd, throw, throwThe, MonadExceptOf.throw, List.filter, pure, Except.pure,
                    bind, Except.bind]) _ _ hgl
          have hgl' := congrArg Array.toList hG
          rw [foldl_pushIf_toList] at hgl'
          simp only [Except.ok.injEq] at he
          subst he
          refine ⟨?_, f, hf1, hf2, hf3, .inl ⟨⟨_, hr⟩, by simpa using hgl', rfl, rfl⟩⟩
          simpa using fun a ha => hfc a (by simpa using ha)
        · have h1 : (CType.function r [] false == .function (.int .int) [] false) = false := by
            simp [hr0]
          have h2 : (CType.function r [] false ==
              .function (.int .int) [.int .int, .pointer {} (.pointer {} (.int .char))] false) =
                false := by
            simp
          simp [h1, h2, throw, throwThe, MonadExceptOf.throw] at he
    · have hnp : isNoProto (.function r [.int .int, argvParamTy] false) = false := rfl
      rcases hold with hold | hold
      all_goals
        simp only [hold, hr, hnp, Bool.false_eq_true, ↓reduceIte] at he
        by_cases hr0 : r = .int .int
        · subst hr0
          have h1 : (CType.function (.int .int) [.int .int, argvParamTy] false ==
              .function (.int .int) [] false) = false := by
            simp
          simp only [↓reduceIte, argvParamTy, beq_self_eq_true, pure,
            Except.pure] at he
          simp only [argvParamTy] at h1
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at he
          split at he
          · cases he
          split at he
          · cases he
          rename_i gl hgl
          have hG := forIn_except_yieldE _ _
            (fun (b : Array GlobalVar) (o : GlobalObj) => if (o.init.isSome || o.tentative) = true then
              b.push (globalOf (completeTentative o)) else b) (fun o ho b => by
              by_cases hd : (o.init.isSome || o.tentative) = true
              · have h3 := hob o ho hd
                have h2 := completeTentative_align o
                have h3' : sizeAlign s.dm s.tenv (completeTentative o).ty.ty ≠ none := by
                  intro h0; rw [h0] at h3; cases h3
                left
                simp [hd, h2, h3', pure, Except.pure, List.filter, globalOf]
              · simp only [Bool.not_eq_true] at hd
                cases hr : s.refs.contains o.name
                · left; simp [hd, pure, Except.pure, List.filter]
                · right
                  simp [hd, throw, throwThe, MonadExceptOf.throw, List.filter, pure, Except.pure,
                    bind, Except.bind]) _ _ hgl
          have hgl' := congrArg Array.toList hG
          rw [foldl_pushIf_toList] at hgl'
          cases he
          refine ⟨by simpa using fun a ha => hfc a (by simpa using ha), f, hf1, hf2, hf3,
            .inr ⟨hr, by simpa [argvG, argvTy] using hgl', rfl, ?_⟩⟩
          rfl
        · have h1 : (CType.function r [.int .int, argvParamTy] false ==
              .function (.int .int) [] false) = false := by
            simp
          have h2 : (CType.function r [.int .int, argvParamTy] false ==
              .function (.int .int) [.int .int, .pointer {} (.pointer {} (.int .char))] false) =
                false := by
            simp [hr0]
          simp [h1, h2, throw, throwThe, MonadExceptOf.throw] at he

section
variable {ptrs : String → Pointer} {FS pre : List (String × LFun)} {OS : List LObj} {opre : List (LObj × Bool)}

/-- Each declaration of a function in the elaborator's state is that of
a function of the program, of its type (§6.2.7p2), defined if and only
if `pre` defines it (§6.9.1). -/
theorem UInv.sig_mem {σ : PEnv} {s : Elab.St}
    (h : UInv dm ptrs FS pre OS opre σ s) {g : FunSig} (hg : g ∈ s.funSigs.toList) :
    ∃ f, FS.lookup g.name = some f ∧ (∃ v, g.ty = .function f.ret f.tys v ∧ (v = true → f.tys = [])) ∧
      (g.defined = true ↔ g.name ∈ pre.map (·.1)) ∧
      (g.old = none ∨ g.old = some []) ∧ g.unit = 0 ∧ g.inlineOnly = false := by
  obtain ⟨h1, h2, h4, ⟨r, ps, v, h5, h6⟩, h7⟩ := h.ls.keys _ (List.mem_map_of_mem (f := sigKey) hg)
  change σ.ids g.name = some (.fn g.name r ps v) at h5
  rcases h.den _ _ h5 with ⟨r', ps', _, he, hl, f, hf, hr, hp⟩ | ⟨t, c, he, -⟩ | ⟨v, he⟩ | ⟨t, c, he⟩
  · simp only [PDen.fn.injEq, true_and] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨f, hf, ?_, h7, h1, h2, h4⟩
    rw [hr, hp]
    exact ⟨_, h6.1, hl.2⟩
  · cases he
  · cases he
  · cases he

/-- Each function definition of the program has a declaration in the
elaborator's state. -/
theorem UInv.mem_sig {σ : PEnv} {s : Elab.St}
    (h : UInv dm ptrs FS pre OS opre σ s) {yf : String × LFun} (hy : yf ∈ pre) :
    ∃ g ∈ s.funSigs.toList, g.name = yf.1 ∧ g.unit = 0 := by
  obtain ⟨r, ps, v', hb⟩ := h.bound _ (List.mem_map_of_mem hy)
  have hm := h.ls.keyOf _ _ _ _ _ hb
  rw [List.map_map] at hm
  obtain ⟨g, hg, hgx⟩ := List.mem_map.1 hm
  obtain ⟨-, hu, -⟩ := h.ls.keys _ (List.mem_map_of_mem (f := sigKey) hg)
  exact ⟨g, hg, hgx, hu⟩

theorem FunsR.length :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm ptrs FS OS fds fs →
      fds.length = fs.length
  | [], [], _ => rfl
  | _ :: _, (_, _) :: _, h => by simp [FunsR.length h.2.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

end

/-- The objects `gs` of the program are, in order, those of `os`
(§6.9.2): each of its name and type, of the alignment its declaration asks
for (§6.7.5p6), read-only if and only if it is
defined `const` (§6.7.3p6), with no
initializer for a tentative definition (§6.9.2p2), or the items of its
constant initializer (§6.7.9p4, `StaticAt`). -/
def GlobalsR (dm : DataModel) (ptrs : String → Pointer) (FS : List (String × LFun))
    (OS : List LObj) : List GlobalVar → List LObj → Prop
  | [], [] => True
  | g :: gs, o :: os => (g.name = o.name ∧ g.ty = o.ty ∧ g.readOnly = o.const ∧ g.align = o.align ∧
      ((o.init = none ∧ g.init = []) ∨ StaticAt dm ptrs FS OS o g.init)) ∧
      GlobalsR dm ptrs FS OS gs os
  | _, _ => False

/-- An object of the elaborator that is defined (§6.9.2p2): the linker
completes it, if it is an array of unknown size only tentatively
defined, to one element (`completeTentative`, `lfill`). -/
theorem ObjOk.complete {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj}
    {g : GlobalObj} {p : LObj × Bool} (h : ObjOk dm ptrs FS OS g p) (hd : p.2 = true) :
    completeTentative g = { g with ty := { g.ty with ty := lfill g.ty.ty } } := by
  obtain ⟨-, h2, -, h4, -, h7, h8⟩ := h
  unfold completeTentative
  split
  · rename_i e he
    rw [he]
    rcases h8 with ⟨-, hg⟩ | ⟨hlc, -⟩
    · rw [hd, hg] at h7
      simp only [Option.isSome_none, Bool.false_or] at h7
      rcases h4 with h4 | h4
      · simp [h7, hg, h4, lfill]
      · rw [h2] at he
        simp only at he
        rw [he] at h4
        simp [lincomplete] at h4
    · rw [h2] at he
      simp only at he
      rw [he] at hlc
      simp [lincomplete] at hlc
  · rename_i hne
    have : lfill g.ty.ty = g.ty.ty := by
      cases hh : g.ty.ty with
      | array e n =>
        cases n with
        | zero => exact absurd hh (hne e)
        | succ => rfl
      | _ => rfl
    rw [this]

/-- The objects of the program that the objects `gs` of the elaborator
define are, in order, those of `os` defined (§6.9.2), not those only
declared (§6.9p5). -/
theorem ObjsR.globals {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj} :
    ∀ {gs : List GlobalObj} {os : List (LObj × Bool)}, ObjsR dm ptrs FS OS gs os →
      GlobalsR dm ptrs FS OS ((gs.filter fun g => g.init.isSome || g.tentative).map
          fun g => globalOf (completeTentative g))
        ((os.filter (·.2)).map fun p => { p.1 with ty := lfill p.1.ty })
  | [], [], _ => trivial
  | g :: _, o :: _, h => by
    have h7 := h.1.2.2.2.2.2.1
    cases hd : o.2
    · rw [hd] at h7
      simp only [List.filter_cons, h7, hd, Bool.false_eq_true, ↓reduceIte]
      exact ObjsR.globals h.2
    · rw [hd] at h7
      have hc := h.1.complete hd
      obtain ⟨⟨h1, h2, -, -, h5, -, h8⟩, h⟩ := h
      simp only [List.filter_cons, h7, hd, ↓reduceIte, List.map_cons]
      rw [hc]
      refine ⟨⟨h1, by simp [globalOf, h2], by simp [globalOf, h2], h5, ?_⟩, ObjsR.globals h⟩
      rcases h8 with ⟨hi, hg⟩ | ⟨hlc, items, hg, hst⟩
      · exact .inl ⟨hi, by simp [globalOf, hg]⟩
      · rw [lfill_of _ hlc]
        exact .inr (show StaticAt dm ptrs FS OS o.1 _ from by simpa [globalOf, hg] using hst)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forIn_st_yield {α : Type} (l : List α) (f : α → PUnit → E (ForInStep PUnit)) (s : Elab.St)
    (h : ∀ a ∈ l, f a PUnit.unit s = .ok (.yield PUnit.unit, s)) :
    forIn l PUnit.unit f s = .ok (PUnit.unit, s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind, h a (List.mem_cons_self ..)]
    exact ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

/-- The structure that holds a `long double` in the core program
(`Fp.ldDef`) has a layout, of a positive size. -/
theorem define_ldDef (dm : DataModel) (hp : 0 < dm.sizeOf .ullong) :
    ∃ X, TypeEnv.define dm [] Fp.ldDef = some X ∧ ∀ ci ∈ X, 0 < ci.size ∧ ci.decl = Fp.ldDef := by
  have he : (["lo", "hi"] : List String).eraseDups.length = 2 := by decide
  simp [TypeEnv.define, Fp.ldDef, TypeEnv.find?, structOffsets, sizeAlign, he]
  exact Nat.lt_of_lt_of_le (by omega) (le_alignUp _ _)

/-- The elaborator proved on a translation unit of function definitions,
declarations of objects with static storage duration and definitions of
structure and union types of the fragment (§6.7.2.1, §6.9, §6.9.1,
§6.9.2) whose `main` has no parameters or the parameters `int, char **`
(§5.1.2.2.1p1), with the objects at `ptrs`: the structure and union
types of the core program define, one after the other as start-up
defines them, the type environment `E`, of types of nonzero size
(§6.2.5p20), empty if the program has none; each function and each
object of the unit is in the scope of some of them, those defined
before it (§6.2.1p4, p7); `main` returns `int`; there are core functions
`funs`, one for each definition, of the same name, in order, each of
which computes its definition: wherever its parameters are (§6.9.1p9),
its body agrees with the body of the definition in the environment of
the function, if the types are `E`, the objects are at `ptrs` and the
calls of the functions of the unit compute what `call'` says (§6.5.2.2).
If `main` has no parameters, the core program has the objects of the
unit, in order (`GlobalsR`), the functions `funs`, and its entry point
is `main`; if it has, the core program has the objects of the unit and
then the object `argvG` for the arguments (§5.1.2.2.1p2), the functions
`funs`, of which `main` returns 0 at its end (`withRet0`, §5.1.2.2.3),
and then the entry point `startFun`, which calls `main`. -/
theorem elabUnit_progG (hs : PSane dm) {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} {prog : Program} {used : List String} (frame : String → Nat)
    (ptrs : String → Pointer)
    (hu : lunit dm frame ptrs { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : elabUnit dm tu = .ok (prog, used)) :
    ∃ E, defineAll dm prog.composites [] = some E ∧ (∀ ci ∈ E, 0 < ci.size) ∧
    (prog.composites = [] → E = []) ∧
    (∀ yf ∈ fs, TExt yf.2.σ.tags E ∧ ∀ ci ∈ yf.2.σ.tags, 0 < ci.size) ∧
    (∀ o ∈ os, TExt o.σ.tags E) ∧
    ∃ f, fs.lookup "main" = some f ∧ f.ret = .int .int ∧
    ∃ funs : List FunDef, funs.map (·.name) = fs.map (·.1) ∧
    (∀ fd ∈ funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = E → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env (sigsOf fs) call' qs st pf) .int ctx (benv fd.params qs []) fd.body (.compound f.body)) ∧
    ((f.params = [] ∧ GlobalsR dm ptrs fs os prog.globals os ∧ prog.main = "main" ∧
        prog.funs = funs) ∨
     (f.params.map (·.2) = [.int .int, argvParamTy] ∧ ∃ gs, GlobalsR dm ptrs fs os gs os ∧
        prog.globals = gs ++ [argvG] ∧ prog.main = ".start" ∧
        prog.funs = funs.map withRet0 ++ [startFun])) := by
  unfold elabUnit elabUnits at he
  have h2 : ¬ ([("", tu)].length > 1) := by simp
  simp only [h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.forIn_cons, List.forIn_nil, bind, StateT.run,
    StateT.bind, Except.bind] at he
  generalize Ast.splitUnit tu = tu' at hu he
  have hnd := lunit_names tu' _ fs os hu
  obtain ⟨⟨u3, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨u2, s2⟩, h2, h3⟩ := bind_ok.1 h3
  obtain ⟨⟨u2', s2'⟩, h2', h2⟩ := bind_ok.1 h2
  obtain ⟨⟨u1, s1⟩, h1', h2'⟩ := bind_ok.1 h2'
  obtain ⟨⟨u0, s0⟩, h0, h1'⟩ := bind_ok.1 h1'
  have huA := lunit_some hu
  let sI : Elab.St :=
    { dm := dm, multi := decide False, files := (List.map (fun x => x.fst) [("", tu)]).toArray }
  change (forIn (Ast.unitDecls tu') PUnit.unit _ : Elab.E PUnit) sI = Except.ok (u0, s0) at h0
  have hinit : UInv dm ptrs fs [] os [] { ids := fun _ => none } sI :=
    ⟨⟨rfl, rfl, (FileTags.init (s := sI) (dm := dm) rfl rfl rfl rfl rfl rfl rfl rfl rfl).keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl, (by simp), rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl),
      (fun y d h => by cases h), (fun y _ _ _ h => by cases h), (fun y _ _ _ h => by cases h),
      (fun y _ h => by cases h), (fun y _ _ h => by cases h), (fun y _ _ h => by cases h)⟩,
      rfl, rfl, (by simp [sI]),
      ⟨(fun l hl => by cases hl), (fun y hy _ => by simp at hy),
        (fun _ h => by simp [sI] at h), (by simp [sI]), (fun y _ _ _ _ h => by cases h)⟩,
      (fun _ h => by cases h), trivial, rfl, trivial,
      (fun p hp => by cases hp), (fun _ h => by cases h),
      (fun p hp => by cases hp),
      by simp⟩
  cases u0
  obtain ⟨σ', acc, hI, hOS⟩ := unit_loop hs hnd (fun l specs d kr body u s r s' h => by
      simp only [StateT.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind,
        Except.bind] at h
      obtain ⟨⟨u5, s5⟩, h5, h⟩ := bind_ok.1 h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases u5
      exact ⟨rfl, h5⟩) (fun l dc u s r s' h => by
      simp only [StateT.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind,
        Except.bind] at h
      obtain ⟨⟨out, s5⟩, h5, h⟩ := bind_ok.1 h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, out, h5⟩) (Ast.unitDecls tu') _ _ [] fs _ s0 hinit huA rfl h0
  dsimp only at h1'
  have e1 := closeUnit_ok h1'
  subst e1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2'
  obtain ⟨rfl, rfl⟩ := h2'
  simp only [pure] at h2
  obtain ⟨-, rfl⟩ := h2
  have hob : ∀ o ∈ s0.objs.toList, (o.init.isSome || o.tentative) = true →
      (sizeAlign s0.dm s0.tenv (completeTentative o).ty.ty).isSome = true := fun g hg hgd => by
    obtain ⟨p, hp, hk⟩ := hI.objs.mem g hg
    have hd : p.2 = true := by rw [← hk.2.2.2.2.2.1]; exact hgd
    rw [hk.complete hd]
    have ho' : { p.1 with ty := lfill p.1.ty } ∈ os := by
      rw [hOS]
      exact List.mem_map_of_mem (f := fun p => { p.1 with ty := lfill p.1.ty })
        (List.mem_filter.2 ⟨hp, hd⟩)
    have hdo := (lunit_objs hu _ ho').1
    simp only [ldeclOk, Bool.and_eq_true] at hdo
    have hsz := hdo.2
    rw [hI.edm, hI.ft.tenv, hk.2.1]
    revert hsz
    cases hsz : sizeAlign dm p.1.σ.tags (lfill p.1.ty) with
    | none => simp
    | some r => intro _; simp [sizeAlign_ext (hI.otags p hp) _ hsz]
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h3
  obtain ⟨-, rfl⟩ := h3
  dsimp only at he
  have hlen : s0.funs.size ≤ s0.funUnits.size := by
    have h1 := hI.funs.length
    have h2 := congrArg List.length hI.units
    simp only [Array.length_toList, List.length_map] at h1 h2
    omega
  have hdef : ∀ g ∈ s0.funSigs.toList, ∃ f, fs.lookup g.name = some f ∧
      (∃ v, g.ty = .function f.ret f.tys v ∧ (v = true → f.tys = [])) ∧ g.defined = true ∧
        (g.old = none ∨ g.old = some []) ∧ g.unit = 0 ∧
        g.inlineOnly = false := fun g hg => by
    obtain ⟨f, hf, hty, hd, h1, h2, h4⟩ := hI.sig_mem hg
    exact ⟨f, hf, hty, hd.2 (lookup_mem_keys hf), h1, h2, h4⟩
  obtain ⟨p0, hlink, hp0⟩ := bind_ok.1 he
  -- the structure that holds a `long double`, if the program needs it
  obtain ⟨b, f1, f2, f3, f4⟩ := Fp.withLd_fields p0 (Fp.fpUses p0)
  have hpe : Fp.withLd p0 (Fp.fpUses p0) = prog := by cases hp0; rfl
  rw [hpe] at f1 f2 f3 f4
  obtain ⟨hcomp, g, hg1, hg2, -, hcase⟩ := link_okG (by exact hI.multi)
    (by exact hI.ft.impl) (by exact hob)
    (fun g hg => by
      obtain ⟨_, _, _, h1, h2, _, h3⟩ := hdef g hg
      exact ⟨h1, h3, h2⟩)
    (fun g hg hn => by
      obtain ⟨f, hf, ⟨v, hty, hv⟩, -⟩ := hdef g hg
      refine ⟨f.ret, ?_⟩
      rw [hty]
      rw [hn] at hf
      rcases hmain _ hf with hp | hp
      · exact .inl ⟨v, by simp [LFun.tys, hp]⟩
      · cases v
        · exact .inr (by simp only [LFun.tys, hp])
        · have := hv rfl
          simp [LFun.tys, hp] at this)
    (fun x hx => by
      obtain ⟨f, hmf, -⟩ := hI.funs.mem x.1 (List.of_mem_zip hx).1
      obtain ⟨g, hg, h1, h2⟩ := hI.mem_sig hmf
      refine ⟨g, hg, h1, ?_⟩
      have hu := (List.of_mem_zip hx).2
      rw [hI.units] at hu
      obtain ⟨_, _, h3⟩ := List.mem_map.1 hu
      rw [← h3]
      exact h2)
    (by exact hlen) hlink
  rw [hcomp] at f1
  rw [← f2, ← f3, ← f4] at hcase
  replace hcomp := f1
  change g ∈ s0.funSigs.toList at hg1
  obtain ⟨f, hlm, ⟨v, ht, -⟩, -⟩ := hdef g hg1
  rw [hg2] at hlm
  have hfs : ∀ fd ∈ s0.funs.toList, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → TExt σ'.tags ctx.tenv → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env (sigsOf fs) call' qs st pf) .int ctx (benv fd.params qs []) fd.body (.compound f.body) :=
    fun fd hfd => by
      obtain ⟨f, hf, hok⟩ := hI.funs.mem fd hfd
      obtain ⟨h1, h2, h3, h4⟩ := hok
      refine ⟨f, lookup_of_mem hnd hf, h1, h2, h3, fun ctx call' hd ht => h4 ctx call' hd ?_⟩
      exact (hI.ftags _ hf).1.trans ht
  have hft : ∀ yf ∈ fs, TExt yf.2.σ.tags σ'.tags ∧ ∀ ci ∈ yf.2.σ.tags, 0 < ci.size :=
    fun yf hyf => ⟨(tagsF_ext (dm := dm) _ yf.2.params yf.2.quals yf.2.body).trans (hI.ftags yf hyf).1,
      (hI.ftags yf hyf).2⟩
  -- the structure that holds a `long double`, if the unit names the type,
  -- is below the unit's types (`Fp.ldDef`)
  obtain ⟨X, hE, hXpos, hE0⟩ : ∃ X : TypeEnv, defineAll dm prog.composites [] = some (σ'.tags ++ X) ∧
      (∀ ci ∈ X, 0 < ci.size) ∧ (prog.composites = [] → σ'.tags ++ X = []) := by
    rw [hcomp]
    cases b
    · refine ⟨[], ?_, ?_, ?_⟩
      · simpa using hI.ft.comps
      · intro _ h; cases h
      · intro h0
        have := hI.ft.comps
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h0
        rw [h0] at this
        simp only [defineAll, Option.some.injEq] at this
        simp [← this]
    · obtain ⟨X, hX, hXp⟩ := define_ldDef dm (hs.sane.pos .ullong)
      refine ⟨X, ?_, fun ci hci => (hXp ci hci).1, fun h0 => by simp at h0⟩
      simp only [↓reduceIte, List.singleton_append, defineAll, hX, Option.bind_some]
      have := defineAll_append_base X _ [] σ'.tags hI.ft.comps (fun d hd => ?_)
      · simpa using this
      rw [Option.eq_none_iff_forall_ne_some]
      intro ci hci
      have h1 := hXp ci (List.mem_of_find?_eq_some hci)
      have h2 := List.find?_some hci
      have h3 := hI.ft.impl d hd
      simp only [h1.2, Fp.ldDef, Fp.ldTag, Bool.and_eq_true, beq_iff_eq] at h2
      simp [implTag, ← h2.2] at h3
  have hXE : TExt σ'.tags (σ'.tags ++ X) := TExt.append _ _
  have hpos : ∀ ci ∈ σ'.tags ++ X, 0 < ci.size := fun ci hci => by
    rcases List.mem_append.1 hci with h | h
    · exact hI.ft.pos ci h
    · exact hXpos ci h
  have hft : ∀ yf ∈ fs, TExt yf.2.σ.tags (σ'.tags ++ X) ∧ ∀ ci ∈ yf.2.σ.tags, 0 < ci.size :=
    fun yf hyf => ⟨(hft yf hyf).1.trans hXE, (hft yf hyf).2⟩
  have hfs : ∀ fd ∈ s0.funs.toList, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = σ'.tags ++ X → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env (sigsOf fs) call' qs st pf) .int ctx (benv fd.params qs []) fd.body (.compound f.body) :=
    fun fd hfd => by
      obtain ⟨f, a, b, c, d, h⟩ := hfs fd hfd
      exact ⟨f, a, b, c, d, fun ctx call' hd ht => h ctx call' hd (by rw [ht]; exact hXE)⟩
  have hotags : ∀ o ∈ os, TExt o.σ.tags (σ'.tags ++ X) := fun o ho => by
    rw [hOS] at ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho
    exact (hI.otags p (List.mem_filter.1 hp).1).trans hXE
  rcases hcase with ⟨⟨v', hg3⟩, hg, hmn, hfuns⟩ | ⟨hg3, hg, hmn, hfuns⟩
  · rw [hg3] at ht
    simp only [CType.function.injEq] at ht
    refine ⟨σ'.tags ++ X, hE, hpos, hE0, hft, hotags, f, hlm, ht.1.symm, s0.funs.toList,
      hI.funs.names, hfs, .inl ⟨?_, ?_, hmn, hfuns⟩⟩
    · have : f.tys = [] := ht.2.1.symm
      simpa [LFun.tys] using this
    · have hgl := hI.objs.globals
      rw [← hOS] at hgl
      rw [hg]; exact hgl
  · rw [hg3, mainArgsTy] at ht
    simp only [CType.function.injEq] at ht
    exact ⟨σ'.tags ++ X, hE, hpos, hE0, hft, hotags, f, hlm, ht.1.symm, s0.funs.toList,
      hI.funs.names, hfs, .inr ⟨ht.2.1.symm, _, by
      have hgl := hI.objs.globals
      rw [← hOS] at hgl
      exact hgl, hg, hmn,
        hfuns⟩⟩

/-- The elaborator proved on a translation unit of function definitions,
declarations of objects with static storage duration and definitions of
structure and union types of the fragment (§6.7.2.1, §6.9, §6.9.1,
§6.9.2) whose `main` has no parameters (§5.1.2.2.1), with the objects
at `ptrs`: the structure and union types of the core program define,
one after the other, the type environment `E`, empty if there is none;
the core program has the objects of the unit, in order (`GlobalsR`),
each with the items of its constant initializer (§6.7.9p4) or none
(§6.9.2p2); one function for each definition, of the same name, in
order; its entry point is `main`, defined as `int main(void)`; and each
core function computes its definition: wherever its parameters are
(§6.9.1p9), its body agrees with the body of the definition in the
environment of the function, if the types are `E`, the objects are at
`ptrs` and the calls of the functions of the unit compute what `call'`
says (§6.5.2.2). -/
theorem elabUnit_prog (hs : PSane dm) {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} {prog : Program} {used : List String} (frame : String → Nat)
    (ptrs : String → Pointer)
    (hu : lunit dm frame ptrs { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (he : elabUnit dm tu = .ok (prog, used)) :
    ∃ E, defineAll dm prog.composites [] = some E ∧ (prog.composites = [] → E = []) ∧
    GlobalsR dm ptrs fs os prog.globals os ∧ prog.main = "main" ∧
    prog.funs.map (·.name) = fs.map (·.1) ∧
    (∃ f, fs.lookup "main" = some f ∧ f.ret = .int .int ∧ f.params = []) ∧
    ∀ fd ∈ prog.funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = E → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env (sigsOf fs) call' qs) .int ctx (benv fd.params qs []) fd.body (.compound f.body) := by
  obtain ⟨E, hE, -, hE0, -, -, f, hlm, hret, funs, hnames, hfs, hcase⟩ :=
    elabUnit_progG hs frame ptrs hu (fun f h => .inl (hmain f h)) he
  rcases hcase with ⟨hp, hg, hmn, hfuns⟩ | ⟨hp, -⟩
  · subst hfuns
    exact ⟨E, hE, hE0, hg, hmn, hnames, ⟨f, hlm, hret, hp⟩, fun fd hfd => by
      obtain ⟨f, h1, h2, h3, h4, h5⟩ := hfs fd hfd
      exact ⟨f, h1, h2, h3, h4, fun ctx call' hd ht hg hc => h5 ctx call' hd ht hg hc _ storeOk_none _ (DevOk.none _)⟩⟩
  · rw [hmain f hlm] at hp
    simp at hp

/-- The elaborator proved on a translation unit of function definitions
and definitions of structure and union types of the fragment (§6.7.2.1,
§6.9, §6.9.1), without objects, whose `main` has no parameters
(§5.1.2.2.1): the structure and union types of the core program define,
one after the other, the type environment `E`, empty if there is none;
the core program has one function for each definition, of the same
name, in order, and no object; its entry point is `main`, defined as
`int main(void)`; and each core function computes its definition:
wherever its parameters are (§6.9.1p9), its body agrees with the body of
the definition in the environment of the function, if the types are `E`
and the calls of the functions of the unit compute what `call'` says
(§6.5.2.2). -/
theorem elabUnit_funs (hs : PSane dm) {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {prog : Program} {used : List String} (frame : String → Nat) (ptrs : String → Pointer)
    (hu : lunit dm frame ptrs { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, []))
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (he : elabUnit dm tu = .ok (prog, used)) :
    ∃ E, defineAll dm prog.composites [] = some E ∧ (prog.composites = [] → E = []) ∧
    prog.globals = [] ∧ prog.main = "main" ∧
    prog.funs.map (·.name) = fs.map (·.1) ∧
    (∃ f, fs.lookup "main" = some f ∧ f.ret = .int .int ∧ f.params = []) ∧
    ∀ fd ∈ prog.funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = E →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env (sigsOf fs) call' qs) .int ctx (benv fd.params qs []) fd.body (.compound f.body) := by
  obtain ⟨E, hE, hE0, hg, hm, hn, hmn, hf⟩ := elabUnit_prog hs frame ptrs hu hmain he
  refine ⟨E, hE, hE0, ?_, hm, hn, hmn, fun fd hfd => ?_⟩
  · cases h : prog.globals with
    | nil => rfl
    | cons _ _ => rw [h] at hg; exact hg.elim
  · obtain ⟨f, h1, h2, h3, h4, h5⟩ := hf fd hfd
    exact ⟨f, h1, h2, h3, h4, fun ctx call' hd ht hc => h5 ctx call' hd ht (fun _ h => by cases h) hc⟩
end safecc.Front.Sem
