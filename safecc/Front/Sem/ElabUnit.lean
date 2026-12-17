-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabProto
import safecc.Front.Sem.ElabFun
import safecc.Front.Elab.Link

/-!
# The elaborator proved on translation units

A translation unit of function definitions and declarations of
functions of the fragment (`lunit`: §6.9p1, §6.9.1, §6.7.6.3, each
definition in the scope of the declarations before it and of itself,
§6.2.1p4, and each declared function defined once, with one type,
§6.2.2p5, §6.2.7p2) is elaborated to a
program of one core function for each definition, in order, with no
object and no structure or union type, and whose entry point is `main`
if `main` is defined as `int main(void)` (§5.1.2.2.1). Each core function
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
program (`link_ok`, translation phase 8, §5.1.1.2) then keep every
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

/-- The linkage of the identifier of a function definition without a
storage-class specifier, in a program of one translation unit, that no
declaration before it declares: external, and its core name is the
identifier (§6.2.2p5). -/
theorem linkName_new {x : String} {s s' : Elab.St} {c : Ident}
    (hl : s.links.lookup x = none) (hm : s.multi = false)
    (h : linkName x none true s = .ok (c, s')) :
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

/-- The declarations of a function that a definition with a prototype
is the first of (§6.9.1): its core name `c`, its type `ty`, its
translation unit `u`, and whether it has internal linkage. -/
def defSig (c : Ident) (ty : CType) (u : Nat) (internal : Bool) : FunSig :=
  { name := c, ty := ty, defined := true, unit := u, internal := internal, inlineOnly := false }

/-- The first declaration of a function, which defines it with a
prototype (§6.9.1): a new declaration of the translation unit. -/
theorem declareFun_new {x : String} {c : Ident} {ret : CType} {tys : List CType} {s s' : Elab.St}
    {t : CType} (hi : s.funIdx c = none) (ho : s.objIdx c = none)
    (h : declareFun x c (.function ret tys false) true none true false false [] s = .ok (t, s')) :
    t = .function ret tys false ∧ s' = { s with funSigs := s.funSigs.push (defSig c
      (.function ret tys false) s.unit (s.links.any fun l => l.2.1 == c && l.2.2)) } := by
  unfold declareFun at h
  simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, ho, hi] at h
  esimp h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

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

theorem elabFun_state (hs : PSane dm) {specs : List Ast.Spec} {d : Ast.Declarator}
    {body : List Ast.BlockItem} {s0 s1 : Elab.St} {σ0 : PEnv} {x : String} {ret : CType}
    {params : List (String × CType)} (g : String)
    (hd : lfunDecl σ0.stags specs d = some (x, ret, params))
    (hok : lfunOk dm (σ0.bind x (.fn g ret (params.map (·.2)))) ret params body = true)
    (ht : TagsOk σ0.stags s0) {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hln : ∀ c s', linkName x none true s0 = .ok (c, s') → c = x ∧ s' = { s0 with links := lk })
    (hdf : ∀ T s', declareFun x x (.function ret (params.map (·.2)) false) true none true false false []
      { s0 with links := lk } = .ok (T, s') →
      T = .function ret (params.map (·.2)) false ∧ s' = { s0 with links := lk, funSigs := sigs })
    (hfs : ∀ n, s0.funSigs.any (·.name == n) = true → sigs.any (·.name == n) = true)
    (he : elabFun specs d [] body s0 = .ok ((), s1))
    {ctx : Ctx Stmt} {call' : String → List SV → Mem → Except Err (SV × Mem)} {p : Pointer}
    (hc : ctx.dm = dm) (ha : PAgrees dm { σ0 with call := call' } s0 ctx [])
    (hfo : FileObjs σ0 s0) (hcp : ctx.funPtrs.lookup x = some p)
    (hcall : CallOk s0.dm ctx (coreFunType ret (params.map (·.2)) false) p ret (params.map (·.2))
      (call' g)) :
    ∃ fd : FunDef, fd.name = x ∧ s1.funs = s0.funs.push fd ∧ s1.funUnits = s0.funUnits.push s0.unit ∧
      s1.funSigs.toList.map sigKey = sigs.toList.map sigKey ∧
      s1.links = lk ∧ s1.objs = s0.objs ∧ s1.composites = s0.composites ∧
      s1.ld = s0.ld ∧ s1.unit = s0.unit ∧ s1.multi = s0.multi ∧ s1.dm = s0.dm ∧
      s1.guard = s0.guard ∧ s1.tenv = s0.tenv ∧ s1.flex = s0.flex ∧
      s1.memberQuals = s0.memberQuals ∧ s1.tags = s0.tags ∧
      s1.ids = bindIds s0.ids x (.func x (.function ret (params.map (·.2)) false)) := by
  obtain ⟨ptrs, pps, t0, rfl, hb, hpt, hps, rfl⟩ := lfunDecl_some hd
  obtain ⟨hid, -⟩ := lparams_identList hps
  unfold elabFun at he
  simp only [bind, StateT.bind, Except.bind] at he
  obtain ⟨⟨info, sa⟩, h1, he⟩ := bind_ok.1 he
  obtain ⟨rfl, rfl⟩ := elabSpecs_lbase hb ht h1
  simp only [stripIdents_fun hid] at he
  esimp he
  obtain ⟨⟨di, sb⟩, h2, he⟩ := bind_ok.1 he
  obtain ⟨rfl, rfl⟩ := elabDeclarator_fun hb hpt hps ht h2
  have hsc : scalarTy (ptrDecl (t0, false) ptrs).1 = true := by
    simp only [lfunOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
  have key : ∃ (ps : List (Ident × CType)) (u9 : List Ident) (i9 : List (List (String × Binding)))
      (r9 : List Ident) (css : List Stmt) (sQ : Elab.St) (fd : FunDef) (sigs' : Array FunSig),
      ParamsRun params (FunSt sb x x lk sigs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body) ps
        { FunSt sb x x lk sigs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body with
          used := u9, ids := i9, registers := r9 } ∧
      elabItems fuel body { FunSt sb x x lk sigs (ptrDecl (t0, false) ptrs).1 (params.map (·.2)) body with
          used := u9, ids := i9, registers := r9 } = .ok (css, sQ) ∧ fd.name = x ∧
      s1.funs = sQ.funs.push fd ∧ s1.funUnits = sQ.funUnits.push sQ.unit ∧ s1.funSigs = sigs' ∧
      sigs'.toList.map sigKey = sQ.funSigs.toList.map sigKey ∧ s1.links = sQ.links ∧
      s1.objs = sQ.objs ∧ s1.composites = sQ.composites ∧ s1.ld = sQ.ld ∧ s1.unit = sQ.unit ∧
      s1.multi = sQ.multi ∧ s1.dm = sQ.dm ∧ s1.guard = sQ.guard ∧ s1.tenv = sQ.tenv ∧
      s1.flex = sQ.flex ∧ s1.memberQuals = sQ.memberQuals ∧ s1.tags = sQ.tags.tail ∧
      s1.ids = sQ.ids.tail := by
    generalize (ptrDecl (t0, false) ptrs).1 = ret at he hsc hok hdf ⊢
    cases ret <;> simp only [scalarTy, Bool.false_eq_true] at hsc <;> esimp he <;>
    · rw [isComplete_scalar rfl] at he
      esimp he
      obtain ⟨⟨u, sc⟩, h3, he⟩ := bind_ok.1 he
      cases checkFree_ok h3
      obtain ⟨⟨c, sd⟩, h4, he⟩ := bind_ok.1 he
      obtain ⟨hcx, rfl⟩ := hln _ _ h4
      subst c
      obtain ⟨⟨T, se⟩, h5, he⟩ := bind_ok.1 he
      dsimp only at h5 he
      obtain ⟨rfl, rfl⟩ := hdf _ _ h5
      simp only [bindId_eq] at he
      obtain ⟨⟨r6, sF⟩, h6, he⟩ := bind_ok.1 he
      obtain ⟨⟨u8, sG⟩, -, he⟩ := bind_ok.1 he
      simp only [Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      unfold inScope at h6
      simp only [bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet] at h6
      obtain ⟨⟨r7, sQ⟩, h7, h6⟩ := bind_ok.1 h6
      obtain ⟨⟨r8, sP⟩, h8, h7⟩ := bind_ok.1 h7
      have hsc' : ∀ a ∈ params, scalarTy a.2 = true := by
        simp only [lfunOk, Bool.and_eq_true, List.all_eq_true] at hok
        exact fun a ha => (hok.1.2 a ha).1
      have hlen : params.length ≤ 8 := by
        simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1.1.1.2
      obtain ⟨ps, rfl, hpr⟩ := forIn_params (k := params.length) params (fun a ha acc s r s' hk h => by
        simp only [StateT.bind, isComplete_scalar (hsc' a ha)] at h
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
          exact ⟨c, _, rfl, hu, hfr.2, rfl⟩) [] _ _ _ (by simp) h8
      obtain ⟨u9, i9, r9, rfl⟩ := hpr.frame
      have hhb : hasBlock (params.map (·.2)) false = false := by simp [hasBlock]; omega
      simp only [hhb] at h7
      esimp h7
      obtain ⟨⟨css, sQ'⟩, h9, h7⟩ := bind_ok.1 h7
      simp only [Except.ok.injEq, Prod.mk.injEq] at h7
      obtain ⟨rfl, rfl⟩ := h7
      esimp h6
      obtain ⟨rfl, rfl⟩ := h6
      refine ⟨ps, u9, i9, r9, css, sQ', _, _, hpr, h9, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      split
      · exact map_modify_sigKey _ _ _ fun _ => rfl
      · rfl
  obtain ⟨ps, u9, i9, r9, css, sQ, fd, sigs, hpr, h9, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
    e12, e13, e14, e15, e16, e17⟩ := key
  obtain ⟨hty, hnd, hfr, htl, hlen'⟩ := hpr.props (List.cons_ne_nil _ _)
  simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, hokb⟩ := hok
  have ha0 := funSt_pagrees (x := x) (lk := lk) (body := body) ha hfo hfs
    (by simpa using hlen) hcp hcall
  have hl2 : 2 ≤ i9.length := by
    rw [hlen']
    show 2 ≤ (bindIds sb.ids x _).length + 1
    cases sb.ids <;> simp [bindIds]
  have hq0 : (params.map fun _ => (default : Pointer)).length = params.length := by simp
  have ha1 := hpr.pagrees (ha0.fresh hfr _) (benv_new ps _ [] hnd
    (by rw [hq0, ← List.length_map (f := (·.2)), ← hty, List.length_map]))
  obtain ⟨k, -⟩ := (lstmtClaim hs hc fuel _ _).2 body _ css sQ [] [] (litemsOk_params call' hq0 hokb)
    ha1 rfl hl2 h9
  have kp := k.prog
  simp only [progOf, FunSt, Prod.mk.injEq] at kp
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := kp
  refine ⟨fd, e0, by rw [e1, p3], by rw [e2, p4, p8], by rw [e3, e4, p2], by rw [e5, p5], by rw [e6, p1],
    by rw [e7, p6], by rw [e8, p7], by rw [e9, p8], by rw [e10, p9], by rw [e11, k.dm]; rfl,
    by rw [e12, k.guard]; rfl, by rw [e13, k.tenv]; rfl, by rw [e14, k.flex]; rfl,
    by rw [e15, k.memberQuals]; rfl, by rw [e16, k.tags]; rfl, ?_⟩
  rw [e17, ← List.drop_one, k.ids, List.drop_one, htl]
  rfl

/-! ## The function definitions of a translation unit -/

/-- The calls of the functions `FS` compute what `call'` says: each is a
core function with a prototype, at a pointer `ctx` gives its name
(§6.5.2.2p5, p10, §6.9.1p11). -/
def CallsAt (dm : DataModel) (FS : List (String × LFun)) (ctx : Ctx Stmt)
    (call' : String → List SV → Mem → Except Err (SV × Mem)) : Prop :=
  ∀ g f, FS.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p ∧
    CallOk dm ctx (Elab.coreFunType f.ret f.tys false) p f.ret f.tys (call' g)

/-- The core function `fd` computes the function definition `f` of the
program `FS` (§6.9.1): its return and parameter types are those of `f`,
its parameters are distinct, and wherever the parameters are its body
agrees with the body of `f` in the environment of the function, where
the calls compute what `call'` says. -/
def FunOk (dm : DataModel) (FS : List (String × LFun)) (fd : FunDef) (f : LFun) : Prop :=
  fd.ret = f.ret ∧ fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
    ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (SV × Mem)),
      ctx.dm = dm → ctx.tenv = [] → CallsAt dm FS ctx call' →
      ∀ qs : List Pointer, qs.length = f.params.length →
        AgreeL dm (f.env call' qs) .int ctx (benv fd.params qs []) fd.body (.compound f.body)

/-- The core functions `fds` are, in order, those of the function
definitions `fs` of the program `FS` (§6.9.1), with their names. -/
def FunsR (dm : DataModel) (FS : List (String × LFun)) :
    List FunDef → List (String × LFun) → Prop
  | [], [] => True
  | fd :: fds, (y, f) :: fs => fd.name = y ∧ FunOk dm FS fd f ∧ FunsR dm FS fds fs
  | _, _ => False

theorem FunsR.snoc {FS : List (String × LFun)} {fd : FunDef} {y : String} {f : LFun} :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm FS fds fs → fd.name = y →
      FunOk dm FS fd f → FunsR dm FS (fds ++ [fd]) (fs ++ [(y, f)])
  | [], [], _, h1, h2 => ⟨h1, h2, trivial⟩
  | _ :: _, (_, _) :: _, h, h1, h2 => ⟨h.1, h.2.1, FunsR.snoc h.2.2 h1 h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem FunsR.names {FS : List (String × LFun)} :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm FS fds fs →
      fds.map (·.name) = fs.map (·.1)
  | [], [], _ => rfl
  | _ :: _, (_, _) :: _, h => by simp [h.1, FunsR.names h.2.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem FunsR.mem {FS : List (String × LFun)} :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm FS fds fs →
      ∀ fd ∈ fds, ∃ f, (fd.name, f) ∈ fs ∧ FunOk dm FS fd f
  | [], [], _, _, h => by cases h
  | fd' :: _, (y, f) :: _, h, fd, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨f, by rw [h.1]; exact List.mem_cons_self .., h.2.1⟩
    · obtain ⟨f', h1, h2⟩ := FunsR.mem h.2.2 fd hm
      exact ⟨f', List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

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
theorem lfunOk_ret (σ : PEnv) (a ret : CType) (params : List (String × CType))
    (body : List Ast.BlockItem) :
    lfunOk dm { σ with ret := a } ret params body = lfunOk dm σ ret params body := rfl

/-- The function definitions of a translation unit of the fragment have
distinct identifiers (§6.9p3, p5). -/
theorem lunit_names {frame : String → Nat} :
    ∀ (tu : Ast.TransUnit) (σ : PEnv) (fs : List (String × LFun)), lunit dm frame σ tu = some fs →
      (fs.map (·.1)).Nodup
  | [], _, fs, h => by
    simp only [lunit, Option.some.injEq] at h
    subst h; simp
  | .decl _ (.decl specs [⟨d, none⟩]) :: rest, σ, fs, h => by
    simp only [lunit] at h
    split at h
    · split at h
      · obtain ⟨fs', h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · split at h2
          · cases h2; exact lunit_names rest _ _ h1
          · cases h2
        · cases h2
      · split at h
        · exact lunit_names rest _ _ h
        · cases h
    · cases h
  | .fn _ specs d [] body :: rest, σ, fs, h => by
    simp only [lunit] at h
    split at h
    · split at h
      · obtain ⟨fs', h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · rename_i hx
          cases h2
          exact List.nodup_cons.2 ⟨hx, lunit_names rest _ _ h1⟩
      · cases h
    · cases h
  | .fn _ _ _ (_ :: _) _ :: _, _, _, h | .decl _ (.assert ..) :: _, _, _, h
  | .decl _ (.decl _ []) :: _, _, _, h | .decl _ (.decl _ [⟨_, some _⟩]) :: _, _, _, h
  | .decl _ (.decl _ (_ :: _ :: _)) :: _, _, _, h => by simp [lunit] at h

/-- The functions `lunit` reads from a translation unit whose identifiers
at file scope declare no structure or union type: each is in a scope
without such types, takes the frame `frame` gives for its identifier,
and is of the fragment. -/
theorem lunit_mem {frame : String → Nat} :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)},
    lunit dm frame σ tu = some fs → σ.tags = [] →
    ∀ x f, fs.lookup x = some f →
      f.σ.tags = [] ∧ f.frame = frame x ∧ lfunOk dm f.σ f.ret f.params f.body = true
  | _, [], fs, h, _, x, f, hx => by
    simp only [lunit, Option.some.injEq] at h
    subst h; simp at hx
  | σ, .decl _ (.decl specs [⟨d, none⟩]) :: rest, fs, h, ht, x, f, hx => by
    simp only [lunit] at h
    split at h
    · split at h
      · obtain ⟨fs', h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · split at h2
          · cases h2; exact lunit_mem h1 ht x f hx
          · cases h2
        · cases h2
      · split at h
        · exact lunit_mem h ht x f hx
        · cases h
    · cases h
  | σ, .fn _ specs d [] body :: rest, fs, h, ht, x, f, hx => by
    simp only [lunit] at h
    split at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨fs', h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · cases h2
          simp only [List.lookup_cons] at hx
          split at hx
          · rename_i hb
            cases hx
            simp only [beq_iff_eq] at hb
            subst hb
            exact ⟨ht, rfl, hc.2⟩
          · exact lunit_mem h1 ht x f hx
      · cases h
    · cases h
  | _, .fn _ _ _ (_ :: _) _ :: _, _, h, _, _, _, _ | _, .decl _ (.assert ..) :: _, _, h, _, _, _, _
  | _, .decl _ (.decl _ []) :: _, _, h, _, _, _, _
  | _, .decl _ (.decl _ [⟨_, some _⟩]) :: _, _, h, _, _, _, _
  | _, .decl _ (.decl _ (_ :: _ :: _)) :: _, _, h, _, _, _, _ => by simp [lunit] at h

/-- What the program takes of the declarations of a function (`sigKey`,
§6.2.7p2, §6.9p5). -/
abbrev Key := Ident × CType × Bool × Option (List CType) × Nat × Bool × Bool

/-- What the elaborator has of the declarations of a function of the
translation unit, with the identifiers `σ` at file scope and after the
function definitions `pre`: a function of the unit with external
linkage (§6.2.2p5), of the type with a prototype the identifier has
(§6.2.7p2), and defined if and only if `pre` defines it (§6.9.1). -/
def KeyOk (σ : PEnv) (pre : List (String × LFun)) : Key → Prop
  | (n, ty, dfd, old, u, int, inl) => old = none ∧ u = 0 ∧ int = false ∧ inl = false ∧
      (∃ r ps, σ.ids n = some (.fn n r ps) ∧ ty = .function r ps false) ∧
      (dfd = true ↔ n ∈ pre.map (·.1))

theorem KeyOk.bind {σ : PEnv} {pre pre' : List (String × LFun)} {x : String} {dd : PDen}
    {k : Key} (h : KeyOk σ pre k) (hx : k.1 ≠ x)
    (hp : k.1 ∈ pre.map (·.1) ↔ k.1 ∈ pre'.map (·.1)) : KeyOk (σ.bind x dd) pre' k := by
  obtain ⟨n, ty, dfd, old, u, int, inl⟩ := k
  obtain ⟨h1, h2, h3, h4, ⟨r, ps, h5, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ⟨r, ps, ?_, h6⟩, h7.trans hp⟩
  simp only [PEnv.bind, hx, ↓reduceIte]
  exact h5

theorem KeyOk.isSome {σ : PEnv} {pre : List (String × LFun)} {k : Key} (h : KeyOk σ pre k) :
    (σ.ids k.1).isSome = true := by
  obtain ⟨n, ty, dfd, old, u, int, inl⟩ := k
  obtain ⟨-, -, -, -, ⟨r, ps, h5, -⟩, -⟩ := h
  simp [h5]

/-- The identifiers with linkage of the translation unit and the
declarations of its functions (§6.2.2, §6.7.6.3), with the identifiers
`σ` at file scope and after the function definitions `pre`: each
identifier declared at file scope has external linkage and the same
core name, and one declaration of the unit, with the key `KeyOk` says. -/
structure LinkSigs (σ : PEnv) (pre : List (String × LFun)) (lk : List (String × Ident × Bool))
    (ks : List Key) : Prop where
  links : ∀ l ∈ lk, l.2.2 = false ∧ l.2.1 = l.1 ∧ (σ.ids l.1).isSome
  linked : ∀ y, (σ.ids y).isSome → (lk.lookup y).isSome
  keys : ∀ k ∈ ks, KeyOk σ pre k
  nodup : (ks.map (·.1)).Nodup
  keyOf : ∀ y, (σ.ids y).isSome → y ∈ ks.map (·.1)

theorem bind_isSome {σ : PEnv} {x y : String} {dd : PDen} (h : (σ.ids y).isSome = true) :
    ((σ.bind x dd).ids y).isSome = true := by
  simp only [PEnv.bind]
  split
  · rfl
  · exact h

/-- A new identifier `x` declared at file scope as a function with
external linkage (§6.2.2p5): a new link, and a new declaration. -/
theorem LinkSigs.fresh {σ : PEnv} {pre pre' : List (String × LFun)}
    {lk : List (String × Ident × Bool)} {ks : List Key} {x : String} {ret : CType}
    {tys : List CType} {dfn : Bool} (h : LinkSigs σ pre lk ks) (hx : σ.ids x = none)
    (hd : dfn = true ↔ x ∈ pre'.map (·.1))
    (hp : ∀ y, y ≠ x → (y ∈ pre.map (·.1) ↔ y ∈ pre'.map (·.1))) :
    LinkSigs (σ.bind x (.fn x ret tys)) pre' ((x, x, false) :: lk)
      (ks ++ [(x, .function ret tys false, dfn, none, 0, false, false)]) := by
  have hne : ∀ k ∈ ks, k.1 ≠ x := fun k hk he => by
    have := (h.keys k hk).isSome
    rw [he, hx] at this
    cases this
  refine ⟨fun l hl => ?_, fun y hy => ?_, fun k hk => ?_, ?_, fun y hy => ?_⟩
  · rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨rfl, rfl, by simp [PEnv.bind]⟩
    · obtain ⟨h1, h2, h3⟩ := h.links l hl
      exact ⟨h1, h2, bind_isSome h3⟩
  · by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · simp only [PEnv.bind, hyx, ↓reduceIte] at hy
      simp only [List.lookup, beq_false_of_ne hyx]
      exact h.linked y hy
  · rcases List.mem_append.1 hk with hk | hk
    · exact (h.keys k hk).bind (hne k hk) (hp _ (hne k hk))
    · simp only [List.mem_singleton] at hk
      subst hk
      exact ⟨rfl, rfl, rfl, rfl, ⟨ret, tys, by simp [PEnv.bind], rfl⟩, hd⟩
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
      exact List.mem_append_left _ (h.keyOf y hy)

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
    {lk : List (String × Ident × Bool)} {ks : List Key} {x : String} {ret : CType}
    {tys : List CType} {i : Nat} {k' : Key} (h : LinkSigs σ pre lk ks)
    (hx : σ.ids x = some (.fn x ret tys)) (hi : i < ks.length) (hki : ks[i].1 = x) (hk' : k'.1 = x)
    (hok : KeyOk (σ.bind x (.fn x ret tys)) pre' k')
    (hp : ∀ y, y ≠ x → (y ∈ pre.map (·.1) ↔ y ∈ pre'.map (·.1))) :
    LinkSigs (σ.bind x (.fn x ret tys)) pre' lk (ks.set i k') := by
  have hnm : (ks.set i k').map (·.1) = ks.map (·.1) := map_set_same hi (by rw [hk', hki])
  have hσ : ∀ y, ((σ.bind x (.fn x ret tys)).ids y).isSome = true → (σ.ids y).isSome = true := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simpa [PEnv.bind, hyx] using hy
  refine ⟨fun l hl => ?_, fun y hy => h.linked y (hσ y hy), fun k hk => ?_, by rw [hnm]; exact h.nodup,
    fun y hy => by rw [hnm]; exact h.keyOf y (hσ y hy)⟩
  · obtain ⟨h1, h2, h3⟩ := h.links l hl
    exact ⟨h1, h2, bind_isSome h3⟩
  · by_cases hkx : k.1 = x
    · have hm : k' ∈ ks.set i k' := List.mem_set (by simpa using hi) k'
      have hn : ((ks.set i k').map (·.1)).Nodup := by rw [hnm]; exact h.nodup
      rw [nodup_map_inj hn hk hm (hkx.trans hk'.symm)]
      exact hok
    · rcases List.mem_or_eq_of_mem_set hk with hk | rfl
      · exact (h.keys k hk).bind hkx (hp _ hkx)
      · exact absurd hk' hkx

/-- The elaborator's state after the external declarations before the
next one, with the function definitions `pre` among them, of the program
`FS`, with the identifiers `σ` at file scope (§6.2.1p4): one translation
unit, at file scope, of no objects and no structure or union types; each
identifier in scope is a function of `FS`, of its type, which the
elaborator binds to the core function of its name, declared with
external linkage (§6.2.2p5), and defined if `pre` defines it (§6.9.1,
`LinkSigs`); and the core functions are, in order, those of the
definitions `pre`. -/
structure UInv (dm : DataModel) (FS pre : List (String × LFun)) (σ : PEnv) (s : Elab.St) :
    Prop where
  edm : s.dm = dm
  guard : s.guard = false
  tenv : s.tenv = []
  flex : s.flex = []
  quals : s.memberQuals = []
  multi : s.multi = false
  unit : s.unit = 0
  objs : s.objs = #[]
  comps : s.composites = #[]
  ld : s.ld = false
  scope : s.ids ≠ []
  one : s.ids.length ≤ 1
  ptags : σ.tags = []
  stags : ∀ y, σ.stags y = none
  cq : ∀ k t f, σ.cq k t f = false
  den : ∀ y d, σ.ids y = some d → ∃ r ps, d = .fn y r ps ∧ ps.length ≤ 8 ∧
    ∃ f, FS.lookup y = some f ∧ f.ret = r ∧ f.tys = ps
  ids : ∀ y r ps, σ.ids y = some (.fn y r ps) →
    s.ids.findSome? (·.lookup y) = some (.func y (.function r ps false))
  ls : LinkSigs σ pre s.links (s.funSigs.toList.map sigKey)
  bound : ∀ y ∈ pre.map (·.1), (σ.ids y).isSome
  funs : FunsR dm FS s.funs.toList pre
  units : s.funUnits.toList = pre.map fun _ => 0

/-- The identifiers in scope agree with the elaborator's scopes, with
the calls computing what `call'` says. -/
theorem UInv.pagrees {FS pre : List (String × LFun)} {σ : PEnv} {s : Elab.St} {ctx : Ctx Stmt}
    {call' : String → List SV → Mem → Except Err (SV × Mem)} (h : UInv dm FS pre σ s)
    (ht : ctx.tenv = []) (hcs : CallsAt dm FS ctx call') :
    PAgrees dm { σ with ret := s.ret, call := call' } s ctx [] := by
  have nobj : ∀ y t c p, σ.ids y ≠ some (.obj t c p) := fun y t c p hy => by
    obtain ⟨r, ps, he, -⟩ := h.den y _ hy; cases he
  refine ⟨h.edm, h.guard, fun y t c p hy _ => (nobj y t c p hy).elim, fun y v hy => ?_,
    by rw [h.tenv, h.ptags], by rw [ht, h.ptags], by simp [h.ptags], by simp [h.ptags],
    fun k tag => by rw [h.flex]; rfl, fun k tag f => by rw [h.quals, h.cq]; rfl, rfl,
    fun y t c p hy _ => (nobj y t c p hy).elim, h.scope, fun tg k c h' => ?_, fun tag ci h' => ?_,
    fun y g r ps hy => ?_⟩
  · obtain ⟨r, ps, he, -⟩ := h.den y _ hy; cases he
  · change σ.stags tg = some (k, c) at h'
    rw [h.stags] at h'; cases h'
  · change σ.tags.find? .struct tag = some ci at h'
    rw [h.ptags] at h'; cases h'
  · change σ.ids y = some (.fn g r ps) at hy
    obtain ⟨r', ps', he, hl, f, hf, hr, hp⟩ := h.den y _ hy
    cases he
    obtain ⟨p, hp1, hp2⟩ := hcs y f hf
    refine ⟨y, p, h.ids y r ps hy, hl, hp1, ?_⟩
    rw [h.edm, ← hr, ← hp]
    exact hp2

/-- A context where each function of `FS` is at a pointer, for calls
that never return (§6.5.2.2): with it the elaborator's state after a
definition is known whatever the calls compute. -/
def dummyCtx (dm : DataModel) (FS : List (String × LFun)) : Ctx Stmt :=
  { dm := dm, tenv := [], globals := [], funPtrs := FS.map fun yf => (yf.1, default), funcs := [],
    mainName := "main" }

theorem dummy_callsAt (FS : List (String × LFun)) :
    CallsAt dm FS (dummyCtx dm FS) fun _ _ _ => .error .unseq := by
  intro g f hf
  refine ⟨default, ?_, fun _ _ _ _ _ _ h => by cases h⟩
  show (FS.map fun yf => (yf.1, (default : Pointer))).lookup g = some default
  rw [lookup_map_const, hf]
  rfl

theorem UInv.line {FS pre : List (String × LFun)} {σ : PEnv} {s : Elab.St} (l : Nat)
    (h : UInv dm FS pre σ s) : UInv dm FS pre σ { s with line := l } :=
  ⟨h.edm, h.guard, h.tenv, h.flex, h.quals, h.multi, h.unit, h.objs, h.comps, h.ld, h.scope, h.one,
    h.ptags, h.stags, h.cq, h.den, h.ids, h.ls, h.bound, h.funs, h.units⟩

/-- The function definition of the identifier `x` with the return type
`ret`, the parameters `params` and the body `body`, in the scope `σ` and
of itself (§6.2.1p4, §6.9.1), whose frame takes `fr` (§5.2.4.1). -/
def LFun.ofDef (σ : PEnv) (x : String) (ret : CType) (params : List (String × CType))
    (body : List Ast.BlockItem) (fr : Nat) : LFun :=
  { σ := σ.bind x (.fn x ret (params.map (·.2))), ret := ret, params := params, body := body,
    frame := fr }

/-- The elaborator on the next function definition of the translation
unit (§6.9.1), whose linkage and declaration are as `hln` and `hdf` say:
its core function computes it, and the state after it is that after the
definitions before it and it, with its identifier in scope (§6.2.1p4). -/
theorem UInv.stepGen (hs : PSane dm) {FS pre : List (String × LFun)} {σ : PEnv} {s s1 : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {body : List Ast.BlockItem} {x : String}
    {ret : CType} {params : List (String × CType)} (fr : Nat) (h : UInv dm FS pre σ s)
    (hd : lfunDecl σ.stags specs d = some (x, ret, params))
    (hok : lfunOk dm (σ.bind x (.fn x ret (params.map (·.2)))) ret params body = true)
    (hF : FS.lookup x = some (LFun.ofDef σ x ret params body fr))
    {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hln : ∀ c s', linkName x none true s = .ok (c, s') → c = x ∧ s' = { s with links := lk })
    (hdf : ∀ T s', declareFun x x (.function ret (params.map (·.2)) false) true none true false false []
      { s with links := lk } = .ok (T, s') →
      T = .function ret (params.map (·.2)) false ∧ s' = { s with links := lk, funSigs := sigs })
    (hfs : ∀ n, s.funSigs.any (·.name == n) = true → sigs.any (·.name == n) = true)
    (hls : LinkSigs (σ.bind x (.fn x ret (params.map (·.2))))
      (pre ++ [(x, LFun.ofDef σ x ret params body fr)]) lk (sigs.toList.map sigKey))
    (he : elabFun specs d [] body s = .ok ((), s1)) :
    UInv dm FS (pre ++ [(x, LFun.ofDef σ x ret params body fr)])
      (σ.bind x (.fn x ret (params.map (·.2)))) s1 := by
  have ht : TagsOk ({ σ with ret := s.ret } : PEnv).stags s := fun tg k c h' => by
    change σ.stags tg = some (k, c) at h'
    rw [h.stags] at h'; cases h'
  have hfo : FileObjs { σ with ret := s.ret } s := fun y t c p hy _ => by
    obtain ⟨_, _, he, -⟩ := h.den y _ hy
    cases he
  obtain ⟨p0, hp0, hcall0⟩ := dummy_callsAt (dm := dm) FS x _ hF
  obtain ⟨fd, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ :=
    elabFun_state (σ0 := { σ with ret := s.ret }) hs x hd hok ht hln hdf hfs he
      (ctx := dummyCtx dm FS) rfl (h.pagrees rfl (dummy_callsAt FS)) hfo hp0
      (by rw [h.edm]; exact hcall0)
  obtain ⟨c, fd', hb, hn, hr, hps, hnd, hall⟩ :=
    elabFun_ok (σ0 := { σ with ret := s.ret }) hs x fr hd hok ht he
  rw [e1, Array.back?_push] at hb
  cases hb
  have hcx : c = x := hn.symm.trans e0
  have hfun : FunOk dm FS fd (LFun.ofDef σ x ret params body fr) :=
    ⟨hr, hps, hnd, fun ctx call' hc ht' hcs qs hq => by
      obtain ⟨p, hp1, hp2⟩ := hcs x _ hF
      exact ((hall ctx call' p hc (h.pagrees ht' hcs) hfo (by rw [hcx]; exact hp1)
        (by rw [h.edm]; exact hp2)).2 qs hq)⟩
  have hlen : (params.map (·.2)).length ≤ 8 := by
    simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    simpa using hok.1.1.1.2
  refine ⟨by rw [e10, h.edm], by rw [e11, h.guard], by rw [e12, h.tenv], by rw [e13, h.flex],
    by rw [e14, h.quals], by rw [e9, h.multi], by rw [e8, h.unit], by rw [e5, h.objs],
    by rw [e6, h.comps], by rw [e7, h.ld], by rw [e16]; cases s.ids <;> simp [bindIds],
    by have h1 := h.one; rw [e16]; revert h1; cases s.ids <;> simp [bindIds], h.ptags,
    h.stags, h.cq, fun y dd hy => ?_, fun y r ps hy => ?_, by rw [e3, e4]; exact hls, ?_, ?_, ?_⟩
  · simp only [PEnv.bind] at hy
    split at hy
    · rename_i hyx
      subst hyx
      cases hy
      exact ⟨ret, _, rfl, hlen, _, hF, rfl, rfl⟩
    · exact h.den y dd hy
  · rw [e16, findSome_bindIds h.scope]
    simp only [PEnv.bind] at hy
    split
    · rename_i hyx
      subst hyx
      simp only [↓reduceIte, Option.some.injEq, PDen.fn.injEq] at hy
      obtain ⟨-, rfl, rfl⟩ := hy
      rfl
    · rename_i hyx
      simp only [hyx, ↓reduceIte] at hy
      exact h.ids y r ps hy
  · intro y hy
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact bind_isSome (h.bound y hy)
    · simp [PEnv.bind]
  · rw [e1, Array.toList_push]
    exact h.funs.snoc e0 hfun
  · rw [e2, Array.toList_push, h.units, h.unit, List.map_append]
    rfl

theorem any_links {lk : List (String × Ident × Bool)} (h : ∀ l ∈ lk, l.2.2 = false) (c : Ident) :
    lk.any (fun l => l.2.1 == c && l.2.2) = false := by
  rw [List.any_eq_false]
  intro l hl
  simp [h l hl]

/-- What the state has of an identifier `x` that no declaration before
declares (§6.2.1p4): no linkage, and no declaration of a function or
object of its core name. -/
theorem UInv.fresh {FS pre : List (String × LFun)} {σ : PEnv} {s : Elab.St} {x : String}
    (h : UInv dm FS pre σ s) (hx : σ.ids x = none) :
    s.links.lookup x = none ∧ s.funIdx x = none ∧ s.objIdx x = none ∧
      ((x, x, false) :: s.links).any (fun l => l.2.1 == x && l.2.2) = false ∧
      x ∉ pre.map (·.1) := by
  refine ⟨?_, ?_, by unfold Elab.St.objIdx; rw [h.objs]; simp, any_links (fun l hl => ?_) x,
    fun hm => by have := h.bound x hm; rw [hx] at this; cases this⟩
  · cases hlk : s.links.lookup x with
    | none => rfl
    | some v =>
      have := (h.ls.links _ (lookup_mem hlk)).2.2
      simp [hx] at this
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
  · rcases List.mem_cons.1 hl with rfl | hl
    · rfl
    · exact (h.ls.links l hl).1

/-- What the state has of an identifier `x` declared before as a
function (§6.2.2p5): its linkage, its declaration, of its type, and its
binding. -/
theorem UInv.declared {FS pre : List (String × LFun)} {σ : PEnv} {s : Elab.St} {x : String}
    {ret : CType} {tys : List CType} (h : UInv dm FS pre σ s) (hx : σ.ids x = some (.fn x ret tys)) :
    s.links.lookup x = some (x, false) ∧ s.objIdx x = none ∧
      s.ids.findSome? (·.lookup x) = some (.func x (.function ret tys false)) ∧
      ∃ i, s.funIdx x = some i ∧ ∃ hi : i < s.funSigs.size, s.funSigs[i]!.ty = .function ret tys false ∧
        s.funSigs[i].name = x ∧ s.funSigs[i]! = s.funSigs[i] ∧
        KeyOk σ pre (sigKey s.funSigs[i]) := by
  have hsx : (σ.ids x).isSome = true := by simp [hx]
  refine ⟨?_, by unfold Elab.St.objIdx; rw [h.objs]; simp, h.ids x ret tys hx, ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h.ls.linked x hsx)
    obtain ⟨h1, h2, -⟩ := h.ls.links _ (lookup_mem hv)
    obtain ⟨c, i⟩ := v
    simp only at h1 h2
    subst h1 h2
    exact hv
  · have hm := h.ls.keyOf x hsx
    rw [List.map_map] at hm
    obtain ⟨g, hg, hgx⟩ := List.mem_map.1 hm
    change g.name = x at hgx
    have hk := h.ls.keys _ (List.mem_map_of_mem hg)
    have hnd : (s.funSigs.toList.map (·.name)).Nodup := by
      have := h.ls.nodup
      rw [List.map_map] at this
      exact this
    obtain ⟨-, hu, -, -, ⟨r, ps, h5, h6⟩, -⟩ := hk
    change σ.ids g.name = some (.fn g.name r ps) at h5
    change g.ty = .function r ps false at h6
    rw [hgx, hx] at h5
    simp only [Option.some.injEq, PDen.fn.injEq, true_and] at h5
    obtain ⟨rfl, rfl⟩ := h5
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

theorem sigKey_set {a : Array FunSig} {i : Nat} {v : FunSig} :
    (a.set! i v).toList.map sigKey = (a.toList.map sigKey).set i (sigKey v) := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]

/-- The elaborator on the definition of a function whose identifier no
declaration before declares (§6.9.1). -/
theorem UInv.step (hs : PSane dm) {FS pre : List (String × LFun)} {σ : PEnv} {s s1 : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {body : List Ast.BlockItem} {x : String}
    {ret : CType} {params : List (String × CType)} (fr : Nat) (h : UInv dm FS pre σ s)
    (hd : lfunDecl σ.stags specs d = some (x, ret, params)) (hx : σ.ids x = none)
    (hok : lfunOk dm (σ.bind x (.fn x ret (params.map (·.2)))) ret params body = true)
    (hF : FS.lookup x = some (LFun.ofDef σ x ret params body fr))
    (he : elabFun specs d [] body s = .ok ((), s1)) :
    UInv dm FS (pre ++ [(x, LFun.ofDef σ x ret params body fr)])
      (σ.bind x (.fn x ret (params.map (·.2)))) s1 := by
  obtain ⟨hl, hfi, hob, hint, hpre⟩ := h.fresh hx
  refine h.stepGen hs fr hd hok hF (fun c s' h4 => linkName_new hl h.multi h4)
    (fun T s' h5 => declareFun_new (s := { s with links := (x, x, false) :: s.links }) hfi hob h5)
    (fun n hn => by simp only [Array.any_push, hn, Bool.true_or]) ?_ he
  rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
  have e : sigKey (defSig x (.function ret (params.map (·.2)) false) s.unit
      (((x, x, false) :: s.links).any fun l => l.2.1 == x && l.2.2)) =
      (x, .function ret (params.map (·.2)) false, true, none, 0, false, false) := by
    rw [hint, h.unit]; rfl
  rw [e]
  refine h.ls.fresh hx (by simp) (fun y hy => ?_)
  simp [hy]

/-- The elaborator on the definition of a function declared before
(§6.9.1, §6.2.2p5). -/
theorem UInv.stepOld (hs : PSane dm) {FS pre : List (String × LFun)} {σ : PEnv} {s s1 : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {body : List Ast.BlockItem} {x : String}
    {ret : CType} {params : List (String × CType)} (fr : Nat) (h : UInv dm FS pre σ s)
    (hd : lfunDecl σ.stags specs d = some (x, ret, params))
    (hx : σ.ids x = some (.fn x ret (params.map (·.2))))
    (hok : lfunOk dm (σ.bind x (.fn x ret (params.map (·.2)))) ret params body = true)
    (hF : FS.lookup x = some (LFun.ofDef σ x ret params body fr))
    (he : elabFun specs d [] body s = .ok ((), s1)) :
    UInv dm FS (pre ++ [(x, LFun.ofDef σ x ret params body fr)])
      (σ.bind x (.fn x ret (params.map (·.2)))) s1 := by
  obtain ⟨hlk, hob, hids, i, hi, hlt, hty, hnm, e, hk⟩ := h.declared hx
  have hp : isNoProto (.function ret (params.map (·.2)) false) = false := by
    cases params <;> rfl
  refine h.stepGen hs fr hd hok hF (lk := s.links)
    (sigs := s.funSigs.set! i (updSig s.funSigs[i]! (.function ret (params.map (·.2)) false) true))
    (fun c s' h4 => linkName_old hlk hids h4) (fun T s' h5 => declareFun_old hob hi hty hp h5)
    (fun n hn => by
      rw [Array.set!_eq_setIfInBounds, any_setIfInBounds _ _ _ _ (fun _ => by rw [e]; rfl)]
      exact hn) ?_ he
  rw [sigKey_set]
  have hl : i < (s.funSigs.toList.map sigKey).length := by simpa using hlt
  refine h.ls.old hx hl (by simpa [sigKey] using hnm) (by simpa [sigKey, updSig, e] using hnm) ?_
    (fun y hy => by simp [hy])
  rw [e]
  obtain ⟨h1, h2, h3, -, -, -⟩ := hk
  refine ⟨h1, h2, h3, rfl, ⟨ret, _, ?_, rfl⟩, ?_⟩
  · show (σ.bind x _).ids (updSig s.funSigs[i] _ true).name = _
    simp [updSig, hnm, PEnv.bind]
  · simp [updSig, hnm]

/-- The elaborator on a declaration of a function that is not a
definition (§6.7.6.3), whose linkage and declaration are as `hln` and
`hdf` say: the identifier denotes the function (§6.2.1p4). -/
theorem UInv.declGen {FS pre : List (String × LFun)} {σ : PEnv} {s s' : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    {out : List Stmt} (h : UInv dm FS pre σ s)
    (hd : lprotoDecl σ.stags specs d = some (x, ret, tys))
    (hden : tys.length ≤ 8 ∧ ∃ f, FS.lookup x = some f ∧ f.ret = ret ∧ f.tys = tys)
    {lk : List (String × Ident × Bool)} {sigs : Array FunSig}
    (hln : ∀ c s2, linkName x none true s = .ok (c, s2) → c = x ∧ s2 = { s with links := lk })
    (hdf : ∀ T s3, declareFun x x (.function ret tys false) false none true false false []
      { s with links := lk } = .ok (T, s3) →
      T = .function ret tys false ∧ s3 = { s with links := lk, funSigs := sigs })
    (hls : LinkSigs (σ.bind x (.fn x ret tys)) pre lk (sigs.toList.map sigKey))
    (he : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    UInv dm FS pre (σ.bind x (.fn x ret tys)) s' := by
  have ht : TagsOk σ.stags s := fun tg k c h' => by
    rw [h.stags] at h'; cases h'
  obtain rfl := elabDecl_proto hd ht h.one hln hdf he
  refine ⟨h.edm, h.guard, h.tenv, h.flex, h.quals, h.multi, h.unit, h.objs, h.comps, h.ld,
    by cases s.ids <;> simp [bindIds], by have h1 := h.one; revert h1; cases s.ids <;> simp [bindIds],
    h.ptags, h.stags, h.cq, fun y dd hy => ?_, fun y r ps hy => ?_, hls,
    fun y hy => bind_isSome (h.bound y hy), h.funs, h.units⟩
  · simp only [PEnv.bind] at hy
    split at hy
    · rename_i hyx
      subst hyx
      cases hy
      obtain ⟨hlen, f, hf, hr, ht⟩ := hden
      exact ⟨ret, tys, rfl, hlen, f, hf, hr, ht⟩
    · exact h.den y dd hy
  · show (bindIds s.ids x _).findSome? _ = _
    rw [findSome_bindIds h.scope]
    simp only [PEnv.bind] at hy
    split
    · rename_i hyx
      subst hyx
      simp only [↓reduceIte, Option.some.injEq, PDen.fn.injEq] at hy
      obtain ⟨-, rfl, rfl⟩ := hy
      rfl
    · rename_i hyx
      simp only [hyx, ↓reduceIte] at hy
      exact h.ids y r ps hy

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
definition (§6.7.6.3), of a function the unit defines later. -/
theorem UInv.decl {FS pre : List (String × LFun)} {σ : PEnv} {s s' : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    {out : List Stmt} (h : UInv dm FS pre σ s)
    (hd : lprotoDecl σ.stags specs d = some (x, ret, tys)) (hx : σ.ids x = none)
    (hden : tys.length ≤ 8 ∧ ∃ f, FS.lookup x = some f ∧ f.ret = ret ∧ f.tys = tys)
    (he : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    UInv dm FS pre (σ.bind x (.fn x ret tys)) s' := by
  obtain ⟨hl, hfi, hob, hint, hpre⟩ := h.fresh hx
  refine h.declGen hd hden (fun c s2 h4 => linkName_new hl h.multi h4)
    (fun T s3 h5 => declareFun_proto (s := { s with links := (x, x, false) :: s.links }) hfi hob h5)
    ?_ he
  rw [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
  have e : sigKey (protoSig x (.function ret tys false) s.unit
      (((x, x, false) :: s.links).any fun l => l.2.1 == x && l.2.2)) =
      (x, .function ret tys false, false, none, 0, false, false) := by
    rw [hint, h.unit]; rfl
  rw [e]
  exact h.ls.fresh hx (by simpa using hpre) (fun _ _ => Iff.rfl)

/-- The elaborator on a declaration of a function that is not a
definition, declared before as the same function of the same type
(§6.2.2p5, §6.2.7p2): nothing changes. -/
theorem UInv.redecl {FS pre : List (String × LFun)} {σ : PEnv} {s s' : Elab.St}
    {specs : List Ast.Spec} {d : Ast.Declarator} {x : String} {ret : CType} {tys : List CType}
    {out : List Stmt} (h : UInv dm FS pre σ s)
    (hd : lprotoDecl σ.stags specs d = some (x, ret, tys)) (hx : σ.ids x = some (.fn x ret tys))
    (he : elabDecl (.decl specs [⟨d, none⟩]) s = .ok (out, s')) :
    UInv dm FS pre σ s' := by
  obtain ⟨hlk, hob, hids, i, hi, hlt, hty, hnm, e, hk⟩ := h.declared hx
  have hp : isNoProto (.function ret tys false) = false := by cases tys <;> rfl
  obtain ⟨r, ps, hrp, hlen, f, hf, hr, ht⟩ := h.den x _ hx
  simp only [PDen.fn.injEq, true_and] at hrp
  obtain ⟨rfl, rfl⟩ := hrp
  have := h.declGen hd ⟨hlen, f, hf, hr, ht⟩ (lk := s.links)
    (sigs := s.funSigs.set! i (updSig s.funSigs[i]! (.function ret tys false) false))
    (fun c s2 h4 => linkName_old hlk hids h4) (fun T s3 h5 => declareFun_old hob hi hty hp h5) ?_ he
  · rwa [PEnv.bind_self hx] at this
  rw [sigKey_set]
  have hl : i < (s.funSigs.toList.map sigKey).length := by simpa using hlt
  refine h.ls.old hx hl (by simpa [sigKey] using hnm) (by simpa [sigKey, updSig, e] using hnm) ?_
    (fun _ _ => Iff.rfl)
  rw [e] at hty ⊢
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hk
  refine ⟨h1, h2, h3, rfl, ⟨ret, _, ?_, rfl⟩, ?_⟩
  · show (σ.bind x _).ids (updSig s.funSigs[i] _ false).name = _
    simp [updSig, hnm, PEnv.bind]
  · simpa [sigKey, updSig, hnm] using h6

/-- The elaborator on the external declarations of a translation unit of
the fragment (§6.9p1), one after the other: after them, the core
functions are those of all the definitions. -/
theorem unit_loop (hs : PSane dm) {FS : List (String × LFun)} {frame : String → Nat}
    (hnd : (FS.map (·.1)).Nodup) {f : Ast.ExtDecl → PUnit → E (ForInStep PUnit)}
    (hf : ∀ l specs d kr body u s r s', f (.fn l specs d kr body) u s = .ok (r, s') →
      r = .yield PUnit.unit ∧ elabFun specs d kr body { s with line := l } = .ok ((), s'))
    (hg : ∀ l dc u s r s', f (.decl l dc) u s = .ok (r, s') →
      r = .yield PUnit.unit ∧ ∃ out, elabDecl dc { s with line := l } = .ok (out, s')) :
    ∀ (tu : Ast.TransUnit) (σ : PEnv) (s : Elab.St) (pre fsr : List (String × LFun)) (s' : Elab.St),
      UInv dm FS pre σ s → lunit dm frame σ tu = some fsr → pre ++ fsr = FS →
      forIn tu PUnit.unit f s = .ok (PUnit.unit, s') → ∃ σ', UInv dm FS FS σ' s'
  | [], σ, s, pre, fsr, s', h, hu, hp, he => by
    simp only [lunit, Option.some.injEq] at hu
    subst hu
    simp only [List.append_nil] at hp
    subst hp
    simp only [List.forIn_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
    rw [← he.2]
    exact ⟨σ, h⟩
  | .decl l (.decl specs [⟨d, none⟩]) :: rest, σ, s, pre, fsr, s', h, hu, hp, he => by
    simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at he
    obtain ⟨⟨r, s2⟩, h2, he⟩ := bind_ok.1 he
    obtain ⟨rfl, out, h3⟩ := hg l _ _ s r s2 h2
    simp only [lunit] at hu
    split at hu
    · rename_i x ret tys hd
      split at hu
      · rename_i hx
        simp only [Option.isNone_iff_eq_none] at hx
        obtain ⟨fs', h1, h2⟩ := Option.bind_eq_some_iff.1 hu
        split at h2
        · rename_i f' hf'
          split at h2
          · rename_i hc
            cases h2
            have hF : FS.lookup x = some f' :=
              lookup_of_mem hnd (by rw [← hp]; exact List.mem_append_right _ (lookup_mem hf'))
            have hlen : tys.length ≤ 8 := by
              obtain ⟨-, -, hok⟩ := lunit_mem h1 h.ptags x f' hf'
              simp only [lfunOk, Bool.and_eq_true, decide_eq_true_eq] at hok
              rw [← hc.2]
              simpa using hok.1.1.1.2
            have h4 := (h.line l).decl hd hx ⟨hlen, f', hF, hc.1, hc.2⟩ h3
            exact unit_loop hs hnd hf hg rest _ s2 _ fsr s' h4 h1 hp he
          · cases h2
        · cases h2
      · split at hu
        · rename_i hx hdc
          have hx' : σ.ids x = some (.fn x ret tys) := by
            unfold ldeclared at hdc
            split at hdc
            · rename_i y r ts hy
              simp only [decide_eq_true_eq] at hdc
              obtain ⟨rfl, rfl, rfl⟩ := hdc
              exact hy
            · cases hdc
          have h4 := (h.line l).redecl hd hx' h3
          exact unit_loop hs hnd hf hg rest _ s2 _ fsr s' h4 hu hp he
        · cases hu
    · cases hu
  | .fn l specs d [] body :: rest, σ, s, pre, fsr, s', h, hu, hp, he => by
    simp only [lunit] at hu
    split at hu
    · rename_i x ret params hd
      split at hu
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at hc
        obtain ⟨fs', h1, h2⟩ := Option.bind_eq_some_iff.1 hu
        split at h2
        · cases h2
        · cases h2
          simp only [List.forIn_cons, bind, StateT.bind, Except.bind] at he
          obtain ⟨⟨r, s2⟩, h2, he⟩ := bind_ok.1 he
          obtain ⟨rfl, h3⟩ := hf l specs d [] body _ s r s2 h2
          have hF : FS.lookup x = some (LFun.ofDef σ x ret params body (frame x)) :=
            lookup_of_mem hnd (by rw [← hp]; exact List.mem_append_right _ (List.mem_cons_self ..))
          have h4 : UInv dm FS (pre ++ [(x, LFun.ofDef σ x ret params body (frame x))])
              (σ.bind x (.fn x ret (params.map (·.2)))) s2 := by
            rcases hc.1 with hx | hdc
            · exact (h.line l).step hs (frame x) hd hx hc.2 hF h3
            · have hx' : σ.ids x = some (.fn x ret (params.map (·.2))) := by
                unfold ldeclared at hdc
                split at hdc
                · rename_i y r ts hy
                  simp only [decide_eq_true_eq] at hdc
                  obtain ⟨rfl, rfl, rfl⟩ := hdc
                  exact hy
                · cases hdc
              exact (h.line l).stepOld hs (frame x) hd hx' hc.2 hF h3
          exact unit_loop hs hnd hf hg rest _ s2 _ fs' s' h4 h1
            (by rw [← hp, List.append_assoc]; rfl) he
      · cases hu
    · cases hu
  | .fn _ _ _ (_ :: _) _ :: _, _, _, _, _, _, _, hu, _, _
  | .decl _ (.assert ..) :: _, _, _, _, _, _, _, hu, _, _
  | .decl _ (.decl _ []) :: _, _, _, _, _, _, _, hu, _, _
  | .decl _ (.decl _ [⟨_, some _⟩]) :: _, _, _, _, _, _, _, hu, _, _
  | .decl _ (.decl _ (_ :: _ :: _)) :: _, _, _, _, _, _, _, hu, _, _ => by
    simp [lunit] at hu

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

theorem filterMap_all {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, p a = true) →
      l.filterMap (fun a => if p a = true then some (f a) else none) = l.map f
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..), ↓reduceIte, List.map_cons,
      filterMap_all p f l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The program of one translation unit of function definitions
(translation phase 8, §5.1.1.2): each function is defined in it, once,
by an external definition (§6.9p5); `main` is defined as
`int main(void)` (§5.1.2.2.1); and the program has the core functions of
the definitions, no object and no structure or union type. -/
theorem link_ok {s : Elab.St} {prog : Program} {used : List String} (hm : s.multi = false)
    (ho : s.objs = #[]) (hc : s.composites = #[]) (hld : s.ld = false)
    (hsig : ∀ g ∈ s.funSigs.toList, g.defined = true ∧ g.inlineOnly = false ∧ g.old = none)
    (hmain : ∀ g ∈ s.funSigs.toList, g.name = "main" → ∃ r, g.ty = .function r [] false)
    (hfu : ∀ x ∈ s.funs.toList.zip s.funUnits.toList, ∃ g ∈ s.funSigs.toList,
      g.name = x.1.name ∧ g.unit = x.2)
    (hlen : s.funs.size ≤ s.funUnits.size)
    (he : link s = .ok (prog, used)) :
    prog.globals = [] ∧ prog.composites = [] ∧ prog.main = "main" ∧ prog.funs = s.funs.toList ∧
      ∃ g ∈ s.funSigs.toList, g.name = "main" ∧ g.internal = false ∧
        g.ty = .function (.int .int) [] false := by
  unfold link at he
  simp only [hm, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at he
  rw [forIn_except_yield _ _ (fun b f => (f.name, f.unit) :: b) (fun g hg b => by
    obtain ⟨h1, h2, -⟩ := hsig g hg
    simp [h1, h2, pure, Except.pure])] at he
  simp only [ho, hc, hld, Array.toList_empty, List.forIn_nil] at he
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
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hk f hf1,
      hold, hr] at he
    by_cases hr0 : r = .int .int
    · subst hr0
      simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Bool.not_false,
        Except.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨rfl, by simp, rfl, rfl, f, hf1, hf2, hf3, hr⟩
    · have h1 : (CType.function r [] false == .function (.int .int) [] false) = false := by
        simp [hr0]
      simp [h1, throw, throwThe, MonadExceptOf.throw] at he

/-- Each declaration of a function in the elaborator's state is that of
a function of the program, of its type (§6.2.7p2), defined if and only
if `pre` defines it (§6.9.1). -/
theorem UInv.sig_mem {FS pre : List (String × LFun)} {σ : PEnv} {s : Elab.St}
    (h : UInv dm FS pre σ s) {g : FunSig} (hg : g ∈ s.funSigs.toList) :
    ∃ f, FS.lookup g.name = some f ∧ g.ty = .function f.ret f.tys false ∧
      (g.defined = true ↔ g.name ∈ pre.map (·.1)) ∧
      g.old = none ∧ g.unit = 0 ∧ g.internal = false ∧ g.inlineOnly = false := by
  obtain ⟨h1, h2, h3, h4, ⟨r, ps, h5, h6⟩, h7⟩ := h.ls.keys _ (List.mem_map_of_mem (f := sigKey) hg)
  change σ.ids g.name = some (.fn g.name r ps) at h5
  obtain ⟨r', ps', he, -, f, hf, hr, hp⟩ := h.den _ _ h5
  simp only [PDen.fn.injEq, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨f, hf, ?_, h7, h1, h2, h3, h4⟩
  rw [hr, hp]
  exact h6

/-- Each function definition of the program has a declaration in the
elaborator's state. -/
theorem UInv.mem_sig {FS pre : List (String × LFun)} {σ : PEnv} {s : Elab.St}
    (h : UInv dm FS pre σ s) {yf : String × LFun} (hy : yf ∈ pre) :
    ∃ g ∈ s.funSigs.toList, g.name = yf.1 ∧ g.unit = 0 := by
  have hm := h.ls.keyOf _ (h.bound _ (List.mem_map_of_mem hy))
  rw [List.map_map] at hm
  obtain ⟨g, hg, hgx⟩ := List.mem_map.1 hm
  obtain ⟨-, hu, -⟩ := h.ls.keys _ (List.mem_map_of_mem (f := sigKey) hg)
  exact ⟨g, hg, hgx, hu⟩

theorem FunsR.length {FS : List (String × LFun)} :
    ∀ {fds : List FunDef} {fs : List (String × LFun)}, FunsR dm FS fds fs → fds.length = fs.length
  | [], [], _ => rfl
  | _ :: _, (_, _) :: _, h => by simp [FunsR.length h.2.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The elaborator proved on a translation unit of function definitions
of the fragment (§6.9, §6.9.1) whose `main` has no parameters
(§5.1.2.2.1): the core program has one function for each definition, of
the same name, in order, no object and no structure or union type; its
entry point is `main`, defined as `int main(void)`; and each core
function computes its definition: wherever its parameters are
(§6.9.1p9), its body agrees with the body of the definition in the
environment of the function, if the calls of the functions of the unit
compute what `call'` says (§6.5.2.2). -/
theorem elabUnit_funs (hs : PSane dm) {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {prog : Program} {used : List String} (frame : String → Nat)
    (hu : lunit dm frame { ids := fun _ => none } tu = some fs)
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (he : elabUnit dm tu = .ok (prog, used)) :
    prog.globals = [] ∧ prog.composites = [] ∧ prog.main = "main" ∧
    prog.funs.map (·.name) = fs.map (·.1) ∧
    (∃ f, fs.lookup "main" = some f ∧ f.ret = .int .int ∧ f.params = []) ∧
    ∀ fd ∈ prog.funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (SV × Mem)),
        ctx.dm = dm → ctx.tenv = [] →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env call' qs) .int ctx (benv fd.params qs []) fd.body (.compound f.body) := by
  have hnd := lunit_names tu _ fs hu
  unfold elabUnit elabUnits at he
  have h2 : ¬ ([("", tu)].length > 1) := by simp
  simp only [h2, ↓reduceIte, List.forIn_cons, List.forIn_nil, bind, StateT.run,
    StateT.bind, Except.bind] at he
  obtain ⟨⟨u3, s3⟩, h3, he⟩ := bind_ok.1 he
  obtain ⟨⟨u2, s2⟩, h2, h3⟩ := bind_ok.1 h3
  obtain ⟨⟨u2', s2'⟩, h2', h2⟩ := bind_ok.1 h2
  obtain ⟨⟨u1, s1⟩, h1', h2'⟩ := bind_ok.1 h2'
  obtain ⟨⟨u0, s0⟩, h0, h1'⟩ := bind_ok.1 h1'
  have hinit : UInv dm fs [] { ids := fun _ => none }
      { dm := dm, multi := decide False, files := (List.map (fun x => x.fst) [("", tu)]).toArray } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (by simp), (by simp), rfl, fun _ => rfl,
      fun _ _ _ => rfl, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h),
      ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by simp at h), (by simp),
        (fun _ h => by cases h)⟩,
      (fun _ h => by cases h), trivial, rfl⟩
  cases u0
  obtain ⟨σ', hI⟩ := unit_loop hs hnd (fun l specs d kr body u s r s' h => by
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
      exact ⟨rfl, out, h5⟩) tu _ _ [] fs s0 hinit hu rfl h0
  dsimp only at h1'
  have e1 := closeUnit_ok h1'
  subst e1
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2'
  obtain ⟨rfl, rfl⟩ := h2'
  simp only [pure] at h2
  obtain ⟨-, rfl⟩ := h2
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, hI.objs] at h3
  rw [← Array.forIn_toList, Array.toList_empty, List.forIn_nil] at h3
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨-, rfl⟩ := h3
  dsimp only at he
  have hlen : s0.funs.size ≤ s0.funUnits.size := by
    have h1 := hI.funs.length
    have h2 := congrArg List.length hI.units
    simp only [Array.length_toList, List.length_map] at h1 h2
    omega
  have hdef : ∀ g ∈ s0.funSigs.toList, ∃ f, fs.lookup g.name = some f ∧
      g.ty = .function f.ret f.tys false ∧ g.defined = true ∧ g.old = none ∧ g.unit = 0 ∧
        g.internal = false ∧ g.inlineOnly = false := fun g hg => by
    obtain ⟨f, hf, hty, hd, h1, h2, h3, h4⟩ := hI.sig_mem hg
    exact ⟨f, hf, hty, hd.2 (lookup_mem_keys hf), h1, h2, h3, h4⟩
  obtain ⟨hg, hcomp, hmn, hfuns, g, hg1, hg2, -, hg3⟩ := link_ok (by exact hI.multi)
    (by exact rfl) (by exact hI.comps) (by exact hI.ld)
    (fun g hg => by
      obtain ⟨_, _, _, h1, h2, _, _, h3⟩ := hdef g hg
      exact ⟨h1, h3, h2⟩)
    (fun g hg hn => by
      obtain ⟨f, hf, hty, -⟩ := hdef g hg
      refine ⟨f.ret, ?_⟩
      rw [hty]
      rw [hn] at hf
      have hp := hmain _ hf
      simp [LFun.tys, hp])
    (fun x hx => by
      obtain ⟨f, hmf, -⟩ := hI.funs.mem x.1 (List.of_mem_zip hx).1
      obtain ⟨g, hg, h1, h2⟩ := hI.mem_sig hmf
      refine ⟨g, hg, h1, ?_⟩
      have hu := (List.of_mem_zip hx).2
      rw [hI.units] at hu
      obtain ⟨_, _, h3⟩ := List.mem_map.1 hu
      rw [← h3]
      exact h2)
    (by exact hlen) he
  change prog.funs = s0.funs.toList at hfuns
  change g ∈ s0.funSigs.toList at hg1
  obtain ⟨f, hlm, ht, -⟩ := hdef g hg1
  rw [hg2] at hlm
  rw [hg3] at ht
  simp only [CType.function.injEq] at ht
  refine ⟨hg, hcomp, hmn, by rw [hfuns]; exact hI.funs.names, ⟨f, hlm, ht.1.symm, hmain _ hlm⟩,
    fun fd hfd => ?_⟩
  rw [hfuns] at hfd
  obtain ⟨f, hf, hok⟩ := hI.funs.mem fd hfd
  exact ⟨f, lookup_of_mem hnd hf, hok⟩
end safecc.Front.Sem
