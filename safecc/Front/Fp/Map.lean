-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.LdOk
import safecc.C.Interp
import safecc.Compiler.Kit

/-!
# Replacing the floating types keeps the meaning of a core program

`Elab.Fp.coreProgram` replaces every floating type of a core program by
the type that holds its encoding. An object of floating type is one of
its encoding in the interpreter (`Interp.loadVal`, `Interp.storeVal`), so
nothing else changes: the program starts with the same memory
(`startProgram_core`), and what it returns, and the memory it leaves, are
the same (`runMain_core`).

The size of `long double` is that of the structure `.ld` that replaces it
(`Elab.Fp.ldDef`), which the program has to define before it is used. So
the types that occur are asked to be in order (`Fp.tyOk`): the program
defines the structure first, or neither it nor `long double` occurs in
it.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Interp safecc.Front.Elab.Fp

/-! ## Monads: what succeeds in one succeeds in the other -/

/-- Whatever `x` gives, `y` gives. -/
def Le {ε σ α : Type} (x y : StateT σ (Except ε) α) : Prop := ∀ m r, x m = .ok r → y m = .ok r

section

variable {ε σ α β : Type}

theorem Le.refl (x : StateT σ (Except ε) α) : Le x x := fun _ _ h => h

theorem Le.bind {x y : StateT σ (Except ε) α} {f g : α → StateT σ (Except ε) β} (h : Le x y)
    (hf : ∀ a, Le (f a) (g a)) : Le (x >>= f) (y >>= g) := by
  intro m r hr
  simp only [Bind.bind, StateT.bind, Except.bind] at hr ⊢
  split at hr
  · cases hr
  · rename_i p hp
    rw [h m p hp]
    exact hf _ _ _ hr

theorem Le.same {x : StateT σ (Except ε) α} {f g : α → StateT σ (Except ε) β}
    (hf : ∀ a, Le (f a) (g a)) : Le (x >>= f) (x >>= g) := .bind (.refl _) hf

/-- What always fails gives nothing. -/
theorem Le.throw (e : ε) (y : StateT σ (Except ε) α) : Le (throw e) y := fun _ _ h => by cases h

end

theorem Le.act {α : Type} {x y : Act α} (h : Le x y) : Le (act x) (act y) := by
  intro m r hr
  unfold C.act at hr ⊢
  split at hr
  · rename_i p hp; rw [h m p hp]; exact hr
  · cases hr

theorem Le.stuck {α : Type} (s : String) (y : Act α) : Le (stuck s) y := .throw _ _

/-! ## The context of the program with the types replaced -/

/-- A structure or union type with the types of its members replaced. -/
def coreDef (d : CompositeDef) : CompositeDef :=
  { d with tag := id d.tag, members := d.members.map fun m => { m with ty := coreTy m.ty } }

/-- The layout of a type is that of the type with the types replaced. -/
def coreInfo (ci : CompositeInfo) : CompositeInfo := { ci with decl := coreDef ci.decl }

def coreEnv (E : TypeEnv) : TypeEnv := E.map coreInfo

/-- A function with the types replaced, as `coreProgram` has it. -/
def coreFun (f : FunDef) : FunDef :=
  { f with ret := coreTy f.ret, params := f.params.map fun q => (q.1, coreTy q.2),
           body := mapStmt coreTy id f.body }

/-- The context of a program with the types replaced. -/
def coreCtx (ctx : Ctx Stmt) : Ctx Stmt :=
  { ctx with tenv := coreEnv ctx.tenv, funcs := ctx.funcs.map fun x => (x.1, coreFun x.2) }

theorem coreEnv_find (E : TypeEnv) (k : CompositeKind) (tag : String) :
    (coreEnv E).find? k tag = (E.find? k tag).map coreInfo := by
  unfold TypeEnv.find? coreEnv
  rw [List.find?_map]; rfl

/-- The size and the alignment of a type and of the type that replaces it
(§6.2.6.1p4, the psABI). -/
theorem coreTy_size {dm : DataModel} (hd : dm.sizeofInt = 4 ∧ dm.sizeofLongLong = 8) {ld : Bool}
    {E : TypeEnv} (hl : ld = true → ∃ ci, E.find? .struct ldTag = some ci ∧ ci.size = 16 ∧ ci.align = 16) :
    ∀ t, tyOk ld t = true → sizeAlign dm (coreEnv E) (coreTy t) = sizeAlign dm E t
  | .float .float, _ => by simp [coreTy, sizeAlign, DataModel.sizeOf, hd.1]
  | .float .double, _ => by simp [coreTy, sizeAlign, DataModel.sizeOf, hd.2]
  | .float .longDouble, h => by
    obtain ⟨ci, h1, h2, h3⟩ := hl (by simpa [tyOk, noLd] using h)
    simp [coreTy, sizeAlign, coreEnv_find, h1, coreInfo, h2, h3]
  | .array t n, h => by simp only [coreTy, sizeAlign, coreTy_size hd hl t h]
  | .composite k tag, _ => by
    simp only [coreTy, sizeAlign, coreEnv_find, Option.map_map]; rfl
  | .void, _ | .int _, _ | .pointer .., _ | .function .., _ => rfl

theorem coreTy_member (E : TypeEnv) (k : CompositeKind) (tag f : String) :
    memberOffset? (coreEnv E) k tag f = (memberOffset? E k tag f).map fun r => (r.1, coreTy r.2) := by
  unfold memberOffset?
  rw [coreEnv_find]
  cases E.find? k tag with
  | none => rfl
  | some ci =>
    simp only [Option.map_some, bind, Option.bind, coreInfo, coreDef]
    generalize ci.offsets = os
    generalize ci.decl.members = ms
    induction ms generalizing os with
    | nil => cases os <;> rfl
    | cons m ms ih =>
      cases os with
      | nil => rfl
      | cons o os =>
        simp only [List.map_cons, memberOffset?.go]
        split
        · rfl
        · exact ih os

theorem coreTys_map (ts : List CType) : coreTy.coreTys ts = ts.map coreTy := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [coreTy.coreTys, ih]

theorem coreFun_type (f : FunDef) : (coreFun f).type = coreTy f.type := by
  simp [Fun.type, coreFun, coreTy, coreTys_map, Function.comp_def]

theorem coreTy_void {t : CType} : coreTy t = .void ↔ t = .void := by
  cases t with
  | float k => cases k <;> simp [coreTy]
  | _ => simp [coreTy]

/-! ## Labels -/

theorem mapStmt_hasLabel (l : Label) (s : Stmt) : (mapStmt coreTy id s).hasLabel l = s.hasLabel l := by
  induction s <;> simp_all [mapStmt, Stmt.hasLabel]

theorem mapStmt_caseLabels (s : Stmt) : (mapStmt coreTy id s).caseLabels = s.caseLabels := by
  induction s <;> simp_all [mapStmt, Stmt.caseLabels]

theorem mapStmt_catches (l : Ident) (s : Stmt) : (mapStmt coreTy id s).catches l = s.catches l := by
  cases s <;> simp [mapStmt, Stmt.catches, Stmt.hasLabel, mapStmt_hasLabel]

/-! ## The primitive actions -/

/-- What the actions need of the context: the sizes of the integer types
that hold encodings, and the structure of a `long double` if the program
has it. -/
structure CoreOk (ld : Bool) (ctx : Ctx Stmt) : Prop where
  dm : ctx.dm.sizeofInt = 4 ∧ ctx.dm.sizeofLongLong = 8
  hld : ld = true → ∃ ci, ctx.tenv.find? .struct ldTag = some ci ∧ ci.size = 16 ∧ ci.align = 16
  funs : ∀ x ∈ ctx.funcs, stmtOk ld x.2.body = true ∧ x.2.params.all (fun d => tyOk ld d.2) = true

section

variable {ld : Bool} {ctx : Ctx Stmt} (C : CoreOk ld ctx)
include C

theorem sizeAlignOf_core {t : CType} (h : tyOk ld t = true) :
    Le (sizeAlignOf ctx t) (sizeAlignOf (coreCtx ctx) (coreTy t)) := by
  intro m r hr
  unfold sizeAlignOf at hr ⊢
  rw [show sizeAlign (coreCtx ctx).dm (coreCtx ctx).tenv (coreTy t) = _ from coreTy_size C.dm C.hld t h]
  cases hs : sizeAlign ctx.dm ctx.tenv t with
  | some r => rw [hs] at hr; exact hr
  | none => rw [hs] at hr; cases hr

theorem loadVal_core {t : CType} (h : tyOk ld t = true) (p : Pointer) :
    Le (loadVal ctx t p) (loadVal (coreCtx ctx) (coreTy t) p) := by
  unfold loadVal
  refine .bind (sizeAlignOf_core C h) fun sa => .same fun m => .same fun bs => ?_
  cases t with
  | float k =>
    cases k with
    | longDouble => exact .refl _
    | float =>
      show Le (_ : Act Value) (liftUB (decodeIntVal ctx.dm .uint bs))
      rw [Compiler.Kit.decodeIntVal_num (by rfl)]
      cases Mem.decodeInt ctx.dm .uint bs <;> exact .refl _
    | double =>
      show Le (_ : Act Value) (liftUB (decodeIntVal ctx.dm .ullong bs))
      rw [Compiler.Kit.decodeIntVal_num (by rfl)]
      cases Mem.decodeInt ctx.dm .ullong bs <;> exact .refl _
  | int | pointer | composite => exact .refl _
  | _ => exact .stuck _ _

theorem storeVal_core {t : CType} (h : tyOk ld t = true) (p : Pointer) (v : Value) :
    Le (storeVal ctx t p v) (storeVal (coreCtx ctx) (coreTy t) p v) := by
  unfold storeVal
  refine .bind (sizeAlignOf_core C h) fun sa => ?_
  obtain ⟨sz, al⟩ := sa
  cases t with
  | float k => cases k <;> cases v <;> first | exact .refl _ | exact fun _ _ h => by cases h
  | int | pointer | composite => cases v <;> first | exact .refl _ | exact fun _ _ h => by cases h
  | _ => cases v <;> exact fun _ _ h => by cases h

theorem castVal_core {t : CType} (h : tyOk ld t = true) (v : Value) :
    Le (castVal ctx t v) (castVal (coreCtx ctx) (coreTy t) v) := by
  cases t with
  | pointer q t =>
    have e : sizeAlign (coreCtx ctx).dm (coreCtx ctx).tenv (coreTy t) = _ := coreTy_size C.dm C.hld t h
    cases v with
    | ptr p => simp only [castVal, coreTy, e]; exact .refl _
    | _ => first | exact .refl _ | exact fun _ _ h => by cases h
  | void => cases v <;> exact .refl _
  | int k => cases k <;> cases v <;> exact .refl _
  | _ => cases v <;> exact fun _ _ h => by cases h

omit C in
theorem retCheck_core (t : CType) (v : Value) : Le (retCheck t v) (retCheck (coreTy t) v) := by
  cases t with
  | float k =>
    cases k <;> cases v <;> first | exact .refl _ | exact (fun _ _ h => by cases h) | skip
    all_goals (rename_i k _; cases k <;> first | exact .refl _ | exact fun _ _ h => by cases h)
  | _ => cases v <;> first | exact .refl _ | exact fun _ _ h => by cases h

theorem allocObjects_core (env : Env) (ds : List (Ident × CType)) (h : ds.all (fun d => tyOk ld d.2) = true) :
    Le (allocObjects ctx env ds) (allocObjects (coreCtx ctx) env (ds.map fun d => (d.1, coreTy d.2))) := by
  unfold allocObjects
  generalize (env, ([] : List AllocId)) = a
  induction ds generalizing a with
  | nil => exact .refl _
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.foldlM_cons]
    refine .bind ?_ fun b => ih h.2 b
    obtain ⟨env, ids⟩ := a
    refine .bind (sizeAlignOf_core C h.1) fun sa => ?_
    rw [show freshBytes (coreTy d.2) sa.1 = freshBytes d.2 sa.1 from by
      cases d.2 with
      | float k => cases k <;> rfl
      | _ => rfl]
    exact .refl _

theorem ptrAddVal_core {t : CType} (h : tyOk ld t = true) (p : Pointer) (v : Value) :
    Le (ptrAddVal ctx t p v) (ptrAddVal (coreCtx ctx) (coreTy t) p v) :=
  .same fun _ => .bind (sizeAlignOf_core C h) fun _ => .refl _

theorem ptrDiffVal_core {t : CType} (h : tyOk ld t = true) (p : Pointer) (v : Value) :
    Le (ptrDiffVal ctx t p v) (ptrDiffVal (coreCtx ctx) (coreTy t) p v) :=
  .same fun _ => .bind (sizeAlignOf_core C h) fun _ => .refl _

theorem assignVal_core {t : CType} (h : tyOk ld t = true) (p : Pointer) (v : Value) :
    Le (assignVal ctx t p v) (assignVal (coreCtx ctx) (coreTy t) p v) :=
  .bind (storeVal_core C h p v) fun _ => loadVal_core C h p

theorem uninitVar_core {t : CType} (h : tyOk ld t = true) (env : Env) (x : Ident) :
    Le (uninitVar ctx env x t) (uninitVar (coreCtx ctx) env x (coreTy t)) :=
  .same fun _ => .bind (sizeAlignOf_core C h) fun sa => by
    dsimp only
    rw [show staleBytes (coreTy t) sa.1 = staleBytes t sa.1 from by
      cases t with
      | float k => cases k <;> rfl
      | _ => rfl]
    exact .refl _

theorem ptrAssignAddVal_core {t : CType} (h : tyOk ld t = true) (post : Bool) (p old : Pointer) (v : Value) :
    Le (ptrAssignAddVal ctx t post p old v) (ptrAssignAddVal (coreCtx ctx) (coreTy t) post p old v) :=
  .same fun _ => .bind (sizeAlignOf_core C h) fun _ => .refl _

omit C in
theorem memberPtr_core (p : Pointer) (k : CompositeKind) (tag f : String) :
    Le (memberPtr ctx p k tag f) (memberPtr (coreCtx ctx) p k tag f) := by
  unfold memberPtr
  rw [show memberOffset? (coreCtx ctx).tenv k tag f = _ from coreTy_member ctx.tenv k tag f]
  cases memberOffset? ctx.tenv k tag f with
  | none => exact .stuck _ _
  | some r => exact .refl _

/-! ## Calls -/

theorem lookupFun_core (p : Pointer) {f : FunDef} {m m1 : Mem} (h : lookupFun ctx p m = .ok (f, m1)) :
    lookupFun (coreCtx ctx) p m = .ok (coreFun f, m1) ∧ stmtOk ld f.body = true ∧
      f.params.all (fun d => tyOk ld d.2) = true := by
  unfold lookupFun at h ⊢
  cases hp : p.prov with
  | alloc id =>
    simp only [hp] at h ⊢
    simp only [bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure] at h ⊢
    have e : (coreCtx ctx).funcs.lookup id = (ctx.funcs.lookup id).map coreFun := by
      show List.lookup id (ctx.funcs.map _) = _
      induction ctx.funcs with
      | nil => rfl
      | cons x xs ih =>
        obtain ⟨i, g⟩ := x
        simp only [List.map_cons, List.lookup_cons, ih]
        split <;> rfl
    rw [e]
    cases hg : ctx.funcs.lookup id with
    | none => simp only [hg] at h; cases h
    | some g =>
    cases ha : m.allocs[id]? with
    | none => simp only [hg, ha] at h; cases h
    | some a =>
      simp only [hg, ha, Option.map_some] at h ⊢
      split at h
      · rename_i hb
        rw [ite_eq_left hb]
        have hmem : ∀ (l : List (AllocId × FunDef)), l.lookup id = some g → (id, g) ∈ l := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons x xs ih =>
            obtain ⟨i, g'⟩ := x
            rw [List.lookup_cons] at hl
            split at hl
            · rename_i hx; cases hl
              rw [show id = i by simpa using hx]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih hl)
        have hx := C.funs _ (hmem _ hg)
        simp only [StateT.bind, bind, Except.bind] at h ⊢
        split at h
        · cases h
        · rename_i r hr
          rw [show pushFrame (coreCtx ctx) (coreFun g) m = .ok r from hr]
          simp only [StateT.pure, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨⟨rfl, rfl⟩, hx⟩
      · cases h
  | empty => simp only [hp] at h; cases h

/-- The arguments are stored in the parameters. -/
theorem storeArgs_core (env : Env) : ∀ (ps : List (Ident × CType)) (args : List Value),
    ps.all (fun d => tyOk ld d.2) = true →
    Le (forIn (ps.zip args) PUnit.unit fun (x : (Ident × CType) × Value) (_ : PUnit) => (match x with
        | ((x, t), v) => match env.lookup x with
          | some p => do storeVal ctx t p v; pure (ForInStep.yield PUnit.unit)
          | none => do stuck "parameter"; pure (ForInStep.yield PUnit.unit) : Act (ForInStep PUnit)))
      (forIn ((ps.map fun d => (d.1, coreTy d.2)).zip args) PUnit.unit
        fun (x : (Ident × CType) × Value) (_ : PUnit) => (match x with
        | ((x, t), v) => match env.lookup x with
          | some p => do storeVal (coreCtx ctx) t p v; pure (ForInStep.yield PUnit.unit)
          | none => do stuck "parameter"; pure (ForInStep.yield PUnit.unit) : Act (ForInStep PUnit)))
  | [], _, _ | _ :: _, [], _ => .refl _
  | d :: ps, v :: args, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.zip_cons_cons, List.forIn_cons]
    refine .bind ?_ fun r => ?_
    · cases env.lookup d.1 with
      | none => exact .refl _
      | some p => exact .bind (storeVal_core C h.1 p v) fun _ => .refl _
    · cases r with
      | done _ => exact .refl _
      | yield _ => exact storeArgs_core env ps args h.2

omit C in
/-- `coreTy` keeps types compatible (§6.2.7p1). -/
theorem coreTy_map : TypeMap coreTy where
  ptr _ _ := rfl
  arr _ _ := rfl
  fn r ps v := by rw [coreTy, coreTys_map]
  self t h := by
    cases t with
    | float k => cases k <;> simp_all [coreTy, selfPromoting]
    | _ => first | exact h | rfl
  args t h := by
    cases t with
    | pointer q t =>
      simp only [coreTy, argsTy, CType.pointer.injEq] at h ⊢
      refine ⟨h.1, ?_⟩
      cases t with
      | void => rfl
      | float k => cases k <;> simp [coreTy] at h
      | _ => simp [coreTy] at h
    | float k => cases k <;> simp [coreTy, argsTy] at h
    | _ => simp [coreTy, argsTy] at h

theorem bindParams_core (fty fdty : CType) (ps : List (Ident × CType)) (args : List Value)
    (h : ps.all (fun d => tyOk ld d.2) = true) :
    Le (bindParams ctx fty fdty ps args)
      (bindParams (coreCtx ctx) (coreTy fty) (coreTy fdty) (ps.map fun d => (d.1, coreTy d.2)) args) := by
  unfold bindParams
  by_cases hc : !callable fdty fty ∨ ps.length != args.length
  · intro m r hr
    rw [ite_eq_left hc] at hr; cases hr
  · have hc' : ¬(!callable (coreTy fdty) (coreTy fty) ∨ (ps.map fun d => (d.1, coreTy d.2)).length != args.length) := by
      simp only [Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Bool.not_eq_false, Decidable.not_not] at hc ⊢
      exact ⟨callable_map coreTy_map hc.1, by rw [List.length_map]; exact hc.2⟩
    rw [ite_eq_right hc, ite_eq_right hc']
    refine .bind (allocObjects_core C [] ps h) fun r => ?_
    exact .bind (storeArgs_core C r.1 ps args h) fun _ => .refl _

omit C in
theorem leaveFun_core (f : FunDef) (ids : List AllocId) (out : Outcome) :
    Le (leaveFun ctx f ids out) (leaveFun (coreCtx ctx) (coreFun f) ids out) := by
  unfold leaveFun
  refine .bind (.refl _) fun _ => .same fun _ => ?_
  have e : ((coreFun f).ret == .void) = (f.ret == .void) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact coreTy_void
  cases out with
  | ret v =>
    cases v with
    | some v => exact .bind (retCheck_core f.ret v) fun _ => .refl _
    | none => simp only [e]; exact .refl _
  | normal => simp only [e]; exact .refl _
  | _ => exact .refl _

/-- A volatile access to a pointer; an integer type is the same in the core program. -/
theorem volatileRead_core {t : CType} (h : tyOk ld t = true) (p : Pointer) :
    Le (volatileRead ctx t p) (volatileRead (coreCtx ctx) (coreTy t) p) := by
  cases t with
  | int k => exact .refl _
  | pointer q t =>
    exact .bind (x := sizeAlignOf ctx (.pointer q t)) (.refl _) fun _ =>
      .bind (loadVal_core C h p) fun _ => .refl _
  | _ => exact .stuck _ _

theorem volatileWrite_core {t : CType} (h : tyOk ld t = true) (p : Pointer) (v : Value) :
    Le (volatileWrite ctx t p v) (volatileWrite (coreCtx ctx) (coreTy t) p v) := by
  cases t with
  | int k => exact .refl _
  | pointer q t =>
    exact .bind (x := sizeAlignOf ctx (.pointer q t)) (.refl _) fun _ => .bind (.refl _) fun _ =>
      .bind (storeVal_core C h p _) fun _ => .refl _
  | _ => exact .stuck _ _

/-! ## The evaluation -/

/-- What the evaluation with the fuel `n` gives, it gives with the types
replaced. -/
structure CoreAt (ld : Bool) (ctx : Ctx Stmt) (n : Nat) : Prop where
  lv : ∀ env e, exprOk ld e = true → Le (evalLv ctx env n e) (evalLv (coreCtx ctx) env n (mapExpr coreTy id e))
  rv : ∀ env e, exprOk ld e = true → Le (evalRv ctx env n e) (evalRv (coreCtx ctx) env n (mapExpr coreTy id e))
  args : ∀ env es, exprsOk ld es = true →
    Le (evalArgs ctx env n es) (evalArgs (coreCtx ctx) env n (mapExprs coreTy id es))
  call : ∀ fty fv vs, Le (callFun ctx n fty fv vs) (callFun (coreCtx ctx) n (coreTy fty) fv vs)
  exec : ∀ env s tgt, stmtOk ld s = true →
    Le (execStmt ctx env n s tgt) (execStmt (coreCtx ctx) env n (mapStmt coreTy id s) tgt)

omit C in
theorem coreAt_zero : CoreAt ld ctx 0 where
  lv _ _ _ := fun _ _ h => by rw [evalLv] at h; cases h
  rv _ _ _ := fun _ _ h => by rw [evalRv] at h; cases h
  args _ _ _ := fun _ _ h => by rw [evalArgs] at h; cases h
  call _ _ _ := fun _ _ h => by rw [callFun] at h; cases h
  exec _ _ _ _ := fun _ _ h => by rw [execStmt] at h; cases h

/-- One step of an evaluation, by what the parts of it do. -/
macro "core_step" ih:ident : tactic => `(tactic| first
  | exact Le.refl _
  | exact ($ih).lv _ _ (by assumption)
  | exact ($ih).rv _ _ (by assumption)
  | exact ($ih).args _ _ (by assumption)
  | exact ($ih).call _ _ _
  | exact Le.act (loadVal_core (by assumption) (by assumption) _)
  | exact Le.act (castVal_core (by assumption) (by assumption) _)
  | exact Le.act (ptrAddVal_core (by assumption) (by assumption) _ _)
  | exact Le.act (ptrDiffVal_core (by assumption) (by assumption) _ _)
  | exact Le.act (assignVal_core (by assumption) (by assumption) _ _)
  | exact Le.act (volatileRead_core (by assumption) (by assumption) _)
  | exact Le.act (volatileWrite_core (by assumption) (by assumption) _ _)
  | exact Le.act (ptrAssignAddVal_core (by assumption) (by assumption) _ _ _ _)
  | exact Le.act (memberPtr_core _ _ _ _)
  | refine Le.bind ?_ fun _ => ?_)

omit C in
theorem coreAt_lv {n : Nat} (ih : CoreAt ld ctx n) (env : Env) (e : Expr) (h : exprOk ld e = true) :
    Le (evalLv ctx env (n + 1) e) (evalLv (coreCtx ctx) env (n + 1) (mapExpr coreTy id e)) := by
  cases e <;> simp only [evalLv, mapExpr] <;> simp only [exprOk] at h <;>
    first | (repeat core_step ih) | exact Le.act (.stuck _ _)

theorem coreAt_rv {n : Nat} (ih : CoreAt ld ctx n) (env : Env) (e : Expr) (h : exprOk ld e = true) :
    Le (evalRv ctx env (n + 1) e) (evalRv (coreCtx ctx) env (n + 1) (mapExpr coreTy id e)) := by
  cases e <;> simp only [evalRv, mapExpr] <;> simp only [exprOk, Bool.and_eq_true] at h <;>
    (try obtain ⟨⟨h1, h2⟩, h3⟩ := h) <;> (try obtain ⟨h1, h2⟩ := h) <;> try (repeat core_step ih)
  all_goals (rename_i b; cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> repeat core_step ih)

omit C in
theorem coreAt_args {n : Nat} (ih : CoreAt ld ctx n) (env : Env) (es : List Expr) (h : exprsOk ld es = true) :
    Le (evalArgs ctx env (n + 1) es) (evalArgs (coreCtx ctx) env (n + 1) (mapExprs coreTy id es)) := by
  cases es <;> simp only [evalArgs, mapExprs] <;> simp only [exprsOk, Bool.and_eq_true] at h <;>
    (try obtain ⟨h1, h2⟩ := h) <;> repeat core_step ih

/-- A function is entered in the same way with the types replaced. -/
theorem enter_core {fty : CType} {fv : Value} {vs : List Value} {fd : FunDef} {env : Env} {ids : List AllocId} {m m1 : Mem}
    (hx : act (enterFun ctx fty fv vs) m = .ok ((fd, env, ids), m1)) :
    act (enterFun (coreCtx ctx) (coreTy fty) fv vs) m = .ok ((coreFun fd, env, ids), m1) ∧ stmtOk ld fd.body = true := by
  unfold safecc.C.act at hx ⊢
  split at hx
  · rename_i y hy
    cases hx
    unfold enterFun at hy ⊢
    simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at hy ⊢
    split at hy
    · cases hy
    rename_i p hp
    split at hy
    · cases hy
    rename_i f hf
    obtain ⟨g1, g2, g3⟩ := lookupFun_core C p.1 hf
    rw [g1]
    simp only at hy ⊢
    split at hy
    · cases hy
    rename_i q hq
    cases hy
    have := bindParams_core C fty f.1.type f.1.params vs g3 _ _ hq
    rw [coreFun_type, show (coreFun f.1).params = f.1.params.map fun d => (d.1, coreTy d.2) from rfl, this]
    exact ⟨rfl, g2⟩
  · cases hx

theorem coreAt_call {n : Nat} (ih : CoreAt ld ctx n) (fty : CType) (fv : Value) (vs : List Value) :
    Le (callFun ctx (n + 1) fty fv vs) (callFun (coreCtx ctx) (n + 1) (coreTy fty) fv vs) := by
  intro m r h
  rw [callFun] at h ⊢
  simp only [bind, StateT.bind, Except.bind] at h ⊢
  split at h
  · cases h
  rename_i x hx
  obtain ⟨⟨fd, env, ids⟩, m1⟩ := x
  have key := enter_core C hx
  rw [key.1]
  simp only at h ⊢
  exact Le.bind (ih.exec env fd.body none key.2) (fun out => Le.act (leaveFun_core fd ids out)) _ _ h

/-- The end of the execution of a loop body or a statement. -/
macro "core_exec" ih:ident : tactic => `(tactic| first
  | core_step $ih
  | exact ($ih).exec _ _ _ (by assumption)
  | exact Le.act (allocObjects_core (by assumption) _ _ (by assumption))
  | exact Le.act (uninitVar_core (by assumption) (by assumption) _ _)
  | split)

theorem coreAt_exec {n : Nat} (ih : CoreAt ld ctx n) (env : Env) (s : Stmt) (tgt : Option Label)
    (h : stmtOk ld s = true) :
    Le (execStmt ctx env (n + 1) s tgt) (execStmt (coreCtx ctx) env (n + 1) (mapStmt coreTy id s) tgt) := by
  rw [execStmt.eq_def, execStmt.eq_def (coreCtx ctx)]
  dsimp only
  refine .bind ?_ fun o => ?_
  · have hw := ih.exec env s none h
    cases s with
    | ite c a b =>
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [mapStmt, mapStmt_hasLabel]
      cases tgt with
      | none => 
        refine .bind (ih.rv env c h1) fun v => .same fun b => ?_
        cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> core_exec ih
      | some l => simp only [mapStmt_hasLabel]; split <;> core_exec ih
    | «for» c st b =>
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [mapStmt] at hw ⊢
      cases c <;> cases st <;> cases tgt <;>
        simp only [Option.map_none, Option.map_some, Option.all_some] at h1 h2 hw ⊢ <;>
        repeat first | exact hw | core_exec ih
    | «return» e =>
      cases e <;> simp only [stmtOk] at h <;> cases tgt <;> simp only [mapStmt, Option.map_none, Option.map_some] <;>
        repeat core_exec ih
    | switch k e b =>
      simp only [stmtOk, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have hsw : ∀ v, switchTarget (coreCtx ctx).dm (mapStmt coreTy id b) v = switchTarget ctx.dm b v := by
        intro v
        unfold switchTarget
        simp only [mapStmt_hasLabel, mapStmt_caseLabels]; rfl
      cases tgt <;> simp only [mapStmt, hsw] <;> repeat core_exec ih
    | _ =>
      simp only [stmtOk, Bool.and_eq_true] at h
      try obtain ⟨h1, h2⟩ := h
      cases tgt <;> simp only [mapStmt, mapStmt_hasLabel] at hw ⊢ <;>
        repeat first | exact hw | core_exec ih
  · cases o with
    | goto l =>
      simp only [mapStmt_catches]
      split
      · exact ih.exec _ _ _ h
      · exact .refl _
    | _ => exact .refl _

theorem coreAt (n : Nat) : CoreAt ld ctx n := by
  induction n with
  | zero => exact coreAt_zero
  | succ n ih =>
    exact ⟨coreAt_lv ih, coreAt_rv C ih, coreAt_args ih, coreAt_call C ih, coreAt_exec C ih⟩

end

/-! ## The program -/

/-- With the structure of `long double`, every type may occur. -/
theorem exprOk_true : (∀ e, exprOk true e = true) ∧ ∀ es, exprsOk true es = true := by
  have key : ∀ n, (∀ e : Expr, sizeOf e < n → exprOk true e = true) ∧
      ∀ es : List Expr, sizeOf es < n → exprsOk true es = true := by
    intro n
    induction n with
    | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      refine ⟨fun e h => ?_, fun es h => ?_⟩
      · cases e <;> simp only [exprOk, tyOk, Bool.true_or, Bool.true_and, Bool.and_eq_true] <;>
          simp only [Expr.assign.sizeOf_spec, Expr.deref.sizeOf_spec, Expr.member.sizeOf_spec,
            Expr.addrOf.sizeOf_spec, Expr.decay.sizeOf_spec, Expr.unop.sizeOf_spec, Expr.lnot.sizeOf_spec,
            Expr.vload.sizeOf_spec, Expr.load.sizeOf_spec, Expr.cast.sizeOf_spec, Expr.binop.sizeOf_spec,
            Expr.cmp.sizeOf_spec, Expr.ptrCmp.sizeOf_spec, Expr.logAnd.sizeOf_spec, Expr.logOr.sizeOf_spec,
            Expr.comma.sizeOf_spec, Expr.assignOp.sizeOf_spec, Expr.vstore.sizeOf_spec, Expr.ptrAdd.sizeOf_spec,
            Expr.ptrDiff.sizeOf_spec, Expr.ptrAssignAdd.sizeOf_spec, Expr.cond.sizeOf_spec,
            Expr.call.sizeOf_spec] at h <;>
          (try constructor) <;> (try constructor) <;>
          first | exact ih.1 _ (by omega) | exact ih.2 _ (by omega)
      · cases es with
        | nil => rfl
        | cons e es =>
          simp only [List.cons.sizeOf_spec] at h
          simp only [exprsOk, Bool.and_eq_true]
          exact ⟨ih.1 _ (by omega), ih.2 _ (by omega)⟩
  exact ⟨fun e => (key _).1 e (Nat.lt_succ_self _), fun es => (key _).2 es (Nat.lt_succ_self _)⟩

theorem stmtOk_true (s : Stmt) : stmtOk true s = true := by
  have h := exprOk_true.1
  induction s with
  | «for» c s _ ih => cases c <;> cases s <;> simp [stmtOk, h, ih]
  | «return» e => cases e <;> simp [stmtOk, h]
  | _ => simp_all [stmtOk, tyOk]

theorem typesOk_true (p : Program) : typesOk true p = true := by
  simp [typesOk, tyOk, stmtOk_true]

section start

variable {ld : Bool} {dm : DataModel} (hd : dm.sizeofInt = 4 ∧ dm.sizeofLongLong = 8)
include hd

/-- The structure of a `long double` is there. -/
def LdIn (ld : Bool) (E : TypeEnv) : Prop :=
  ld = true → ∃ ci, E.find? .struct ldTag = some ci ∧ ci.size = 16 ∧ ci.align = 16

theorem structOffsets_core {E : TypeEnv} (hl : LdIn ld E) : ∀ (ms : List Member) (cur al : Nat),
    ms.all (fun m => tyOk ld m.ty) = true →
    structOffsets dm (coreEnv E) (ms.map fun m => { m with ty := coreTy m.ty }) cur al =
      structOffsets dm E ms cur al
  | [], _, _, _ => rfl
  | m :: ms, cur, al, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, structOffsets, coreTy_size hd hl m.ty h.1]
    split
    · rfl
    · simp only [structOffsets_core hl ms _ _ h.2]

theorem unionSizeAlign_core {E : TypeEnv} (hl : LdIn ld E) : ∀ (ms : List Member),
    ms.all (fun m => tyOk ld m.ty) = true →
    unionSizeAlign dm (coreEnv E) (ms.map fun m => { m with ty := coreTy m.ty }) = unionSizeAlign dm E ms
  | [], _ => rfl
  | m :: ms, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, unionSizeAlign, coreTy_size hd hl m.ty h.1, unionSizeAlign_core hl ms h.2]

theorem define_core {E : TypeEnv} (hl : LdIn ld E) (d : CompositeDef)
    (h : d.members.all (fun m => tyOk ld m.ty) = true) :
    TypeEnv.define dm (coreEnv E) (coreDef d) = (TypeEnv.define dm E d).map coreEnv := by
  unfold TypeEnv.define
  have e1 : ((coreEnv E).find? (coreDef d).kind (coreDef d).tag).isSome = (E.find? d.kind d.tag).isSome := by
    rw [coreEnv_find, Option.isSome_map]; rfl
  have e2 : (coreDef d).members.isEmpty = d.members.isEmpty := by simp [coreDef]
  have e3 : (coreDef d).members.map (·.name) = d.members.map (·.name) := by
    simp [coreDef, Function.comp_def]
  have e4 : (coreDef d).members.length = d.members.length := by simp [coreDef]
  rw [e1, e2, e3, e4, show (coreDef d).align = d.align from rfl]
  have e5 := structOffsets_core hd hl d.members 0 d.align h
  have e6 := unionSizeAlign_core hd hl d.members h
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp only [show (coreDef d).kind = d.kind from rfl]
  cases d.kind with
  | struct =>
    simp only
    rw [show structOffsets dm (coreEnv E) (coreDef d).members 0 d.align = _ from e5]
    split <;> rfl
  | union =>
    simp only
    rw [show unionSizeAlign dm (coreEnv E) (coreDef d).members = _ from e6]
    split
    · rfl
    · simp [coreEnv, coreInfo, coreDef]

omit hd in
theorem define_find {E E' : TypeEnv} {d : CompositeDef} (h : TypeEnv.define dm E d = some E')
    {k : CompositeKind} {tag : String} {ci : CompositeInfo} (hf : E.find? k tag = some ci) :
    E'.find? k tag = some ci := by
  have key : E.find? d.kind d.tag = none ∧ ∃ c, E' = c :: E ∧ c.decl = d := by
    unfold TypeEnv.define at h
    split at h
    · cases h
    rename_i h0
    refine ⟨by simpa using h0, ?_⟩
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h <;> split at h <;> first | cases h; done | (cases h; exact ⟨_, rfl, rfl⟩)
  obtain ⟨h0, c, rfl, hc⟩ := key
  unfold TypeEnv.find? at *
  rw [List.find?_cons]
  split
  · rename_i hk
    rw [hc] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    rw [hk.1, hk.2, hf] at h0
    cases h0
  · exact hf

/-- One definition at start-up, as `startup` has it. -/
def defStep (dm : DataModel) (env : TypeEnv) (d : CompositeDef) : Except Stop TypeEnv :=
  match TypeEnv.define dm env d with
  | some env' => .ok env'
  | none => .error (.stuck s!"invalid composite definition {d.tag}")

/-- The structure or union types, defined in order. -/
theorem fold_core : ∀ (ds : List CompositeDef) (E : TypeEnv), LdIn ld E →
    ds.all (fun d => d.members.all fun m => tyOk ld m.ty) = true →
    (ds.map coreDef).foldlM (init := coreEnv E) (defStep dm) =
    (ds.foldlM (init := E) (defStep dm)).map coreEnv
  | [], _, _, _ => rfl
  | d :: ds, E, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.foldlM_cons, defStep, define_core hd hl d h.1]
    cases hdef : TypeEnv.define dm E d with
    | none => rfl
    | some E' =>
      exact fold_core ds E' (fun hx => by
        obtain ⟨ci, h1, h2⟩ := hl hx
        exact ⟨ci, define_find hdef h1, h2⟩) h.2

omit hd in
theorem forIn_map_congr {α β σ : Type} {m : Type → Type} [Monad m] {f : α → β}
    {b : α → σ → m (ForInStep σ)} {b' : β → σ → m (ForInStep σ)} : ∀ (l : List α) (s : σ),
    (∀ x ∈ l, ∀ s, b' (f x) s = b x s) → forIn (l.map f) s b' = forIn l s b
  | [], _, _ => rfl
  | x :: xs, s, h => by
    simp only [List.map_cons, List.forIn_cons, h x List.mem_cons_self]
    congr 1; funext r
    cases r with
    | done _ => rfl
    | yield s => exact forIn_map_congr xs s fun y hy => h y (List.mem_cons_of_mem _ hy)

def coreGlobal (g : GlobalVar) : GlobalVar := { g with ty := coreTy g.ty }

/-- The composites of a program that defines the structure of `long
double` first, or has no `long double`. -/
theorem fold_all {cs : List CompositeDef}
    (hc : cs.all (fun d => d.members.all fun m => tyOk ld m.ty) = true)
    (h0 : ld = true → ∃ ds, cs = ldDef :: ds) :
    (cs.map coreDef).foldlM (init := ([] : TypeEnv)) (defStep dm) =
    (cs.foldlM (init := ([] : TypeEnv)) (defStep dm)).map coreEnv ∧
    ∀ E, cs.foldlM (init := ([] : TypeEnv)) (defStep dm) = .ok E → LdIn ld E := by
  cases ld with
  | false => exact ⟨fold_core hd cs [] (fun h => by cases h) hc, fun _ _ h => by cases h⟩
  | true =>
    obtain ⟨ds, rfl⟩ := h0 rfl
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have hdef : ∃ ci, TypeEnv.define dm [] ldDef = some [ci] ∧ ci.size = 16 ∧ ci.align = 16 ∧
        ci.decl = ldDef := by
      refine ⟨⟨ldDef, 16, 16, [0, 8]⟩, ?_, rfl, rfl, rfl⟩
      have e : structOffsets dm [] ldDef.members 0 ldDef.align = some ([0, 8], 16, 16) := by
        simp [ldDef, structOffsets, sizeAlign, DataModel.sizeOf, hd.2, alignUp]
      unfold TypeEnv.define
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide)]
      simp only [e, show ldDef.kind = .struct from rfl]
      rfl
    obtain ⟨ci, h1, h2, h3, h4⟩ := hdef
    have hl : LdIn true [ci] := fun _ => ⟨ci, by simp [TypeEnv.find?, h4, ldDef, ldTag], h2, h3⟩
    have h1' : TypeEnv.define dm (coreEnv []) (coreDef ldDef) = some (coreEnv [ci]) := by
      rw [define_core hd (ld := false) (fun h => by cases h) ldDef (by decide), h1]; rfl
    refine ⟨?_, fun E hE => ?_⟩
    · simp only [List.map_cons, List.foldlM_cons, defStep, h1]
      rw [show TypeEnv.define dm [] (coreDef ldDef) = _ from h1']
      exact fold_core hd ds [ci] hl hc.2
    · simp only [List.foldlM_cons, defStep, h1] at hE
      have key : ∀ (ds : List CompositeDef) (E0 : TypeEnv), LdIn true E0 →
          ds.foldlM (init := E0) (defStep dm) = .ok E → LdIn true E := by
        intro ds
        induction ds with
        | nil => intro E0 h0 h; cases h; exact h0
        | cons d ds ih =>
          intro E0 h0 h
          simp only [List.foldlM_cons, defStep, bind, Except.bind] at h
          cases hd' : TypeEnv.define dm E0 d with
          | none => rw [hd'] at h; cases h
          | some E' =>
            rw [hd'] at h
            refine ih E' (fun hx => ?_) h
            obtain ⟨ci, g1, g2⟩ := h0 hx
            exact ⟨ci, define_find hd' g1, g2⟩
      exact key ds [ci] hl hE

theorem startup_core {xlen : Nat} {cs : List CompositeDef} {gs : List GlobalVar} {ns : List Ident}
    {pf : Platform} (hc : cs.all (fun d => d.members.all fun m => tyOk ld m.ty) = true)
    (hg : gs.all (fun g => tyOk ld g.ty) = true) (h0 : ld = true → ∃ ds, cs = ldDef :: ds) :
    startup dm xlen (cs.map coreDef) (gs.map coreGlobal) ns pf =
      (startup dm xlen cs gs ns pf).map (fun r => { r with tenv := coreEnv r.tenv }) ∧
    ∀ r, startup dm xlen cs gs ns pf = .ok r → LdIn ld r.tenv := by
  obtain ⟨f1, f2⟩ := fold_all hd hc h0
  cases hF : cs.foldlM (init := ([] : TypeEnv)) (defStep dm) with
  | error e =>
    rw [hF] at f1
    unfold startup
    erw [f1, hF]
    exact ⟨rfl, fun _ h => by cases h⟩
  | ok E =>
    rw [hF] at f1
    unfold startup
    erw [f1, hF]
    have hl := f2 E hF
    simp only [Except.map, bind, Except.bind, pure, Except.pure]
    split
    · exact ⟨rfl, fun _ h => by cases h⟩
    rw [forIn_map_congr (f := coreGlobal) gs _ (fun g hgm s => by
      have := coreTy_size hd hl g.ty (List.all_eq_true.1 hg g hgm)
      simp only [coreGlobal, this]
      rfl)]
    have hm : ∀ {σ : Type} (b : GlobalVar → σ → Except Stop (ForInStep σ)) (s : σ),
        forIn (gs.map coreGlobal) s b = forIn gs s fun g => b (coreGlobal g) :=
      fun b s => forIn_map_congr gs s fun _ _ _ => rfl
    simp only [hm, coreGlobal]
    generalize (forIn gs _ _ : Except Stop (Mem × List (Ident × Pointer) × List (Ident × AllocId))) = r1
    cases r1 with
    | error _ => exact ⟨rfl, fun _ h => by cases h⟩
    | ok r1 =>
    simp only
    generalize (forIn ns _ _ : Except Stop (Mem × List (Ident × Pointer) × List AllocId)) = r2
    cases r2 with
    | error _ => exact ⟨rfl, fun _ h => by cases h⟩
    | ok r2 =>
    simp only
    generalize (forIn gs r2.1 _ : Except Stop Mem) = r3
    cases r3 with
    | error _ => exact ⟨rfl, fun _ h => by cases h⟩
    | ok r3 =>
    simp only
    refine ⟨?_, fun _ h => ?_⟩
    · split
      · rename_i e he
        erw [show _ = Except.error e from he]
      · rename_i v he
        erw [show _ = Except.ok v from he]
    · split at h
      · cases h
      · cases h; exact hl

end start

/-- What is asked of a program: every type in it may occur (`typesOk`),
and if `long double` may, the structure for it is the first type. -/
def ProgOk (ld : Bool) (p : Program) : Prop :=
  typesOk ld p = true ∧ (ld = true → ∃ ds, p.composites = ldDef :: ds)

/-- What `ldOk` checks. -/
theorem ldOk_progOk {p : Program} {used : List String} (h : ldOk p used = true) : ∃ ld, ProgOk ld p := by
  simp only [ldOk, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · refine ⟨true, typesOk_true p, fun _ => ?_⟩
    simp only [hasLd, beq_iff_eq] at h
    cases hc : p.composites with
    | nil => rw [hc] at h; cases h
    | cons d ds => rw [hc] at h; cases h; exact ⟨ds, rfl⟩
  · exact ⟨false, h.1, fun h => by cases h⟩

/-- **The program with the floating types replaced starts as the program
does**: with the same memory, objects and functions at the same
addresses, or it fails as the program does. -/
theorem startProgram_core {t : Target} {ld : Bool} {p : Program} {pf : Platform}
    (hd : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8) (hp : ProgOk ld p) :
    startProgram t (coreProgram p) pf = (startProgram t p pf).map (fun r => (coreCtx r.1, r.2)) ∧
    ∀ ctx m q, startProgram t p pf = .ok (ctx, m, q) → CoreOk ld ctx := by
  obtain ⟨ht, h0⟩ := hp
  simp only [typesOk, Bool.and_eq_true] at ht
  obtain ⟨⟨hc, hg⟩, hf⟩ := ht
  obtain ⟨g1, g2⟩ := startup_core hd (xlen := t.xlen) (ns := p.funs.map (·.name)) (pf := pf) hc hg h0
  have hn : (coreProgram p).funs.map (·.name) = p.funs.map (·.name) := by
    simp [coreProgram, mapProgram, Function.comp_def]
  unfold startProgram initProgram
  rw [hn, show (coreProgram p).composites = p.composites.map coreDef from rfl,
    show (coreProgram p).globals = p.globals.map coreGlobal from rfl, g1]
  cases hs : startup t.dataModel t.xlen p.composites p.globals (p.funs.map (·.name)) pf with
  | error e => exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | ok r =>
    simp only [Except.map, bind, Except.bind, pure, Except.pure,
      show (coreProgram p).main = p.main from rfl]
    have hz : r.funIds.zip (coreProgram p).funs.reverse =
        (r.funIds.zip p.funs.reverse).map fun x => (x.1, coreFun x.2) := by
      rw [show (coreProgram p).funs = p.funs.map coreFun from rfl, ← List.map_reverse, List.zip_map_right]
      rfl
    rw [hz]
    split
    · refine ⟨rfl, fun ctx m q h => ?_⟩
      cases h
      refine ⟨hd, g2 r hs, fun x hx => ?_⟩
      have := List.all_eq_true.1 hf x.2 (List.mem_reverse.1 (List.of_mem_zip hx).2)
      simpa only [Bool.and_eq_true] using this
    · exact ⟨rfl, fun _ _ _ h => by cases h⟩

/-- **The program with the floating types replaced does what the program
does**: if `main` returns, with some fuel, it returns the same value with
the same memory. -/
theorem runMain_core {t : Target} {ld : Bool} {p : Program} {pf : Platform}
    (hd : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8) (hp : ProgOk ld p) {n : Nat}
    {r : Value × Mem} (h : runMain t p pf n = .ok r) : runMain t (coreProgram p) pf n = .ok r := by
  obtain ⟨g1, g2⟩ := startProgram_core (pf := pf) hd hp
  unfold runMain at h ⊢
  rw [g1]
  cases hs : startProgram t p pf with
  | error e => rw [hs] at h; cases h
  | ok x =>
    obtain ⟨ctx, m, q⟩ := x
    rw [hs] at h
    exact (coreAt (g2 ctx m q hs) n).call mainType (.ptr q) [] m r h

end safecc.Front.Fp
