-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabLStmt
import safecc.Front.Sem.LStmtRet
import safecc.Front.Sem.Fun

/-!
# The elaborator proved on functions

The calls of a program mean what the core program computes. Each
function `g` of the program `P` is a core function at the pointer
`ptr g`; if a call of each core function computes what a call of its
function returns with the calls in the body meaning `call'`
(`LCall`), then every meaning of the calls at any depth (`Justified`)
is computed by the core calls (`justified_callOk`), by induction on the
depth: the meanings at depth `d + 1` return only what the bodies return
with the calls in them meaning what a meaning at depth `d` says.

A core function whose body agrees with the body of a function of the
program computes each call of it that returns (`lcall_core`), for
parameters and return types of scalar, structure or union types, whose
values are copied (§6.5.2.2p4, §6.8.6.4p3): the core takes the frame of the call
as `LCall` does, allocates the parameters as `lalloc` does and stores
the arguments in them as `lstores` does (§6.9.1p9, p10, §6.5.2.2p4),
runs the body, and gives back the frame and ends the lifetimes of the
parameters (§6.2.4p2); the value is the value of the `return`
statement, converted to the return type (§6.8.6.4p3, §6.5.2.2p5).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp

variable {dm : DataModel} {ctx : Ctx Stmt}

/-- The types of the parameters of `f`. -/
def LFun.tys (f : LFun) : List CType := f.params.map (·.2)

/-- The core function at `ptr g` computes each call of the function `g`
of `P` as `call g` says (`CallOk`). -/
def CallsOk (dm : DataModel) (ctx : Ctx Stmt) (P : LProg) (ptr : String → Pointer)
    (call : String → List SV → Mem → Except Err (Option SV × Mem)) : Prop :=
  ∀ g f, P.funs g = some f →
    CallOk dm ctx (Elab.coreFunType f.ret f.tys false) (ptr g) f.ret f.tys (call g)

/-- The core function at `ptr g` computes each call of the function `g`
of `P` that returns, with the calls in its body meaning what `call'`
says (`LCall`): the same memory, and the same value where the call
has one. -/
def BodiesOk (dm : DataModel) (ctx : Ctx Stmt) (P : LProg) (ptr : String → Pointer)
    (call' : String → List SV → Mem → Except Err (Option SV × Mem)) : Prop :=
  ∀ g f, P.funs g = some f → ∀ m, Small dm ctx m → ∀ vs, FitsAll dm f.tys vs →
    ∀ ov m', LCall dm P call' g f vs m ov m' →
      Small dm ctx m' ∧ ∃ w N, (∀ T, callable (Elab.coreFunType f.ret f.tys false) T = true → ∀ n, N ≤ n → callFun ctx n T
          (.ptr (ptr g)) (List.zipWith toVal f.tys vs) m = .ok (w, m')) ∧
        ∀ v, ov = some v → Fits dm f.ret v ∧ w = toVal f.ret v

/-- The meanings of the calls of a program at every depth are computed
by the core calls, if the core function of each function computes what
its body returns whenever the calls in the body are computed by the
core calls (§6.5.2.2p5, p11). -/
theorem justified_callOk {P : LProg} {ptr : String → Pointer}
    (H : ∀ call', CallsOk dm ctx P ptr call' → BodiesOk dm ctx P ptr call') :
    ∀ d call, Justified dm P d call → CallsOk dm ctx P ptr call
  | 0, call, hJ => fun g _ _ _ _ _ _ v m' hc => absurd hc (hJ g _ _ (v, m'))
  | d + 1, call, hJ => by
    obtain ⟨call', hJ', hcall⟩ := hJ
    have hB := H call' (justified_callOk H d call' hJ')
    intro g f hf m hm vs hvs v m' hc
    obtain ⟨f', hf', hl⟩ := hcall g vs m v m' hc
    rw [hf] at hf'
    cases hf'
    obtain ⟨hm', w, N, hN, hw⟩ := hB g f hf m hm vs hvs v m' hl
    exact ⟨hm', w, N, hN, hw⟩

/-- The parameters do not change the return type (§6.8.6.4p3). -/
theorem LFun.env_ret (f : LFun) (sigs : String → Option (CType × List CType))
    (call : String → List SV → Mem → Except Err (Option SV × Mem))
    (ps : List Pointer) (st : FpStore) (pf : Platform) : (f.env sigs call ps st pf).ret = f.ret := by
  unfold LFun.env
  generalize f.params.zip ps = l
  suffices h : ∀ σ : PEnv, (l.foldl (fun σ (xt, p) => σ.bind xt.1 (.obj xt.2 { const := f.consts.contains xt.1 } p)) σ).ret = σ.ret from
    h _
  induction l with
  | nil => intro; rfl
  | cons a l ih => intro σ; rw [List.foldl_cons, ih]; rfl

/-- Taking or giving back a frame changes no allocation (§5.2.4.1). -/
theorem Small.frames {m : Mem} (hm : Small dm ctx m) (n : Nat) :
    Small dm ctx { m with frames := n } := hm

/-- A store of the fragment keeps the memory small (§6.2.6.1p2). -/
theorem Small.ofPstore {σ : PEnv} {m m' : Mem} {t : CType} {p : Pointer} {v : SV}
    (hm : Small dm ctx m) (h : pstore dm σ m t p v = .ok m') : Small dm ctx m' := by
  unfold pstore at h
  split at h
  · unfold writeSV at h
    split at h <;> exact hm.store h
  · exact hm.store h
  · exact hm.store h
  · split at h
    · split at h
      · exact hm.store h
      · cases h
    · cases h; exact hm
  · cases h; exact hm

/-- The stores of the arguments in the parameters keep the memory small
(§6.9.1p10). -/
theorem Small.lstores {σ : PEnv} : ∀ {ts : List CType} {ps : List Pointer} {vs : List SV} {m m' : Mem},
    Small dm ctx m → lstores dm σ ts ps vs m = .ok m' → Small dm ctx m'
  | t :: ts, p :: ps, v :: vs, m, m', hm, h => by
    obtain ⟨m1, h1, h2⟩ := mbind_ok.1 h
    exact (hm.ofPstore h1).lstores h2
  | [], _, _, _, _, hm, h | _ :: _, [], _, _, _, hm, h | _ :: _, _ :: _, [], _, _, hm, h => by
    cases h; exact hm

/-- The core stores a value of a scalar type as `pstore` does
(§6.2.6.1p2, §6.3.1.3), and a value of a structure or union type, the
bytes of its object, of a type complete in `σ` (§6.2.6.1p4). -/
theorem storeVal_pstore (hs : PSane dm) (hc : ctx.dm = dm) {σ : PEnv} {m m' : Mem} {t : CType} {p : Pointer} {v : SV}
    (hte : TExt σ.tags ctx.tenv) (ht : valTy t = true) (hf : Fits dm t v)
    (hsz : (sizeAlign dm σ.tags t).isSome = true) (h : pstore dm σ m t p v = .ok m') :
    storeVal ctx t p (toVal t v) m = .ok ((), m') := by
  cases t with
  | int k =>
    exact storeVal_sv hc hf h
  | pointer q t =>
    simp only [pstore] at h
    ev_simp [storeVal, toVal, Interp.sizeAlignOf, sizeAlign, hc, h, set, StateT.set, MonadStateOf.set]
  | composite k tag =>
    cases v with
    | int _ | byte _ _ | ptr _ | flt _ _ => cases hf
    | agg bs =>
    rcases hsa : sizeAlign dm σ.tags (.composite k tag) with _ | ⟨n, a⟩
    · rw [hsa] at hsz; cases hsz
    have hsa' : sizeAlign ctx.dm ctx.tenv (.composite k tag) = some (n, a) := by
      rw [hc]; exact sizeAlign_ext hte _ hsa
    simp only [pstore, hsa] at h
    split at h
    · rename_i hlen
      ev_simp [storeVal, toVal, Interp.sizeAlignOf, hsa', hlen, h, set, StateT.set, MonadStateOf.set]
    · cases h
  | float k =>
    obtain ⟨b, rfl, hb⟩ := hf.flt
    exact storeVal_flt hs hc ht hb h
  | _ => simp [valTy] at ht

/-- The core accepts a value of a return type of the fragment, converted
to it (§6.8.6.4p3): a scalar, or the bytes of a structure or union. -/
theorem retCheck_retConv {t : CType} (ht : valTy t = true) (v : SV) (m : Mem) :
    retCheck t (toVal t (retConv dm t v)) m = .ok ((), m) := by
  cases t <;> simp [valTy] at ht
  · rename_i k
    rw [retConv_int]
    split
    · rename_i hc
      cases v <;> simp only [SV.conv, toVal, retCheck, hc, and_self, ↓reduceIte] <;> rfl
    · simp only [toVal, retCheck, ↓reduceIte]; rfl
  · rename_i k
    cases k <;> first | rfl | cases ht
  · simp [retCheck, retConv, toVal, pure, StateT.pure, Except.pure]
  · cases v <;> simp [retCheck, retConv, toVal, pure, StateT.pure, Except.pure]


/-- The stores of the arguments in the parameters of a call, as the core
interpreter makes them, are the stores `lstores` makes. -/
theorem forIn_stores (hs : PSane dm) (hc : ctx.dm = dm) {σ : PEnv} (env : C.Env) :
    ∀ (D : List (Ident × CType)) (ps : List Pointer) (vs : List SV) (m1 m2 : Mem),
    TExt σ.tags ctx.tenv → Pend env D ps →
    (∀ t ∈ D.map (·.2), valTy t = true ∧ (sizeAlign dm σ.tags t).isSome = true) →
    FitsAll dm (D.map (·.2)) vs →
    lstores dm σ (D.map (·.2)) ps vs m1 = .ok m2 →
    forIn (D.zip (List.zipWith toVal (D.map (·.2)) vs)) PUnit.unit (fun x _ =>
      match x with
      | ((x, t), v) =>
        match List.lookup x env with
        | some p => do
          storeVal ctx t p v
          pure (ForInStep.yield PUnit.unit)
        | none => do
          stuck "parameter"
          pure (ForInStep.yield PUnit.unit) : _ → _ → Act _) m1 = .ok (PUnit.unit, m2)
  | [], _, _, m1, m2, _, _, _, _, h => by cases h; rfl
  | (x, t) :: D, p :: ps, v :: vs, m1, m2, hte, hp, ht, hl, h => by
    obtain ⟨m3, h1, h2⟩ := mbind_ok.1 h
    have e : storeVal ctx t p (toVal t v) m1 = .ok ((), m3) :=
      storeVal_pstore hs hc hte (ht _ (List.mem_cons_self ..)).1 hl.1 (ht _ (List.mem_cons_self ..)).2 h1
    have ih := forIn_stores hs hc env D ps vs m3 m2 hte hp.2 (fun t h => ht t (List.mem_cons_of_mem _ h))
      hl.2 h2
    simp only [List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons, List.forIn_cons]
    simp only [bind, StateT.bind, Except.bind, pure] at ih ⊢
    simp only [hp.1, StateT.bind, e, StateT.pure]
    exact ih
  | _ :: _, [], _, _, _, _, hp, _, _, _ => hp.elim
  | _ :: _, _ :: _, [], _, _, _, _, _, hl, _ => hl.elim

/-- The core finds the function at its pointer (§6.5.2.2p1) and takes
the frame of the call, when it fits (§5.2.4.1). -/
theorem lookupFun_ok {core : Ident} {p : Pointer} {id : AllocId} {fd : FunDef} {m : Mem}
    (hm : FunsAt ctx m) (hfp : ctx.funPtrs.lookup core = some p) (hpid : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd)
    (hroom : m.frames + ctx.platform.frame fd.name ≤ ctx.platform.frameRoom) :
    lookupFun ctx p m = .ok (fd, { m with frames := m.frames + ctx.platform.frame fd.name }) := by
  obtain ⟨id', a, hp', ha, hb⟩ := hm.1 _ _ hfp
  rw [hpid] at hp'
  cases hp'
  have hr : ¬ ctx.platform.frameRoom < m.frames + ctx.platform.frame fd.name := by omega
  ev_simp [lookupFun, hpid, hf, ha, hb, pushFrame, hr, set, StateT.set, MonadStateOf.set]


/-- Values of the types `ts` are as many as the types. -/
theorem FitsAll.length : ∀ {ts : List CType} {vs : List SV}, FitsAll dm ts vs → vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.length]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- A value converted to a return type of the fragment is a value of it
(§6.8.6.4p3). -/
theorem fits_retConv_val (hs : Sane dm) {rt : CType} (h : valTy rt = true) (w : SV) :
    Fits dm rt (retConv dm rt w) := by
  cases rt <;> simp [valTy] at h
  · rw [retConv_int]
    split
    · rename_i hc
      cases w <;> first
        | exact dm.convert_inRange _ _ (hs.width _)
        | exact ⟨hc, dm.convert_inRange _ _ (hs.width _)⟩
    · exact dm.convert_inRange _ _ (hs.width _)
  · exact ⟨rfl, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  · trivial
  · cases w <;> trivial

/-- The core statement `cs` gives each `return` that ends an execution of
`st` from its beginning, from a small memory (§6.8.6.4): what a call
needs of the body of a function (`lcall_coreR`). -/
def AgreeRet (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (st : Ast.Stmt) : Prop :=
  ∀ m v m', Small dm ctx m → LRun dm σ m st none (.jump (.ret v) m') →
    Small dm ctx m' ∧ ∃ f, execStmt ctx env f cs none m = lcoreOut (.jump (.ret v) m')

theorem AgreeL.ret {k : IntKind} {σ : PEnv} {env : C.Env} {cs : Stmt} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) : AgreeRet dm σ ctx env cs st :=
  fun _ _ _ hm hr => h.fwdN hm hr rfl

/-- A statement after one that returns is not reached (§6.8.6.4p2): the
core `cs; s2` returns as `cs` does. -/
theorem AgreeRet.seq {σ : PEnv} {env : C.Env} {cs : Stmt} {st : Ast.Stmt}
    (h : AgreeRet dm σ ctx env cs st) (s2 : Stmt) : AgreeRet dm σ ctx env (.seq cs s2) st := by
  intro m v m' hm hr
  obtain ⟨hm', f, hf⟩ := h m v m' hm hr
  refine ⟨hm', f + 1, ?_⟩
  have e : ∃ o, lcoreOut (.jump (.ret v) m') = .ok (.ret o, m') := by
    rcases v with _ | ⟨t, w⟩ <;> exact ⟨_, rfl⟩
  obtain ⟨o, ho⟩ := e
  rw [ho] at hf ⊢
  rw [execStmt]
  simp only [bind, StateT.bind, Except.bind, hf, pure, StateT.pure, Except.pure]

/-- The core statement `cs` completes at each completion of `st` from its
beginning, from a small memory (§6.9.1p12): what a call of a function
other than `main` that reaches its `}` needs of its body
(`lcall_coreR`). -/
def AgreeNorm (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (cs : Stmt)
    (st : Ast.Stmt) : Prop :=
  ∀ m m', Small dm ctx m → LRun dm σ m st none (.ok .normal m') →
    Small dm ctx m' ∧ ∃ f, execStmt ctx env f cs none m = .ok (.normal, m')

theorem AgreeL.agreeNorm {k : IntKind} {σ : PEnv} {env : C.Env} {cs : Stmt} {st : Ast.Stmt}
    (h : AgreeL dm σ k ctx env cs st) : AgreeNorm dm σ ctx env cs st :=
  fun _ _ hm hr => h.fwdN hm hr rfl

/-- The core statement `cs`, the body of the core function `name`, gives
the value 0 of the call at each completion of `st` from its beginning,
from a small memory (§6.9.1p12, §5.1.2.2.3p1): it completes too, as the
body of the core's `main`, which then returns 0 (`leaveFun`), or it
returns 0. What a call of `main` that reaches its `}` needs of its body
(`lcall_coreR`). -/
def AgreeEnd (dm : DataModel) (σ : PEnv) (ctx : Ctx Stmt) (env : C.Env) (name : Ident)
    (cs : Stmt) (st : Ast.Stmt) : Prop :=
  ∀ m m', Small dm ctx m → LRun dm σ m st none (.ok .normal m') →
    Small dm ctx m' ∧ ∃ f o, execStmt ctx env f cs none m = .ok (o, m') ∧
      (o = .normal ∧ name = ctx.mainName ∨ o = .ret (some (.int .int 0)))

/-- The body of the core's `main` completes as the body of the function
does (§5.1.2.2.3p1). -/
theorem AgreeL.agreeEnd {k : IntKind} {σ : PEnv} {env : C.Env} {cs : Stmt} {st : Ast.Stmt}
    {name : Ident} (h : AgreeL dm σ k ctx env cs st) (hn : name = ctx.mainName) :
    AgreeEnd dm σ ctx env name cs st := fun _ _ hm hr => by
  obtain ⟨hs, f, hf⟩ := h.fwdN hm hr rfl
  exact ⟨hs, f, .normal, hf, .inl ⟨rfl, hn⟩⟩

/-- A body followed by `return 0;` returns 0 where the body completes
(§6.8.6.4p3, §5.1.2.2.3p1). -/
theorem AgreeL.agreeEnd_ret0 {k : IntKind} {σ : PEnv} {env : C.Env} {cs : Stmt} {st : Ast.Stmt}
    {name : Ident} (h : AgreeL dm σ k ctx env cs st) (h0 : ctx.dm.inRange .int 0) :
    AgreeEnd dm σ ctx env name (.seq cs (Stmt.return (some (.intConst .int 0)))) st :=
  fun m m' hm hr => by
  obtain ⟨hs, f, hf⟩ := h.fwdN hm hr rfl
  refine ⟨hs, f + 3, _, ?_, .inr rfl⟩
  have e : execStmt ctx env (f + 2) cs none m = .ok (.normal, m') := by
    rw [execStmt_mono _ _ _ (by omega : f ≤ f + 2) m (by rw [hf]; simp [lcoreOut]), hf]
    rfl
  have e2 : execStmt ctx env (f + 2) (Stmt.return (some (.intConst .int 0))) none m' =
      .ok (.ret (some (.int .int 0)), m') := by
    rw [execStmt]
    have : evalRv ctx env (f + 1) (.intConst .int 0) m' = .ok (.int .int 0, m') := by
      rw [evalRv]; ev_simp [Interp.constVal, h0]
    ev_simp [this]
  rw [execStmt]
  ev_simp [e, e2]

/-- A core function is entered as `LCall` enters the function `f`: the frame is taken, the parameters are allocated as `lalloc` does and get the
values of the arguments as `lstores` gives them (§6.9.1p9, p10, §6.5.2.2p4). -/
theorem lenter_core (hs : PSane dm) (hc : ctx.dm = dm) {f : LFun} {fd : FunDef} {core : Ident} {p : Pointer} {id : AllocId}
    (hct : TExt f.σ.tags ctx.tenv) (hpos : ∀ ci ∈ f.σ.tags, 0 < ci.size)
    (hfp : ctx.funPtrs.lookup core = some p) (hpid : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd)
    (hframe : ctx.platform.frame fd.name = f.frame) (hret : fd.ret = f.ret)
    (hpt : fd.params.map (·.2) = f.tys) (hnd : (fd.params.map (·.1)).Nodup)
    (hty : ∀ t ∈ f.tys, valTy t = true ∧ objTy f.σ.tags t = true)
    (hsz : ∀ t ∈ f.tys, (szOf dm f.σ.tags t : Int) ≤ dm.maxValue (pdKind dm))
    (h8 : f.params.length ≤ 8) {m : Mem} (hm : Small dm ctx m) {vs : List SV} (hvs : FitsAll dm f.tys vs)
    (hroomL : m.frames + f.frame ≤ ctx.platform.frameRoom) {m1 m2 : Mem} {ps : List Pointer}
    (hal : lalloc dm f.σ.tags { m with frames := m.frames + f.frame } f.tys = some (m1, ps))
    (hst : lstores dm f.σ f.tys ps vs m1 = .ok m2) :
    Small dm ctx m2 ∧ ps.length = f.params.length ∧ ∃ ids, (∀ m, ids.foldl Mem.kill m = lkillM ps m) ∧
      ∀ T, callable (Elab.coreFunType f.ret f.tys false) T = true → enterFun ctx T (.ptr p) (List.zipWith toVal f.tys vs) m =
        .ok ((fd, benv fd.params ps [], ids), m2) := by
  -- the parameters: allocated as `lalloc` does, then the arguments stored
  have hsz' : ∀ t ∈ f.tys, ∀ sz a, sizeAlign dm f.σ.tags t = some (sz, a) →
      0 < sz ∧ (sz : Int) ≤ dm.maxValue (pdKind dm) := by
    intro t ht sz a h
    obtain ⟨a', h', hp⟩ := objTy_size hs _ hpos t (hty t ht).2
    rw [h] at h'
    cases h'
    exact ⟨hp, hsz t ht⟩
  have hm2 := (Small.ofLalloc _ (hm.frames _) hsz' hal).lstores hst
  have hal' : lalloc dm f.σ.tags { m with frames := m.frames + f.frame } (fd.params.map (·.2)) =
      some (m1, ps) := by rw [hpt]; exact hal
  obtain ⟨ids, h1, hk, hl⟩ := allocFold_some hc hct fd.params [] [] _ m1 ps hal'
  have hlf : fd.params.length = f.params.length := by
    rw [← List.length_map (f := (·.2)), hpt]; simp [LFun.tys]
  refine ⟨hm2, hl.trans hlf, ids, hk, fun T hcl => ?_⟩
  have hlook := lookupFun_ok hm.2.1 hfp hpid hf (by rw [hframe]; exact hroomL)
  rw [hframe] at hlook
  have hvl := hvs.length
  have hty' : fd.type = Elab.coreFunType f.ret f.tys false := by
    have h8' : f.tys.length ≤ 8 := by simpa [LFun.tys] using h8
    simp [Fun.type, Elab.coreFunType, Elab.regParams, Elab.hasBlock, hret, hpt, h8']
  have hstores := forIn_stores hs hc (benv fd.params ps []) fd.params ps vs m1 m2 hct
    (benv_new _ _ _ hnd hl) (by
      rw [hpt]
      refine fun t ht => ⟨(hty t ht).1, ?_⟩
      obtain ⟨a', h', -⟩ := objTy_size hs _ hpos t (hty t ht).2
      rw [h']; rfl)
    (by rw [hpt]; exact hvs) (by rw [hpt]; exact hst)
  rw [hpt] at hstores
  have hlen : fd.params.length = (List.zipWith toVal f.tys vs).length := by
    simp [hlf, hvl, LFun.tys]
  ev_simp [enterFun, bindParams, asPtr, hlook, hty', hcl, hlen, allocObjects_eq, h1]
  erw [hstores]

/-- A core function whose body agrees with the body of the function `f`,
of the name `g`, on the `return`s that end it (`AgreeRet`) and on its
completions, as the body of `main` (`AgreeEnd`) or of another function
(`AgreeNorm`), computes each call of `f` that returns (`LCall`), for
parameters of scalar, structure or union types and such a return type or
`void`; as `lcall_core`. -/
theorem lcall_coreR (hs : PSane dm) (hc : ctx.dm = dm) {P : LProg}
    {call' : String → List SV → Mem → Except Err (Option SV × Mem)} {g : String} {f : LFun} {fd : FunDef}
    {core : Ident} {p : Pointer} {id : AllocId}
    (hct : TExt f.σ.tags ctx.tenv) (hpos : ∀ ci ∈ f.σ.tags, 0 < ci.size)
    (hfp : ctx.funPtrs.lookup core = some p) (hpid : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd)
    (hframe : ctx.platform.frame fd.name = f.frame) (hroom : ctx.platform.frameRoom = P.room)
    (hret : fd.ret = f.ret) (hrt : valTy f.ret = true ∨ f.ret = .void)
    (hpt : fd.params.map (·.2) = f.tys) (hnd : (fd.params.map (·.1)).Nodup)
    (hty : ∀ t ∈ f.tys, valTy t = true ∧ objTy f.σ.tags t = true)
    (hsz : ∀ t ∈ f.tys, (szOf dm f.σ.tags t : Int) ≤ dm.maxValue (pdKind dm))
    (h8 : f.params.length ≤ 8)
    (hbody : ∀ ps : List Pointer, ps.length = f.params.length →
      AgreeRet dm (f.env P.sigs call' ps P.fst P.pf) ctx (benv fd.params ps []) fd.body (.compound f.body))
    (hend : g = "main" → ∀ ps : List Pointer, ps.length = f.params.length →
      AgreeEnd dm (f.env P.sigs call' ps P.fst P.pf) ctx (benv fd.params ps []) fd.name fd.body (.compound f.body))
    (hnorm : g ≠ "main" → ∀ ps : List Pointer, ps.length = f.params.length →
      AgreeNorm dm (f.env P.sigs call' ps P.fst P.pf) ctx (benv fd.params ps []) fd.body (.compound f.body)) :
    ∀ m, Small dm ctx m → ∀ vs, FitsAll dm f.tys vs → ∀ ov m', LCall dm P call' g f vs m ov m' →
      Small dm ctx m' ∧ ∃ w N, (∀ T, callable (Elab.coreFunType f.ret f.tys false) T = true → ∀ n, N ≤ n → callFun ctx n T
          (.ptr p) (List.zipWith toVal f.tys vs) m = .ok (w, m')) ∧
        ∀ v, ov = some v → Fits dm f.ret v ∧ w = toVal f.ret v := by
  intro m hm vs hvs ov m' ⟨hroomL, m1, ps, m2, m3, hal, hst, hrun, hm'⟩
  subst hm'
  obtain ⟨hm2, hl, ids, hkm, hent⟩ := lenter_core hs hc hct hpos hfp hpid hf hframe hret hpt hnd hty hsz h8 hm hvs
    (by rw [hroom]; exact hroomL) hal hst
  -- the body ends, by a `return` or at its `}`, and the core leaves the
  -- function with the value of the call
  obtain ⟨hr, fu, o, w, hg, hleave, hv⟩ : Small dm ctx m3 ∧ ∃ fu o w,
      execStmt ctx (benv fd.params ps []) fu fd.body none m2 = .ok (o, m3) ∧
      leaveFun ctx fd ids o m3 = .ok (w, lkillM ps { m3 with frames := m3.frames - f.frame }) ∧
      ∀ v, ov = some v → Fits dm f.ret v ∧ w = toVal f.ret v := by
    rcases hrun with ⟨v, rfl, hnv, hrun⟩ | ⟨rfl, hvd, hrun⟩ | ⟨hov, hrun⟩
    · have hrt' : valTy f.ret = true := hrt.resolve_right hnv
      obtain ⟨hr, fu, hg⟩ := hbody ps hl m2 _ m3 hm2 hrun
      have hrc := hrun.retConvd
      rw [LFun.env_ret] at hrc
      obtain ⟨-, w, rfl⟩ := hrc
      simp only [lcoreOut] at hg
      refine ⟨hr, fu, _, toVal f.ret (retConv dm f.ret w), hg, ?_, fun v' hv' => ?_⟩
      · have := retCheck_retConv (dm := dm) hrt' w
        ev_simp [leaveFun, popFrame, killAll, hframe, hret, hkm, this, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet]
      · cases hv'
        exact ⟨fits_retConv_val hs.sane hrt' w, rfl⟩
    · obtain ⟨hr, fu, hg⟩ := hbody ps hl m2 _ m3 hm2 hrun
      simp only [lcoreOut] at hg
      refine ⟨hr, fu, _, .void, hg, ?_, fun v' hv' => by cases hv'⟩
      ev_simp [leaveFun, popFrame, killAll, hframe, hret, hvd, hkm, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet]
    · by_cases hgm : g = "main"
      · simp only [hgm, ↓reduceIte] at hov
        obtain ⟨hfr, rfl⟩ := hov
        obtain ⟨hr, fu, o, hg, ho⟩ := hend hgm ps hl m2 m3 hm2 hrun
        refine ⟨hr, fu, o, .int .int 0, hg, ?_, fun v' hv' => ?_⟩
        · rcases ho with ⟨rfl, hn⟩ | rfl
          · have hfm : ctx.platform.frame ctx.mainName = f.frame := hn ▸ hframe
            ev_simp [leaveFun, popFrame, killAll, hfm, hret, hfr, hkm, hn,
              modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
          · ev_simp [leaveFun, popFrame, killAll, hframe, hret, hfr, hkm, retCheck,
              modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
        · cases hv'
          rw [hfr]
          exact ⟨inRange_zero hs.sane _, rfl⟩
      · simp only [hgm, ↓reduceIte] at hov
        subst hov
        obtain ⟨hr, fu, hg⟩ := hnorm hgm ps hl m2 m3 hm2 hrun
        refine ⟨hr, fu, .normal, if fd.ret == .void then .void
          else if fd.name == ctx.mainName then .int .int 0 else .missing, hg, ?_,
          fun v' hv' => by cases hv'⟩
        ev_simp [leaveFun, popFrame, killAll, hframe, hkm, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet]
        split
        · rfl
        · split <;> rfl
  refine ⟨(Small.frames hr _).killAll ps, w, fu + 1, fun T hT n hn => ?_, hv⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- the body
  have hexec : execStmt ctx (benv fd.params ps []) n fd.body none m2 = .ok (o, m3) := by
    rw [execStmt_mono _ _ _ (by omega : fu ≤ n) m2 (by rw [hg]; simp), hg]
  rw [callFun]
  ev_simp [hent T hT, hexec, hleave]

/-- A core function whose body agrees with the body of the function `f`
computes each call of `f` that returns (`LCall`), for parameters of
scalar, structure or union types and such a return type or `void`
(§6.9.1p9, p10, §6.5.2.2p4, p5,
§6.8.6.4p3): the memory after it is small, the core call gives the
memory with enough fuel, and the value, if the call has one, which is
one of the return type. The size of each
parameter fits in `ptrdiff_t` (`hsz`), as the size of an object a
declaration of the fragment declares does (`ldeclOk`). A call of `main`
that reaches its `}` returns 0 (§5.1.2.2.3p1), as the core's `main`
does (`hmn`). -/
theorem lcall_core (hs : PSane dm) (hc : ctx.dm = dm) {P : LProg}
    {call' : String → List SV → Mem → Except Err (Option SV × Mem)} {g : String} {f : LFun} {fd : FunDef}
    {core : Ident} {p : Pointer} {id : AllocId} {k : IntKind}
    (hct : TExt f.σ.tags ctx.tenv) (hpos : ∀ ci ∈ f.σ.tags, 0 < ci.size)
    (hfp : ctx.funPtrs.lookup core = some p) (hpid : p.prov = .alloc id)
    (hf : ctx.funcs.lookup id = some fd)
    (hframe : ctx.platform.frame fd.name = f.frame) (hroom : ctx.platform.frameRoom = P.room)
    (hret : fd.ret = f.ret) (hrt : valTy f.ret = true ∨ f.ret = .void)
    (hpt : fd.params.map (·.2) = f.tys) (hnd : (fd.params.map (·.1)).Nodup)
    (hty : ∀ t ∈ f.tys, valTy t = true ∧ objTy f.σ.tags t = true)
    (hsz : ∀ t ∈ f.tys, (szOf dm f.σ.tags t : Int) ≤ dm.maxValue (pdKind dm))
    (h8 : f.params.length ≤ 8) (hmn : g = "main" → fd.name = ctx.mainName)
    (hbody : ∀ ps : List Pointer, ps.length = f.params.length →
      AgreeL dm (f.env P.sigs call' ps P.fst P.pf) k ctx (benv fd.params ps []) fd.body (.compound f.body)) :
    ∀ m, Small dm ctx m → ∀ vs, FitsAll dm f.tys vs → ∀ ov m', LCall dm P call' g f vs m ov m' →
      Small dm ctx m' ∧ ∃ w N, (∀ T, callable (Elab.coreFunType f.ret f.tys false) T = true → ∀ n, N ≤ n → callFun ctx n T
          (.ptr p) (List.zipWith toVal f.tys vs) m = .ok (w, m')) ∧
        ∀ v, ov = some v → Fits dm f.ret v ∧ w = toVal f.ret v :=
  lcall_coreR hs hc hct hpos hfp hpid hf hframe hroom hret hrt hpt hnd hty hsz h8
    (fun ps hl => (hbody ps hl).ret) (fun hg ps hl => (hbody ps hl).agreeEnd (hmn hg))
    fun _ ps hl => (hbody ps hl).agreeNorm

end safecc.Front.Sem
