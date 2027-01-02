-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabProg
import safecc.Front.Sem.ElabStatic
import safecc.Front.Sem.ElabUnit
import safecc.Front.Sem.LSplit

/-!
# The elaborator proved on programs with objects of static storage duration

What a translation unit of the fragment with objects of static storage
duration returns from `main`, the core program the elaborator gives
returns (`elabUnit_runStatic`). The start-up of the core program
allocates each object zero-filled (`startProgram_globals`, §6.7.9p10),
in the memory the program starts with, which is defined from the
translation unit and the platform (`InitMem`, `allocGs_objs`) and in
which each object is at its pointer (`ZeroObjs`); the
start-up's stores of the constant initializers make the memory that the
initializations of the surface semantics make (`linitObjs`,
`staticInit_stores`); start-up then places the `const` objects in
read-only storage, as the surface semantics does (`markRO_lprotect`,
§6.7.3p6); and from there the core call of `main` computes what `main`
returns (`prog_main`).

A `main` with parameters, `int main(int argc, char **argv)`
(§5.1.2.2.1p1), is called by the entry point the elaborator adds
(`startFun`) with 0 and a pointer to an object of its own, an array of
one `char *`, zero-filled, so a null pointer (`argvG`, §5.1.2.2.1p2,
§6.7.9p10); the surface semantics calls it so too (`LProg.Returns`,
`argvObj`), and the core call of the entry point computes what `main`
returns (`start_call`). Both programs with objects and programs of
functions only are proved (`elabUnit_runStatic`, `elabUnit_run`), for
the executions in which `main` returns.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel}

/-! ## The initializations do not depend on the return type -/

section
variable (σ : PEnv) (r : CType)

theorem qconv_ret : qconv dm { σ with ret := r } = qconv dm σ := rfl
theorem qconvN_ret : qconvN dm { σ with ret := r } = qconvN dm σ := rfl
theorem padd_ret : padd dm { σ with ret := r } = padd dm σ := rfl
theorem pdiff_ret : pdiff dm { σ with ret := r } = pdiff dm σ := rfl
theorem pstore_ret : pstore dm { σ with ret := r } = pstore dm σ := rfl
theorem lconv_ret : lconv dm { σ with ret := r } = lconv dm σ := rfl
theorem qstore_ret : qstore dm { σ with ret := r } = qstore dm σ := rfl
theorem qvupd_ret : qvupd dm { σ with ret := r } = qvupd dm σ := rfl

theorem qvupdBy_ret : qvupdBy dm { σ with ret := r } = qvupdBy dm σ := rfl
theorem qupd_ret : qupd dm { σ with ret := r } = qupd dm σ := rfl
theorem lstore_ret : lstore dm { σ with ret := r } = lstore dm σ := rfl
theorem lat_ret : lat dm { σ with ret := r } = lat dm σ := rfl
theorem offCast_ret : offCast dm { σ with ret := r } = offCast dm σ := by
  funext tn e
  simp only [offCast, offAddr_congr (dm := dm) (σ := { σ with ret := r }) (τ := σ) (.of_ids rfl) rfl rfl
    (member_ret σ r) rfl]
  rfl
theorem castRun_ret : castRun dm { σ with ret := r } = castRun dm σ := rfl
theorem lstoreF_ret : lstoreF dm { σ with ret := r } = lstoreF dm σ := rfl
theorem slotRun_ret : slotRun dm { σ with ret := r } = slotRun dm σ := rfl
theorem vaStartRun_ret : vaStartRun dm { σ with ret := r } = vaStartRun dm σ := rfl
theorem callRun_ret : callRun { σ with ret := r } = callRun σ := rfl
theorem ptrConvRun_ret : ptrConvRun dm { σ with ret := r } = ptrConvRun dm σ := rfl
theorem ptrConvRun_at_ret (e : Ast.Expr) : ptrConvRun dm (PEnv.fpAt dm { σ with ret := r } e) =
    ptrConvRun dm (PEnv.fpAt dm σ e) := rfl
theorem castRun_at_ret (e : Ast.Expr) : castRun dm (PEnv.fpAt dm { σ with ret := r } e) =
    castRun dm (PEnv.fpAt dm σ e) := rfl
theorem fpAt_ret (e : Ast.Expr) : (PEnv.fpAt dm { σ with ret := r } e).fst = (PEnv.fpAt dm σ e).fst := rfl
theorem ldAsg_ret : ldAsg dm { σ with ret := r } = ldAsg dm σ := rfl
theorem widePtr_ret : widePtr { σ with ret := r } = widePtr σ := rfl
theorem fpAsgBy_ret : fpAsgBy dm { σ with ret := r } = fpAsgBy dm σ := rfl
theorem fpPostBy_ret : fpPostBy dm { σ with ret := r } = fpPostBy dm σ := rfl
theorem bfRhs_ret : bfRhs dm { σ with ret := r } = bfRhs dm σ := rfl
theorem qbfUpdF_ret : qbfUpdF dm { σ with ret := r } = qbfUpdF dm σ := rfl
theorem stashPtr_ret : stashPtr { σ with ret := r } = stashPtr σ := rfl
theorem placePtr_ret : placePtr { σ with ret := r } = placePtr σ := rfl
theorem lleafRun_ret : lleafRun dm { σ with ret := r } = lleafRun dm σ := rfl
theorem condArm_ret : condArm dm { σ with ret := r } = condArm dm σ := rfl

theorem scratchPtr_ret : scratchPtr { σ with ret := r } = scratchPtr σ := rfl
theorem volIn_ret (e : Ast.Expr) : volIn dm { σ with ret := r } e = volIn dm σ e := by
  induction e using volIn.induct (dm := dm) (σ := σ) (motive_1 := fun _ => True)
    (motive_2 := fun _ => True) (motive_3 := fun _ => True) (motive_4 := fun _ => True)
    (motive_5 := fun _ => True) (motive_7 := fun _ => True) (motive_8 := fun _ _ _ => True)
    (motive_9 := fun _ => True) <;>
    first
    | trivial
    | (rw [volIn, volIn]; simp_all [tds_ret, qty_ret, bfOfV_withRet]; done)
    | (rename_i ih; simp only [volIn, ih, qty_ret]; rename_i h0 h1 h2; simp only [h0, h1, h2, ↓reduceIte]; done)
    | (rename_i h ih1 ih2; simp only [volIn, ih1, ih2, qty_ret]; simp [h]; done)
    | (rw [volIn.eq_def, volIn.eq_def]; split <;> simp_all [qty_ret]; done)

theorem qtyProm_ret : ∀ as : List Ast.Expr, qtyProm dm { σ with ret := r } as = qtyProm dm σ as
  | [] => by rw [qtyProm, qtyProm]
  | a :: as => by rw [qtyProm, qtyProm, qty_ret, qtyProm_ret as]

theorem bfL_ret (e : Ast.Expr) : bfL dm { σ with ret := r } e = bfL dm σ e := by
  cases e with
  | member e arrow f => simp only [bfL, qty_ret, volIn_ret, bfLhs_ret, placePtr_ret]
  | _ => simp only [bfL]
theorem bfLV_ret (e : Ast.Expr) : bfLV dm { σ with ret := r } e = bfLV dm σ e := by
  cases e with
  | member e arrow f => simp only [bfLV, qty_ret, volIn_ret, bfOfV_withRet, placePtr_ret]
  | _ => simp only [bfLV]
theorem bfMemV_ret : bfMemV dm { σ with ret := r } = bfMemV dm σ := by
  funext e a f; simp only [bfMemV, qty_ret, bfOfV_withRet]
theorem unitPtr_ret : unitPtr { σ with ret := r } = unitPtr σ := rfl
theorem qvbGet_ret : qvbGet dm { σ with ret := r } = qvbGet dm σ := rfl
theorem qvbStore_ret : qvbStore dm { σ with ret := r } = qvbStore dm σ := rfl
theorem qvbUpd_ret : qvbUpd dm { σ with ret := r } = qvbUpd dm σ := rfl
theorem qvbPost_ret : qvbPost dm { σ with ret := r } = qvbPost dm σ := rfl
theorem bfMem_ret : bfMem dm { σ with ret := r } = bfMem dm σ := by
  funext e a f; simp only [bfMem, qty_ret, bfOf_congr (σ := σ) (σ' := { σ with ret := r }) rfl rfl]

theorem qtyTab_ret (items : List Ast.InitItem) :
    qtyTab dm { σ with ret := r } items = qtyTab dm σ items := by
  simp only [qtyTab_eq, qty_ret]

/-- The initialization of the object of a compound literal does not
depend on the return type of the function it is in (§6.8.6.4p3). -/
theorem linitF_ret : linitF dm { σ with ret := r } = linitF dm σ := by
  funext Q V m t p i
  have h1 : lzeros dm { σ with ret := r } = lzeros dm σ := by
    funext p zs; induction zs <;> funext m <;> simp_all [lzeros, lstore_ret, lat_ret]
  have h2 : lleavesF dm { σ with ret := r } = lleavesF dm σ := by
    funext Q V p ls
    have hs : lstoreF dm { σ with ret := r } = lstoreF dm σ := rfl
    induction ls <;> funext m <;>
      simp_all [lleavesF, lat_ret, lleafRun_ret, scratchPtr_ret]
  have h3 : lokQ dm { σ with ret := r } = lokQ dm σ := by
    funext Q t e; simp only [lokQ, linitOkQ, nullConst_ret, voidNull_ret]
  cases i <;> simp only [linitF, h1, h2, h3, ptrConvRun_at_ret] <;> rfl

theorem qrun_lit_ret (m : Mem) {specs : List Ast.Spec} {d : Ast.Declarator}
    {items : List Ast.InitItem} {b : Bool} (ih : (∃ t c p, d.name?.bind σ.ids = some (.obj t c p)) →
      qrunTab dm { σ with ret := r } items = qrunTab dm σ items) :
    qrun dm { σ with ret := r } m (.compound (.mk specs d) items b) =
      qrun dm σ m (.compound (.mk specs d) items b) := by
  simp only [qrun, qtyTab_ret, linitF_ret]
  rcases h : d.name?.bind σ.ids with _ | d1
  · rfl
  · cases d1 with
    | obj t c p => rw [ih ⟨t, c, p, h⟩]
    | _ => rfl

theorem vasgn_ret : vasgn dm { σ with ret := r } = vasgn dm σ := rfl

theorem vasgnP_ret : vasgnP dm { σ with ret := r } = vasgnP dm σ := by
  funext t m p v; simp only [vasgnP, pstore_ret]

set_option maxHeartbeats 1000000 in
/-- The evaluation of an expression does not depend on the return type of
the function it is in: only a `return` statement converts to it
(§6.8.6.4p3). -/
theorem qrun_ret (m : Mem) (e : Ast.Expr) : qrun dm { σ with ret := r } m e = qrun dm σ m e := by
  induction m, e using qrun.induct (dm := dm) (σ := σ)
    (motive_2 := fun m p i as => qrunTrail dm { σ with ret := r } m p i as = qrunTrail dm σ m p i as)
    (motive_3 := fun m as i => qrunGen dm { σ with ret := r } m as i = qrunGen dm σ m as i)
    (motive_4 := fun items => qrunTab dm { σ with ret := r } items = qrunTab dm σ items)
    (motive_5 := fun m e => qbase dm { σ with ret := r } m e = qbase dm σ m e)
    (motive_6 := fun m o as ts => qrunArgs dm { σ with ret := r } m o as ts = qrunArgs dm σ m o as ts) <;>
    first
    -- not by `rfl`, which would have to unfold `qrun` in both environments: an
    -- independent checker (scripts/check-independent.sh) runs over its limits
    | (rw [qrun, qrun]; done)
    | (simp only [qrun, tds_ret]; done)
    | (rw [qrunTab, qrunTab]; done)
    | (rw [qrunGen, qrunGen]; done)
    | (rw [qrunGen, qrunGen]; assumption)
    | (rw [qbase, qbase]; done)
    | (simp only [qbase, qty_ret, qconv_ret, qconvN_ret]; simp_all; done)
    | (rw [qbase.eq_def, qbase.eq_def]; split <;> simp_all; done)
    | (rw [qrunTrail, qrunTrail]; done)
    | (simp only [qrunTrail, qty_ret, qconv_ret, qconvN_ret, lstoreF_ret, slotRun_ret, ptrConvRun_at_ret]; simp_all; done)
    | (rw [qrunArgs, qrunArgs]; done)
    -- a generic selection
    | (simp only [qrun, qty_ret, genIx_ret, *]; done)
    -- a compound literal
    | (apply qrun_lit_ret; first | exact fun _ => by assumption | exact fun ⟨t, c, p, h⟩ => by simp_all)
    | (simp only [qrunTab, qty_ret, qconv_ret, qconvN_ret]; simp_all; done)
    | (rw [qrun.eq_def, qrun.eq_def] <;> simp_all [qty_ret, qtyProm_ret, qconv_ret, qconvN_ret, padd_ret, pdiff_ret,
        pstore_ret, vasgnP_ret, vasgn_ret, lconv_ret, qstore_ret, qupd_ret, qvupd_ret, qvupdBy_ret, volIn_ret, offCast_ret, castRun_ret, callRun_ret, ptrConvRun_ret,
        ptrConvRun_at_ret, castRun_at_ret, fpAt_ret, fpAsgBy_ret, fpPostBy_ret, bfRhs_ret, qbfUpdF_ret, stashPtr_ret, ldAsg_ret, widePtr_ret, placePtr_ret, placeFor_withRet, volPlace_withRet,
        condArm_ret, scratchPtr_ret, lvWay_withRet, nfId_withRet, bfL_ret, bfMem_ret, bfLV_ret, bfMemV_ret, unitPtr_ret, qvbGet_ret, qvbStore_ret, qvbUpd_ret, qvbPost_ret,
        member_ret, flexOf_ret, flexAddr_ret, rvMem_ret, rvBit_ret, aggVal_ret, vaStartRun_ret]; done)
    | (rw [qrunArgs.eq_def, qrunArgs.eq_def] <;> simp_all [qty_ret, qconv_ret, qconvN_ret, ptrConvRun_at_ret]; done)

theorem qval_ret : qval dm { σ with ret := r } = qval dm σ := by
  funext m e; simp only [qval, qrun_ret, qty_ret, qconv_ret]

theorem lzeros_ret : lzeros dm { σ with ret := r } = lzeros dm σ := by
  funext p zs; induction zs <;> funext m <;> simp_all [lzeros, lstore_ret, lat_ret]

theorem lval_ret : lval dm { σ with ret := r } = lval dm σ := by
  funext l m; simp only [lval, qval_ret]

theorem lleaves_ret : lleaves dm { σ with ret := r } = lleaves dm σ := by
  have hv := lval_ret (dm := dm) σ r
  funext p ls; induction ls <;> funext m <;>
    simp_all [lleaves, lstore_ret, lat_ret, lleafRun_ret, qty_ret, scratchPtr_ret]

theorem lok_ret : lok dm { σ with ret := r } = lok dm σ := by
  funext t e; simp only [lok, linitOk, qty_ret, nullConst_ret, voidNull_ret]

theorem trAt_ret (t : CType) (e : Ast.Expr) :
    ({ σ with ret := r } : PEnv).trAt dm t e = { σ.trAt dm t e with ret := r } := by
  unfold PEnv.trAt
  show (if (trCst dm σ.ecs t e).isSome = true then _ else _) = _
  by_cases h : (trCst dm σ.ecs t e).isSome = true
  · simp only [if_pos h]; rfl
  · simp only [if_neg h]

theorem trNone_ret : trNone dm { σ with ret := r } = trNone dm σ := rfl

theorem lbitS_ret : lbitS dm { σ with ret := r } = lbitS dm σ := by
  funext p path bit w U n
  induction n with
  | zero => rfl
  | succ n ih => funext m; simp only [lbitS, ih, lstore_ret, lat_ret]

theorem lleafS_ret : lleafS dm { σ with ret := r } = lleafS dm σ := by
  funext p l m
  simp only [lleafS, trAt_ret, lbitS_ret, lleaves_ret, lval_ret, lleafRun_ret, qty_ret]

theorem lleavesS_ret (p : Pointer) : ∀ (ls : List LLeaf) (m : Mem),
    lleavesS dm { σ with ret := r } p ls m = lleavesS dm σ p ls m
  | [], _ => rfl
  | l :: ls, m => by
    simp only [lleavesS, trNone_ret, lleafS_ret, funext (lleavesS_ret p ls)]

/-- The initialization of an object with static storage duration does not
depend on the return type of the function it is in (§6.7.9p11, §6.8.6.4p3). -/
theorem linitS_ret (m : Mem) (t : CType) (p : Pointer) (i : Ast.Init) :
    linitS dm { σ with ret := r } m t p i = linitS dm σ m t p i := by
  cases i with
  | expr e => simp only [linitS, trAt_ret, trNone_ret, linit, lstore_ret, qval_ret, ptrConvRun_at_ret, qty_ret]
  | list items b =>
    have h1 := lzeros_ret (dm := dm) σ.atStart r
    simp only [linitS, lok_ret, lleavesS_ret]
    rw [show ({ σ with ret := r } : PEnv).atStart = { σ.atStart with ret := r } from rfl, h1]
    rfl

end

/-! ## The identifiers of a translation unit -/

theorem implName_fp {x : String} (h : implName x = false) : x.startsWith Fp.pre = false := by
  simp only [implName, Bool.or_eq_false_iff] at h
  exact h.1.1

theorem implName_start {x : String} (h : implName x = false) : x ≠ ".start" := by
  simp only [implName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  exact h.1.2

theorem implName_argv {x : String} (h : implName x = false) : x ≠ ".argv" := by
  simp only [implName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  exact h.2

/-- No function of a translation unit of the fragment has an identifier
that starts with `Fp.pre`, which the implementation reserves for its
floating helper functions (§7.1.3p1). -/
theorem lunit_noFp {frame : String → Nat} {ptrs : String → Pointer} {σ : PEnv}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (h : lunit dm frame ptrs σ tu = some (fs, os)) :
    ∀ y ∈ fs.map (·.1), y.startsWith Fp.pre = false :=
  fun y hy => implName_fp (lunit_noImpl h y hy)

/-! ## The objects of the program -/

section
variable {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj}

theorem GlobalsR.names :
    ∀ {gs : List GlobalVar} {os : List LObj}, GlobalsR dm ptrs FS OS gs os →
      gs.map (·.name) = os.map (·.name)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.1.1, GlobalsR.names h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem GlobalsR.mem :
    ∀ {gs : List GlobalVar} {os : List LObj}, GlobalsR dm ptrs FS OS gs os →
      ∀ g ∈ gs, ∃ o ∈ os, g.name = o.name ∧ g.ty = o.ty ∧ g.readOnly = o.const ∧ g.align = o.align
  | [], [], _, _, h => by cases h
  | g' :: _, o :: _, h, g, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨o, List.mem_cons_self .., h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1⟩
    · obtain ⟨o', h1, h2⟩ := GlobalsR.mem h.2 g hm
      exact ⟨o', List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem GlobalsR.mem' :
    ∀ {gs : List GlobalVar} {os : List LObj}, GlobalsR dm ptrs FS OS gs os →
      ∀ o ∈ os, ∃ g ∈ gs, g.name = o.name ∧ g.ty = o.ty ∧ g.align = o.align
  | [], [], _, _, h => by cases h
  | g :: _, o' :: _, h, o, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨g, List.mem_cons_self .., h.1.1, h.1.2.1, h.1.2.2.2.1⟩
    · obtain ⟨g', h1, h2⟩ := GlobalsR.mem' h.2 o hm
      exact ⟨g', List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

end

/-- A store of an item of the object at `p` leaves every other
allocation as it was (§6.2.4p2). -/
theorem storeItem_other {gl fp : List (Ident × Pointer)} {p : Pointer} {m m' : Mem}
    {it : InitItem} {id : AllocId} (hp : p.prov = .alloc id)
    (h : storeItem dm gl fp p m it = .ok m') : ∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]? := by
  have key : ∀ (q : Pointer) (bs : List MemByte), q.prov = .alloc id →
      m.storeBytes q bs 1 = .ok m' → ∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]? := by
    intro q bs hq h j hj
    obtain ⟨i, off, a, hc, -, -, rfl⟩ := storeBytes_ok h
    obtain ⟨-, -, hqi, -⟩ := Mem.check_some hc
    rw [hq] at hqi
    cases hqi
    exact List.getElem?_set_ne (Ne.symm hj)
  cases it with
  | int => exact key _ _ (by exact hp) h
  | addr off x delta =>
    simp only [storeItem] at h
    split at h
    · exact key _ _ (by exact hp) h
    · cases h

/-- The stores of the items of the object at `p` leave every other
allocation as it was (§6.2.4p2). -/
theorem storeItems_other {gl fp : List (Ident × Pointer)} {p : Pointer} {id : AllocId}
    (hp : p.prov = .alloc id) :
    ∀ {its : List InitItem} {m m' : Mem}, storeItems dm gl fp p its m = .ok m' →
      ∀ j, j ≠ id → m'.allocs[j]? = m.allocs[j]?
  | [], m, m', h => by cases h; intro _ _; rfl
  | it :: its, m, m', h => by
    simp only [storeItems] at h
    split at h
    · rename_i m1 h1
      intro j hj
      rw [storeItems_other hp h j hj, storeItem_other hp h1 j hj]
    · cases h

/-- **The start-up's stores are the initializations of the surface
semantics** (§5.1.2p1, §6.7.9p10). From a memory in which each object
`os'` not yet initialized is an allocation of its own whose bytes are all
zero, the start-up's stores of the constant initializers of the objects
(`storeAll`) give the memory that the initializations of the surface
semantics give (`linitObjs`): each object as `staticInit_stores` says,
in the scope of the structure and union types of its declaration
(§6.2.1p4), and a store into one object leaves the others zero. -/
theorem linitObjs_storeAll (hs : PSane dm) {ctx : Ctx Stmt} (hc : ctx.dm = dm)
    {os : List LObj}
    (hszs : ∀ o ∈ os, o.init.isSome = true → dm.sizeOf (sizeKind dm) = dm.sizeofLong ∧
      dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    {ptrs : String → Pointer} {fs : List (String × LFun)}
    (hga : GlobalsAt ptrs os ctx)
    (hfn : ∀ g f, fs.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p)
    (hob : ∀ o ∈ os, ldeclOk dm o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitSOk dm o.σ o.ty i = true ∧ lstaticOk o.σ.tags o.ty i = true)
    (hinj : ∀ o ∈ os, ∀ o' ∈ os, (ptrs o.name).prov = (ptrs o'.name).prov → o.name = o'.name) :
    ∀ (gs : List GlobalVar) (os' : List LObj) (m m1 : Mem),
    GlobalsR dm ptrs fs os gs os' → (∀ o ∈ os', o ∈ os) → (os'.map (·.name)).Nodup →
    Small dm ctx m → NoExposed m →
    (∀ o ∈ os', ∃ id a, (ptrs o.name).prov = .alloc id ∧ m.allocs[id]? = some a ∧
      a.base = (ptrs o.name).addr ∧ a.bytes = List.replicate a.size (.byte 0 .empty)) →
    linitObjs dm ptrs os' m = .ok m1 →
    storeAll dm ctx.globals ctx.funPtrs gs m = .ok m1
  | [], [], m, m1, _, _, _, _, _, _, h => by cases h; rfl
  | [], _ :: _, _, _, hr, _, _, _, _, _, _ | _ :: _, [], _, _, hr, _, _, _, _, _, _ => hr.elim
  | g :: gs, o :: os', m, m1, hr, hsub, hnd, hsm, hx, hz, h => by
    obtain ⟨⟨hgn, hgt, -, -, hinit⟩, hr⟩ := hr
    have ho : o ∈ os := hsub o List.mem_cons_self
    have hsub' : ∀ o ∈ os', o ∈ os := fun o' h' => hsub o' (List.mem_cons_of_mem _ h')
    have hnd' := (List.nodup_cons.1 hnd).2
    have hne : ∀ o' ∈ os', o'.name ≠ o.name := fun o' h' e =>
      (List.nodup_cons.1 hnd).1 (by show o.name ∈ _; rw [← e]; exact List.mem_map_of_mem h')
    have hlk : ctx.globals.lookup g.name = some (ptrs o.name) := by rw [hgn]; exact hga o ho
    obtain ⟨id, a, hpid, ha, hab, hzero⟩ := hz o List.mem_cons_self
    simp only [storeAll, hlk]
    rcases hinit with ⟨hi, hgi⟩ | hinit
    · simp only [hgi, storeItems]
      simp only [linitObjs, hi, bind, Except.bind] at h
      exact linitObjs_storeAll hs hc hszs hgf hga hfn hob hinj gs os' m m1 hr hsub'
        hnd' hsm hx (fun o' h' => hz o' (List.mem_cons_of_mem _ h')) h
    · -- the initializer in the scope of the types of the declaration; it
      -- calls no function, so the context may have no bodies
      let ctx' : Ctx Stmt := { ctx with tenv := o.σ.tags, funcs := [] }
      obtain ⟨t, i, i0, s, ty', s', env, hi, hu, hT, hst, hpa'⟩ := hinit.2 ctx' hc rfl hga hfn
      simp only [linitObjs, hi, bind, Except.bind] at h
      split at h
      · cases h
      rename_i m2 h2
      obtain ⟨hok, hio⟩ := hob o ho
      have h2' : linitS dm { o.σ with ret := s.ret } m o.ty (ptrs o.name) i = .ok m2 := by
        rw [linitS_ret]; exact h2
      obtain ⟨hsz, hszp⟩ := hszs o ho (by simp [hi])
      obtain ⟨-, hsi, -⟩ := staticInit_stores (ctx := ctx') (σ := { o.σ with ret := s.ret })
        (x := o.name) (qt := { ty := t, const := o.const, volatile := o.volatile }) hs hc hsz hszp hgf
        (fun _ _ _ _ _ _ => rfl) hpa' rfl hu
        hT (by exact hok) (by rw [linitSOk_ret]; exact (hio i hi).1) (hio i hi).2 hsm hx hpid ha hab
        hzero hst h2'
      change storeItems dm ctx.globals ctx.funPtrs (ptrs o.name) g.init m = .ok m2 at hsi
      rw [hsi]
      have hoth := storeItems_other hpid hsi
      refine linitObjs_storeAll hs hc hszs hgf hga hfn hob hinj gs os' m2 m1 hr hsub'
        hnd' (storeItems_small hsm hsi) (hx.storeItems hsi) (fun o' h' => ?_) h
      obtain ⟨id', a', hpid', ha', hab', hzero'⟩ := hz o' (List.mem_cons_of_mem _ h')
      have hij : id' ≠ id := by
        intro e
        subst e
        exact hne o' h' (hinj o' (hsub' o' h') o ho (by rw [hpid', hpid]))
      exact ⟨id', a', hpid', by rw [hoth id' hij]; exact ha', hab', hzero'⟩

/-- Start-up places in read-only storage the objects that the surface
semantics places there (§6.7.3p6): the `const` ones, at their pointers. -/
theorem markRO_lprotect {gl : List (Ident × Pointer)} {ptrs : String → Pointer}
    {FS : List (String × LFun)} {OS : List LObj} :
    ∀ {gs : List GlobalVar} {os : List LObj} (m : Mem), GlobalsR dm ptrs FS OS gs os →
      (∀ o ∈ os, gl.lookup o.name = some (ptrs o.name)) → markRO gl gs m = lprotect ptrs os m
  | [], [], _, _, _ => rfl
  | g :: gs, o :: os, m, h, hl => by
    obtain ⟨⟨hn, -, hro, -⟩, h⟩ := h
    have e : markOne gl m g = if o.const then protectAt (ptrs o.name) m else m := by
      simp only [markOne, hro, hn, hl o List.mem_cons_self]
    show markRO gl gs (markOne gl m g) = lprotect ptrs os (if o.const then _ else m)
    rw [e]
    exact markRO_lprotect _ h fun o' h' => hl o' (List.mem_cons_of_mem _ h')
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

/-- `CoreFuns` from the facts of the elaborator about the core functions
(`elabUnit_prog`), where the objects are at their pointers
(`GlobalsAt`). -/
theorem coreFuns_ofG {ctx : Ctx Stmt} {E : TypeEnv} {fs : List (String × LFun)}
    {funs : List (Fun Stmt)} {ptrs : String → Pointer} {os : List LObj}
    (hnames : funs.map (·.name) = fs.map (·.1))
    (hptr : ∀ fd ∈ funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd)
    (hel : ∀ fd ∈ funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = E → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeRet dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.body (.compound f.body))
    (hend : ∀ fd ∈ funs, fd.name = "main" → ∀ f, fs.lookup fd.name = some f →
      ∀ call' : String → List SV → Mem → Except Err (Option SV × Mem),
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeEnd dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.name fd.body (.compound f.body))
    (hnorm : ∀ fd ∈ funs, fd.name ≠ "main" → ∀ f, fs.lookup fd.name = some f →
      ∀ call' : String → List SV → Mem → Except Err (Option SV × Mem),
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeNorm dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.body (.compound f.body))
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = E) (hga : GlobalsAt ptrs os ctx) :
    CoreFuns dm ctx fs := by
  intro x f hx
  have hm : x ∈ funs.map (·.name) := by
    rw [hnames]
    exact lookup_mem_keys hx
  obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 hm
  obtain ⟨p, id, hp, hpid, hf⟩ := hptr fd hfd
  obtain ⟨f', hf', hret, hpt, hnd, hbody⟩ := hel fd hfd
  rw [hx] at hf'
  cases hf'
  exact ⟨p, id, fd, hp, hpid, hf, rfl, hret, hpt, hnd, fun call' hok st hst pf hpf qs hq =>
    ⟨hbody ctx call' hdm htenv hga hok st hst pf hpf qs hq, fun hn => hend fd hfd hn f hx call' hok st hst pf hpf qs hq,
      fun hn => hnorm fd hfd hn f hx call' hok st hst pf hpf qs hq⟩⟩

/-! ## The arguments of `main` -/

section
variable {ptrs : String → Pointer} {FS : List (String × LFun)}

/-- `GlobalsR` asks of the objects `OS` that they be at their pointers:
it holds of more objects too. -/
theorem GlobalsR.mono {OS OS' : List LObj} (hs : ∀ o ∈ OS, o ∈ OS') :
    ∀ {gs : List GlobalVar} {os : List LObj}, GlobalsR dm ptrs FS OS gs os →
      GlobalsR dm ptrs FS OS' gs os
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    obtain ⟨⟨h1, h2, h3, h5, h4⟩, h⟩ := h
    refine ⟨⟨h1, h2, h3, h5, ?_⟩, GlobalsR.mono hs h⟩
    rcases h4 with h4 | ⟨hi, hst⟩
    · exact .inl h4
    · exact .inr ⟨hi, fun ctx hc ht hga hfn => hst ctx hc ht (fun o ho => hga o (hs o ho)) hfn⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem GlobalsR.append {OS : List LObj} :
    ∀ {gs gs' : List GlobalVar} {os os' : List LObj}, GlobalsR dm ptrs FS OS gs os →
      GlobalsR dm ptrs FS OS gs' os' → GlobalsR dm ptrs FS OS (gs ++ gs') (os ++ os')
  | [], _, [], _, _, h' => h'
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, GlobalsR.append h.2 h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

/-- The core object for the arguments of `main` is the object the
environment provides (§5.1.2.2.1p2). -/
theorem globalsR_argv {OS : List LObj} : GlobalsR dm ptrs FS OS [argvG] [argvObj] :=
  ⟨⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, trivial⟩

end

theorem mem_argvObjs {f : Option LFun} {o : LObj} (h : o ∈ argvObjs f) : o = argvObj := by
  cases f with
  | none => simp [argvObjs] at h
  | some f =>
    simp only [argvObjs] at h
    split at h
    · simp at h
    · simpa using h

/-- Objects without an initializer keep their bytes (§6.7.9p10). -/
theorem linitObjs_none (ptrs : String → Pointer) :
    ∀ (os : List LObj) (m : Mem), (∀ o ∈ os, o.init = none) → linitObjs dm ptrs os m = .ok m
  | [], _, _ => rfl
  | o :: os, m, h => by
    simp only [linitObjs, h o List.mem_cons_self, bind, Except.bind]
    exact linitObjs_none ptrs os m fun o' h' => h o' (List.mem_cons_of_mem _ h')

theorem linitObjs_append (ptrs : String → Pointer) (os' : List LObj)
    (h : ∀ o ∈ os', o.init = none) :
    ∀ (os : List LObj) (m : Mem), linitObjs dm ptrs (os ++ os') m = linitObjs dm ptrs os m
  | [], m => linitObjs_none ptrs os' m h
  | o :: os, m => by
    simp only [List.cons_append, linitObjs, bind, Except.bind]
    split
    · split
      · rfl
      · exact linitObjs_append ptrs os' h os _
    · exact linitObjs_append ptrs os' h os _

/-- Objects not defined `const` stay where they are (§6.7.3p6). -/
theorem lprotect_append (ptrs : String → Pointer) (os : List LObj) :
    ∀ (os' : List LObj), (∀ o ∈ os', o.const = false) →
      ∀ m, lprotect ptrs (os ++ os') m = lprotect ptrs os m := by
  intro os' h m
  unfold lprotect
  rw [List.foldl_append]
  generalize List.foldl _ m os = m'
  induction os' generalizing m' with
  | nil => rfl
  | cons o os' ih =>
    simp only [List.foldl_cons, h o List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun o' h' => h o' (List.mem_cons_of_mem _ h')) m'

/-- The object for the arguments of `main` is one of the fragment, when
a pointer fits in `ptrdiff_t` (§5.1.2.2.1p2). -/
theorem argvObj_ok (h : (dm.sizeofPointer : Int) ≤ dm.maxValue (pdKind dm)) (E : TypeEnv) :
    TExt argvObj.σ.tags E ∧ ldeclOk dm argvObj.σ argvObj.name argvObj.ty = true ∧
      ∀ i, argvObj.init = some i → linitSOk dm argvObj.σ argvObj.ty i = true ∧
        lstaticOk argvObj.σ.tags argvObj.ty i = true := by
  refine ⟨TExt.nil E, ?_, fun i hi => by cases hi⟩
  have hr : reserved ".argv" = false := by decide
  have hf : flexArr [] [] ((CType.pointer {} (CType.int IntKind.char)).array 1) = false := rfl
  simp [ldeclOk, argvObj, argvTy, objTy, hr, sizeAlign, h, hf]

theorem argvTy_size : sizeAlign dm [] argvTy = some (dm.sizeofPointer, dm.sizeofPointer) := by
  simp [argvTy, sizeAlign]

/-- A pointer fits in `ptrdiff_t` when `main` has the parameter `argv`
(`ldeclOk`). -/
theorem main_ptrBound {frame : String → Nat} {ptrs : String → Pointer} {σ : PEnv}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj}
    (hu : lunit dm frame ptrs σ tu = some (fs, os)) {f : LFun}
    (hf : fs.lookup "main" = some f) (hps : f.params.map (·.2) = [.int .int, argvParamTy]) :
    (dm.sizeofPointer : Int) ≤ dm.maxValue (pdKind dm) := by
  obtain ⟨-, hok⟩ := lunit_mem hu "main" f hf
  obtain ⟨-, -, hty⟩ := lfunOk_facts hok
  have := (hty argvParamTy (by rw [hps]; simp)).2.2
  simpa [szOf, sizeAlign, argvParamTy] using this

theorem withRet0_name (fd : FunDef) : (withRet0 fd).name = fd.name := by
  unfold withRet0; split <;> rfl

theorem withRet0_names (funs : List FunDef) :
    (funs.map withRet0).map (·.name) = funs.map (·.name) := by
  simp only [List.map_map]
  exact List.map_congr_left fun fd _ => withRet0_name fd

/-- `main`, which returns 0 at its end, returns as its body does
(`AgreeRet.seq`); the other functions are as they are. -/
theorem withRet0_agree {σ : PEnv} {ctx : Ctx Stmt} {env : C.Env} {fd : FunDef} {st : Ast.Stmt}
    (h : AgreeRet dm σ ctx env fd.body st) : AgreeRet dm σ ctx env (withRet0 fd).body st := by
  unfold withRet0
  split
  · exact h.seq _
  · exact h

/-- **The start-up's call of `main` with arguments** (§5.1.2.2.1p2): the
entry point `startFun`, which calls `main` with 0 and the pointer to the
object for the arguments, returns what `main` returns when the program
returns from `main` (`LProg.Returns`, a `main` with parameters), with
enough fuel; its frame is the room `P.startFrame` the surface semantics
takes for it. -/
theorem start_call (hs : PSane dm) {ctx : Ctx Stmt} (hc : ctx.dm = dm) {frame : String → Nat}
    {σ : PEnv} {ptrs : String → Pointer} {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} {P : LProg} (hu : lunit dm frame ptrs σ tu = some (fs, os)) {E : TypeEnv}
    (hft : ∀ g f, fs.lookup g = some f → TExt f.σ.tags E ∧ ∀ ci ∈ f.σ.tags, 0 < ci.size)
    (hcf : CoreFuns dm ctx fs) (hP : P.funs = fun g => fs.lookup g)
    (hfr : ctx.platform.frame = frame) (hroom : ctx.platform.frameRoom = P.room)
    (hstart : P.startFrame = frame ".start") (htenv : ctx.tenv = E) (hfst : StoreOk ctx P.fst)
    (hdev : DevOk P.pf ctx.platform)
    {f : LFun} (hf : fs.lookup "main" = some f) (hret : f.ret = .int .int)
    (hps : f.params.map (·.2) = [.int .int, argvParamTy])
    {sp : Pointer} {id : AllocId} (hsp : ctx.funPtrs.lookup ".start" = some sp)
    (hspid : sp.prov = .alloc id) (hsf : ctx.funcs.lookup id = some startFun)
    {ap : Pointer} (hap : ctx.globals.lookup ".argv" = some ap)
    {m m' : Mem} {v : SV} (hm : Small dm ctx m) (hr : P.Returns dm ap m v m') :
    Fits dm (.int .int) v ∧ ∃ N, ∀ n, N ≤ n →
      callFun ctx n mainType (.ptr sp) [] m = .ok (toVal (.int .int) v, m') := by
  obtain ⟨d, call, f', hJ, hf', hl⟩ := hr
  have hf2 : fs.lookup "main" = some f' := by rw [hP] at hf'; exact hf'
  rw [hf] at hf2
  cases hf2
  obtain ⟨x, xs, hxs⟩ : ∃ x xs, f.params = x :: xs := by
    cases h : f.params with
    | nil => rw [h] at hps; cases hps
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hxs] at hl
  obtain ⟨m1, hl, rfl⟩ := hl
  have hB := prog_bodiesOk hs hc hu hft hcf hP hfr hroom htenv hfst hdev call
    (justified_callOk (prog_bodiesOk hs hc hu hft hcf hP hfr hroom htenv hfst hdev) d call hJ)
  have htys : f.tys = [.int .int, argvParamTy] := hps
  have hfit : FitsAll dm f.tys [.int 0, .ptr ap] := by
    rw [htys]; exact ⟨inRange_zero hs.sane _, trivial, trivial⟩
  have hroomL := hl.1
  obtain ⟨-, w, N, hN, hw⟩ := hB "main" f (by rw [hP]; exact hf) _ (hm.frames _) _ hfit _ m1 hl
  obtain ⟨hv, rfl⟩ := hw v rfl
  rw [hret] at hv
  refine ⟨hv, N + 8, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  obtain ⟨p, -, -, hp, -⟩ := hcf "main" f hf
  have hmc := hN (Elab.coreFunType f.ret f.tys false) (callable_refl ..) (k + 5) (by omega)
  rw [htys, hret, show corePtr ctx "main" = p by simp [corePtr, hp]] at hmc
  have hty : Elab.coreFunType (.int .int) [.int .int, argvParamTy] false = mainArgsTy := by
    simp [Elab.coreFunType, Elab.regParams, Elab.hasBlock, mainArgsTy]
  rw [hty] at hmc
  have hlook := lookupFun_ok hm.2.1 hsp hspid hsf (by
    rw [show startFun.name = ".start" from rfl, hfr, ← hstart, hroom]
    simp only at hroomL
    omega)
  have hfs : ctx.platform.frame startFun.name = P.startFrame := by
    rw [show startFun.name = ".start" from rfl, hfr, hstart]
  rw [hfs] at hlook
  have h0 : ctx.dm.inRange .int 0 := by rw [hc]; exact inRange_zero hs.sane _
  have hcall : evalRv ctx [] (k + 6) startCall { m with frames := m.frames + P.startFrame } =
      .ok (toVal (.int .int) v, m1) := by
    generalize { m with frames := m.frames + P.startFrame } = m2 at hmc ⊢
    have hf1 : evalRv ctx [] (k + 5) (.funcAddr "main") m2 = .ok (.ptr p, m2) := by
      rw [evalRv]; ev_simp [Interp.funcVal, hp]
    have hc0 : evalRv ctx [] (k + 4) (.intConst .int 0) m2 = .ok (.int .int 0, m2) := by
      rw [evalRv]; ev_simp [Interp.constVal, h0]
    have hlv : evalLv ctx [] (k + 2) (.var ".argv") m2 = .ok (ap, m2) := by
      rw [evalLv]; ev_simp [Interp.lookupVar, hap]
    have hav : evalRv ctx [] (k + 3) (.decay (.var ".argv")) m2 = .ok (.ptr ap, m2) := by
      rw [evalRv]; ev_simp [hlv]
    have ha1 : evalArgs ctx [] (k + 3) [] m2 = .ok ([], m2) := by
      rw [evalArgs]; ev_simp
    have ha2 : evalArgs ctx [] (k + 4) [.decay (.var ".argv")] m2 = .ok ([.ptr ap], m2) := by
      rw [evalArgs]; ev_simp [hav, ha1]
    have ha3 : evalArgs ctx [] (k + 5) [.intConst .int 0, .decay (.var ".argv")] m2 =
        .ok ([.int .int 0, .ptr ap], m2) := by
      rw [evalArgs]; ev_simp [hc0, ha2]
    simp only [List.zipWith, toVal, SV.toInt, SV.toPtr, argvParamTy] at hmc
    simp only [startCall]
    rw [evalRv]
    ev_simp [hf1, ha3]
    exact hmc
  have hent : enterFun ctx mainType (.ptr sp) [] m =
      .ok ((startFun, [], []), { m with frames := m.frames + P.startFrame }) := by
    ev_simp [enterFun, bindParams, asPtr, hlook, Interp.allocObjects]
    rfl
  have hexec : execStmt ctx [] (k + 7) startFun.body none { m with frames := m.frames + P.startFrame } =
      .ok (.ret (some (toVal (.int .int) v)), m1) := by
    show execStmt ctx [] (k + 6 + 1) (.return (some startCall)) none _ = _
    rw [execStmt]
    ev_simp [hcall]
  obtain ⟨z, rfl, -⟩ := Fits.int rfl hv
  have hleave : leaveFun ctx startFun [] (.ret (some (toVal (.int .int) (.int z)))) m1 =
      .ok (toVal (.int .int) (.int z), { m1 with frames := m1.frames - P.startFrame }) := by
    have hfs2 : ctx.platform.frame ".start" = P.startFrame := hfs
    ev_simp [leaveFun, popFrame, killAll, hfs2, retCheck, toVal, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, startFun]
  rw [callFun]
  ev_simp [hent, hexec, hleave]

/-- The core start-up allocates the objects of the program as the
surface semantics does (`allocObjs`): they are, in order, those of the
translation unit (`GlobalsR`), of the same types, whose sizes and
alignments the types `E` give as the unit's do. -/
theorem allocGs_objs {ptrs : String → Pointer} {FS : List (String × LFun)} {OS : List LObj}
    {E : TypeEnv} :
    ∀ {gs : List GlobalVar} {os : List LObj}, GlobalsR dm ptrs FS OS gs os →
      (∀ o ∈ os, sizeAlign dm o.σ.tags o.ty = sizeAlign dm E o.ty) →
      ∀ m, allocGs dm E gs m = allocObjs dm os m
  | [], [], _, _, _ => rfl
  | g :: gs, o :: os, h, hsa, m => by
    obtain ⟨⟨-, hty, -, hal, -⟩, h⟩ := h
    rw [allocGs, allocObjs, hty, hal, ← hsa o List.mem_cons_self]
    rcases sizeAlign dm o.σ.tags o.ty with _ | ⟨sz, al⟩
    · rfl
    simp only [LObj.al]
    rcases m.alloc .object sz (Nat.lcm al (max o.align 1)) false (List.replicate sz (.byte 0 .empty)) with _ | ⟨m', i⟩
    · rfl
    exact allocGs_objs h (fun o ho => hsa o (List.mem_cons_of_mem _ ho)) m'
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- **The start-up of a program with objects of static storage duration**
(§5.1.2p1, §6.7.9p10, §6.7.3p6). When the core program `prog` starts,
whose objects are those of `OS` (`GlobalsR`), each at its pointer
`ptrs` gives (`hptrs`), there is a memory `m0` in which each object is an
allocation of its own whose bytes are all zero (`ZeroObjs`), and from
which the initializations of the surface semantics (`linitObjs`) and the
placement of the `const` objects in read-only storage (`lprotect`) give
the memory of start-up, which is small. The structure and union types
of the program define the type environment `E`, of types of nonzero
size, in which each object's types are (§6.2.1p4); the context has
them. The functions are at their pointers; their names are no object's. -/
theorem static_start {t : Target} {pf : Platform} {prog : Program} {ctx : Ctx Stmt} {m : Mem}
    {mainPtr : Pointer} (hs : PSane t.dataModel) {ptrs : String → Pointer}
    {FS : List (String × LFun)} {OS : List LObj}
    (hptrs : ∀ x p, ctx.globals.lookup x = some p → ptrs x = p)
    (hgr : GlobalsR t.dataModel ptrs FS OS prog.globals OS)
    {E : TypeEnv} (hco : defineAll t.dataModel prog.composites [] = some E)
    (hpos : ∀ ci ∈ E, 0 < ci.size) (hnd : (prog.funs.map (·.name)).Nodup)
    (hob : ∀ o ∈ OS, TExt o.σ.tags E ∧ ldeclOk t.dataModel o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitSOk t.dataModel o.σ o.ty i = true ∧
        lstaticOk o.σ.tags o.ty i = true)
    (hszs : ∀ o ∈ OS, o.init.isSome = true →
      t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofLong ∧
      t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofPointer)
    (hond : (OS.map (·.name)).Nodup)
    (hdisj : ∀ y ∈ prog.funs.map (·.name), ∀ o ∈ OS, y ≠ o.name)
    (hfn : ∀ g f, FS.lookup g = some f → g ∈ prog.funs.map (·.name))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) :
    ctx.dm = t.dataModel ∧ ctx.tenv = E ∧ ctx.platform = pf ∧
    ctx.funPtrs.lookup prog.main = some mainPtr ∧
    (∀ fd ∈ prog.funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd) ∧ GlobalsAt ptrs OS ctx ∧
    ∃ m0, ZeroObjs t.dataModel OS ptrs m0 ∧
      (allocObjs t.dataModel OS (emptyMem t.xlen pf)).bind
        (allocFuns (prog.funs.map (·.name))) = some m0 ∧
      ∀ m1, linitObjs t.dataModel ptrs OS m0 = .ok m1 →
      m = lprotect ptrs OS m1 ∧ Small t.dataModel ctx m := by
  have hgn : (prog.globals.map (·.name)).Nodup := by rw [hgr.names]; exact hond
  obtain ⟨hdm, htenv, hpf, -, hmp, hptr, m0, hsm0, hG, hGk, hGinj, -, hsa, hsm, hx0, hfk, hinit⟩ :=
    startProgram_globalsE hs hco hpos hnd hgn (fun g hg => by
      obtain ⟨o, ho, hn, hty, -⟩ := hgr.mem g hg
      obtain ⟨ht, hok, -⟩ := hob o ho
      simp only [ldeclOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨sz, al⟩, h1, h2⟩ := hok
      exact ⟨sz, al, by rw [hty]; exact sizeAlign_ext ht o.ty h1, h2⟩) hst
  -- each object is where the start-up put it
  have hat : ∀ o ∈ OS, ∃ g ∈ prog.globals, g.name = o.name ∧ g.ty = o.ty ∧ g.align = o.align ∧
      ctx.globals.lookup o.name = some (ptrs o.name) := by
    intro o ho
    obtain ⟨g, hg, hn, hty, hal⟩ := hgr.mem' o ho
    obtain ⟨p, -, -, -, -, h1, -⟩ := hG g hg
    refine ⟨g, hg, hn, hty, hal, ?_⟩
    rw [← hn, h1, hptrs _ _ h1]
  have hga : GlobalsAt ptrs OS ctx := fun o ho => by
    obtain ⟨-, -, -, -, -, h⟩ := hat o ho
    exact h
  have hzero : ZeroObjs t.dataModel OS ptrs m0 := by
    refine ⟨fun o ho => ?_, fun o ho o' ho' he => ?_⟩
    · obtain ⟨g, hg, hn, hty, hga', hl⟩ := hat o ho
      obtain ⟨p, id, a, sz, al, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hG g hg
      rw [hn, hl] at h1
      cases h1
      refine ⟨id, a, sz, al, h2, h3, h4, ?_, h6, h7, h8, h9, h10, by rw [← h4, LObj.al, ← hga']; exact h11, h12⟩
      obtain ⟨ht, hok, -⟩ := hob o ho
      simp only [ldeclOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨sz', al'⟩, h1, -⟩ := hok
      have h1' := sizeAlign_ext ht o.ty h1
      rw [← hty, h5] at h1'
      rw [h1, h1']
    · obtain ⟨g, hg, hn, -, -, hl⟩ := hat o ho
      have hl' := hga o' ho'
      obtain ⟨p, id, -, -, -, hp, hpid, -⟩ := hG g hg
      rw [hn, hl] at hp
      cases hp
      exact hGinj _ _ _ _ id hl hl' hpid (he.symm.trans hpid)
  have hinit' : (allocObjs t.dataModel OS (emptyMem t.xlen pf)).bind
      (allocFuns (prog.funs.map (·.name))) = some m0 := by
    rw [← allocGs_objs hgr (fun o ho => ?_)]
    · exact hinit
    obtain ⟨ht, hok, -⟩ := hob o ho
    simp only [ldeclOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hok
    obtain ⟨-, ⟨sz, al⟩, h1, -⟩ := hok
    rw [h1, sizeAlign_ext ht o.ty h1]
  refine ⟨hdm, htenv, hpf, hmp, hptr, hga, m0, hzero, hinit', fun m1 hl => ?_⟩
  have hfn' : ∀ g f, FS.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p := by
    intro g f hf
    obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 (hfn g f hf)
    obtain ⟨p, -, hp, -⟩ := hptr fd hfd
    exact ⟨p, hp⟩
  have hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none := by
    intro y q hq
    cases hy : ctx.globals.lookup y with
    | none => rfl
    | some p =>
      exfalso
      have h1 := hfk y q hq
      have h2 := hGk y p hy
      rw [hgr.names] at h2
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h2
      exact hdisj _ h1 o ho rfl
  have hs1 : storeAll t.dataModel ctx.globals ctx.funPtrs prog.globals m0 = .ok m1 :=
    linitObjs_storeAll hs hdm hszs hgf hga hfn'
      (fun o ho => (hob o ho).2) hzero.2 _ _ m0 m1 hgr
      (fun _ h => h) hond hsm0 hx0 (fun o ho => by
        obtain ⟨id, a, sz, al, h1, h2, h3, -, h5, h6, -⟩ := hzero.1 o ho
        exact ⟨id, a, h1, h2, h3, by rw [h5]; exact h6⟩) hl
  obtain ⟨m2, hs2, rfl⟩ := hsa
  rw [hs2] at hs1
  cases hs1
  rw [markRO_lprotect _ hgr hga] at hsm ⊢
  exact ⟨rfl, hsm⟩

/-- The end of a run (§5.1.2.2.3): when the core program starts and the
core call of its entry point gives `main`'s value, a value of `int`,
`runMain` gives it and `runProgram` exits with it. -/
theorem run_finish {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt} {m : Mem}
    {mainPtr : Pointer} (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) {v : SV} {m' : Mem}
    (hv : Fits t.dataModel (.int .int) v)
    (hN : ∃ N, ∀ n, N ≤ n →
      callFun ctx n mainType (.ptr mainPtr) [] m = .ok (toVal (.int .int) v, m')) :
    t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
      runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
        runProgram t prog n pf = .ok v.toInt := by
  obtain ⟨N, hN⟩ := hN
  obtain ⟨z, rfl, hz⟩ := Fits.int rfl hv
  refine ⟨hz, N, fun n hn => ?_⟩
  have e : runMain t prog pf n = .ok (.int .int (SV.int z).toInt, m') := by
    simp only [runMain, hst, bind, Except.bind]
    exact hN n hn
  refine ⟨e, ?_⟩
  simp only [runProgram, e, bind, Except.bind, exitStatus]

/-- The objects of the program, the functions and the object for the
arguments of `main`: their names are distinct, and none starts with
`Fp.pre` (§7.1.3p1). The core functions of a `main` with parameters are
the functions of the unit and `startFun`; its objects, those of the unit
and `argvObj`. -/
theorem args_names {frame : String → Nat} {ptrs : String → Pointer} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {funs : List FunDef}
    (hu : lunit dm frame ptrs { ids := fun _ => none } tu = some (fs, os))
    (hfn : funs.map (·.name) = fs.map (·.1)) :
    ((funs.map withRet0 ++ [startFun]).map (·.name)).Nodup ∧
    ((os ++ [argvObj]).map (·.name)).Nodup ∧
    (∀ y ∈ (funs.map withRet0 ++ [startFun]).map (·.name), ∀ o ∈ os ++ [argvObj], y ≠ o.name) ∧
    (∀ y ∈ (funs.map withRet0 ++ [startFun]).map (·.name), y.startsWith Fp.pre = false) ∧
    (∀ g f, fs.lookup g = some f → g ∈ (funs.map withRet0 ++ [startFun]).map (·.name)) := by
  have hnm : (funs.map withRet0 ++ [startFun]).map (·.name) = fs.map (·.1) ++ [".start"] := by
    rw [List.map_append, withRet0_names, hfn]; rfl
  rw [hnm]
  have hnd := lunit_names _ _ _ _ hu
  have himp := lunit_noImpl hu
  have hoimp := lunit_objImpl hu
  obtain ⟨hond, hdisj⟩ := lunit_distinct hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hnd, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact implName_start (himp a ha)
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨hond, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
    exact implName_argv (hoimp o ho)
  · intro y hy o ho
    rcases List.mem_append.1 hy with hy | hy <;> rcases List.mem_append.1 ho with ho | ho
    · exact hdisj y hy o ho
    · rw [List.mem_singleton] at ho; subst ho
      exact implName_argv (himp y hy)
    · rw [List.mem_singleton] at hy; subst hy
      exact (implName_start (hoimp o ho)).symm
    · rw [List.mem_singleton] at hy ho; subst hy ho
      decide
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact implName_fp (himp y hy)
    · rw [List.mem_singleton] at hy; subst hy
      decide
  · intro g f hf
    exact List.mem_append_left _ (lookup_mem_keys hf)

theorem withRet0_ret (fd : FunDef) : (withRet0 fd).ret = fd.ret := by
  unfold withRet0; split <;> rfl

theorem withRet0_params (fd : FunDef) : (withRet0 fd).params = fd.params := by
  unfold withRet0; split <;> rfl

/-- The facts `elabUnit_progG` gives of the core functions, as `CoreFuns`
takes them, for the functions `withRet0` gives: each returns as the
function it is made from (`withRet0_agree`). -/
theorem withRet0_facts {E : TypeEnv} {ptrs : String → Pointer} {fs : List (String × LFun)}
    {os : List LObj} {funs : List FunDef}
    (hel : ∀ fd ∈ funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = E → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env (sigsOf fs) call' qs st pf) .int ctx (benv fd.params qs []) fd.body (.compound f.body)) :
    ∀ fd ∈ funs.map withRet0, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
        ctx.dm = dm → ctx.tenv = E → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeRet dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.body (.compound f.body) := by
  intro fd hfd
  obtain ⟨fd0, hfd0, rfl⟩ := List.mem_map.1 hfd
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := hel fd0 hfd0
  rw [withRet0_name, withRet0_ret, withRet0_params]
  exact ⟨f, h1, h2, h3, h4, fun ctx call' a b c d st hst pf hpf qs hq => withRet0_agree (h5 ctx call' a b c d st hst pf hpf qs hq).ret⟩

/-- The facts `elabUnit_progG` gives of the core functions: their bodies
agree with the bodies of the functions wherever the objects are at
their pointers, the types are `E` and the core calls compute the calls
(`AgreeL`). -/
def ElFacts (dm : DataModel) (E : TypeEnv) (ptrs : String → Pointer)
    (fs : List (String × LFun)) (os : List LObj) (funs : List FunDef) : Prop :=
  ∀ fd ∈ funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
    fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
    ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (Option SV × Mem)),
      ctx.dm = dm → ctx.tenv = E → GlobalsAt ptrs os ctx →
      (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
        CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
      ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
        AgreeL dm (f.env (sigsOf fs) call' qs st pf) .int ctx (benv fd.params qs []) fd.body (.compound f.body)

/-- The core function `main`, when it is the core's `main`, completes
as the body of `main` does, and so returns 0 (§5.1.2.2.3p1). -/
theorem elFacts_end {ptrs : String → Pointer} {fs : List (String × LFun)} {os : List LObj}
    {funs : List FunDef} {E : TypeEnv} (hel : ElFacts dm E ptrs fs os funs) {ctx : Ctx Stmt}
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = E) (hga : GlobalsAt ptrs os ctx) (hmn : ctx.mainName = "main") :
    ∀ fd ∈ funs, fd.name = "main" → ∀ f, fs.lookup fd.name = some f →
      ∀ call' : String → List SV → Mem → Except Err (Option SV × Mem),
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeEnd dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.name fd.body
            (.compound f.body) := by
  intro fd hfd hn f hf call' hok st hst pf hpf qs hq
  obtain ⟨f', h1, -, -, -, h5⟩ := hel fd hfd
  rw [hf] at h1
  cases h1
  exact (h5 ctx call' hdm htenv hga hok st hst pf hpf qs hq).agreeEnd (by rw [hn, hmn])

/-- A core function other than `main` completes as the body of its
function does (§6.9.1p12). -/
theorem elFacts_norm {ptrs : String → Pointer} {fs : List (String × LFun)} {os : List LObj}
    {funs : List FunDef} {E : TypeEnv} (hel : ElFacts dm E ptrs fs os funs) {ctx : Ctx Stmt}
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = E) (hga : GlobalsAt ptrs os ctx) :
    ∀ fd ∈ funs, fd.name ≠ "main" → ∀ f, fs.lookup fd.name = some f →
      ∀ call' : String → List SV → Mem → Except Err (Option SV × Mem),
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeNorm dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.body (.compound f.body) := by
  intro fd hfd _ f hf call' hok st hst pf hpf qs hq
  obtain ⟨f', h1, -, -, -, h5⟩ := hel fd hfd
  rw [hf] at h1
  cases h1
  exact (h5 ctx call' hdm htenv hga hok st hst pf hpf qs hq).agreeNorm

/-- `withRet0` changes no function other than `main`. -/
theorem withRet0_norm {ptrs : String → Pointer} {fs : List (String × LFun)} {os : List LObj}
    {funs : List FunDef} {E : TypeEnv} (hel : ElFacts dm E ptrs fs os funs) {ctx : Ctx Stmt}
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = E) (hga : GlobalsAt ptrs os ctx) :
    ∀ fd ∈ funs.map withRet0, fd.name ≠ "main" → ∀ f, fs.lookup fd.name = some f →
      ∀ call' : String → List SV → Mem → Except Err (Option SV × Mem),
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeNorm dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.body (.compound f.body) := by
  intro fd hfd hn
  obtain ⟨fd0, hfd0, rfl⟩ := List.mem_map.1 hfd
  have e : withRet0 fd0 = fd0 := by
    rw [withRet0_name] at hn
    simp [withRet0, hn]
  rw [e] at hn ⊢
  exact elFacts_norm hel hdm htenv hga fd0 hfd0 hn

/-- `main`, which `withRet0` ends with `return 0;`, returns 0 where its
body completes (§5.1.2.2.3p1). -/
theorem withRet0_end {ptrs : String → Pointer} {fs : List (String × LFun)} {os : List LObj}
    {funs : List FunDef} {E : TypeEnv} (hel : ElFacts dm E ptrs fs os funs) {ctx : Ctx Stmt}
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = E) (hga : GlobalsAt ptrs os ctx) (h0 : ctx.dm.inRange .int 0) :
    ∀ fd ∈ funs.map withRet0, fd.name = "main" → ∀ f, fs.lookup fd.name = some f →
      ∀ call' : String → List SV → Mem → Except Err (Option SV × Mem),
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ st : FpStore, StoreOk ctx st → ∀ pf : Platform, DevOk pf ctx.platform → ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeEnd dm (f.env (sigsOf fs) call' qs st pf) ctx (benv fd.params qs []) fd.name fd.body
            (.compound f.body) := by
  intro fd hfd hn f hf call' hok st hst pf hpf qs hq
  obtain ⟨fd0, hfd0, rfl⟩ := List.mem_map.1 hfd
  rw [withRet0_name] at hn hf ⊢
  rw [withRet0_params]
  obtain ⟨f', h1, -, -, -, h5⟩ := hel fd0 hfd0
  rw [hf] at h1
  cases h1
  have hb : (withRet0 fd0).body = .seq fd0.body (Stmt.return (some (.intConst .int 0))) := by
    simp [withRet0, hn]
  rw [hb]
  exact (h5 ctx call' hdm htenv hga hok st hst pf hpf qs hq).agreeEnd_ret0 h0

/-- The core's `main` is the entry point of the program (§5.1.2.2.1). -/
theorem startProgram_mainName {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt}
    {m : Mem} {mainPtr : Pointer} (h : startProgram t prog pf = .ok (ctx, m, mainPtr)) :
    ctx.mainName = prog.main := by
  unfold startProgram initProgram at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i v hv
  split at h <;> cases h
  split at hv
  · cases hv
  · cases hv
    rfl

/-- `elabUnit_runStatic`, with the memory the core start-up gives: the
memory `m0` the program starts with (`InitMem`, which no other memory
is), from which the surface semantics, once it initializes the objects
(`linitObjs`) and protects the `const` ones (`lprotect`), has the memory
of the core start-up. -/
theorem elabUnit_runStaticM {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame) :
    ∃ m0, InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0 ∧
      ZeroObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
        (fun x => (ctx.globals.lookup x).getD default) m0 ∧
      (∀ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 →
        m = lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) ∧
      ∀ v m', ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
                 startFrame := frame ".start" } : LProg).RunsFrom
          t.dataModel (fun x => (ctx.globals.lookup x).getD default) m0 v m' →
        t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
          runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
            runProgram t prog n pf = .ok v.toInt := by
  have hsz : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofLong := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  have hszp : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofPointer := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  generalize hptrs : (fun x => (ctx.globals.lookup x).getD default) = ptrs at hu ⊢
  have hptrs' : ∀ x p, ctx.globals.lookup x = some p → ptrs x = p := fun x p h => by
    rw [← hptrs]; simp [h]
  obtain ⟨E, hco, hpos, -, hft, hot, f, hfm, hret, funs, hfnames, hel, hcase⟩ :=
    elabUnit_progG hs frame ptrs hu hmain he
  have hob := lunit_objs hu
  have hft' : ∀ g f, fs.lookup g = some f → TExt f.σ.tags E ∧ ∀ ci ∈ f.σ.tags, 0 < ci.size :=
    fun g f hf =>
    hft (g, f) (lookup_mem hf)
  rw [hfm]
  rcases hcase with ⟨hp, hgr, hmn, hfuns⟩ | ⟨hp, gs, hgr, hgl, hmn, hfuns⟩
  · -- `int main(void)`
    have hE : argvObjs (some f) = [] := by simp [argvObjs, hp]
    have hsf : startFuns fs = prog.funs.map (·.name) := by
      rw [hfuns, hfnames]; simp [startFuns, hfm, hp]
    rw [hE, List.append_nil, hsf]
    obtain ⟨hond, hdisj⟩ := lunit_distinct hu
    obtain ⟨hdm, htenv, hpf, hmp, hptr, hga, m0, hzero, hinit, hrun⟩ := static_start hs hptrs' hgr hco
      hpos (by rw [hfuns, hfnames]; exact lunit_names _ _ _ _ hu)
      (fun o ho => ⟨hot o ho, (hob o ho).1, (hob o ho).2⟩)
      (fun _ _ _ => ⟨hsz, hszp⟩) hond (by rw [hfuns, hfnames]; exact hdisj)
      (fun g f hf => by rw [hfuns, hfnames]; exact lookup_mem_keys hf) hst
    refine ⟨m0, hinit, hzero, fun m1 hl => (hrun m1 hl).1, fun v m' hr => ?_⟩
    obtain ⟨m1, hl, hret'⟩ := hr
    obtain ⟨rfl, hsm⟩ := hrun m1 hl
    have hcf := coreFuns_ofG hfnames (fun fd hfd => hptr fd (by rw [hfuns]; exact hfd))
      (fun fd hfd => by
        obtain ⟨f, h1, h2, h3, h4, h5⟩ := hel fd hfd
        exact ⟨f, h1, h2, h3, h4, fun ctx call' a b c d st hst pf hpf qs hq => (h5 ctx call' a b c d st hst pf hpf qs hq).ret⟩)
      (elFacts_end hel hdm htenv hga (by rw [startProgram_mainName hst, hmn]))
      (elFacts_norm hel hdm htenv hga) hdm htenv hga
    obtain ⟨hv, hN⟩ := prog_main hs hdm hu hft' hcf rfl (by rw [hpf, hfr]) (by rw [hpf])
      htenv storeOk_none (DevOk.none _) ⟨f, hfm, hret, hp⟩ hsm hret'
    rw [show corePtr ctx "main" = mainPtr by simp [corePtr, ← hmn, hmp]] at hN
    exact run_finish hst hv hN
  · -- `int main(int argc, char **argv)`
    have hE : argvObjs (some f) = [argvObj] := by
      have : f.params ≠ [] := fun h => by rw [h] at hp; cases hp
      simp [argvObjs, this]
    have hsf : startFuns fs = prog.funs.map (·.name) := by
      have : f.params ≠ [] := fun h => by rw [h] at hp; cases hp
      rw [hfuns, List.map_append, withRet0_names, hfnames]
      simp [startFuns, hfm, this, startFun]
    rw [hE, hsf]
    obtain ⟨hnd, hond, hdisj, -, hfn⟩ := args_names hu hfnames
    have hgr' : GlobalsR t.dataModel ptrs fs (os ++ [argvObj]) prog.globals (os ++ [argvObj]) := by
      rw [hgl]; exact (hgr.append globalsR_argv).mono fun o ho => List.mem_append_left _ ho
    obtain ⟨hdm, htenv, hpf, hmp, hptr, hga, m0, hzero, hinit, hrun⟩ := static_start hs hptrs' hgr' hco
      hpos (by rw [hfuns]; exact hnd)
      (fun o ho => by
        rcases List.mem_append.1 ho with ho | ho
        · exact ⟨hot o ho, (hob o ho).1, (hob o ho).2⟩
        · rw [List.mem_singleton] at ho
          subst ho
          exact argvObj_ok (main_ptrBound hu hfm hp) E)
      (fun _ _ _ => ⟨hsz, hszp⟩) hond (by rw [hfuns]; exact hdisj)
      (fun g f hf => by rw [hfuns]; exact hfn g f hf) hst
    have hnone : ∀ o ∈ [argvObj], o.init = none := by simp [argvObj]
    have hconst : ∀ o ∈ [argvObj], o.const = false := by simp [argvObj]
    refine ⟨m0, hinit, hzero, fun m1 hl => ?_, fun v m' hr => ?_⟩
    · have := (hrun m1 (by rw [linitObjs_append _ _ hnone]; exact hl)).1
      rwa [lprotect_append _ _ _ hconst] at this
    obtain ⟨m1, hl, hret'⟩ := hr
    obtain ⟨rfl, hsm⟩ := hrun m1 (by rw [linitObjs_append _ _ hnone]; exact hl)
    rw [lprotect_append _ _ _ hconst] at hsm hst
    have hcf := coreFuns_ofG (by rw [withRet0_names]; exact hfnames)
      (fun fd hfd => hptr fd (by rw [hfuns]; exact List.mem_append_left _ hfd))
      (withRet0_facts hel)
      (withRet0_end hel hdm htenv (fun o ho => hga o (List.mem_append_left _ ho))
        (by rw [hdm]; exact inRange_zero hs.sane _))
      (withRet0_norm hel hdm htenv fun o ho => hga o (List.mem_append_left _ ho))
      hdm htenv fun o ho => hga o (List.mem_append_left _ ho)
    obtain ⟨sp, id, hsp, hspid, hsf⟩ := hptr startFun (by rw [hfuns]; simp)
    obtain ⟨hv, hN⟩ := start_call hs hdm hu hft' hcf rfl (by rw [hpf, hfr]) (by rw [hpf]) rfl
      htenv storeOk_none (DevOk.none _) hfm hret hp hsp hspid hsf (hga argvObj (by simp)) hsm hret'
    have hsp' : ctx.funPtrs.lookup ".start" = some sp := hsp
    rw [hmn, hsp'] at hmp
    cases hmp
    exact run_finish hst hv hN

/-- **The elaborator proved on programs with objects of static storage
duration.** A translation unit of function definitions, declarations of
functions and definitions of objects with static storage duration of the
fragment, `const`-qualified or not, of structure and union types defined
among them at file scope, each in scope after its definition (`lunit`,
§6.9.1, §6.9.2, §6.7.6.3, §6.7.3, §6.7.2.1, §6.2.1p4, p7), once each
declaration and member declaration has one declarator (`Ast.splitUnit`,
§6.7p1, §6.7.2.1p1, §6.7.6p3), with `int main(void)` or `int main(int argc, char **argv)`
(§5.1.2.2.1p1), means what the core program the elaborator gives for it
computes (§5.1.1.2, §5.1.2.2), on the targets' data models (`size_t` is
`unsigned long`, of the size of a pointer), when `main` returns.

When the core program starts (the start-up may fail on a lack of memory,
§5.2.4.1), the objects are where the core start-up puts them
(`ctx.globals`). The memory the program starts with is defined from the
translation unit and the platform alone (`InitMem`, §5.1.2p1,
§6.2.4p2, p3, §6.7.9p10): from a memory with nothing in it, no call in
progress and nothing observed, each object, and the object for the
arguments of `main` if it has parameters (`argvObj`, §5.1.2.2.1p2), is
an allocation of its own whose bytes are all zero, placed by the
platform, then each function. There is such a memory, and only one (the
first conjunct; `InitMem` is a function of the unit and the platform).
For every memory `m0` that is it: each object is at its pointer in it
(`ZeroObjs`), and whenever the program, started from `m0`, initializes
its objects (§5.1.2p1, §6.7.9), places the `const` ones in read-only
storage (§6.7.3p6) and `main` returns `v` (`LProg.RunsFrom`, at some
depth of calls; with parameters, `main` is called with `argc` 0 and
`argv` pointing to that object, from a start-up whose frame takes the
room `frame ".start"`), the core program returns `v` from `main`, a
value of `int`, with the same memory, and exits with it (§5.1.2.2.3),
with enough fuel.

The theorem is about the executions of the source in which `main`
returns, in one direction: it says nothing of executions that diverge,
that have undefined behaviour, or whose start-up runs out of memory, and
nothing of what the core program does when the source has no execution
that returns. That the hypothesis `RunsFrom` is satisfiable, so that the
theorem is not vacuous, is shown on concrete programs in
`safecc_tests/Witness.lean`, which derive `runProgram` results from it.
The memory is quantified universally, so it cannot be chosen to make
`RunsFrom` fail (as a memory with its frames in use would). -/
theorem elabUnit_runStatic {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame) :
    (∃ m0, InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0) ∧
    ∀ m0, InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0 →
      ZeroObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
        (fun x => (ctx.globals.lookup x).getD default) m0 ∧
      ∀ v m', ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
                 startFrame := frame ".start" } : LProg).RunsFrom
          t.dataModel (fun x => (ctx.globals.lookup x).getD default) m0 v m' →
        t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
          runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
            runProgram t prog n pf = .ok v.toInt := by
  obtain ⟨m0, hi, h1, -, h3⟩ := elabUnit_runStaticM hs hdmt hu hmain he hst hfr
  refine ⟨⟨m0, hi⟩, fun m0' hi' => ?_⟩
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  exact ⟨h1, h3⟩

/-- **The elaborator proved on programs of functions.** (Only the
executions in which `main` returns, in one direction: nothing is said of
divergence or undefined behaviour; the memory `m` the hypothesis `hr`
starts from is the core start-up's, which `elabUnit_run_mem` shows is the
memory the program starts with, `InitMem`, defined from the source.) A translation
unit of function definitions and declarations of functions of the
fragment, without objects of its own (`lunit`, §6.9.1, §6.7.6.3), with `int
main(void)` or `int main(int argc, char **argv)` (§5.1.2.2.1p1), means
what the core program the elaborator gives for it computes (§5.1.1.2,
§5.1.2.2): when the core program starts (the start-up may fail on a lack
of memory, §5.2.4.1) and `main` returns `v` in the surface semantics
(`LProg.Returns`, at some depth of calls; with parameters, `main` is
called with `argc` 0 and `argv` pointing to the object for the arguments
where the start-up put it, §5.1.2.2.1p2, from a start-up whose frame
takes the room `frame ".start"`), the core program returns `v` from
`main`, a value of `int`, and exits with it (§5.1.2.2.3), with enough
fuel. -/
theorem elabUnit_run {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {prog : Program} {used : List String}
    {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) =
        some (fs, []))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame)
    {v : SV} {m' : Mem}
    (hr : ({ LProg.ofList fs pf.frameRoom with startFrame := frame ".start" } : LProg).Returns
      t.dataModel ((ctx.globals.lookup ".argv").getD default) m v m') :
    t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
      runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
        runProgram t prog n pf = .ok v.toInt := by
  change lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default) _ _ =
    some (fs, []) at hu
  change LProg.Returns _ _ ((fun x => (ctx.globals.lookup x).getD default) ".argv") m v m' at hr
  generalize hptrs : (fun x => (ctx.globals.lookup x).getD default) = ptrs at hu hr
  generalize hos : ([] : List LObj) = os at hu
  have hptrs' : ∀ x p, ctx.globals.lookup x = some p → ptrs x = p := fun x p h => by
    rw [← hptrs]; simp [h]
  have hnone : ∀ o ∈ os, o.init = none := by rw [← hos]; simp
  have hconst : ∀ o ∈ os, o.const = false := by rw [← hos]; simp
  have hprot : ∀ m, lprotect ptrs os m = m := fun m => by rw [← hos]; simp [lprotect]
  obtain ⟨E, hco, hpos, -, hft, hot, f, hfm, hret, funs, hfnames, hel, hcase⟩ :=
    elabUnit_progG hs frame ptrs hu hmain he
  have hob := lunit_objs hu
  have hft' : ∀ g f, fs.lookup g = some f → TExt f.σ.tags E ∧ ∀ ci ∈ f.σ.tags, 0 < ci.size :=
    fun g f hf =>
    hft (g, f) (lookup_mem hf)
  rcases hcase with ⟨hp, hgr, hmn, hfuns⟩ | ⟨hp, gs, hgr, hgl, hmn, hfuns⟩
  · -- `int main(void)`
    obtain ⟨hond, hdisj⟩ := lunit_distinct hu
    obtain ⟨hdm, htenv, hpf, hmp, hptr, hga, m0, -, -, hrun⟩ := static_start hs hptrs' hgr hco
      hpos (by rw [hfuns, hfnames]; exact lunit_names _ _ _ _ hu)
      (fun o ho => ⟨hot o ho, (hob o ho).1, (hob o ho).2⟩)
      (fun o ho h => by rw [hnone o ho] at h; cases h) hond (by rw [hfuns, hfnames]; exact hdisj)
      (fun g f hf => by rw [hfuns, hfnames]; exact lookup_mem_keys hf) hst
    obtain ⟨hm, hsm⟩ := hrun m0 (linitObjs_none _ _ _ hnone)
    rw [hprot] at hm
    subst hm
    have hcf := coreFuns_ofG hfnames (fun fd hfd => hptr fd (by rw [hfuns]; exact hfd))
      (fun fd hfd => by
        obtain ⟨f, h1, h2, h3, h4, h5⟩ := hel fd hfd
        exact ⟨f, h1, h2, h3, h4, fun ctx call' a b c d st hst pf hpf qs hq => (h5 ctx call' a b c d st hst pf hpf qs hq).ret⟩)
      (elFacts_end hel hdm htenv hga (by rw [startProgram_mainName hst, hmn]))
      (elFacts_norm hel hdm htenv hga) hdm htenv hga
    obtain ⟨hv, hN⟩ := prog_main hs hdm hu hft' hcf rfl (by rw [hpf, hfr]) (by rw [hpf]; rfl)
      htenv storeOk_none (DevOk.none _) ⟨f, hfm, hret, hp⟩ hsm hr
    rw [show corePtr ctx "main" = mainPtr by simp [corePtr, ← hmn, hmp]] at hN
    exact run_finish hst hv hN
  · -- `int main(int argc, char **argv)`
    obtain ⟨hnd, hond, hdisj, -, hfn⟩ := args_names hu hfnames
    have hgr' : GlobalsR t.dataModel ptrs fs (os ++ [argvObj]) prog.globals (os ++ [argvObj]) := by
      rw [hgl]; exact (hgr.append globalsR_argv).mono fun o ho => List.mem_append_left _ ho
    obtain ⟨hdm, htenv, hpf, hmp, hptr, hga, m0, -, -, hrun⟩ := static_start hs hptrs' hgr' hco
      hpos (by rw [hfuns]; exact hnd)
      (fun o ho => by
        rcases List.mem_append.1 ho with ho | ho
        · exact ⟨hot o ho, (hob o ho).1, (hob o ho).2⟩
        · rw [List.mem_singleton] at ho
          subst ho
          exact argvObj_ok (main_ptrBound hu hfm hp) E)
      (fun o ho h => by
        rcases List.mem_append.1 ho with ho | ho
        · rw [hnone o ho] at h; cases h
        · rw [List.mem_singleton] at ho; subst ho; cases h)
      hond (by rw [hfuns]; exact hdisj)
      (fun g f hf => by rw [hfuns]; exact hfn g f hf) hst
    have hnone' : ∀ o ∈ os ++ [argvObj], o.init = none := by
      intro o ho
      rcases List.mem_append.1 ho with ho | ho
      · exact hnone o ho
      · rw [List.mem_singleton] at ho; subst ho; rfl
    have hconst' : ∀ o ∈ [argvObj], o.const = false := by simp [argvObj]
    obtain ⟨hm, hsm⟩ := hrun m0 (linitObjs_none _ _ _ hnone')
    rw [lprotect_append _ _ _ hconst', hprot] at hm
    subst hm
    have hga' : GlobalsAt ptrs os ctx := fun o ho => hga o (List.mem_append_left _ ho)
    have hcf := coreFuns_ofG (by rw [withRet0_names]; exact hfnames)
      (fun fd hfd => hptr fd (by rw [hfuns]; exact List.mem_append_left _ hfd))
      (withRet0_facts hel)
      (withRet0_end hel hdm htenv hga' (by rw [hdm]; exact inRange_zero hs.sane _))
      (withRet0_norm hel hdm htenv hga') hdm htenv hga'
    obtain ⟨sp, id, hsp, hspid, hsf⟩ := hptr startFun (by rw [hfuns]; simp)
    obtain ⟨hv, hN⟩ := start_call hs hdm hu hft' hcf rfl (by rw [hpf, hfr]) (by rw [hpf]; rfl)
      rfl htenv storeOk_none (DevOk.none _) hfm hret hp hsp hspid hsf (hga argvObj (by simp)) hsm hr
    have hsp' : ctx.funPtrs.lookup ".start" = some sp := hsp
    rw [hmn, hsp'] at hmp
    cases hmp
    exact run_finish hst hv hN

/-- The memory `elabUnit_run` starts `main` from, the core start-up's,
is the memory the program starts with (`InitMem`, §5.1.2p1, §6.2.4p3,
§6.7.9p10), defined from the translation unit and the platform: its
only object is that for
the arguments of `main` if it has parameters (§5.1.2.2.1p2), which has no
initializer and is not `const`, so its initialization and
protection change nothing. -/
theorem elabUnit_run_mem {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {prog : Program} {used : List String}
    {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) =
        some (fs, []))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame) :
    (∃ m0, InitMem t.dataModel t.xlen pf
      (argvObjs (fs.lookup "main"))
      (startFuns fs) m0) ∧
    ∀ m0, InitMem t.dataModel t.xlen pf
      (argvObjs (fs.lookup "main"))
      (startFuns fs) m0 → m = m0 := by
  obtain ⟨m0, hi, -, hm, -⟩ := elabUnit_runStaticM hs hdmt hu hmain he hst hfr
  refine ⟨⟨m0, hi⟩, fun m0' hi' => ?_⟩
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  have := hm m0' (linitObjs_none _ _ _ (by simp))
  rw [this]
  simp [lprotect]

/-- `elabUnit_runStatic` with the hypothesis on the unit itself, as
before declarations were given one declarator each: `lunit` takes the
`Ast.splitUnit` of each unit it takes (`lunit_splitUnit`), so the
theorem on the `Ast.splitUnit` is at least as strong. -/
theorem elabUnit_runStatic' {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } tu = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame) :
    (∃ m0, InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0) ∧
    ∀ m0, InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0 →
      ZeroObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
        (fun x => (ctx.globals.lookup x).getD default) m0 ∧
      ∀ v m', ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
                 startFrame := frame ".start" } : LProg).RunsFrom
          t.dataModel (fun x => (ctx.globals.lookup x).getD default) m0 v m' →
        t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
          runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
            runProgram t prog n pf = .ok v.toInt :=
  elabUnit_runStatic hs hdmt (lunit_splitUnit hu) hmain he hst hfr

/-- `elabUnit_run` with the hypothesis on the unit itself
(`lunit_splitUnit`), as `elabUnit_runStatic'`. -/
theorem elabUnit_run' {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {prog : Program} {used : List String}
    {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } tu =
        some (fs, []))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame)
    {v : SV} {m' : Mem}
    (hr : ({ LProg.ofList fs pf.frameRoom with startFrame := frame ".start" } : LProg).Returns
      t.dataModel ((ctx.globals.lookup ".argv").getD default) m v m') :
    t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
      runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
        runProgram t prog n pf = .ok v.toInt :=
  elabUnit_run hs (lunit_splitUnit hu) hmain he hst hfr hr

end safecc.Front.Sem
