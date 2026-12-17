-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabProg
import safecc.Front.Sem.ElabStatic
import safecc.Front.Sem.ElabUnit

/-!
# The elaborator proved on programs with objects of static storage duration

What a translation unit of the fragment with objects of static storage
duration returns from `main`, the core program the elaborator gives
returns (`elabUnit_runStatic`). The start-up of the core program
allocates each object zero-filled (`startProgram_globals`, §6.7.9p10),
which is a layout the surface semantics may start from (`ZeroObjs`); the
start-up's stores of the constant initializers make the memory that the
initializations of the surface semantics make (`linitObjs`,
`staticInit_stores`); start-up then places the `const` objects in
read-only storage, as the surface semantics does (`markRO_lprotect`,
§6.7.3p6); and from there the core call of `main` computes what `main`
returns (`prog_main`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab

variable {dm : DataModel}

/-! ## The initializations do not depend on the return type -/

section
variable (σ : PEnv) (r : CType)

theorem qconv_ret : qconv dm { σ with ret := r } = qconv dm σ := rfl
theorem padd_ret : padd dm { σ with ret := r } = padd dm σ := rfl
theorem pdiff_ret : pdiff dm { σ with ret := r } = pdiff dm σ := rfl
theorem pstore_ret : pstore dm { σ with ret := r } = pstore dm σ := rfl
theorem lconv_ret : lconv dm { σ with ret := r } = lconv dm σ := rfl
theorem qstore_ret : qstore dm { σ with ret := r } = qstore dm σ := rfl
theorem qupd_ret : qupd dm { σ with ret := r } = qupd dm σ := rfl
theorem lstore_ret : lstore dm { σ with ret := r } = lstore dm σ := rfl
theorem lelem_ret : lelem dm { σ with ret := r } = lelem dm σ := rfl

/-- The evaluation of an expression does not depend on the return type of
the function it is in: only a `return` statement converts to it
(§6.8.6.4p3). -/
theorem qrun_ret (m : Mem) (e : Ast.Expr) : qrun dm { σ with ret := r } m e = qrun dm σ m e := by
  induction m, e using qrun.induct (dm := dm) (σ := σ)
    (motive_2 := fun m as ts => qrunArgs dm { σ with ret := r } m as ts = qrunArgs dm σ m as ts) <;>
    first
    | rfl
    | (rw [qrun.eq_def, qrun.eq_def] <;> simp_all [qty_ret, qconv_ret, padd_ret, pdiff_ret,
        pstore_ret, lconv_ret, qstore_ret, qupd_ret]; done)
    | (rw [qrunArgs.eq_def, qrunArgs.eq_def] <;> simp_all [qty_ret, qconv_ret]; done)

theorem qval_ret : qval dm { σ with ret := r } = qval dm σ := by
  funext m e; simp only [qval, qrun_ret, qty_ret, qconv_ret]

/-- The initialization of an object does not depend on the return type of
the function it is in (§6.7.9p11, §6.8.6.4p3). -/
theorem linitI_ret (m : Mem) (t : CType) (p : Pointer) (i : Ast.Init) :
    linitI dm { σ with ret := r } m t p i = linitI dm σ m t p i := by
  have h1 : lzeros dm { σ with ret := r } = lzeros dm σ := by
    funext t p is; induction is <;> funext m <;> simp_all [lzeros, lstore_ret, lelem_ret]
  have h2 : linits dm { σ with ret := r } = linits dm σ := by
    funext t p i es
    induction es generalizing i <;> funext m <;> simp_all [linits, lstore_ret, lelem_ret, qval_ret]
  have h3 : lmzeros dm { σ with ret := r } = lmzeros dm σ := by
    funext p mos; induction mos <;> funext m <;> simp_all [lmzeros, lstore_ret]
  have h4 : lminits dm { σ with ret := r } = lminits dm σ := by
    funext p mos es
    induction mos generalizing es <;> cases es <;> funext m <;> simp_all [lminits, lstore_ret, qval_ret]
  cases i <;> simp only [linitI, linit, lstore_ret, qval_ret, h1, h2, h3, h4]

end

/-! ## The identifiers of a translation unit -/

theorem bind_ids_ne {σ : PEnv} {x y : String} {d : PDen} (h : y ≠ x) :
    (σ.bind x d).ids y = σ.ids y := by
  simp [PEnv.bind, h]

theorem bind_ids_self {σ : PEnv} {x : String} {d : PDen} : (σ.bind x d).ids x = some d := by
  simp [PEnv.bind]

/-- The objects of a translation unit are declared by no declaration
before it (§6.9.2, the identifiers of the fragment's units). -/
theorem lunit_objFresh {frame : String → Nat} {ptrs : String → Pointer} :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) → ∀ o ∈ os, σ.ids o.name = none
  | _, [], fs, os, h, o, ho => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; simp at ho
  | σ, .decl _ dcl :: rest, fs, os, h, o, ho => by
    simp only [lunit] at h
    split at h
    · rename_i x ret tys _
      split at h
      · rename_i hn
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · split at h2
          · cases h2
            have := lunit_objFresh h1 o ho
            by_cases e : o.name = x
            · rw [e, bind_ids_self] at this; cases this
            · rwa [bind_ids_ne e] at this
          · cases h2
        · cases h2
      · split at h
        · exact lunit_objFresh h o ho
        · cases h
    · split at h
      · rename_i x t c init _
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          rcases List.mem_cons.1 ho with rfl | ho
          · simpa using hc.1.1
          · have := lunit_objFresh h1 o ho
            by_cases e : o.name = x
            · rw [e, bind_ids_self] at this; cases this
            · rwa [bind_ids_ne e] at this
        · cases h
      · cases h
  | σ, .fn _ specs d [] body :: rest, fs, os, h, o, ho => by
    simp only [lunit] at h
    split at h
    · rename_i x ret params _
      split at h
      · obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have := lunit_objFresh h1 o ho
          by_cases e : o.name = x
          · rw [e, bind_ids_self] at this; cases this
          · rwa [bind_ids_ne e] at this
      · cases h
    · cases h
  | _, .fn _ _ _ (_ :: _) _ :: _, _, _, h, _, _ => by simp [lunit] at h

/-- The functions a translation unit defines are declared by no
declaration before it, or as functions (§6.9.1, §6.2.2p2). -/
theorem lunit_funFresh {frame : String → Nat} {ptrs : String → Pointer} :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) →
      ∀ y ∈ fs.map (·.1), σ.ids y = none ∨ ∃ r ps, σ.ids y = some (.fn y r ps)
  | _, [], fs, os, h, y, hy => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; simp at hy
  | σ, .decl _ dcl :: rest, fs, os, h, y, hy => by
    simp only [lunit] at h
    split at h
    · rename_i x ret tys _
      split at h
      · rename_i hn
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · split at h2
          · cases h2
            have := lunit_funFresh h1 y hy
            by_cases e : y = x
            · subst e; exact .inl (by simpa using hn)
            · rwa [bind_ids_ne e] at this
          · cases h2
        · cases h2
      · split at h
        · exact lunit_funFresh h y hy
        · cases h
    · split at h
      · rename_i x t c init _
        split at h
        · obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have := lunit_funFresh h1 y hy
          by_cases e : y = x
          · subst e; rw [bind_ids_self] at this
            rcases this with h | ⟨_, _, h⟩ <;> cases h
          · rwa [bind_ids_ne e] at this
        · cases h
      · cases h
  | σ, .fn _ specs d [] body :: rest, fs, os, h, y, hy => by
    simp only [lunit] at h
    split at h
    · rename_i x ret params _
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        have hx : σ.ids x = none ∨ ∃ r ps, σ.ids x = some (.fn x r ps) := by
          rcases hc.1 with hn | hd
          · exact .inl (by simpa using hn)
          · right
            simp only [ldeclared] at hd
            split at hd
            · rename_i y' r ts he
              simp only [decide_eq_true_eq] at hd
              obtain ⟨rfl, -, -⟩ := hd
              exact ⟨r, ts, he⟩
            · cases hd
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          by_cases e : y = x
          · subst e; exact hx
          · have hy' : y ∈ r.1.map (·.1) := by
              simp only [List.map_cons, List.mem_cons] at hy
              exact hy.resolve_left e
            have := lunit_funFresh h1 y hy'
            rwa [bind_ids_ne e] at this
      · cases h
    · cases h
  | _, .fn _ _ _ (_ :: _) _ :: _, _, _, h, _, _ => by simp [lunit] at h

/-- No function of a translation unit of the fragment has an identifier
that starts with `Fp.pre`, which the implementation reserves for its
floating helper functions (§7.1.3p1). -/
theorem lunit_noFp {frame : String → Nat} {ptrs : String → Pointer} :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) → ∀ y ∈ fs.map (·.1), y.startsWith Fp.pre = false
  | _, [], fs, os, h, y, hy => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; simp at hy
  | σ, .decl _ dcl :: rest, fs, os, h, y, hy => by
    simp only [lunit] at h
    split at h
    · split at h
      · obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · split at h2
          · cases h2
            exact lunit_noFp h1 y hy
          · cases h2
        · cases h2
      · split at h
        · exact lunit_noFp h y hy
        · cases h
    · split at h
      · split at h
        · obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact lunit_noFp h1 y hy
        · cases h
      · cases h
  | σ, .fn _ specs d [] body :: rest, fs, os, h, y, hy => by
    simp only [lunit] at h
    split at h
    · rename_i x ret params _
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          simp only [List.map_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hc.2
          · exact lunit_noFp h1 y hy
      · cases h
    · cases h
  | _, .fn _ _ _ (_ :: _) _ :: _, _, _, h, _, _ => by simp [lunit] at h

/-- The objects of a translation unit have distinct identifiers, and no
function has the identifier of an object (§6.9p3, §6.9p5, §6.7p3). -/
theorem lunit_distinct {frame : String → Nat} {ptrs : String → Pointer} :
    ∀ {σ : PEnv} {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj},
    lunit dm frame ptrs σ tu = some (fs, os) →
      (os.map (·.name)).Nodup ∧ ∀ y ∈ fs.map (·.1), ∀ o ∈ os, y ≠ o.name
  | _, [], fs, os, h => by
    simp only [lunit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | σ, .decl _ dcl :: rest, fs, os, h => by
    simp only [lunit] at h
    split at h
    · split at h
      · obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · split at h2
          · cases h2; exact lunit_distinct h1
          · cases h2
        · cases h2
      · split at h
        · exact lunit_distinct h
        · cases h
    · split at h
      · rename_i x t c init _
        split at h
        · obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hn, hd⟩ := lunit_distinct h1
          have hf := lunit_objFresh h1
          refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, hn⟩, fun y hy o ho => ?_⟩
          · obtain ⟨o, ho, he⟩ := List.mem_map.1 hm
            have := hf o ho
            rw [he, bind_ids_self] at this
            cases this
          · rcases List.mem_cons.1 ho with rfl | ho
            · intro e
              have := lunit_funFresh h1 y hy
              rw [e, bind_ids_self] at this
              rcases this with h | ⟨_, _, h⟩ <;> cases h
            · exact hd y hy o ho
        · cases h
      · cases h
  | σ, .fn _ specs d [] body :: rest, fs, os, h => by
    simp only [lunit] at h
    split at h
    · rename_i x ret params _
      split at h
      · obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        split at h2
        · cases h2
        · simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hn, hd⟩ := lunit_distinct h1
          refine ⟨hn, fun y hy o ho => ?_⟩
          simp only [List.map_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · intro e
            have := lunit_objFresh h1 o ho
            rw [← e, bind_ids_self] at this
            cases this
          · exact hd y hy o ho
      · cases h
    · cases h
  | _, .fn _ _ _ (_ :: _) _ :: _, _, _, h => by simp [lunit] at h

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
      ∀ g ∈ gs, ∃ o ∈ os, g.name = o.name ∧ g.ty = o.ty ∧ g.readOnly = o.const
  | [], [], _, _, h => by cases h
  | g' :: _, o :: _, h, g, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨o, List.mem_cons_self .., h.1.1, h.1.2.1, h.1.2.2.1⟩
    · obtain ⟨o', h1, h2⟩ := GlobalsR.mem h.2 g hm
      exact ⟨o', List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem GlobalsR.mem' :
    ∀ {gs : List GlobalVar} {os : List LObj}, GlobalsR dm ptrs FS OS gs os →
      ∀ o ∈ os, ∃ g ∈ gs, g.name = o.name ∧ g.ty = o.ty
  | [], [], _, _, h => by cases h
  | g :: _, o' :: _, h, o, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨g, List.mem_cons_self .., h.1.1, h.1.2.1⟩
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
and a store into one object leaves the others zero. -/
theorem linitObjs_storeAll (hs : PSane dm) {ctx : Ctx Stmt} (hc : ctx.dm = dm)
    (htenv : ctx.tenv = []) (hsz : dm.sizeOf (sizeKind dm) = dm.sizeofLong)
    (hszp : dm.sizeOf (sizeKind dm) = dm.sizeofPointer)
    (hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none)
    (hfp : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none)
    {ptrs : String → Pointer} {fs : List (String × LFun)} {os : List LObj}
    (hga : GlobalsAt ptrs os ctx)
    (hfn : ∀ g f, fs.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p)
    (hob : ∀ o ∈ os, o.σ.tags = [] ∧ ldeclOk dm o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitIOk dm o.σ o.ty i = true)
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
    obtain ⟨⟨hgn, hgt, -, hinit⟩, hr⟩ := hr
    have ho : o ∈ os := hsub o List.mem_cons_self
    have hsub' : ∀ o ∈ os', o ∈ os := fun o' h' => hsub o' (List.mem_cons_of_mem _ h')
    have hnd' := (List.nodup_cons.1 hnd).2
    have hne : ∀ o' ∈ os', o'.name ≠ o.name := fun o' h' e =>
      (List.nodup_cons.1 hnd).1 (by show o.name ∈ _; rw [← e]; exact List.mem_map_of_mem h')
    have hlk : ctx.globals.lookup g.name = some (ptrs o.name) := by rw [hgn]; exact hga o ho
    obtain ⟨id, a, hpid, ha, hab, hzero⟩ := hz o List.mem_cons_self
    simp only [storeAll, hlk]
    rcases hinit with ⟨hi, hgi⟩ | ⟨i, i0, s, ty', s', hi, hu, hst, hpa⟩
    · simp only [hgi, storeItems]
      simp only [linitObjs, hi, bind, Except.bind] at h
      exact linitObjs_storeAll hs hc htenv hsz hszp hgf hfp hga hfn hob hinj gs os' m m1 hr hsub'
        hnd' hsm hx (fun o' h' => hz o' (List.mem_cons_of_mem _ h')) h
    · simp only [linitObjs, hi, bind, Except.bind] at h
      split at h
      · cases h
      rename_i m2 h2
      obtain ⟨hot, hok, hio⟩ := hob o ho
      have hpa' := hpa ctx hc htenv hga hfn
      have h2' : linitI dm { o.σ with ret := s.ret } m o.ty (ptrs o.name) i = .ok m2 := by
        rw [linitI_ret]; exact h2
      obtain ⟨-, hsi, -⟩ := staticInit_stores (σ := { o.σ with ret := s.ret }) (x := o.name)
        (qt := { ty := o.ty, const := o.const }) hs hc hsz hszp hgf hfp (by simp [hot]) hpa' rfl hu
        (by exact hok) (by rw [linitIOk_ret]; exact hio i hi) hsm hx hpid ha hab hzero hst h2'
      rw [hsi]
      have hoth := storeItems_other hpid hsi
      refine linitObjs_storeAll hs hc htenv hsz hszp hgf hfp hga hfn hob hinj gs os' m2 m1 hr hsub'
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

/-- A program returns what it returns whatever its objects: `Returns`
reads only the functions and the room for the frames. -/
theorem returns_objs {fs : List (String × LFun)} {room : Nat} {os : List LObj} {m m' : Mem}
    {v : SV} (h : ({ funs := fun g => fs.lookup g, room, objs := os } : LProg).Returns dm m v m') :
    (LProg.ofList fs room).Returns dm m v m' := by
  have hj : ∀ d call, Justified dm ({ funs := fun g => fs.lookup g, room, objs := os } : LProg)
      d call → Justified dm (LProg.ofList fs room) d call := by
    intro d
    induction d with
    | zero => exact fun _ h => h
    | succ d ih =>
      intro call ⟨call', hj, hc⟩
      exact ⟨call', ih call' hj, hc⟩
  obtain ⟨d, call, f, hJ, hf, hl⟩ := h
  exact ⟨d, call, f, hj d call hJ, hf, hl⟩

/-- `CoreFuns` from the facts of the elaborator about the core functions
(`elabUnit_prog`), where the objects are at their pointers
(`GlobalsAt`). -/
theorem coreFuns_ofG {ctx : Ctx Stmt} {fs : List (String × LFun)} {funs : List (Fun Stmt)}
    {ptrs : String → Pointer} {os : List LObj}
    (hnames : funs.map (·.name) = fs.map (·.1))
    (hptr : ∀ fd ∈ funs, ∃ p id, ctx.funPtrs.lookup fd.name = some p ∧ p.prov = .alloc id ∧
      ctx.funcs.lookup id = some fd)
    (hel : ∀ fd ∈ funs, ∃ f, fs.lookup fd.name = some f ∧ fd.ret = f.ret ∧
      fd.params.map (·.2) = f.tys ∧ (fd.params.map (·.1)).Nodup ∧
      ∀ (ctx : Ctx Stmt) (call' : String → List SV → Mem → Except Err (SV × Mem)),
        ctx.dm = dm → ctx.tenv = [] → GlobalsAt ptrs os ctx →
        (∀ g f', fs.lookup g = some f' → ∃ p, ctx.funPtrs.lookup g = some p ∧
          CallOk dm ctx (Elab.coreFunType f'.ret f'.tys false) p f'.ret f'.tys (call' g)) →
        ∀ qs : List Pointer, qs.length = f.params.length →
          AgreeL dm (f.env call' qs) .int ctx (benv fd.params qs []) fd.body (.compound f.body))
    (hdm : ctx.dm = dm) (htenv : ctx.tenv = []) (hga : GlobalsAt ptrs os ctx) :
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
  exact ⟨p, id, fd, hp, hpid, hf, rfl, hret, hpt, hnd, fun call' hok qs hq =>
    hbody ctx call' hdm htenv hga hok qs hq⟩

/-- **The elaborator proved on programs with objects of static storage
duration.** A translation unit of function definitions, declarations of
functions and definitions of objects with static storage duration of the
fragment, `const`-qualified or not (`lunit`, §6.9.1, §6.9.2, §6.7.6.3,
§6.7.3), with `int main(void)`,
means what the core program the elaborator gives for it computes
(§5.1.1.2, §5.1.2.2), on the targets' data models (`size_t` is `unsigned
long`, of the size of a pointer). When the core program starts (the
start-up may fail on a lack of memory, §5.2.4.1), the objects are where
the core start-up puts them (`ctx.globals`); there is a memory `m0` in
which each object is an allocation of its own whose bytes are all zero
(`ZeroObjs`, §6.7.9p10), and whenever the program, started from `m0`,
initializes its objects (§5.1.2p1, §6.7.9), places the `const` ones in
read-only storage (§6.7.3p6) and `main` returns `v` (`LProg.RunsFrom`,
at some depth of calls), the core program returns `v`
from `main`, a value of `int`, with the same memory, and exits with it
(§5.1.2.2.3), with enough fuel. -/
theorem elabUnit_runStatic {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } tu = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f → f.params = [])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame) :
    ∃ m0, ZeroObjs t.dataModel os (fun x => (ctx.globals.lookup x).getD default) m0 ∧
      ∀ v m', ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os } : LProg).RunsFrom
          t.dataModel (fun x => (ctx.globals.lookup x).getD default) m0 v m' →
        t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
          runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
            runProgram t prog n pf = .ok v.toInt := by
  have hsz : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofLong := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  have hszp : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofPointer := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  generalize hptrs : (fun x => (ctx.globals.lookup x).getD default) = ptrs at hu ⊢
  obtain ⟨hgr, hco, hmn, hnames, hm, hel⟩ := elabUnit_prog hs frame ptrs hu hmain he
  have hnd : (prog.funs.map (·.name)).Nodup := by
    rw [hnames]; exact lunit_names _ _ _ _ hu
  have hob := lunit_objs hu rfl
  obtain ⟨hond, hdisj⟩ := lunit_distinct hu
  have hgn : (prog.globals.map (·.name)).Nodup := by rw [hgr.names]; exact hond
  obtain ⟨hdm, htenv, hpf, -, hmp, hptr, m0, hsm0, hG, hGk, hGinj, -, hsa, hsm, hx0, hfk⟩ :=
    startProgram_globalsRO hs hco hnd hgn (fun g hg => by
      obtain ⟨o, ho, hn, hty, -⟩ := hgr.mem g hg
      obtain ⟨ht, -, hok, -⟩ := hob o ho
      simp only [ldeclOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨sz, al⟩, h1, h2⟩ := hok
      rw [ht] at h1
      exact ⟨sz, al, by rw [hty]; exact h1, h2⟩) hst
  -- each object is where the start-up put it
  have hat : ∀ o ∈ os, ∃ g ∈ prog.globals, g.name = o.name ∧ g.ty = o.ty ∧
      ctx.globals.lookup o.name = some (ptrs o.name) := by
    intro o ho
    obtain ⟨g, hg, hn, hty⟩ := hgr.mem' o ho
    obtain ⟨p, -, -, -, -, h1, -⟩ := hG g hg
    refine ⟨g, hg, hn, hty, ?_⟩
    rw [← hn, h1, ← hptrs]
    simp [h1]
  have hga : GlobalsAt ptrs os ctx := fun o ho => by
    obtain ⟨-, -, -, -, h⟩ := hat o ho
    exact h
  have hzero : ZeroObjs t.dataModel os ptrs m0 := by
    refine ⟨fun o ho => ?_, fun o ho o' ho' he => ?_⟩
    · obtain ⟨g, hg, hn, hty, hl⟩ := hat o ho
      obtain ⟨p, id, a, sz, al, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hG g hg
      rw [hn, hl] at h1
      cases h1
      refine ⟨id, a, sz, al, h2, h3, h4, ?_, h6, h7, h8, h9, h10⟩
      rw [(hob o ho).1, ← hty]
      exact h5
    · obtain ⟨g, hg, hn, -, hl⟩ := hat o ho
      have hl' := hga o' ho'
      obtain ⟨p, id, -, -, -, hp, hpid, -⟩ := hG g hg
      rw [hn, hl] at hp
      cases hp
      exact hGinj _ _ _ _ id hl hl' hpid (he.symm.trans hpid)
  refine ⟨m0, hzero, fun v m' hr => ?_⟩
  obtain ⟨m1, hl, hret⟩ := hr
  have hfn : ∀ g f, fs.lookup g = some f → ∃ p, ctx.funPtrs.lookup g = some p := by
    intro g f hf
    have hm : g ∈ prog.funs.map (·.name) := by rw [hnames]; exact lookup_mem_keys hf
    obtain ⟨fd, hfd, rfl⟩ := List.mem_map.1 hm
    obtain ⟨p, -, hp, -⟩ := hptr fd hfd
    exact ⟨p, hp⟩
  have hgf : ∀ y q, ctx.funPtrs.lookup y = some q → ctx.globals.lookup y = none := by
    intro y q hq
    cases hy : ctx.globals.lookup y with
    | none => rfl
    | some p =>
      exfalso
      have h1 := hfk y q hq
      rw [hnames] at h1
      have h2 := hGk y p hy
      rw [hgr.names] at h2
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h2
      exact hdisj _ h1 o ho rfl
  have hfp' : ∀ f, f.startsWith Fp.pre = true → ctx.funPtrs.lookup f = none := by
    intro f hf
    cases hq : ctx.funPtrs.lookup f with
    | none => rfl
    | some q =>
      have h1 := hfk f q hq
      rw [hnames] at h1
      rw [lunit_noFp hu f h1] at hf
      cases hf
  have hs1 : storeAll t.dataModel ctx.globals ctx.funPtrs prog.globals m0 = .ok m1 :=
    linitObjs_storeAll hs hdm htenv hsz hszp hgf hfp' hga hfn
      (fun o ho => ⟨(hob o ho).1, (hob o ho).2.2.1, (hob o ho).2.2.2⟩) hzero.2 _ _ m0 m1 hgr
      (fun _ h => h) hond hsm0 hx0 (fun o ho => by
        obtain ⟨id, a, sz, al, h1, h2, h3, -, h5, h6, -⟩ := hzero.1 o ho
        exact ⟨id, a, h1, h2, h3, by rw [h5]; exact h6⟩) hl
  obtain ⟨m2, hs2, rfl⟩ := hsa
  rw [hs2] at hs1
  cases hs1
  rw [markRO_lprotect _ hgr hga] at hst hsm
  have hcf := coreFuns_ofG hnames hptr hel hdm htenv hga
  obtain ⟨hv, N, hN⟩ := prog_main hs hdm hu rfl hcf (by rw [hpf, hfr]) (by rw [hpf]) htenv
    hm hsm (returns_objs hret)
  have hptr' : corePtr ctx "main" = mainPtr := by simp [corePtr, ← hmn, hmp]
  rw [hptr'] at hN
  refine ⟨?_, N, fun n hn => ?_⟩
  · cases v <;> first | exact hv | exact hv.elim
  have e : runMain t prog pf n = .ok (.int .int v.toInt, m') := by
    simp only [runMain, hst, bind, Except.bind]
    exact hN n hn
  refine ⟨e, ?_⟩
  simp only [runProgram, e, bind, Except.bind, exitStatus]

end safecc.Front.Sem
