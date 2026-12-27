-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndProgram
import safecc.Front.Wide.Program

/-!
# The end-to-end theorem with 64-bit integers on RV32

On a target with registers of 32 bits the driver compiles the program
that `Front.forTarget` gives: 64-bit integers are structures of two words,
and their arithmetic is in functions in front (`Wide.lower`). The theorems
of `safecc.EndToEndProgram` leave out such programs (`Wide.narrowProg`);
here they are in (`Wide.okProg`). `docs/planning/11-wide.md` says what each
hypothesis is for.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab safecc.Compiler

/-- The function that stands for one of the lowering has no floating type. -/
theorem coreFun_dummy (g : FunDef) : Front.Fp.coreFun (Wide.dummy g) = Wide.dummy g := rfl

/-- The core program with functions in front that nobody calls is the program `P` of the unit before its floating types are replaced, with these
functions and those for floating types in front. -/
theorem core_front {t : Target} {path : String} {tu : Ast.TransUnit} {p1 p0 : Program} {used : List String} {added : List FunDef}
    (he : Elab.elabProgram t [(path, tu)] = .ok p1) (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used)) :
    let P := Front.Fp.withFuns (added.map Wide.dummy) (Front.Fp.withFuns (Front.Fp.needed used) p0)
    ∃ ld, Front.Fp.withFuns (added.map Wide.dummy) p1 = Elab.Fp.coreProgram P ∧ Front.Fp.ProgOk ld P := by
  obtain ⟨hprog, ld, hok⟩ := Front.Fp.elabProgram_eq he
    (show Elab.elabUnits t.dataModel [(path, tu)] = .ok (p0, used) from h0)
  have hdummy : ∀ f ∈ added.map Wide.dummy, ∃ g ∈ added, Wide.dummy g = f := fun f hf => List.mem_map.1 hf
  refine ⟨ld, ?_, hok.withFuns fun f hf => by obtain ⟨g, -, rfl⟩ := hdummy f hf; rfl⟩
  rw [Front.Fp.coreProgram_withFuns (fun f hf => by
    obtain ⟨g, -, rfl⟩ := hdummy f hf; exact coreFun_dummy g), ← hprog]

/-- The functions that the lowering of a program `pg` adds may stand in front of the unit `p0`, if `pg` has the names of the core program `p1` of the
unit: no two have one name, and they are not those of the unit. -/
theorem inFront_added {chk : Bool} {t : Target} {path : String} {tu : Ast.TransUnit} {prog pg p1 p0 : Program} {used : List String}
    (ht : t ∈ Target.all) (he : Elab.elabProgram t [(path, tu)] = .ok p1) (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hf : Front.forTarget t pg chk = .ok prog) (hn : pg.funs.map (·.name) = p1.funs.map (·.name)) (hg : pg.globals = p1.globals) :
    InFront p0 ((Wide.addedFuns t pg chk).map Wide.dummy ++ Front.Fp.needed used) := by
  obtain ⟨hprog, ld, hok⟩ := Front.Fp.elabProgram_eq he
    (show Elab.elabUnits t.dataModel [(path, tu)] = .ok (p0, used) from h0)
  obtain ⟨hn1, hn2⟩ := Front.Fp.needed_names used
  have hnames : ((Wide.addedFuns t pg chk).map Wide.dummy ++ Front.Fp.needed used).map (·.name) =
      (Wide.addedFuns t pg chk).map (·.name) ++ (Front.Fp.needed used).map (·.name) := by
    simp [Wide.dummy, Function.comp_def]
  have hf1 : pg.funs.map (·.name) = (Front.Fp.needed used).map (·.name) ++ p0.funs.map (·.name) := by
    rw [hn, hprog]; simp [Elab.Fp.coreProgram, Elab.Fp.mapProgram, Front.Fp.withFuns, Function.comp_def]
  have hg1 : pg.globals.map (·.name) = p0.globals.map (·.name) := by
    rw [hg, hprog]; simp [Elab.Fp.coreProgram, Elab.Fp.mapProgram, Front.Fp.withFuns, Function.comp_def]
  rcases Wide.forTarget_cases ht hf with ⟨hch, -⟩ | ⟨hch, hd, -, -, -, h2, h3⟩
  · have e : Wide.addedFuns t pg chk = [] := by simp [Wide.addedFuns, hch]
    rw [e, List.map_nil, List.nil_append]
    exact ⟨hn1, fun y hy => .inl (hn2 y hy)⟩
  · have e : Wide.addedFuns t pg chk = Wide.inFront .ilp32 chk pg := by simp [Wide.addedFuns, hch, hd]
    have h4 : (Wide.lowered .ilp32 chk pg).funs.map (·.name) =
        (Wide.inFront .ilp32 chk pg).map (·.name) ++ pg.funs.map (·.name) := by
      simp [Wide.lowered, Wide.fn, Function.comp_def]
    rw [h4, hf1] at h2
    obtain ⟨a1, -, a3⟩ := List.nodup_append.1 h2
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hnames, e]
      exact List.nodup_append.2 ⟨a1, hn1, fun a ha b hb => a3 a ha b (List.mem_append_left _ hb)⟩
    · rw [hnames, e] at hy
      rcases List.mem_append.1 hy with hy | hy
      · refine .inr ⟨fun h => a3 y hy y (List.mem_append_right _ h) rfl, fun h => ?_⟩
        rw [← hg1] at h
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
        exact h3 g hg hy
      · exact .inl (hn2 y hy)

/-- Both for the functions of the lowering of the program itself. -/
theorem driver_core_front {t : Target} {path : String} {tu : Ast.TransUnit} {prog p1 p0 : Program} {used : List String} (ht : t ∈ Target.all)
    (he : Elab.elabProgram t [(path, tu)] = .ok p1) (hf : Front.forTarget t p1 = .ok prog)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used)) :
    let P := Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy) (Front.Fp.withFuns (Front.Fp.needed used) p0)
    ∃ ld, Wide.withAdded t p1 = Elab.Fp.coreProgram P ∧ Front.Fp.ProgOk ld P ∧
      InFront p0 ((Wide.addedFuns t p1).map Wide.dummy ++ Front.Fp.needed used) := by
  obtain ⟨ld, h1, h2⟩ := core_front (added := Wide.addedFuns t p1) he h0
  exact ⟨ld, h1, h2, inFront_added ht he h0 hf rfl rfl⟩

/-- **From the source to the core program with functions `added`
in front** that nobody calls, on any platform `U` with the frame sizes of the surface
program: when the initializations have succeeded and `main` returns `v` in
the surface semantics, it does in the core program
(`linkedUnit_runStaticM`), whatever the devices answer. -/
theorem driver_core_run_front {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {p1 p0 : Program} {used : List String} {added : List FunDef}
    {frame : String → Nat} {U : Platform} {ctx ctx2 : Ctx Stmt} {m : Mem} {p : Pointer} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hfront : InFront p0 (added.map Wide.dummy ++ Front.Fp.needed used))
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used)) (hUf : U.frame = frame)
    (hst2 : startProgram t (Front.Fp.withFuns (added.map Wide.dummy) p1) U = .ok (ctx2, m, p)) (hg2 : ctx2.globals = ctx.globals)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen U (os ++ argvObjs (fs.lookup "main"))
      ((added ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {st : FpStore} (hsto : ∀ ctx0, startProgram t (Front.Fp.withFuns ((added).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) U = .ok (ctx0, m, p) →
      ∀ I, StoreOk (ctx0.withInput I) st) {dv : Platform} :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := U.frameRoom, objs := os,
               startFrame := frame ".start", fst := st, pf := dv } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    ∀ I : Rv.Input, DevOk dv (U.withInput I) → t.dataModel.inRange .int v.toInt ∧ ∃ N,
      runMain t (Front.Fp.withFuns (added.map Wide.dummy) p1) (U.withInput I) N = .ok (.int .int v.toInt, m') := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  have hsz : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8 := by
    rcases hdm with e | e <;> rw [e] <;> decide
  let P : Program := Front.Fp.withFuns ((added).map Wide.dummy)
    (Front.Fp.withFuns (Front.Fp.needed used) p0)
  obtain ⟨ld, hP, hokP⟩ := core_front (added := added) he h0
  -- the start of that program
  obtain ⟨ctx0, hst0, hctx⟩ : ∃ ctx0, startProgram t P U = .ok (ctx0, m, p) ∧ ctx.globals = ctx0.globals := by
    have h1 := (Front.Fp.startProgram_core (pf := U) hsz hokP).1
    rw [← hP, hst2] at h1
    cases h2 : startProgram t P U with
    | error e => rw [h2] at h1; cases h1
    | ok r =>
      obtain ⟨c, m2, q⟩ := r
      rw [h2] at h1
      cases h1
      exact ⟨c, rfl, hg2.symm⟩
  rw [hctx] at hu ⊢
  have hnm : ((added).map Wide.dummy ++ Front.Fp.needed used).map (·.name) =
      (added ++ Front.Fp.needed used).map (·.name) := by
    simp [Wide.dummy, Function.comp_def]
  have hpl : ∀ I, (ctx0.withInput I).platform = U.withInput I := fun I =>
    (FrameProof.start_platform (Pipeline.startProgram_withInput I hst0)).1
  have run := fun (I : Rv.Input) (dv : Platform) (hdev : DevOk dv (U.withInput I)) =>
    linkedUnit_runStaticM (prog := P) (pf := U.withInput I) (ctx := ctx0.withInput I)
      hps hdm hu hmain h0 hfront (by simp [P, Front.Fp.withFuns, List.append_assoc])
      (Pipeline.startProgram_withInput I hst0) hUf (hsto ctx0 hst0 I) (dv := dv) (by rw [hpl]; exact hdev)
  rw [hnm] at run
  obtain ⟨m1, h1⟩ : ∃ m1, linitObjs t.dataModel (fun x => (ctx0.globals.lookup x).getD default) os m0 =
      .ok m1 := by
    obtain ⟨m0', hi', hz, -⟩ := run U.input {} (DevOk.none _)
    obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
    exact linitObjs_init hps hu (fun g hg => List.mem_append_right _ (List.mem_append_left _ hg)) hi hz
      (fun o ho => List.mem_append_left _ ho) (Nat.le_of_eq (xlen_target ht))
  refine ⟨m1, h1, fun v m' hr => ?_⟩
  have key : ∀ I : Rv.Input, DevOk dv (U.withInput I) → t.dataModel.inRange .int v.toInt ∧ ∃ N,
      runMain t P (U.withInput I) N = .ok (.int .int v.toInt, m') := by
    intro I hdev
    obtain ⟨m0', hi', -, -, hrun⟩ := run I dv hdev
    obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
    obtain ⟨h2, N, hN⟩ := hrun v m' ⟨m1, h1, hr⟩
    exact ⟨h2, N, (hN N (Nat.le_refl N)).1⟩
  intro I hdev
  obtain ⟨hv, N, hN⟩ := key I hdev
  have hN := Front.Fp.runMain_core hsz hokP hN
  rw [← hP] at hN
  exact ⟨hv, N, hN⟩

/-- **From the source to the core program with the functions of the lowering
in front**, on any platform `U` with the frame sizes of the surface
program: when the initializations have succeeded and `main` returns `v` in
the surface semantics, it does in the core program
(`linkedUnit_runStaticM`), whatever the devices answer. -/
theorem driver_core_run {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {frame : String → Nat} {U : Platform} {ctx ctx2 : Ctx Stmt} {m : Mem} {p : Pointer} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used)) (hUf : U.frame = frame)
    (hst2 : startProgram t (Wide.withAdded t p1) U = .ok (ctx2, m, p)) (hg2 : ctx2.globals = ctx.globals)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen U (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {st : FpStore} (hsto : ∀ ctx0, startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) U = .ok (ctx0, m, p) →
      ∀ I, StoreOk (ctx0.withInput I) st) {dv : Platform} :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := U.frameRoom, objs := os,
               startFrame := frame ".start", fst := st, pf := dv } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    ∀ I : Rv.Input, DevOk dv (U.withInput I) → t.dataModel.inRange .int v.toInt ∧ ∃ N,
      runMain t (Wide.withAdded t p1) (U.withInput I) N = .ok (.int .int v.toInt, m') := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  have hsz : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8 := by
    rcases hdm with e | e <;> rw [e] <;> decide
  exact driver_core_run_front ht hu hmain he (inFront_added ht he h0 hf rfl rfl) h0 hUf hst2 hg2 hi hsto (dv := dv)

/-- The theorem with any storage `st` of the operations on floating types
that is the program's (`elabProgram_compile_exit_st`). -/
theorem driver_compile_exit_wide_st {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {st : FpStore} (hsto : ∀ ctx0, startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Stk.stackPlatform o.pf o.top) = .ok (ctx0, m, p) →
      ∀ I, StoreOk (ctx0.withInput I) st) {dv : Platform} :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := st, pf := dv } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    ∀ I : Rv.Input, DevOk dv (o.pf.withInput I) → t.dataModel.inRange .int v.toInt ∧ (
    (Wide.changes t p1 = true → ∀ k e,
      runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) k = .error e → ¬ Wide.Lim e) →
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s) := by
  obtain ⟨ctx2, hst2, hg2, -⟩ := Wide.forTarget_run ht hf hw (pf := Stk.stackPlatform o.pf o.top) rfl hst
  obtain ⟨m1, h1, h⟩ := driver_core_run (U := Stk.stackPlatform o.pf o.top) ht hu hmain he hf h0 rfl hst2 hg2 hi hsto (dv := dv)
  refine ⟨m1, h1, fun v m' hr I hdev => ?_⟩
  obtain ⟨hv, N, hN⟩ := h v m' hr I hdev
  refine ⟨hv, fun hlim => ?_⟩
  obtain ⟨-, -, -, hsim⟩ := Wide.forTarget_run ht hf hw (pf := (Stk.stackPlatform o.pf o.top).withInput I) rfl
    (Pipeline.startProgram_withInput I hst)
  obtain ⟨k, m2, h2, h3⟩ := hsim hN hlim
  rw [← h3]
  exact compile_exit_of_runMain_input ht hc hst hp hs I h2

/-- **The C source to the process, for the program that the driver hands
to the compiler, 64-bit integers on RV32 included** (§5.1.2.2.3). As
`driver_compile_exit_init`, where on a target with registers of 32 bits
the program may have integers of 64 bits and arithmetic on them (`hw`;
`Wide.okProg` leaves out volatile objects of that size). The functions of the lowering (`Wide.addedFuns`) are in the
memory the program starts with. For a program that the lowering changes
(`Wide.changes`) the statement about the process has one hypothesis more:
no run of the lowered program runs out of memory (`Wide.Lim`), of which it
needs more than the C program (§5.2.4.1). -/
theorem driver_compile_exit_wide {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start" } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    (Wide.changes t p1 = true → ∀ k e,
      runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) k = .error e → ¬ Wide.Lim e) →
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s :=
  exit_nodev (driver_compile_exit_wide_st ht hu hmain he hf hw h0 hc hst hp hs hi (dv := {}) fun _ _ _ => storeOk_none)

/-- **The same with floating types**: with the storage of the operations as
in `elabProgram_compile_exit_fp`. -/
theorem driver_compile_exit_wide_fp {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Stk.stackPlatform o.pf o.top) = .ok (ctx0, m, p)) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    (Wide.changes t p1 = true → ∀ k e,
      runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) k = .error e → ¬ Wide.Lim e) →
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s :=
  exit_nodev (driver_compile_exit_wide_st ht hu hmain he hf hw h0 hc hst hp hs hi (dv := {}) fun c h I => by
    rw [hst0] at h; cases h; exact storeOk_input I)

/-! ## Without a condition on the lowered program -/

/-- The devices of a compiled program are above its objects or below its
stack, which are in the address space. -/
theorem compile_devices {t : Target} {prog : Program} {ly : Layout} {o : Compiled} (hc : compile t prog ly = .ok o) :
    o.top ≤ 2 ^ t.xlen ∧ ∀ d ∈ o.pf.devices, 4096 ≤ d.1 ∧ (o.top ≤ d.1 ∨ d.1 + d.2 + 4096 ≤ o.pf.floor) := by
  unfold compile compileCfg at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  simp only at hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  split at hc <;> try cases hc
  rename_i hl
  split at hc <;> try cases hc
  rename_i hlay
  split at hc <;> try cases hc
  rename_i hdev
  split at hc <;> try cases hc
  obtain ⟨h1, -, h2, h3⟩ := hlay
  have h6 := (EmitProof.linkProgram_bases hl).2.2
  dsimp only [Layout.platform] at h1 h2 h3 hdev ⊢
  refine ⟨by omega, fun d hd => ?_⟩
  obtain ⟨h4, -, h5⟩ := hdev d hd
  exact ⟨h4, h5.imp (fun h => by omega) (fun h => h)⟩

theorem userPlatform_input (t : Target) (p : Program) (pf : Platform) (I : Rv.Input) (chk : Bool := false) :
    Wide.userPlatform t p (pf.withInput I) chk = (Wide.userPlatform t p pf chk).withInput I := by
  unfold Wide.userPlatform
  rw [show (pf.withInput I).frame = pf.frame from rfl, show (pf.withInput I).frameRoom = pf.frameRoom from rfl,
    show (pf.withInput I).floor = pf.floor from rfl, show (pf.withInput I).place = pf.place from rfl]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The platform for the C program has the devices of that of the executable. -/
theorem userPlatform_dev {dv pf : Platform} {t : Target} {p : Program} {top : Nat} {I : Rv.Input} (h : DevOk dv (pf.withInput I))
    (chk : Bool := false) :
    DevOk dv ((Wide.userPlatform t p (Stk.stackPlatform pf top) chk).withInput I) := by
  unfold Wide.userPlatform
  repeat' split
  all_goals exact h

theorem userPlatform_dev_refl (t : Target) (p : Program) (pf : Platform) (top : Nat) (chk : Bool := false) :
    DevOk pf (Wide.userPlatform t p (Stk.stackPlatform pf top) chk) := by
  unfold Wide.userPlatform
  repeat' split
  all_goals exact DevOk.refl pf

theorem userPlatform_frame (t : Target) (p : Program) (pf : Platform) (chk : Bool := false) :
    (Wide.userPlatform t p pf chk).frame = pf.frame := by
  unfold Wide.userPlatform
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- **The C source to the core program that is compiled** (§5.1.2.2.3):
the part of `driver_compile_exit_room_st` that is about the core program,
without the machine. The program `prog` that `compile` takes starts on the
platform of the executable, and when `main` returns `v` in the surface
semantics, then whatever the devices answer, it does under the interpreter
of the core language, with the same accesses to volatile objects. -/
theorem driver_core_exit_room_st {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx, m, p))
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top))
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {st : FpStore} (hsto : ∀ ctx0, startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx0, m, p) →
      ∀ I, StoreOk (ctx0.withInput I) st) {dv : Platform} :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∃ ctxR mR pR, startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctxR, mR, pR) ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom,
               objs := os,
               startFrame := o.pf.frame ".start", fst := st, pf := dv } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    ∀ I : Rv.Input, DevOk dv (o.pf.withInput I) → t.dataModel.inRange .int v.toInt ∧ ∃ k m2,
      runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) k = .ok (.int .int v.toInt, m2) ∧
      m2.events = m'.events := by
  obtain ⟨htop, hdvs⟩ := compile_devices hc
  obtain ⟨ctx2, ctx1, m', hst2, hg2, hstR, -⟩ := Wide.forTarget_room ht hf hw (pf := Stk.stackPlatform o.pf o.top) rfl
    htop hdvs hst
  obtain ⟨m1, h1, h⟩ := driver_core_run (U := Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) ht hu hmain he hf h0
    (userPlatform_frame t p1 (Stk.stackPlatform o.pf o.top)) hst2 hg2 hi hsto (dv := dv)
  refine ⟨m1, h1, _, _, _, hstR, fun v m' hr I hdev => ?_⟩
  obtain ⟨hv, N, hN⟩ := h v m' hr I (userPlatform_dev hdev)
  rw [← userPlatform_input] at hN
  obtain ⟨-, -, -, -, -, -, hsim⟩ := Wide.forTarget_room ht hf hw (pf := (Stk.stackPlatform o.pf o.top).withInput I) rfl
    htop hdvs (by rw [userPlatform_input]; exact Pipeline.startProgram_withInput I hst)
  exact ⟨hv, hsim hN⟩

/-- The theorem with any storage `st` of the operations on floating types
that is the program's (`elabProgram_compile_exit_st`). -/
theorem driver_compile_exit_room_st {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top))
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {st : FpStore} (hsto : ∀ ctx0, startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx0, m, p) →
      ∀ I, StoreOk (ctx0.withInput I) st) {dv : Platform} :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom,
               objs := os,
               startFrame := o.pf.frame ".start", fst := st, pf := dv } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    ∀ I : Rv.Input, DevOk dv (o.pf.withInput I) → t.dataModel.inRange .int v.toInt ∧
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨m1, h1, _, _, _, hstR, h⟩ := driver_core_exit_room_st ht hu hmain he hf hw h0 hc hst hi hsto (dv := dv)
  refine ⟨m1, h1, fun v m' hr I hdev => ?_⟩
  obtain ⟨hv, k, m2, h2, h3⟩ := h v m' hr I hdev
  rw [← h3]
  exact ⟨hv, compile_exit_of_runMain_input ht hc hstR hp hs I h2⟩

/-- **The C source to the process, for every program that the driver
compiles in the fragment** (§5.1.2.2.3): as `driver_compile_exit_init`, for
the program `p1` of `elabProgram` and the program `prog` that `forTarget`
makes of it for the target, with 64-bit integers on RV32 and no condition
on what `prog` does.

On RV32 the lowering adds functions to a program that has 64-bit integers
(`Wide.addedFuns`), and their calls need memory. So that the C program does
not run out of it where the executable would not, or the other way round,
it runs on a platform that has as much less (`Wide.userPlatform`): the
memory for its objects ends `n.1` bytes above that of the executable, and
its calls have `n.2` bytes less for their frames, where `n` is what the
functions may need (`Wide.memNeed`), computed from the program. For a
program that the lowering does not change (`Wide.changes`), and so on RV64,
the platform is that of the executable, and this is
`driver_compile_exit_init`. -/
theorem driver_compile_exit_room {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top))
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom,
               objs := os,
               startFrame := o.pf.frame ".start" } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s :=
  exit_nodev (driver_compile_exit_room_st ht hu hmain he hf hw h0 hc hst hp hs hi (dv := {}) fun _ _ _ => storeOk_none)

/-- **The same with floating types**: with the storage of the operations as
in `elabProgram_compile_exit_fp`. -/
theorem driver_compile_exit_room_fp {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top))
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx0, m, p)) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom,
               objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s :=
  exit_nodev (driver_compile_exit_room_st ht hu hmain he hf hw h0 hc hst hp hs hi (dv := {}) fun c h I => by
    rw [hst0] at h; cases h; exact storeOk_input I)

end safecc.Front.Sem
