-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndWide
import safecc.Front.Sem.FpRunOk
import safecc.Front.Sem.FastEq

/-!
# The end-to-end theorems, with the run of the source computed

The last hypothesis of the end-to-end theorems is that `main` returns `v` in
the surface semantics, a relation. Here it is a computation: the evaluator
(`evalProg`) gives `v`. The storage of the operations on floating types is
computed too (`fpStore`).

`runSource` computes everything that the theorems suppose of a source file:
that the front end and the compiler take it, that it is in the proved
fragment, and what it returns. So there is one theorem about it
(`runSource_exit`): if `runSource` gives the executable and the value `v`,
the process exits with `v`. The driver runs it (`safecc --run-surface`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab safecc.Compiler

/-- **The end-to-end theorem with the run of the source computed**
(§5.1.2.2.3). As `driver_compile_exit_init`, where the hypothesis on the
source program is a computation: from the memory the source defines
(`InitMem`), the evaluator of the surface semantics gives the value `v` for
some fuel and depth of calls (`evalProg`). Then the process exits with `v`. -/
theorem driver_compile_exit_init_eval {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : t.xlen < 64 → Wide.narrowProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {fuel d : Nat} {v : SV} {m' : Mem}
    (hr : evalProg t.dataModel
        { funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
          startFrame := o.pf.frame ".start" } fuel d (fun x => (ctx.globals.lookup x).getD default) m0 =
      .ok (v, m')) :
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨m1, h1, h2⟩ := evalProg_sound hr
  obtain ⟨m1', h1', h⟩ := driver_compile_exit_init ht hu hmain he hf hw h0 hc hst hp hs hi
  obtain rfl : m1 = m1' := Except.ok.inj (h1.symm.trans h1')
  exact h v m' h2

/-- The storage of `fpStore`, whatever the devices answer (`storeOk_input`). -/
theorem StoreOk.input {ctx : Ctx Stmt} {st : FpStore} (h : StoreOk ctx st) (I : List Event → Nat → Nat → Int) :
    StoreOk (ctx.withInput I) st := fun o m as ha => storeOk_input I o m as (h o m as ha)

/-- **The same with floating types**: as `driver_compile_exit_fp`, where the
storage of the operations is computed too (`fpStore`). -/
theorem driver_compile_exit_fp_eval {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 = .ok prog)
    (hw : t.xlen < 64 → Wide.narrowProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} {m2 : Mem} {p2 : Pointer} (hst0 : startProgram t (Front.Fp.withFuns (Front.Fp.needed used) p0)
      (Stk.stackPlatform o.pf o.top) = .ok (ctx0, m2, p2))
    {fuel d fpFuel : Nat} {v : SV} {m' : Mem}
    (hr : evalProg t.dataModel
        { funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
          startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0 } fuel d (fun x => (ctx.globals.lookup x).getD default) m0 =
      .ok (v, m')) :
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain rfl := Front.forTarget_eq hw hf
  obtain ⟨m1, h1, h2⟩ := evalProg_sound hr
  obtain ⟨m1', h1', h⟩ := elabProgram_compile_exit_st (st := fpStore fpFuel ctx0) (dv := {}) ht hu hmain he h0 hc hst hp hs hi
    fun c h I => by rw [hst0] at h; cases h; exact (fpStore_ok fpFuel ctx0).input I
  obtain rfl : m1 = m1' := Except.ok.inj (h1.symm.trans h1')
  exact ⟨(h v m' h2 o.pf.input (DevOk.none _)).1, fun I => (h v m' h2 I (DevOk.none _)).2⟩

/-- **The same for every program of the fragment that the driver compiles**,
64-bit integers on RV32 included: as `driver_compile_exit_room`, with the run
of the source computed, on the platform that has as much less memory as the
functions of the lowering may need (`Wide.userPlatform`). Nothing is supposed
of what the lowered program does. -/
theorem driver_compile_exit_room_eval {t : Target} {path : String} {tu : Ast.TransUnit}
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
    {fuel d : Nat} {v : SV} {m' : Mem}
    (hr : evalProg t.dataModel
        { funs := fun g => fs.lookup g,
          room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom, objs := os,
          startFrame := o.pf.frame ".start" } fuel d (fun x => (ctx.globals.lookup x).getD default) m0 =
      .ok (v, m')) :
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨m1, h1, h2⟩ := evalProg_sound hr
  obtain ⟨m1', h1', h⟩ := driver_compile_exit_room ht hu hmain he hf hw h0 hc hst hp hs hi
  obtain rfl : m1 = m1' := Except.ok.inj (h1.symm.trans h1')
  exact h v m' h2

/-- **The same with floating types**: as `driver_compile_exit_room_fp`, with
the run of the source and the storage of the operations computed. -/
theorem driver_compile_exit_room_fp_eval {t : Target} {path : String} {tu : Ast.TransUnit}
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
    {ctx0 : Ctx Stmt} {m2 : Mem} {p2 : Pointer} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) = .ok (ctx0, m2, p2))
    {fuel d fpFuel : Nat} {v : SV} {m' : Mem}
    (hr : evalProg t.dataModel
        { funs := fun g => fs.lookup g,
          room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom, objs := os,
          startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0 } fuel d (fun x => (ctx.globals.lookup x).getD default) m0 =
      .ok (v, m')) :
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨m1, h1, h2⟩ := evalProg_sound hr
  obtain ⟨m1', h1', h⟩ := driver_compile_exit_room_st (st := fpStore fpFuel ctx0) (dv := {}) ht hu hmain he hf hw h0 hc hst hp hs hi
    fun c h I => by rw [hst0] at h; cases h; exact (fpStore_ok fpFuel ctx0).input I
  obtain rfl : m1 = m1' := Except.ok.inj (h1.symm.trans h1')
  exact ⟨(h v m' h2 o.pf.input (DevOk.none _)).1, fun I => (h v m' h2 I (DevOk.none _)).2⟩

/-- The platform for the C program places its objects as that of the
executable does. -/
theorem _root_.safecc.Front.Wide.userPlatform_place (t : Target) (p : Program) (pf : Platform) :
    (Wide.userPlatform t p pf).place = pf.place := by
  unfold Wide.userPlatform
  repeat' split
  all_goals rfl

/-- Why `runSource` gives no value. -/
inductive SrcFail where
  /-- The front end or the compiler rejects the program. -/
  | reject (msg : String)
  /-- The core start-up fails: no room for the objects (§5.2.4.1). -/
  | start
  /-- The surface semantics does not read the program (`lunit`). -/
  | outside
  /-- The target has registers of 32 bits, and the program is not one for which
  the lowering of 64-bit integers is proved (`Wide.okProg`). -/
  | wide
  /-- There is no `main`, or it has another type (§5.1.2.2.1p1). -/
  | main
  /-- The surface semantics gives no value, or the evaluator stops. -/
  | why (w : Why)

/-- Whether `main` is defined as §5.1.2.2.1p1 says. -/
def mainOk (fs : List (String × LFun)) : Bool :=
  match fs.lookup "main" with
  | none => false
  | some f => f.params.isEmpty || decide (f.params.map (·.2) = [.int .int, argvParamTy])

/-- **What the program of a source file does, by the surface semantics**
(§5.1.2.2.3), computed: the file `path`, whose translation unit is `tu`, is
compiled for the target `t` with the layout `ly`; the surface semantics
reads the unit with the frames and the addresses of the executable
(`lunit`), which the standard leaves to the implementation (§6.2.4p2,
§5.2.4.1) and the end-to-end theorems take from it; and the evaluator runs
it from the memory that the source defines (`InitMem`), with the fuel `fuel`,
the depth of calls `d` and the fuel `fpFuel` for each operation on floating
types. The devices of the program are those of the layout, with its input (`LProg.pf`). On RV32 the memory is less than that of the executable by what the
functions for 64-bit integers may need (`Wide.userPlatform`). The executable, the value that `main` returns and the memory then,
or why there are none. -/
def runSource (t : Target) (path : String) (tu : Ast.TransUnit) (ly : Layout) (fuel d fpFuel : Nat) :
    Except SrcFail (Compiled × SV × Mem) :=
  match Elab.elabProgram t [(path, tu)] with
  | .error e => .error (.reject e)
  | .ok p1 =>
  match Front.forTarget t p1 with
  | .error e => .error (.reject e)
  | .ok prog =>
  if Wide.changes t p1 && !Wide.okProg t.dataModel p1 then .error .wide else
  match Elab.elabUnit t.dataModel tu with
  | .error e => .error (.reject e)
  | .ok (p0, used) =>
  match compile t prog ly with
  | .error e => .error (.reject e)
  | .ok o =>
  match startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) with
  | .error _ => .error .start
  | .ok (ctx, _, _) =>
  match lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) with
  | none => .error .outside
  | some (fs, os) =>
  if mainOk fs then
    match (allocObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
        (emptyMem t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)))).bind
        (allocFuns ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs)) with
    | none => .error .start
    | some m0 =>
    match startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) with
    | .error _ => .error .start
    | .ok (ctx0, _, _) =>
    match evalProg t.dataModel
        { funs := fun g => fs.lookup g,
          room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom, objs := os,
          startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0, pf := o.pf } fuel d
        (fun x => (ctx.globals.lookup x).getD default) m0 with
    | .error w => .error (.why w)
    | .ok (v, m') => .ok (o, v, m')
  else .error .main

/-- `runSource`, with the evaluator on a fast memory
(`safecc.Front.Sem.FastEval`). -/
def runSourceFast (t : Target) (path : String) (tu : Ast.TransUnit) (ly : Layout) (fuel d fpFuel : Nat) :
    Except SrcFail (Compiled × SV × Mem) :=
  match Elab.elabProgram t [(path, tu)] with
  | .error e => .error (.reject e)
  | .ok p1 =>
  match Front.forTarget t p1 with
  | .error e => .error (.reject e)
  | .ok prog =>
  if Wide.changes t p1 && !Wide.okProg t.dataModel p1 then .error .wide else
  match Elab.elabUnit t.dataModel tu with
  | .error e => .error (.reject e)
  | .ok (p0, used) =>
  match compile t prog ly with
  | .error e => .error (.reject e)
  | .ok o =>
  match startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) with
  | .error _ => .error .start
  | .ok (ctx, _, _) =>
  match lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) with
  | none => .error .outside
  | some (fs, os) =>
  if mainOk fs then
    match (allocObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
        (emptyMem t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)))).bind
        (allocFuns ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs)) with
    | none => .error .start
    | some m0 =>
    match startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) with
    | .error _ => .error .start
    | .ok (ctx0, _, _) =>
    let ctx1 := withFrameTab ctx0
    match Fast.evalProg t.dataModel (fpFast fpFuel ctx1)
        { funs := fun g => fs.lookup g,
          room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom, objs := os,
          startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0, pf := o.pf } fuel d
        (fun x => (ctx.globals.lookup x).getD default) (FMem.ofMem m0 o.top o.pf.code) with
    | .error w => .error (.why w)
    | .ok (v, m') => .ok (o, v, m'.mem)
  else .error .main

/-- **The fast evaluator gives what the evaluator gives**, so Lean's compiler
may take it (`@[csimp]`, which asks for this proof): `safecc --run-surface`
runs `runSourceFast`. -/
@[csimp] theorem runSource_eq_fast : @runSource = @runSourceFast := by
  funext t path tu ly fuel d fpFuel
  unfold runSource runSourceFast
  cases Elab.elabProgram t [(path, tu)] with
  | error e => rfl
  | ok p1 =>
  dsimp only
  cases Front.forTarget t p1 with
  | error e => rfl
  | ok prog =>
  dsimp only
  split
  case isTrue => rfl
  cases Elab.elabUnit t.dataModel tu with
  | error e => rfl
  | ok r =>
  obtain ⟨p0, used⟩ := r
  dsimp only
  cases compile t prog ly with
  | error e => rfl
  | ok o =>
  dsimp only
  cases startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) with
  | error e => rfl
  | ok r =>
  obtain ⟨ctx, _, _⟩ := r
  dsimp only
  cases hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) with
  | none => rfl
  | some r =>
  obtain ⟨fs, os⟩ := r
  dsimp only
  split
  case isFalse => rfl
  cases hi : (allocObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
      (emptyMem t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)))).bind
      (allocFuns ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs)) with
  | none => rfl
  | some m0 =>
  dsimp only
  cases startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) with
  | error e => rfl
  | ok r =>
  obtain ⟨ctx0, _, _⟩ := r
  dsimp only
  rw [withFrameTab_eq]
  have hm : (FMem.ofMem m0 o.top o.pf.code).mem = m0 := FMem.ofMem_mem ((Fast.initMem_place hi).trans (Wide.userPlatform_place ..))
  have key := Fast.evalProg_eq (dm := t.dataModel) (fs := fpFast fpFuel ctx0)
    (P :=
      { funs := fun g => fs.lookup g,
        room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom, objs := os,
        startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0, pf := o.pf }) (Fast.lunit_nocall hu) fuel d
    (fun x => (ctx.globals.lookup x).getD default) (FMem.ofMem m0 o.top o.pf.code)
  rw [hm] at key
  rw [← key]
  cases Fast.evalProg t.dataModel (fpFast fpFuel ctx0)
      { funs := fun g => fs.lookup g,
        room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).frameRoom, objs := os,
        startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0, pf := o.pf } fuel d
      (fun x => (ctx.globals.lookup x).getD default) (FMem.ofMem m0 o.top o.pf.code) with
  | error w => rfl
  | ok r => rfl

/-- **What `runSource` says of the program that is compiled**, the core
program: the part of `runSource_exit` before the machine, for the theorems
about other machines (the Sail model, `bridge/`). Let `runSource` give the
executable `o`, the value `v` and the memory `m'`. Then `o` is what `compile`
gives for a core program (`Front.forTarget`: on RV32 the one whose 64-bit
integers are lowered); this program starts on the platform of `o`; and
if the devices answer as the layout says, or answer anything where the run has no access to one, it does not
fail, terminates with the exit
status `v` and the accesses of `m'` to volatile objects, with no other, and
does not run forever. -/
theorem runSource_core {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : SV} {m' : Mem} (ht : t ∈ Target.all)
    (h : runSource t path tu ly fuel d fpFuel = .ok (o, v, m')) :
    ∃ (prog : Program) (ctx : Ctx Stmt) (m : Mem) (p : Pointer),
      compile t prog ly = .ok o ∧
      startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p) ∧
      t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input, I = ly.input ∨ deviceEvents o.pf m'.events.reverse = [] →
        let L := cLTS (ctx.withInput I)
        let s := ((.call mainType (.ptr p) [] [], m) : L.S)
        L.Safe s ∧ (∀ x tr, L.Terminates s x tr ↔ x = v.toInt ∧ tr = m'.events.reverse) ∧
          ¬ L.Diverges s := by
  unfold runSource at h
  split at h
  · cases h
  rename_i p1 he
  split at h
  · cases h
  rename_i prog hf
  split at h
  · cases h
  rename_i hw
  split at h
  · cases h
  rename_i p0 used h0
  split at h
  · cases h
  rename_i o' hc
  split at h
  · cases h
  rename_i ctx m p hst
  split at h
  · cases h
  rename_i fs os hu
  split at h
  case isFalse => cases h
  rename_i hmn
  split at h
  · cases h
  rename_i m0 hi
  split at h
  · cases h
  rename_i ctx0 _ _ hst0
  split at h
  · cases h
  rename_i v' m2 hr
  cases h
  obtain ⟨m1, h1, h2⟩ := evalProg_sound hr
  obtain ⟨m1', h1', ctxR, mR, pR, hstR, hrun⟩ := driver_core_exit_room_st (st := fpStore fpFuel ctx0) (dv := o.pf) ht hu
    (fun f hf => by
      unfold mainOk at hmn
      rw [hf] at hmn
      simpa using hmn) he hf (fun hch => by simpa [hch] using hw) h0 hc hst hi
    fun c h I => by rw [hst0] at h; cases h; exact (fpStore_ok fpFuel ctx0).input I
  obtain rfl : m1 = m1' := Except.ok.inj (h1.symm.trans h1')
  have hly : o.pf.input = ly.input := compile_input hc
  obtain ⟨hv, k, m2, hk, hev⟩ := hrun v m' h2 o.pf.input (DevOk.refl _)
  refine ⟨_, ctxR, mR, pR, hc, hstR, hv, fun I hI => ?_⟩
  have hk : runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) k = .ok (.int .int v.toInt, m2) := by
    rcases hI with rfl | he
    · rw [← hly]; exact hk
    · exact runMain_nodev (pf := Stk.stackPlatform o.pf o.top) I hk (by rw [hev]; exact he)
  rw [← hev]
  exact cLTS_safe_of_runMain hk (Pipeline.startProgram_withInput (pf := Stk.stackPlatform o.pf o.top) I hstR)

/-- The core program that `runSource` compiles, which does not depend on the layout. -/
theorem runSource_compile {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : SV} {m' : Mem}
    (h : runSource t path tu ly fuel d fpFuel = .ok (o, v, m')) :
    ∃ p1 prog, Elab.elabProgram t [(path, tu)] = .ok p1 ∧ Front.forTarget t p1 = .ok prog ∧ compile t prog ly = .ok o := by
  unfold runSource at h
  split at h
  · cases h
  rename_i p1 he
  split at h
  · cases h
  rename_i prog hf
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i o' hc
  refine ⟨p1, prog, he, hf, ?_⟩
  split at h
  · cases h
  split at h
  · cases h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact hc

/-- **One executable for all inputs** (`compile_withInput`). -/
theorem runSource_file {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout} {fuel d fpFuel : Nat}
    {o o' : Compiled} {v v' : SV} {m' m2 : Mem} {I : Rv.Input}
    (h : runSource t path tu ly fuel d fpFuel = .ok (o, v, m'))
    (h' : runSource t path tu { ly with input := I } fuel d fpFuel = .ok (o', v', m2)) : o'.file = o.file := by
  obtain ⟨p1, prog, he, hf, hc⟩ := runSource_compile h
  obtain ⟨p1', prog', he', hf', hc'⟩ := runSource_compile h'
  rw [he] at he'; cases he'
  rw [hf] at hf'; cases hf'
  rw [compile_withInput I hc] at hc'
  cases hc'
  rfl

/-- **If `runSource` says what a program returns, the executable does it**
(§5.1.2.2.3), on both targets, 64-bit integers on RV32 and floating types
included. Let `runSource` give the executable `o`, the value `v` and the
memory `m'` for a source file. Then:

* `v` is a value of `int`;
* if the devices answer as the layout says (`Layout.input`), which `runSource` reads, or if `main` makes no access to a
  device and they answer anything, the process that the executable makes, loaded as `s`, never
  fails, terminates with the exit status `v` and the accesses of `main` to
  devices as its trace, with no other, and does not run forever;
* the executable is the same for all answers: `runSource` gives this file for the layout with any other input too, if it gives
  one. So for each input the statement speaks of one and the same process.

Every hypothesis but that the machine has loaded the executable is a computation. -/
theorem runSource_exit {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout}
    {fuel d fpFuel : Nat} {o : Compiled} {v : SV} {m' : Mem} (ht : t ∈ Target.all)
    (h : runSource t path tu ly fuel d fpFuel = .ok (o, v, m'))
    {img : Rv.Elf.Image} {s : Rv.State} (hp : Rv.Elf.parse o.file = some img)
    (hs : EmitProof.Loads img s) :
    t.dataModel.inRange .int v.toInt ∧
    (∀ I : Rv.Input, I = ly.input ∨ deviceEvents o.pf m'.events.reverse = [] →
      let L := Rv.eflts ((o.cfg t).withInput I)
      L.Safe s ∧
        (∀ x tr, L.Terminates s x tr ↔
          x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
        ¬ L.Diverges s) ∧
    ∀ (I : Rv.Input) (o' : Compiled) (v' : SV) (m2 : Mem),
      runSource t path tu { ly with input := I } fuel d fpFuel = .ok (o', v', m2) → o'.file = o.file := by
  obtain ⟨prog, ctx, m, p, hc, hst, hv, hrun⟩ := runSource_core ht h
  refine ⟨hv, fun I hI => ?_, fun I o' v' m2 h' => ?_⟩
  rotate_left
  · exact runSource_file h h'
  obtain ⟨hsafe, hterm, hdiv⟩ := hrun I hI
  obtain ⟨hS, hT, hD, -⟩ := compile_correct_input ht hc hst hp hs I hsafe
  refine ⟨hS, fun y tr => ?_, fun h => hdiv (hD.mpr h)⟩
  rw [hT y tr]
  constructor
  · rintro ⟨tr0, h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := (hterm y tr0).mp h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hterm _ _).mpr ⟨rfl, rfl⟩, rfl⟩

end safecc.Front.Sem
