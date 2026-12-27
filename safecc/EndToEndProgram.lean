-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEnd
import safecc.Front.Fp.Front
import safecc.Front.Sem.ElabLinked
import safecc.Front.Wide

/-!
# The end-to-end theorem for the program that is compiled

The theorems of `safecc.EndToEnd` are about the core program that
`elabUnit` gives. The compiler compiles the one of `elabProgram`: it has
the floating types replaced by those that hold their encodings
(`Elab.Fp.coreProgram`), and the functions for floating-point arithmetic
in front (`Fp.needed`). Here is the theorem for that program. Replacing
the types keeps what the program does (`Fp.startProgram_core`,
`Fp.runMain_core`), and the functions in front only change the memory it
starts with (`linkedUnit_runStaticM`). A program that computes with
floating types uses storage for the operations, which are calls of those
functions; the theorems with the ending `_fp` have that storage in the
semantics (`callStore`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab safecc.Compiler

/-- The core program of one translation unit does not depend on the name
of its file, which only the messages have. -/
theorem elabUnits_path (dm : DataModel) (path : String) (tu : Ast.TransUnit) :
    Elab.elabUnits dm [(path, tu)] = Elab.elabUnit dm tu := rfl

theorem deviceEvents_reverse (pf : Platform) (l : List Event) : deviceEvents pf l.reverse = (deviceEvents pf l).reverse := by
  unfold deviceEvents; exact List.filterMap_reverse

/-- **A run without an access to a device is the same for every input** (`callFun_input`). -/
theorem runMain_nodev {t : Target} {prog : Program} {pf : Platform} {n : Nat} {v : Value} {m' : Mem} (I : Rv.Input)
    (h : runMain t prog pf n = .ok (v, m')) (he : deviceEvents pf m'.events.reverse = []) :
    runMain t prog (pf.withInput I) n = .ok (v, m') := by
  unfold runMain at h ⊢
  cases hst : startProgram t prog pf with
  | error e => rw [hst] at h; cases h
  | ok r =>
    obtain ⟨ctx, m, p⟩ := r
    rw [Pipeline.startProgram_withInput I hst]
    rw [hst] at h
    have h : callFun ctx n mainType (.ptr p) [] m = .ok (v, m') := h
    have hpl := (FrameProof.start_platform hst).1
    refine callFun_input I h ?_
    have he : deviceEvents pf m'.events = [] := by
      rw [deviceEvents_reverse] at he
      exact List.reverse_eq_nil_iff.1 he
    have hs := deviceEvents_suffix (pf := pf) ((quietAll (ctx := ctx) (I := I) n).call _ _ _ _ _ _ h).1
    unfold NoDev
    rw [hpl, he]
    rw [he] at hs
    exact (List.suffix_nil.1 hs).symm

/-- What `main` returns in the surface semantics, the core program that
`elabProgram` gives returns, whatever the devices answer, with any storage
`st` of the operations on floating types that is the program's: that of
`ctx0`, the start of the program before its floating types are replaced
(`callStore`). -/
theorem elabProgram_runMain_st {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p0 : Program} {used : List String}
    {pf : Platform} {top : Nat} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok prog)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hst : startProgram t prog (Stk.stackPlatform pf top) = .ok (ctx, m, p))
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform pf top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {st : FpStore} (hsto : ∀ ctx0, startProgram t (Front.Fp.withFuns (Front.Fp.needed used) p0)
      (Stk.stackPlatform pf top) = .ok (ctx0, m, p) → ∀ I, StoreOk (ctx0.withInput I) st) {dv : Platform} :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
               startFrame := pf.frame ".start", fst := st, pf := dv } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    ∀ I : Rv.Input, DevOk dv ((Stk.stackPlatform pf top).withInput I) → t.dataModel.inRange .int v.toInt ∧
      ∃ n, runMain t prog ((Stk.stackPlatform pf top).withInput I) n = .ok (.int .int v.toInt, m') := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  have hsz : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8 := by
    rcases hdm with e | e <;> rw [e] <;> decide
  obtain ⟨hprog, ld, hok⟩ := Front.Fp.elabProgram_eq he
    (show Elab.elabUnits t.dataModel [(path, tu)] = .ok (p0, used) from h0)
  obtain ⟨hn1, hn2⟩ := Front.Fp.needed_names used
  -- the start of the program before the floating types are replaced
  obtain ⟨ctx0, hst0, hctx⟩ : ∃ ctx0, startProgram t (Front.Fp.withFuns (Front.Fp.needed used) p0)
      (Stk.stackPlatform pf top) = .ok (ctx0, m, p) ∧ ctx.globals = ctx0.globals := by
    have h1 := (Front.Fp.startProgram_core (pf := Stk.stackPlatform pf top) hsz hok).1
    rw [← hprog, hst] at h1
    cases h2 : startProgram t (Front.Fp.withFuns (Front.Fp.needed used) p0)
        (Stk.stackPlatform pf top) with
    | error e => rw [h2] at h1; cases h1
    | ok r =>
      obtain ⟨c, m2, q⟩ := r
      rw [h2] at h1
      cases h1
      exact ⟨c, rfl, rfl⟩
  rw [hctx] at hu ⊢
  have hpl : ∀ I, (ctx0.withInput I).platform = (Stk.stackPlatform pf top).withInput I := fun I =>
    (FrameProof.start_platform (Pipeline.startProgram_withInput I hst0)).1
  have run := fun (I : Rv.Input) (dv : Platform) (hdev : DevOk dv ((Stk.stackPlatform pf top).withInput I)) =>
    linkedUnit_runStaticM (pf := (Stk.stackPlatform pf top).withInput I) (ctx := ctx0.withInput I)
      hps hdm hu hmain h0 ⟨hn1, fun y h => .inl (hn2 y h)⟩ rfl (Pipeline.startProgram_withInput I hst0) rfl (hsto ctx0 hst0 I) (dv := dv) (by rw [hpl]; exact hdev)
  obtain ⟨m1, h1⟩ : ∃ m1, linitObjs t.dataModel (fun x => (ctx0.globals.lookup x).getD default) os m0 =
      .ok m1 := by
    obtain ⟨m0', hi', hz, -⟩ := run pf.input {} (DevOk.none _)
    obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
    exact linitObjs_init hps hu (fun g hg => List.mem_append_right _ (List.mem_append_left _ hg)) hi hz
      (fun o ho => List.mem_append_left _ ho) (Nat.le_of_eq (xlen_target ht))
  refine ⟨m1, h1, fun v m' hr I hdev => ?_⟩
  obtain ⟨m0', hi', -, -, hrun⟩ := run I dv hdev
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  obtain ⟨hin, N, hN⟩ := hrun v m' ⟨m1, h1, hr⟩
  exact ⟨hin, N, hprog ▸ Front.Fp.runMain_core hsz hok (hN N (Nat.le_refl N)).1⟩

/-- Without devices in the source every input agrees with it (`DevOk.none`), so what holds for each that agrees holds for all. -/
theorem exit_nodev {A : Mem → Prop} {R : Mem → SV → Mem → Prop} {B : SV → Prop} {C : Rv.Input → SV → Mem → Prop} {pf : Platform}
    (h : ∃ m1, A m1 ∧ ∀ v m', R m1 v m' → ∀ I : Rv.Input, DevOk {} (pf.withInput I) → B v ∧ C I v m') :
    ∃ m1, A m1 ∧ ∀ v m', R m1 v m' → B v ∧ ∀ I : Rv.Input, C I v m' := by
  obtain ⟨m1, h1, h2⟩ := h
  exact ⟨m1, h1, fun v m' hr => ⟨(h2 v m' hr pf.input (DevOk.none _)).1, fun I => (h2 v m' hr I (DevOk.none _)).2⟩⟩

/-- The theorem with any storage `st` of the operations on floating types
that is the program's: that of `ctx0`, the start of the program before its
floating types are replaced (`callStore`); and with the devices `dv` in the source, for every
input with which those of the executable answer the same (`DevOk`): without devices, for
every input. -/
theorem elabProgram_compile_exit_st {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok prog)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {st : FpStore} (hsto : ∀ ctx0, startProgram t (Front.Fp.withFuns (Front.Fp.needed used) p0)
      (Stk.stackPlatform o.pf o.top) = .ok (ctx0, m, p) → ∀ I, StoreOk (ctx0.withInput I) st) {dv : Platform} :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := st, pf := dv } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    ∀ I : Rv.Input, DevOk dv (o.pf.withInput I) → t.dataModel.inRange .int v.toInt ∧
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨m1, h1, h2⟩ := elabProgram_runMain_st ht hu hmain he h0 hst hi hsto (dv := dv)
  refine ⟨m1, h1, fun v m' hr I hdev => ?_⟩
  obtain ⟨hv, n, hn⟩ := h2 v m' hr I hdev
  exact ⟨hv, compile_exit_of_runMain_input ht hc hst hp hs I hn⟩

/-- **The C source to the process, for the program that the compiler
compiles** (§5.1.2.2.3). As `elabUnit_compile_exit_init`, for the program
`prog` that `elabProgram` gives for the translation unit `tu`, if the
unit, a file of any name `path`, uses the functions `used` for
floating-point arithmetic (`h0`), which are in the memory the program
starts with, before its own: from the memory the
source defines (`InitMem`), the initializations of the objects (§5.1.2p1,
§6.7.9) succeed, with the memory `m1`; and when, with the `const` objects
then in read-only storage (§6.7.3p6), `main` returns `v` with the memory
`m'` (`LProg.Returns`, at some depth of calls), then `v` is a value of
`int`, and, whatever the devices answer (every input `I`, §6.7.3p7), the
process the executable makes never fails, terminates with exit status `v`
and the accesses of `main` to devices as its trace (§5.1.2.3p6), with no
other, and does not run forever. -/
theorem elabProgram_compile_exit_init {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok prog)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Front.Fp.needed used).map (·.name) ++ startFuns fs) m0) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start" } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s :=
  exit_nodev (elabProgram_compile_exit_st ht hu hmain he h0 hc hst hp hs hi (dv := {}) fun _ _ _ => storeOk_none)

/-- **The C source to the process, for a program that computes with
floating types** (§5.1.2.2.3, Annex F). As `elabProgram_compile_exit_init`,
where `main` returns `v` in the semantics whose operations on floating
types (§6.3.1.4, §6.3.1.5, §6.5) have the storage that the program uses
for them (`callStore ctx0`, for the start `ctx0` of the program before its
floating types are replaced by those that hold the encodings). The values
of the operations are those of IEC 60559 (`safecc.C.Ieee`); the storage
only says which dead objects a call leaves in the memory, and that there
is no room for them (§5.2.4.1, `call_fpRun`). -/
theorem elabProgram_compile_exit_fp {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok prog)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main"))
      ((Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns (Front.Fp.needed used) p0)
      (Stk.stackPlatform o.pf o.top) = .ok (ctx0, m, p)) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s :=
  exit_nodev (elabProgram_compile_exit_st ht hu hmain he h0 hc hst hp hs hi (dv := {}) fun c h I => by
    rw [hst0] at h; cases h; exact storeOk_input I)

/-- **The C source to the process, for the program that the driver hands
to the compiler** (§5.1.2.2.3). As `elabProgram_compile_exit_init`, for
the program `prog` that `compileFiles` of `Main.lean` compiles for the
file `path`: the one of `elabProgram` as `forTarget` takes it for the
target. On RV64 that is the same program, and `hw` holds of every program
(`t.xlen` is 64). On RV32 the theorem is for the programs whose functions
and initializers have no integer type and no operator of 64 bits
(`Wide.narrowProg`), which `Wide.lower` leaves as they are; for the others
there is `driver_compile_exit_room` (`safecc.EndToEndWide`). -/
theorem driver_compile_exit_init {t : Target} {path : String} {tu : Ast.TransUnit}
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
      ((Front.Fp.needed used).map (·.name) ++ startFuns fs) m0) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start" } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain rfl := Front.forTarget_eq hw hf
  exact elabProgram_compile_exit_init ht hu hmain he h0 hc hst hp hs hi

/-- **The C source to the process, for the program that the driver hands
to the compiler, with floating types**: as `driver_compile_exit_init`, with
the storage of the operations as in `elabProgram_compile_exit_fp`. -/
theorem driver_compile_exit_fp {t : Target} {path : String} {tu : Ast.TransUnit}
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
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns (Front.Fp.needed used) p0)
      (Stk.stackPlatform o.pf o.top) = .ok (ctx0, m, p)) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain rfl := Front.forTarget_eq hw hf
  exact elabProgram_compile_exit_fp ht hu hmain he h0 hc hst hp hs hi hst0

end safecc.Front.Sem
