-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndFile
import safecc.EndToEndWide
import safecc.Front.Wide.MachThm
import safecc.Front.Sem.ElabLoop
import safecc.Front.Fp.Loop
import safecc.Compiler.Loop

/-!
# The end-to-end theorem for a program that runs forever

`runFile_exit_spec` is about a program whose `main` returns. A program for a machine that has no operating system often does not:
its `main` ends in a loop without an end, or calls a function that does. `runFile_loop_spec` says of it what the process does, from the characters of the source
file on: it never fails and never ends, and what it does at the devices is what the source does there up to some turn of the loop
(`LProg.Reaches`).
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab safecc.Compiler

/-- Whether `main` has no parameters (§5.1.2.2.1p1). -/
def noParams (fs : List (String × LFun)) : Bool :=
  match fs.lookup "main" with
  | none => false
  | some f => f.params.isEmpty

/-- Whether there is room for the frame of `main` in the memory `m` (§5.2.4.1). -/
def fitsMain (fs : List (String × LFun)) (m : Mem) (room : Nat) : Bool :=
  match fs.lookup "main" with
  | none => false
  | some f => decide (m.frames + f.frame ≤ room)

/-- The executable that the compiler makes of the unit `tu` of the file `path`, and what the surface semantics starts with: the program
and the memory with its objects initialized (§5.1.2p1). It is the first part of `runSource`, which then calls `main`.
`main` has no parameters, and there is room for its frame. On RV32 a program with integers of 64 bits, which the compiler lowers (`Wide.changes`), must be
one for which the lowering is proved (`Wide.okProg`), and it has as much less memory as the functions of the lowering may need (`Wide.userPlatform`). -/
def startSource (t : Target) (path : String) (tu : Ast.TransUnit) (ly : Layout) (fpFuel : Nat) :
    Except SrcFail (Compiled × LProg × Mem) :=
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
  let U := Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)
  match startProgram t prog U with
  | .error _ => .error .start
  | .ok (ctx, _, _) =>
  let ptrs := fun x => (ctx.globals.lookup x).getD default
  match lunit t.dataModel o.pf.frame ptrs { ids := fun _ => none } (Ast.splitUnit tu) with
  | none => .error .outside
  | some (fs, os) =>
  if noParams fs then
    match (allocObjs t.dataModel (os ++ argvObjs (fs.lookup "main")) (emptyMem t.xlen U)).bind
        (allocFuns ((Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) ++ startFuns fs)) with
    | none => .error .start
    | some m0 =>
    match startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
        (Front.Fp.withFuns (Front.Fp.needed used) p0)) U with
    | .error _ => .error .start
    | .ok (ctx0, _, _) =>
    match linitObjs t.dataModel ptrs os m0 with
    | .error e => .error (.why (.err e))
    | .ok m1 =>
      if ¬ fitsMain fs (lprotect ptrs os m1) U.frameRoom then .error .start else
      .ok (o, { funs := fun g => fs.lookup g, room := U.frameRoom, objs := os,
                startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0, pf := o.pf },
        lprotect ptrs os m1)
  else .error .main

/-- `startSource` for the text `src` of the file `path`, which may include the files `files` (`runFile`). -/
def startFile (t : Target) (files : String → Option String) (path src : String) (ly : Layout) (fpFuel : Nat) :
    Except SrcFail (Compiled × LProg × Mem) :=
  match Id.run (parseFile t (fun p => files p) path src) with
  | .error e => .error (.reject e)
  | .ok tu => startSource t path tu ly fpFuel

/-- What `startSource` computes on the way: the core program `p1`, which the target makes to `prog` (`Front.forTarget`), and that is compiled to
`o`; the program `P0` before the floating types are replaced, with the functions `front` for them and for integers of 64 bits in front, and its start;
the unit; and the memory. -/
theorem startSource_inv {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout} {fpFuel : Nat} {o : Compiled}
    {P : LProg} {m : Mem} (ht : t ∈ Target.all) (h : startSource t path tu ly fpFuel = .ok (o, P, m)) :
    ∃ (prog p1 p0 P0 : Program) (front : List FunDef) (used : List String) (ctxL ctx0 : Ctx Stmt) (mc : Mem) (p : Pointer) (ld : Bool)
      (fs : List (String × LFun)) (os : List LObj) (m0 m1 : Mem),
      let U := Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)
      Front.forTarget t p1 = .ok prog ∧ (Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true) ∧
      Elab.elabUnit t.dataModel tu = .ok (p0, used) ∧ compile t prog ly = .ok o ∧
      startProgram t prog U = .ok (ctxL, mc, p) ∧
      startProgram t (Wide.withAdded t p1) U = .ok (Front.Fp.coreCtx ctx0, mc, p) ∧
      startProgram t P0 U = .ok (ctx0, mc, p) ∧
      Front.Fp.CoreOk ld ctx0 ∧ InFront p0 front ∧ P0 = { p0 with funs := front ++ p0.funs } ∧
      lunit t.dataModel o.pf.frame (fun x => (ctx0.globals.lookup x).getD default) { ids := fun _ => none } (Ast.splitUnit tu) =
        some (fs, os) ∧
      (∀ f, fs.lookup "main" = some f → f.params = []) ∧
      InitMem t.dataModel t.xlen U (os ++ argvObjs (fs.lookup "main")) (front.map (·.name) ++ startFuns fs) m0 ∧
      linitObjs t.dataModel (fun x => (ctx0.globals.lookup x).getD default) os m0 = .ok m1 ∧
      m = lprotect (fun x => (ctx0.globals.lookup x).getD default) os m1 ∧
      fitsMain fs m U.frameRoom = true ∧
      P = { funs := fun g => fs.lookup g, room := U.frameRoom, objs := os,
            startFrame := o.pf.frame ".start", fst := fpStore fpFuel ctx0, pf := o.pf } := by
  unfold startSource at h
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
  dsimp only at h
  split at h
  · cases h
  rename_i ctx mc p hst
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
  rename_i ctx0 m2 p2 hst0
  split at h
  · cases h
  rename_i m1 h1
  split at h
  · cases h
  rename_i hfit
  cases h
  have hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true := by simpa using hw
  obtain ⟨-, hdm⟩ := psane_target ht
  have hsz : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8 := by
    rcases hdm with e | e <;> rw [e] <;> decide
  obtain ⟨ld, hP, hok, hfront⟩ := driver_core_front ht he hf h0
  obtain ⟨htop, hdev⟩ := compile_devices hc
  obtain ⟨ctx2, -, -, hst2, hg2, -, -⟩ := Wide.forTarget_room ht hf hw (pf := Stk.stackPlatform o.pf o.top) rfl htop hdev hst
  obtain ⟨hs1, hs2⟩ := Front.Fp.startProgram_core (pf := Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) hsz hok
  have hst2' := hst2
  rw [hP, hs1, hst0] at hst2
  cases hst2
  have hg : ctx.globals = ctx0.globals := hg2.symm
  rw [hg] at hu h1 hfit ⊢
  have hnm : ((Wide.addedFuns t p1).map Wide.dummy ++ Front.Fp.needed used).map (·.name) =
      (Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) := by
    simp [Wide.dummy, Function.comp_def]
  refine ⟨prog, p1, p0, _, _, used, ctx, ctx0, mc, p, ld, fs, os, m0, m1, hf, hw, h0, hc, hst, hst2', hst0, hs2 _ _ _ hst0,
    hfront, by simp [Front.Fp.withFuns, List.append_assoc], hu, fun f hf => (by
      unfold noParams at hmn
      rw [hf] at hmn
      simpa using hmn), ?_, h1, rfl, by simpa using hfit, rfl⟩
  rw [hnm]
  exact hi

/-- **The turns of the loop in the program that is compiled.** Where the source gets to a memory after `n` turns of a loop of `main`, so does the
core program (as `runSource_core`), whatever the devices answer; and the program that the compiler takes, `prog`, which on RV32 has no integers of 64
bits, starts on the platform of the executable and does the same as the core program (`Wide.Behaves`). -/
theorem startSource_core {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout} {fpFuel : Nat} {o : Compiled}
    {P : LProg} {m : Mem} (ht : t ∈ Target.all) (h : startSource t path tu ly fpFuel = .ok (o, P, m)) :
    ∃ (prog : Program) (ctx0 ctx : Ctx Stmt) (mc mR : Mem) (p : Pointer),
      compile t prog ly = .ok o ∧ startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, mR, p) ∧
      (∀ (I : Rv.Input) n m', (P.withInput I).Reaches t.dataModel m n m' → Machine.LoopCall (ctx0.withInput I) p mc n m') ∧
      ∀ I : Rv.Input, (cLTS (ctx0.withInput I)).Safe (Wide.mainCall p mc) →
        Wide.Behaves (cLTS (ctx0.withInput I)) (cLTS (ctx.withInput I)) (Wide.mainCall p mc) (Wide.mainCall p mR) := by
  obtain ⟨prog, p1, p0, P0, front, used, ctxL, ctx0, mc, p, ld, fs, os, m0, m1, hf, hw, h0, hc, hst, hst2, hst0, C, hfront, hP, hu, hmain, hi, h1,
    rfl, hfit, rfl⟩ := startSource_inv ht h
  obtain ⟨hps, hdm⟩ := psane_target ht
  obtain ⟨htop, hdev⟩ := compile_devices hc
  obtain ⟨-, ctxR, mR, -, -, hstR, -⟩ := Wide.forTarget_room ht hf hw (pf := Stk.stackPlatform o.pf o.top) rfl htop hdev hst
  refine ⟨prog, Front.Fp.coreCtx ctx0, ctxR, mc, mR, p, hc, hstR, fun I n m' hr => ?_, fun I hsafe => ?_⟩
  · obtain ⟨m0', hi', hrun⟩ := linkedUnit_loops (prog := P0)
      (pf := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)).withInput I) (ctx := ctx0.withInput I) hps hdm hu hmain h0 hfront hP
      (Pipeline.startProgram_withInput I hst0) (userPlatform_frame t p1 (Stk.stackPlatform o.pf o.top)) ((fpStore_ok fpFuel ctx0).input I)
      (dv := o.pf.withInput I) (by rw [(FrameProof.start_platform (Pipeline.startProgram_withInput I hst0)).1]; exact userPlatform_dev (DevOk.refl _))
    obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
    have CI : Front.Fp.CoreOk ld (ctx0.withInput I) := ⟨C.dm, C.hld, C.funs⟩
    exact Front.Fp.loopCall_core CI (hrun m1 h1 n m' hr)
  · obtain ⟨c0, c1, m2, a1, a2, a3⟩ := Wide.forTarget_behaves ht hf hw (pf := (Stk.stackPlatform o.pf o.top).withInput I) rfl htop hdev
      (by rw [userPlatform_input]; exact Pipeline.startProgram_withInput I hst)
    rw [userPlatform_input, Pipeline.startProgram_withInput I hst2] at a1
    rw [Pipeline.startProgram_withInput I hstR] at a2
    cases a1; cases a2
    exact a3 hsafe

theorem initMem_wf {dm : DataModel} {xlen : Nat} {pf : Platform} {objs : List LObj} {fns : List String} {m0 : Mem}
    (h : InitMem dm xlen pf objs fns m0) : m0.WF := by
  unfold InitMem at h
  obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact (allocFuns_inv fns h2 (allocObjs_inv objs h1 (fun a ha => by cases ha)).1).1

/-- What `startSource` gives of the source, for a proof about its loop: the unit with the frames of the executable and some addresses `ptrs` of
its objects; the program `P` of its functions; and the memory `m`, which comes from a memory `m0` where every object lies at its
address and is zero (`ZeroObjs`, §6.7.9p10), by the initializations (`linitObjs`). There is room for the frame of `main`. -/
theorem startSource_facts {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout} {fpFuel : Nat} {o : Compiled}
    {P : LProg} {m : Mem} (ht : t ∈ Target.all) (h : startSource t path tu ly fpFuel = .ok (o, P, m)) :
    ∃ (ptrs : String → Pointer) (fs : List (String × LFun)) (os : List LObj) (m0 m1 : Mem),
      lunit t.dataModel o.pf.frame ptrs { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os) ∧
      (P.funs = fun g => fs.lookup g) ∧ m0.WF ∧ ZeroObjs t.dataModel (os ++ argvObjs (fs.lookup "main")) ptrs m0 ∧
      linitObjs t.dataModel ptrs os m0 = .ok m1 ∧ m = lprotect ptrs os m1 ∧
      ∀ f, fs.lookup "main" = some f → m.frames + f.frame ≤ P.room := by
  obtain ⟨prog, p1, p0, P0, front, used, ctxL, ctx0, mc, p, ld, fs, os, m0, m1, hf, hw, h0, hc, hst, hst2, hst0, C, hfront, hP, hu, hmain, hi, h1,
    rfl, hfit, rfl⟩ := startSource_inv ht h
  obtain ⟨hps, hdm⟩ := psane_target ht
  obtain ⟨m0', hi', hz, -⟩ := linkedUnit_runStaticM (prog := P0)
    (pf := Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) (ctx := ctx0) hps hdm hu (fun f hf => .inl (hmain f hf)) h0 hfront hP hst0
    (userPlatform_frame t p1 _)
    (fpStore_ok fpFuel ctx0) (dv := o.pf) (by rw [(FrameProof.start_platform hst0).1]; exact userPlatform_dev_refl _ _ _ _)
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  refine ⟨_, fs, os, m0', m1, hu, rfl, initMem_wf hi, hz, h1, rfl, fun f hf => ?_⟩
  unfold fitsMain at hfit
  rw [hf] at hfit
  simpa using hfit

/-- **If the source makes every number of turns, the executable runs forever**: `runFile_loop_spec` for a syntax tree. -/
theorem startSource_loop {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout} {fpFuel : Nat} {o : Compiled}
    {P : LProg} {m : Mem} (ht : t ∈ Target.all) (h : startSource t path tu ly fpFuel = .ok (o, P, m))
    {img : Rv.Elf.Image} {s : Rv.State} (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) (I : Rv.Input)
    (hr : ∀ n, ∃ m', (P.withInput I).Reaches t.dataModel m n m') :
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧ L.Diverges s ∧ (∀ x tr, ¬ L.Terminates s x tr) ∧
      ∀ tr, L.Observes s tr ↔
        ∃ n m', (P.withInput I).Reaches t.dataModel m n m' ∧ tr <+: deviceEvents o.pf m'.events.reverse := by
  obtain ⟨prog, ctx0, ctx, mc, mR, p, hc, hst, hrun, hbeh⟩ := startSource_core ht h
  obtain ⟨h1, h2, h3⟩ := loops_behaviour (T := fun n m' => (P.withInput I).Reaches t.dataModel m n m')
    (fun n m' h => (hrun I n m' h).gets) hr
  obtain ⟨b1, -, b2, b3⟩ := hbeh I h1
  have h2 := b2.mp h2
  have h3 := fun tr => (b3 tr).symm.trans (h3 tr)
  obtain ⟨hS, -, hD, hO⟩ := compile_correct_input ht hc hst hp hs I b1
  refine ⟨hS, hD.mp h2, fun x tr hT => hT.not_diverges (hD.mp h2), fun tr => ?_⟩
  rw [hO tr]
  constructor
  · rintro ⟨tr0, h4, h5⟩
    obtain ⟨n, m', h6, h7⟩ := (h3 tr0).mp h4
    exact ⟨n, m', h6, h5.trans (h7.filterMap _)⟩
  · rintro ⟨n, m', h6, h7⟩
    exact ⟨_, (h3 _).mpr ⟨n, m', h6, List.prefix_refl _⟩, h7⟩

/-- **A program whose `main` returns does not make every number of turns of a loop**, so `runFile_exit_spec` and
`runFile_loop_spec` are never about the same program with the same answers of the devices. -/
theorem returns_not_loops {t : Target} {path : String} {tu : Ast.TransUnit} {ly : Layout} {fpFuel : Nat} {o : Compiled}
    {P : LProg} {m m' : Mem} {v : SV} (ht : t ∈ Target.all) (h : startSource t path tu ly fpFuel = .ok (o, P, m)) {argv : Pointer}
    (hv : P.Returns t.dataModel argv m v m') : ¬ ∀ n, ∃ m', P.Reaches t.dataModel m n m' := by
  intro hr
  obtain ⟨prog, p1, p0, P0, front, used, ctxL, ctx0, mc, p, ld, fs, os, m0, m1, hf, hw, h0, hc, hst, hst2, hst0, C, hfront, hP, hu, hmain, hi, h1,
    rfl, hfit, rfl⟩ := startSource_inv ht h
  obtain ⟨hps, hdm⟩ := psane_target ht
  obtain ⟨m0', hi', -, -, hrun⟩ := linkedUnit_runStaticM (prog := P0)
    (pf := Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) (ctx := ctx0) hps hdm hu (fun f hf => .inl (hmain f hf)) h0 hfront hP hst0
    (userPlatform_frame t p1 _)
    (fpStore_ok fpFuel ctx0) (dv := o.pf) (by rw [(FrameProof.start_platform hst0).1]; exact userPlatform_dev_refl _ _ _ _)
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  obtain ⟨m0'', hi'', hloop⟩ := linkedUnit_loops (prog := P0)
    (pf := Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) (ctx := ctx0) hps hdm hu hmain h0 hfront hP hst0
    (userPlatform_frame t p1 _) (fpStore_ok fpFuel ctx0)
    (dv := o.pf) (by rw [(FrameProof.start_platform hst0).1]; exact userPlatform_dev_refl _ _ _ _)
  obtain rfl : m0'' = m0' := Option.some.inj (hi''.symm.trans hi)
  obtain ⟨-, N, hN⟩ := hrun v m' ⟨m1, h1, by
    -- `main` has no parameters, so the object for its arguments does not matter
    obtain ⟨d, call, f, hJ, hf, hm⟩ := hv
    have hp := hmain f hf
    rw [hp] at hm
    exact ⟨d, call, f, hJ, hf, by rw [hp]; exact hm⟩⟩
  exact (cLTS_safe_of_runMain (hN N (Nat.le_refl N)).1 hst0).2.2 (loops_behaviour (fun n m' h => (hloop m1 h1 n m' h).gets) hr).2.1

/-- **A program that runs forever, from the characters to the process** (§5.1.1.2, §5.1.2.3p6). `startFile` gives the executable `o`
for the text `src`, and the program `P` that the text means (as in `runFile_exit_spec`), with the memory `m` at the call of `main`. For any answers `I` of the devices:
if `main`, or a function that it calls, makes any number of turns of a loop, then the process never fails and never terminates, and its accesses to devices are those of the source, no
others and no fewer: it shows `tr` exactly if `tr` is a beginning of the accesses up to some turn.

That there is a memory for every number of turns is for the reader of the program to prove (`reaches_of_inv`); no computation shows it. -/
theorem runFile_loop_spec {t : Target} {files : String → Option String} {path src : String} {ly : Layout} {fpFuel : Nat}
    {o : Compiled} {P : LProg} {m : Mem} (ht : t ∈ Target.all) (h : startFile t files path src ly fpFuel = .ok (o, P, m))
    {img : Rv.Elf.Image} {s : Rv.State} (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    (∃ (pts : List PP.PTok) (ts : List LTok) (tu : Ast.TransUnit),
      PP.Phase4 .safecc t files path src pts ∧ Phase7 t.dataModel pts ts ∧
      Scoping.Right (ts.map (·.tok)) tu.tree ∧
      (∀ pts' ts' tree, PP.Phase4 .safecc t files path src pts' → Phase7 t.dataModel pts' ts' →
        Scoping.Right (ts'.map (·.tok)) tree → tree = tu.tree) ∧
      startSource t path tu ly fpFuel = .ok (o, P, m)) ∧
    ∀ I : Rv.Input, (∀ n, ∃ m', (P.withInput I).Reaches t.dataModel m n m') →
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧ L.Diverges s ∧ (∀ x tr, ¬ L.Terminates s x tr) ∧
      ∀ tr, L.Observes s tr ↔
        ∃ n m', (P.withInput I).Reaches t.dataModel m n m' ∧ tr <+: deviceEvents o.pf m'.events.reverse := by
  unfold startFile at h
  split at h
  · cases h
  rename_i tu htu
  obtain ⟨pts, ts, h1, h2, h3⟩ := parseFile_sound htu
  have h6 := tokens_iff.1 h2
  refine ⟨⟨_, _, tu, h1, h6, h3, fun pts' ts' tree a b c => ?_, h⟩, fun I hr => startSource_loop ht h hp hs I hr⟩
  cases PP.phase4_unique a h1
  cases phase7_unique b h6
  exact Scoping.right_unique c h3

end safecc.Front.Sem
