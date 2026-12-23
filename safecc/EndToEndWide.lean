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
      ∀ I, StoreOk (ctx0.withInput I) st) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := st } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    (Wide.changes t p1 = true → ∀ k e,
      runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) k = .error e → ¬ Wide.Lim e) →
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  have hsz : t.dataModel.sizeofInt = 4 ∧ t.dataModel.sizeofLongLong = 8 := by
    rcases hdm with e | e <;> rw [e] <;> decide
  obtain ⟨hprog, ld, hok⟩ := Front.Fp.elabProgram_eq he
    (show Elab.elabUnits t.dataModel [(path, tu)] = .ok (p0, used) from h0)
  obtain ⟨hn1, hn2⟩ := Front.Fp.needed_names used
  have hdummy : ∀ f ∈ (Wide.addedFuns t p1).map Wide.dummy, ∃ g ∈ Wide.addedFuns t p1, Wide.dummy g = f :=
    fun f hf => List.mem_map.1 hf
  -- the program before its floating types are replaced, with the functions in front
  let P : Program := Front.Fp.withFuns ((Wide.addedFuns t p1).map Wide.dummy)
    (Front.Fp.withFuns (Front.Fp.needed used) p0)
  have hP : Wide.withAdded t p1 = Elab.Fp.coreProgram P := by
    rw [Front.Fp.coreProgram_withFuns (fun f hf => by
      obtain ⟨g, -, rfl⟩ := hdummy f hf; exact coreFun_dummy g), ← hprog]
    rfl
  have hokP : Front.Fp.ProgOk ld P := hok.withFuns fun f hf => by
    obtain ⟨g, -, rfl⟩ := hdummy f hf; rfl
  -- the functions in front
  have hfront : InFront p0 ((Wide.addedFuns t p1).map Wide.dummy ++ Front.Fp.needed used) := by
    have hnames : ((Wide.addedFuns t p1).map Wide.dummy ++ Front.Fp.needed used).map (·.name) =
        (Wide.addedFuns t p1).map (·.name) ++ (Front.Fp.needed used).map (·.name) := by
      simp [Wide.dummy, Function.comp_def]
    have hf1 : p1.funs.map (·.name) = (Front.Fp.needed used).map (·.name) ++ p0.funs.map (·.name) := by
      rw [hprog]; simp [Elab.Fp.coreProgram, Elab.Fp.mapProgram, Front.Fp.withFuns, Function.comp_def]
    have hg1 : p1.globals.map (·.name) = p0.globals.map (·.name) := by
      rw [hprog]; simp [Elab.Fp.coreProgram, Elab.Fp.mapProgram, Front.Fp.withFuns, Function.comp_def]
    rcases Wide.forTarget_cases ht hf with ⟨hch, -⟩ | ⟨hch, hd, -, -, -, h2, h3⟩
    · have e : Wide.addedFuns t p1 = [] := by simp [Wide.addedFuns, hch]
      rw [e, List.map_nil, List.nil_append]
      exact ⟨hn1, fun y hy => .inl (hn2 y hy)⟩
    · have e : Wide.addedFuns t p1 = Wide.inFront .ilp32 p1 := by simp [Wide.addedFuns, hch, hd]
      have h4 : (Wide.lowered .ilp32 p1).funs.map (·.name) =
          (Wide.inFront .ilp32 p1).map (·.name) ++ p1.funs.map (·.name) := by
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
  -- the start of that program
  obtain ⟨ctx2, hst2, hg2, -⟩ := Wide.forTarget_run ht hf hw (pf := Stk.stackPlatform o.pf o.top) rfl hst
  obtain ⟨ctx0, hst0, hctx⟩ : ∃ ctx0, startProgram t P (Stk.stackPlatform o.pf o.top) = .ok (ctx0, m, p) ∧
      ctx.globals = ctx0.globals := by
    have h1 := (Front.Fp.startProgram_core (pf := Stk.stackPlatform o.pf o.top) hsz hokP).1
    rw [← hP, hst2] at h1
    cases h2 : startProgram t P (Stk.stackPlatform o.pf o.top) with
    | error e => rw [h2] at h1; cases h1
    | ok r =>
      obtain ⟨c, m2, q⟩ := r
      rw [h2] at h1
      cases h1
      exact ⟨c, rfl, hg2.symm⟩
  rw [hctx] at hu ⊢
  have hnm : ((Wide.addedFuns t p1).map Wide.dummy ++ Front.Fp.needed used).map (·.name) =
      (Wide.addedFuns t p1 ++ Front.Fp.needed used).map (·.name) := by
    simp [Wide.dummy, Function.comp_def]
  have run := fun (I : Rv.Input) =>
    linkedUnit_runStaticM (prog := P) (pf := (Stk.stackPlatform o.pf o.top).withInput I) (ctx := ctx0.withInput I)
      hps hdm hu hmain h0 hfront (by simp [P, Front.Fp.withFuns, List.append_assoc])
      (Pipeline.startProgram_withInput I hst0) rfl (hsto ctx0 hst0 I)
  rw [hnm] at run
  obtain ⟨m1, h1⟩ : ∃ m1, linitObjs t.dataModel (fun x => (ctx0.globals.lookup x).getD default) os m0 =
      .ok m1 := by
    obtain ⟨m0', hi', hz, -⟩ := run (o.cfg t).platform.input
    obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
    exact linitObjs_init hps hu (fun g hg => List.mem_append_right _ (List.mem_append_left _ hg)) hi hz
      (fun o ho => List.mem_append_left _ ho) (Nat.le_of_eq (xlen_target ht))
  refine ⟨m1, h1, fun v m' hr => ?_⟩
  have key : ∀ I : Rv.Input, t.dataModel.inRange .int v.toInt ∧ ∃ N,
      runMain t P ((Stk.stackPlatform o.pf o.top).withInput I) N = .ok (.int .int v.toInt, m') := by
    intro I
    obtain ⟨m0', hi', -, -, hrun⟩ := run I
    obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
    obtain ⟨h2, N, hN⟩ := hrun v m' ⟨m1, h1, hr⟩
    exact ⟨h2, N, (hN N (Nat.le_refl N)).1⟩
  refine ⟨(key (o.cfg t).platform.input).1, fun I hlim => ?_⟩
  obtain ⟨-, N, hN⟩ := key I
  have hN := Front.Fp.runMain_core hsz hokP hN
  rw [← hP] at hN
  obtain ⟨-, -, -, hsim⟩ := Wide.forTarget_run ht hf hw (pf := (Stk.stackPlatform o.pf o.top).withInput I) rfl
    (Pipeline.startProgram_withInput I hst)
  obtain ⟨k, m2, h2, h3⟩ := hsim hN hlim
  rw [← h3]
  exact compile_exit_of_runMain_input ht hc hst hp hs I h2

/-- **The C source to the process, for the program that the driver hands
to the compiler, 64-bit integers on RV32 included** (§5.1.2.2.3). As
`driver_compile_exit_init`, where on a target with registers of 32 bits
the program may have integers of 64 bits and arithmetic on them, but no
volatile objects of that size (`hw`; `Wide.okProg` asks nothing else of a
program that the elaborator gives). The functions of the lowering
(`Wide.addedFuns`) are in the memory the program starts with. For a
program that the lowering changes (`Wide.changes`) the statement about the
process has one hypothesis more: no run of the lowered program ends at a
limit (`Wide.Lim`): it has room for its objects and frames, of which it
has more than the C program (§5.2.4.1), and it uses no pointer that it got
from an integer of 64 bits in a way that depends on where it came from
(TS 6010). -/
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
  driver_compile_exit_wide_st ht hu hmain he hf hw h0 hc hst hp hs hi fun _ _ _ => storeOk_none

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
  driver_compile_exit_wide_st ht hu hmain he hf hw h0 hc hst hp hs hi fun c h I => by
    rw [hst0] at h; cases h; exact storeOk_input I

end safecc.Front.Sem
