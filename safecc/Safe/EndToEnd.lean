-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Thm
import safecc.EndToEndWide
import safecc.Safe.Wide

/-!
# The safe profile from the C source

`compileSafe_correct` and `compileBounded_correct` start from the core
program the elaborator gives; `elabUnit_compile_exit_src` starts from the
C source, but assumes that `main` returns in the surface semantics, and
so that the program has no undefined behaviour on that run. Here the two
are joined, for a translation unit in the proved fragment (`lunit`) that
the elaborator, the safe-profile check (`check`) and the compiler with
run-time checks (`compileChecked`) accept, and whose memory bound the
layout has room for (`bounded`):

* the process the executable makes never fails, with no hypothesis on
  the program's execution at all; its exits and its running forever are
  exactly those of the core program in the checked semantics, where an
  arithmetic operator applied where it is undefined ends the program with
  `trapStatus` (§6.5p5);
* if, in the surface semantics, `main` returns `v` from the memory the
  source defines, the process exits with status `v` and the accesses of
  `main` to devices as its trace, with no other status or trace, and does
  not run forever (`elabUnit_compileBounded`).

The program here is elaborated without the checks of indices, counts and
pointers that `--safe` and `--bounded` put in. `safecc.Front.Guard.Checked` has the
theorems for the program with them (`driver_compileSafe_src`).

## What this does not say, and why

The front end is proved in one direction only: a run of the surface
semantics that returns gives a run of the core program that returns the
same value (`elabUnit_runStaticM`). The core semantics is deterministic,
so when the surface semantics has a returning run, the core program, the
checked semantics and the executable have that one behaviour and no
other. But when the surface semantics has no returning run of `main`
(its run is undefined, §3.4.3, or runs forever) nothing relates the
executable's behaviour to the source: the theorem does not say that every
exit of the executable is an exit the surface semantics allows, nor that
an exit with `trapStatus` comes from a run on which the surface semantics
finds an arithmetic operator undefined. That needs the backward
direction of the front end: every run of the core program (in the
checked semantics: every trap) is matched by a run of the surface
semantics, or by an undefined behaviour of it at that point. Such a
theorem needs the surface semantics to be deterministic or total enough
to be run alongside the core one, a simulation from core to surface for
each construct the elaborator handles (the elaborator's proofs today run
from surface to core, `elab_peff`, `elab_lstmt`), and a proof that each
core fault and each trap is an undefined behaviour of the surface
program.
-/

namespace safecc.Compiler

open safecc.C safecc.C.Interp

/-- **A core program that returns from `main` under the interpreter does
not fail in the checked semantics**, and terminates there with the exit
status `x` and the events of `m'` only: a run of the machine that does
not fail is a run of the checked machine (`LTS.run_withTraps_ok`), which
is deterministic. -/
theorem cChecked_safe_of_runMain {t : Target} {prog : Program} {pf : Platform} {fuel : Nat}
    {k : IntKind} {x : Int} {m' : Mem} {ctx : Ctx Stmt} {m : Mem} {p : Pointer}
    (hr : runMain t prog pf fuel = .ok (.int k x, m'))
    (hst : startProgram t prog pf = .ok (ctx, m, p)) :
    let L := cChecked ctx
    let s := ((.call mainType (.ptr p) [] [], m) : L.S)
    L.Safe s ∧ (∀ v tr, L.Terminates s v tr ↔ v = x ∧ tr = m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨n, hn⟩ := safecc.C.Machine.machine_of_interp hr (by simp)
  simp only [Machine.runMain, hst, bind, Except.bind] at hn
  split at hn
  · rename_i v m1 hrun
    cases hn
    exact LTS.safe_of_run (L := cChecked ctx)
      (LTS.run_withTraps_ok (cLTS_run_of_run hrun rfl)) rfl
  · cases hn
  · cases hn

end safecc.Compiler

namespace safecc.Safe

open safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Front.Elab safecc.Compiler

/-- **The compiler with run-time checks, from the C source** (§5.1.2.2.3).
As `elabUnit_compile_exit_src`, for `compileChecked`, with no check of
the safe profile: when, from the memory the source defines (`InitMem`),
the program initializes its objects (§6.7.9), places the `const` ones in
read-only storage (§6.7.3p6) and `main` returns `v` with the memory `m'`
in the surface semantics (`LProg.RunsFrom`), then `v` is a value of
`int`, and the process the executable makes never fails, terminates with
exit status `v` and the accesses of `main` to devices as its trace
(§5.1.2.3p6), with no other, and does not run forever. -/
theorem elabUnit_compileChecked_exit_src {t : Target} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hc : compileChecked t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0)
    {v : SV} {m' : Mem}
    (hr : ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
             startFrame := o.pf.frame ".start" } : LProg).RunsFrom t.dataModel
          (fun x => (ctx.globals.lookup x).getD default) m0 v m') :
    t.dataModel.inRange .int v.toInt ∧
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  obtain ⟨m0', hi', -, -, hrun⟩ :=
    elabUnit_runStaticM (pf := Stk.stackPlatform o.pf o.top) hps hdm hu hmain he hst rfl
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  obtain ⟨hin, N, hN⟩ := hrun v m' hr
  obtain ⟨hsafe, hterm, hdiv⟩ := cChecked_safe_of_runMain (hN N (Nat.le_refl N)).1 hst
  obtain ⟨hS, hT, hD, -⟩ := compileChecked_correct ht hc hst hsafe hp hs
  refine ⟨hin, hS, fun y tr => ?_, fun h => hdiv (hD.mpr h)⟩
  rw [hT y tr]
  constructor
  · rintro ⟨tr0, h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := (hterm y tr0).mp h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hterm _ _).mpr ⟨rfl, rfl⟩, rfl⟩

/-- **The safe profile, from the C source to the process** (§5.1.2.2.3).

Let `tu` be a translation unit on a supported target `t`, in the proved
fragment (`lunit`, with the frames the compiler makes and the objects
where the start-up puts them), with `main` of one of the two standard
signatures (§5.1.2.2.1p1), which the elaborator turns into the core
program `prog`; let the check of the safe profile accept `prog` for
accesses to device registers the executable's platform has (`check`,
`dev`, `inDevice`), let the compiler with run-time checks give the
executable `o.file` (`compileChecked`), with a layout that has room for
the program's bound on memory (`bounded`, §5.2.4.1); let the core
start-up succeed (§5.1.2), the file read as the ELF image `img`, and the
machine start in a state `s` a loader makes from it; and let `m0` be the
memory the source defines (`InitMem`). Then the process on the machine
with the exit code (`Rv.eflts`):

* never fails (`Safe`), whatever the program does;
* terminates with status `x` and trace `tr` exactly when the core program
  terminates in the checked semantics (`cChecked`) with status `x` and
  device events whose accesses are `tr`; the status is `trapStatus` after
  an arithmetic operator applied where it is undefined (§6.5p5, §6.5.5p5,
  §6.5.5p6, §6.5.7p3, §6.5.7p4);
* runs forever exactly when the core program does in the checked
  semantics;
* has as traces the prefixes of the core program's device events;
* and, if in the surface semantics, from `m0`, the program initializes
  its objects (§6.7.9), places the `const` ones in read-only storage
  (§6.7.3p6) and `main` returns `v` with the memory `m'`
  (`LProg.RunsFrom`), then `v` is a value of `int`, and the process
  terminates with exit status `v` and the accesses of `main` to devices
  as its trace (§5.1.2.3p6), with no other status or trace, and does not
  run forever.

It does not say that every exit of the process is one the surface
semantics allows when the surface semantics has no run of `main` that
returns: that needs a front end proved from core to surface (see the
module's documentation). -/
theorem elabUnit_compileBounded {t : Target} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} {dev : Nat → Nat → Bool} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hchk : check t prog dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hb : bounded t prog o.pf o.top = true)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
    (∀ x tr, L.Terminates s x tr ↔
      ∃ tr0, (cChecked ctx).Terminates (.call mainType (.ptr p) [] [], m) x tr0 ∧
        deviceEvents o.pf tr0 = tr) ∧
    ((cChecked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cChecked ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents o.pf tr0) ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start" } : LProg).RunsFrom t.dataModel
            (fun x => (ctx.globals.lookup x).getD default) m0 v m' →
      t.dataModel.inRange .int v.toInt ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hS, hT, hD, hO⟩ := compileBounded_correct ht hchk hdev hc hb hst hp hs
  refine ⟨hS, hT, hD, hO, fun v m' hr => ?_⟩
  obtain ⟨hin, -, hT', hD'⟩ := elabUnit_compileChecked_exit_src ht hu hmain he hc hst hp hs hi hr
  exact ⟨hin, hT', hD'⟩

/-- **The safe profile, from the C source to the process, with the
initializations proved** (§5.1.2.2.3). As `elabUnit_compileBounded`,
with its last part without the hypothesis that the objects are
initialized: from the memory the source defines (`InitMem`), the
initializations of the objects (§5.1.2p1, §6.7.9) succeed, with the
memory `m1` (`elabUnit_linitObjs`), and when, with the `const` objects
then in read-only storage (§6.7.3p6), `main` returns `v` with the memory
`m'` in the surface semantics (`LProg.Returns`), then `v` is a value of
`int`, and the process terminates with exit status `v` and the accesses
of `main` to devices as its trace (§5.1.2.3p6), with no other status or
trace, and does not run forever. -/
theorem elabUnit_compileBounded_init {t : Target} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} {dev : Nat → Nat → Bool} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hchk : check t prog dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hb : bounded t prog o.pf o.top = true)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧
    (∀ x tr, L.Terminates s x tr ↔
      ∃ tr0, (cChecked ctx).Terminates (.call mainType (.ptr p) [] [], m) x tr0 ∧
        deviceEvents o.pf tr0 = tr) ∧
    ((cChecked ctx).Diverges (.call mainType (.ptr p) [] [], m) ↔ L.Diverges s) ∧
    (∀ tr, L.Observes s tr ↔
      ∃ tr0, (cChecked ctx).Observes (.call mainType (.ptr p) [] [], m) tr0 ∧
        tr <+: deviceEvents o.pf tr0) ∧
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
               startFrame := o.pf.frame ".start" } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
      t.dataModel.inRange .int v.toInt ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hS, hT, hD, hO, hR⟩ :=
    elabUnit_compileBounded ht hu hmain he hchk hdev hc hb hst hp hs hi
  obtain ⟨m1, h1⟩ := elabUnit_linitObjs ht hu hmain he hst rfl hi
  exact ⟨hS, hT, hD, hO, m1, h1, fun v m' hr => hR v m' ⟨m1, h1, hr⟩⟩

/-- **The executable of a program with run-time checks does what the core program does in the checked semantics**, if that does not fail: for the
program `prog` that `forTarget` gives for the core program `pg`, on RV32 with 64-bit integers lowered (`compileChecked_correct`,
`Wide.lowered_behaves`). The core program has the objects of `prog` at the same addresses. -/
theorem checked_core {t : Target} {prog pg : Program} {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all) (hf : Front.forTarget t pg true = .ok prog)
    (hw : Wide.changes t pg = true → Wide.okProg t.dataModel pg = true) (hc : compileChecked t prog ly = .ok o)
    (hst : startProgram t prog (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) :
    ∃ ctx1, startProgram t (Wide.withAdded t pg true) (Wide.userPlatform t pg (Stk.stackPlatform o.pf o.top) true) = .ok (ctx1, m, p) ∧
      ctx1.globals = ctx.globals ∧
      ((cChecked ctx1).Safe (Wide.mainCall p m) →
        let L := Rv.eflts (o.cfg t)
        L.Safe s ∧
        (∀ v tr, L.Terminates s v tr ↔
          ∃ tr0, (cChecked ctx1).Terminates (Wide.mainCall p m) v tr0 ∧ deviceEvents o.pf tr0 = tr) ∧
        ((cChecked ctx1).Diverges (Wide.mainCall p m) ↔ L.Diverges s) ∧
        (∀ tr, L.Observes s tr ↔
          ∃ tr0, (cChecked ctx1).Observes (Wide.mainCall p m) tr0 ∧ tr <+: deviceEvents o.pf tr0)) := by
  have hl := Wide.forTarget_lower ht hf
  obtain ⟨htop, hd⟩ := compileCfg_devices hc
  obtain ⟨ctx1, ctx2, m', h1, h2, -, h3⟩ := hl.behaves ht hw (pf := Stk.stackPlatform o.pf o.top) rfl htop hd hst
  refine ⟨ctx1, h1, hl.globals ht hw (pf := Stk.stackPlatform o.pf o.top) rfl htop hd hst h1, fun hsafe => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := h3 rfl hsafe
  obtain ⟨k1, k2, k3, k4⟩ := compileChecked_correct ht hc h2 b1 hp hs
  refine ⟨k1, fun v tr => (k2 v tr).trans ?_, b3.trans k3, fun tr => (k4 tr).trans ?_⟩
  · exact exists_congr fun tr0 => and_congr_left fun _ => (b2 v tr0).symm
  · exact exists_congr fun tr0 => and_congr_left fun _ => (b4 tr0).symm

/-- **The compiler with run-time checks, from the C source, for a program that
computes with floating types** (§5.1.2.2.3, Annex F). As
`elabUnit_compileChecked_exit_src`, for the program that `elabProgram` gives
for the file `path`, which has the functions for the operations in front
(`Front.Fp.needed`): what `safecc --checked` compiles. On RV32 `prog` has the
64-bit integers lowered, with which the operations on floating types compute;
the lowering has to be proved for the program (`Wide.okProg`), and the C program
has as much less memory as its functions may need (`Wide.userPlatform`). A
program that the lowering does not change is compiled as it is.
If `main` returns `v` with the memory `m'` in the surface semantics, with the
storage that the program uses for the operations (`callStore ctx0`), the
process never fails and terminates with exit status `v` and the accesses of
`main` to devices as its trace, with no other. -/
theorem driver_compileChecked_src {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 true = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hc : compileChecked t prog ly = .ok o)
    (hst : startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 true ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1 true).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true) = .ok (ctx0, m, p)) :
    let L := Rv.eflts (o.cfg t)
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true).frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
      t.dataModel.inRange .int v.toInt ∧ L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨ctx1, hst1, hgl, hbeh⟩ := checked_core ht hf hw hc hst hp hs
  obtain ⟨m1, h1, h2⟩ := driver_core_run_front ht hu hmain he (inFront_added ht he h0 hf rfl rfl) h0
    (userPlatform_frame t p1 (Stk.stackPlatform o.pf o.top) true) hst1 hgl hi
    (dv := {}) (st := callStore ctx0) fun c h I => by rw [hst0] at h; cases h; exact storeOk_input I
  refine ⟨m1, h1, fun v m' hr => ?_⟩
  have h2 := h2 v m' hr
  obtain ⟨hin, n, hn⟩ := h2 (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true).input (DevOk.none _)
  obtain ⟨hsafe, hterm, hdiv⟩ := cChecked_safe_of_runMain hn hst1
  obtain ⟨hS, hT, hD, -⟩ := hbeh hsafe
  refine ⟨hin, hS, fun y tr => ?_, fun h => hdiv (hD.mpr h)⟩
  rw [hT y tr]
  constructor
  · rintro ⟨tr0, h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := (hterm y tr0).mp h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hterm _ _).mpr ⟨rfl, rfl⟩, rfl⟩

/-- **The safe profile, from the C source to the process, for a program that
computes with floating types** (§5.1.2.2.3, Annex F). As
`elabUnit_compileBounded_init`, for the program that `elabProgram` gives for
the file `path`, which has the floating types replaced by the integers of
their encodings and the functions for the operations in front
(`Front.Fp.needed`): let the check of the safe profile accept that program,
with those functions, and let the layout have room for its bound on memory,
which counts them. On RV32 the compiler takes `prog`, with 64-bit integers
lowered, for it (`forTarget`, `Wide.okProg`); the check and the bound are asked
of the program before that, with empty functions in front for those of the
lowering (`Wide.withAdded`), and with as much less memory as they may need
(`Wide.userPlatform`).

Then the process never fails, whatever the program does, ends or runs
forever as the core program does in the checked semantics, and, if `main`
returns `v` with the memory `m'` in the surface semantics, with the storage
that the program uses for the operations on floating types
(`callStore ctx0`), it terminates with exit status `v` and the accesses of
`main` to devices as its trace, with no other, and does not run forever. The
values of the operations are those of IEC 60559 (`safecc.C.Ieee`).

As for `elabUnit_compileBounded`, the program is elaborated without the
checks of indices, pointers and conversions that `--safe` adds: the theorem
about the program with them is `driver_compileBounded_src`. -/
theorem driver_compileBounded_fp {t : Target} {path : String} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog p1 p0 : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} {dev : Nat → Nat → Bool} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabProgram t [(path, tu)] = .ok p1)
    (hf : Front.forTarget t p1 true = .ok prog)
    (hw : Wide.changes t p1 = true → Wide.okProg t.dataModel p1 = true)
    (h0 : Elab.elabUnit t.dataModel tu = .ok (p0, used))
    (hchk : check t (Wide.withAdded t p1 true) dev = .ok ())
    (hdev : ∀ a s, dev a s = true → inDevice o.pf a s = true)
    (hc : compileChecked t prog ly = .ok o)
    (hb : bounded t (Wide.withAdded t p1 true) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true) o.top = true)
    (hst : startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true)
      (os ++ argvObjs (fs.lookup "main"))
      ((Wide.addedFuns t p1 true ++ Front.Fp.needed used).map (·.name) ++ startFuns fs) m0)
    {ctx0 : Ctx Stmt} (hst0 : startProgram t (Front.Fp.withFuns ((Wide.addedFuns t p1 true).map Wide.dummy)
      (Front.Fp.withFuns (Front.Fp.needed used) p0)) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true) = .ok (ctx0, m, p)) :
    let L := Rv.eflts (o.cfg t)
    (∃ ctx1, startProgram t (Wide.withAdded t p1 true) (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true) = .ok (ctx1, m, p) ∧
      L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔ ∃ tr0, (cChecked ctx1).Terminates (Wide.mainCall p m) x tr0 ∧ deviceEvents o.pf tr0 = tr) ∧
      ((cChecked ctx1).Diverges (Wide.mainCall p m) ↔ L.Diverges s) ∧
      (∀ tr, L.Observes s tr ↔ ∃ tr0, (cChecked ctx1).Observes (Wide.mainCall p m) tr0 ∧ tr <+: deviceEvents o.pf tr0)) ∧
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 ∧
    ∀ v m', ({ funs := fun g => fs.lookup g, room := (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true).frameRoom, objs := os,
               startFrame := o.pf.frame ".start", fst := callStore ctx0 } : LProg).Returns t.dataModel
            ((fun x => (ctx.globals.lookup x).getD default) ".argv")
            (lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) v m' →
      t.dataModel.inRange .int v.toInt ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨ctx1, hst1, hS, hT, hD, hO⟩ := compileBounded_wide ht (Wide.forTarget_lower ht hf) hw hchk hdev hc hb hst hp hs
  obtain ⟨ctx2, hst2, hgl, -⟩ := checked_core ht hf hw hc hst hp hs
  rw [hst1] at hst2
  cases hst2
  obtain ⟨m1, h1, h2⟩ := driver_core_run_front ht hu hmain he (inFront_added ht he h0 hf rfl rfl) h0
    (userPlatform_frame t p1 (Stk.stackPlatform o.pf o.top) true) hst1 hgl hi
    (dv := {}) (st := callStore ctx0) fun c h I => by rw [hst0] at h; cases h; exact storeOk_input I
  refine ⟨⟨ctx1, hst1, hS, hT, hD, hO⟩, m1, h1, fun v m' hr => ?_⟩
  have h2 := h2 v m' hr
  obtain ⟨hin, n, hn⟩ := h2 (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top) true).input (DevOk.none _)
  obtain ⟨-, hterm, hdiv⟩ := cChecked_safe_of_runMain hn hst1
  refine ⟨hin, fun y tr => ?_, fun h => hdiv (hD.mpr h)⟩
  rw [hT y tr]
  constructor
  · rintro ⟨tr0, g1, rfl⟩
    obtain ⟨rfl, rfl⟩ := (hterm y tr0).mp g1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hterm _ _).mpr ⟨rfl, rfl⟩, rfl⟩

end safecc.Safe
