-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Compile
import safecc.Front.Sem.ElabRun
import safecc.Front.Sem.LInit
import safecc.C.MachineEquiv

/-!
# From the C source to the process: the end-to-end theorem

The front end is proved against the surface semantics of the fragment:
what `main` returns there, the core program the elaborator gives returns
under the interpreter, with enough fuel. Here the surface program's
`main` starts from the memory the core start-up gives, which the program
determines (`elabUnit_runStart`, `elabUnit_run`): a hypothesis about the
surface run from a memory chosen by an existential could be met by a
memory from which nothing runs. The back end is proved against the
abstract machine of the core language, for programs that do not fail
there (`compile_correct`). The interpreter and the machine agree
(`Machine.machine_of_interp`), and the machine is deterministic (`LTS`):
one run of it that reaches the end of `main` is its only behaviour. So it
does not fail (`LTS.safe_of_run`, `cLTS_safe_of_runMain`), and the two
theorems compose (`elabUnit_compile_exit`, `elabUnit_compile_exit_funs`):
the process the executable makes exits with the value `main` returns
(§5.1.2.2.3), never fails, never runs forever, and its accesses to
devices are those of the program, whatever the devices answer to reads
of their registers (`compile_correct_input`: one executable serves every
input). `elabUnit_compile_exit_src` states it with the surface run
started from the memory the source defines (`InitMem`, `RunsFrom`), so
that the memory of the core start-up plays no part in it.
`safecc_tests/EndToEnd.lean` instantiates the theorems for a concrete
program, every hypothesis discharged.
-/

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab safecc.Compiler

/-! ## The data models of the targets -/

/-- Every target meets what the fragment needs of its data model. -/
theorem psane_target {t : Target} (ht : t ∈ Target.all) :
    PSane t.dataModel ∧ (t.dataModel = .lp64 ∨ t.dataModel = .ilp32) := by
  simp only [Target.all, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨psane_lp64, .inl rfl⟩
  · exact ⟨psane_ilp32, .inr rfl⟩

/-! ## The surface program started from the core start-up's memory -/

/-- The memory the core start-up leaves is small (`Small`): what
`static_start` gives once the surface initializations succeed, without
them. -/
theorem static_start_small {t : Target} {pf : Platform} {prog : Program} {ctx : Ctx Stmt}
    {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel) {ptrs : String → Pointer}
    {FS : List (String × LFun)} {OS : List LObj}
    (hgr : GlobalsR t.dataModel ptrs FS OS prog.globals OS)
    {E : TypeEnv} (hco : defineAll t.dataModel prog.composites [] = some E)
    (hpos : ∀ ci ∈ E, 0 < ci.size) (hnd : (prog.funs.map (·.name)).Nodup)
    (hob : ∀ o ∈ OS, TExt o.σ.tags E ∧ ldeclOk t.dataModel o.σ o.name o.ty = true ∧
      ∀ i, o.init = some i → linitIOk t.dataModel o.σ o.ty i = true)
    (hond : (OS.map (·.name)).Nodup)
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) : Small t.dataModel ctx m := by
  have hgn : (prog.globals.map (·.name)).Nodup := by rw [hgr.names]; exact hond
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -⟩ :=
    startProgram_globalsE hs hco hpos hnd hgn (fun g hg => by
      obtain ⟨o, ho, hn, hty, -⟩ := hgr.mem g hg
      obtain ⟨ht, hok, -⟩ := hob o ho
      simp only [ldeclOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hok
      obtain ⟨-, ⟨sz, al⟩, h1, h2⟩ := hok
      exact ⟨sz, al, by rw [hty]; exact sizeAlign_ext ht o.ty h1, h2⟩) hst
  exact hsm

/-- **The elaborator proved from the memory the core start-up gives.**
As `elabUnit_runStaticM`, with the surface program's `main` started from
the memory `m` the core start-up leaves (§5.1.2), which is determined by
the program, rather than from a memory before the initializations: when
`main` returns `v` with the memory `m'` from `m` in the surface semantics
(`LProg.Returns`), the core program returns `v` from `main` and exits
with it (§5.1.2.2.3), with enough fuel. That `m` is what the surface
semantics makes of a zero-filled memory (§6.7.9p10) by its
initializations (§6.7.9) and the protection of the `const` objects
(§6.7.3p6), whenever these succeed, is the conjunct of
`elabUnit_runStaticM` on `linitObjs`. -/
theorem elabUnit_runStart {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {mainPtr : Pointer} (hs : PSane t.dataModel)
    (hdmt : t.dataModel = .lp64 ∨ t.dataModel = .ilp32)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, mainPtr)) (hfr : pf.frame = frame)
    {v : SV} {m' : Mem}
    (hr : ({ funs := fun g => fs.lookup g, room := pf.frameRoom, objs := os,
             startFrame := frame ".start" } : LProg).Returns t.dataModel
          ((ctx.globals.lookup ".argv").getD default) m v m') :
    t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
      runMain t prog pf n = .ok (.int .int v.toInt, m') ∧
        runProgram t prog n pf = .ok v.toInt := by
  have hsz : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofLong := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  have hszp : t.dataModel.sizeOf (sizeKind t.dataModel) = t.dataModel.sizeofPointer := by
    rcases hdmt with e | e <;> rw [e] <;> decide
  change LProg.Returns _ _ ((fun x => (ctx.globals.lookup x).getD default) ".argv") m v m' at hr
  generalize hptrs : (fun x => (ctx.globals.lookup x).getD default) = ptrs at hu hr
  have hptrs' : ∀ x p, ctx.globals.lookup x = some p → ptrs x = p := fun x p h => by
    rw [← hptrs]; simp [h]
  obtain ⟨E, hco, hpos, -, hft, hot, f, hfm, hret, funs, hfnames, hel, hcase⟩ :=
    elabUnit_progG hs frame ptrs hu hmain he
  have hob := lunit_objs hu
  have hft' : ∀ g f, fs.lookup g = some f → TExt f.σ.tags E ∧ ∀ ci ∈ f.σ.tags, 0 < ci.size :=
    fun g f hf => hft (g, f) (lookup_mem hf)
  rcases hcase with ⟨hp, hgr, hmn, hfuns⟩ | ⟨hp, gs, hgr, hgl, hmn, hfuns⟩
  · -- `int main(void)`
    obtain ⟨hond, hdisj⟩ := lunit_distinct hu
    have hob' : ∀ o ∈ os, TExt o.σ.tags E ∧ ldeclOk t.dataModel o.σ o.name o.ty = true ∧
        ∀ i, o.init = some i → linitIOk t.dataModel o.σ o.ty i = true ∧
          lstaticOk o.σ.tags o.ty i = true :=
      fun o ho => ⟨hot o ho, (hob o ho).2.1, (hob o ho).2.2⟩
    have hnd : (prog.funs.map (·.name)).Nodup := by
      rw [hfuns, hfnames]; exact lunit_names _ _ _ _ hu
    obtain ⟨hdm, htenv, hpf, hmp, hptr, hga, -, -, -⟩ := static_start hs hptrs' hgr hco
      hpos hnd hob' (fun _ _ _ => ⟨hsz, hszp⟩) hond (by rw [hfuns, hfnames]; exact hdisj)
      (by rw [hfuns, hfnames]; exact lunit_noFp hu)
      (fun g f hf => by rw [hfuns, hfnames]; exact lookup_mem_keys hf) hst
    have hsm := static_start_small hs hgr hco hpos hnd
      (fun o ho => ⟨(hob' o ho).1, (hob' o ho).2.1, fun i hi => ((hob' o ho).2.2 i hi).1⟩) hond hst
    have hcf := coreFuns_ofG hfnames (fun fd hfd => hptr fd (by rw [hfuns]; exact hfd))
      (fun fd hfd => by
        obtain ⟨f, h1, h2, h3, h4, h5⟩ := hel fd hfd
        exact ⟨f, h1, h2, h3, h4, fun ctx call' a b c d qs hq => (h5 ctx call' a b c d qs hq).ret⟩)
      (elFacts_end hel hdm htenv hga (by rw [startProgram_mainName hst, hmn]))
      (elFacts_norm hel hdm htenv hga) hdm htenv hga
    obtain ⟨hv, hN⟩ := prog_main hs hdm hu hft' hcf rfl (by rw [hpf, hfr]) (by rw [hpf])
      htenv ⟨f, hfm, hret, hp⟩ hsm hr
    rw [show corePtr ctx "main" = mainPtr by simp [corePtr, ← hmn, hmp]] at hN
    exact run_finish hst hv hN
  · -- `int main(int argc, char **argv)`
    obtain ⟨hnd, hond, hdisj, hfp, hfn⟩ := args_names hu hfnames
    have hgr' : GlobalsR t.dataModel ptrs fs (os ++ [argvObj]) prog.globals (os ++ [argvObj]) := by
      rw [hgl]; exact (hgr.append globalsR_argv).mono fun o ho => List.mem_append_left _ ho
    have hob' : ∀ o ∈ os ++ [argvObj], TExt o.σ.tags E ∧
        ldeclOk t.dataModel o.σ o.name o.ty = true ∧
        ∀ i, o.init = some i → linitIOk t.dataModel o.σ o.ty i = true ∧
          lstaticOk o.σ.tags o.ty i = true := fun o ho => by
      rcases List.mem_append.1 ho with ho | ho
      · exact ⟨hot o ho, (hob o ho).2.1, (hob o ho).2.2⟩
      · rw [List.mem_singleton] at ho
        subst ho
        exact argvObj_ok (main_ptrBound hu hfm hp) E
    have hnd' : (prog.funs.map (·.name)).Nodup := by rw [hfuns]; exact hnd
    obtain ⟨hdm, htenv, hpf, hmp, hptr, hga, -, -, -⟩ := static_start hs hptrs' hgr' hco
      hpos hnd' hob' (fun _ _ _ => ⟨hsz, hszp⟩) hond (by rw [hfuns]; exact hdisj)
      (by rw [hfuns]; exact hfp) (fun g f hf => by rw [hfuns]; exact hfn g f hf) hst
    have hsm := static_start_small hs hgr' hco hpos hnd'
      (fun o ho => ⟨(hob' o ho).1, (hob' o ho).2.1, fun i hi => ((hob' o ho).2.2 i hi).1⟩) hond hst
    have hcf := coreFuns_ofG (by rw [withRet0_names]; exact hfnames)
      (fun fd hfd => hptr fd (by rw [hfuns]; exact List.mem_append_left _ hfd))
      (withRet0_facts hel)
      (withRet0_end hel hdm htenv (fun o ho => hga o (List.mem_append_left _ ho))
        (by rw [hdm]; exact inRange_zero hs.sane _))
      (withRet0_norm hel hdm htenv fun o ho => hga o (List.mem_append_left _ ho))
      hdm htenv fun o ho => hga o (List.mem_append_left _ ho)
    obtain ⟨sp, id, hsp, hspid, hsf⟩ := hptr startFun (by rw [hfuns]; simp)
    obtain ⟨hv, hN⟩ := start_call hs hdm hu hft' hcf rfl (by rw [hpf, hfr]) (by rw [hpf]) rfl
      htenv hfm hret hp hsp hspid hsf (hga argvObj (by simp)) hsm hr
    have hsp' : ctx.funPtrs.lookup ".start" = some sp := hsp
    rw [hmn, hsp'] at hmp
    cases hmp
    exact run_finish hst hv hN

end safecc.Front.Sem

namespace safecc.Compiler

open safecc.C

/-! ## A run of the machine to the end of `main` is its behaviour -/

/-- A state of the machine that is final as a state of `cLTS` is final
for the machine. -/
theorem cLTS_final_isFinal {ctx : Ctx Stmt} {s : Machine.State} {m : Mem} {v : Int}
    (h : (cLTS ctx).final (s, m) = some v) : s.isFinal = true := by
  simp only [cLTS] at h
  split at h
  · rfl
  · cases h

/-- A run of the machine that ends where `cLTS` ends is a run of `cLTS`. -/
theorem cLTS_run_of_run {ctx : Ctx Stmt} {n : Nat} {s s' : Machine.State} {m m' : Mem}
    {v : Int} (h : Machine.run ctx n s m = .ok (s', m'))
    (hf : (cLTS ctx).final (s', m') = some v) : (cLTS ctx).run n (s, m) = .ok (s', m') := by
  induction n generalizing s m with
  | zero =>
    simp only [Machine.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    by_cases hs : s.isFinal = true
    · simp only [Machine.run, hs, ite_true] at h
      cases h
      exact LTS.run_final hf _
    · have hn : (cLTS ctx).final (s, m) = none := by
        cases hc : (cLTS ctx).final (s, m) with
        | none => rfl
        | some _ => exact absurd (cLTS_final_isFinal hc) hs
      simp only [Machine.run, hs, Bool.false_eq_true, ite_false] at h
      split at h
      · rename_i s1 m1 hst
        rw [LTS.run_succ hn (by simpa [cLTS] using hst)]
        exact ih h
      · cases h

/-- **A deterministic system that reaches a final state is safe**, and
that final state is its only behaviour. -/
theorem LTS.safe_of_run {L : LTS} {s s' : L.S} {n : Nat} {v : Int} (h : L.run n s = .ok s')
    (hf : L.final s' = some v) :
    L.Safe s ∧ (∀ v' tr, L.Terminates s v' tr ↔ v' = v ∧ tr = L.events s') ∧ ¬ L.Diverges s := by
  refine ⟨fun k f hk => ?_, fun v' tr => ⟨?_, ?_⟩, fun hd => ?_⟩
  · rcases Nat.le_total k n with hkn | hnk
    · rw [LTS.run_mono_error hk hkn] at h; cases h
    · rw [LTS.run_mono_final h hf hnk] at hk; cases hk
  · rintro ⟨k, s1, hk, hf1, rfl⟩
    have h1 := LTS.run_mono_final h hf (Nat.le_max_left n k)
    rw [LTS.run_mono_final hk hf1 (Nat.le_max_right n k)] at h1
    cases h1
    rw [hf] at hf1
    cases hf1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨n, s', h, hf, rfl⟩
  · obtain ⟨s1, h1, hf1⟩ := hd n
    rw [h] at h1
    cases h1
    rw [hf] at hf1
    cases hf1

/-- **A core program that returns from `main` under the interpreter does
not fail on the abstract machine.** If `main` returns the integer `x`
with the final memory `m'` within some fuel (§5.1.2.2.3), then, the
machine being deterministic and agreeing with the interpreter
(`Machine.machine_of_interp`), the machine started as the start-up leaves
it never fails, terminates with exit status `x` and the events of `m'`,
and does nothing else. -/
theorem cLTS_safe_of_runMain {t : Target} {prog : Program} {pf : Platform} {fuel : Nat}
    {k : IntKind} {x : Int} {m' : Mem} {ctx : Ctx Stmt} {m : Mem} {p : Pointer}
    (hr : runMain t prog pf fuel = .ok (.int k x, m'))
    (hst : startProgram t prog pf = .ok (ctx, m, p)) :
    let L := cLTS ctx
    let s := ((.call mainType (.ptr p) [] [], m) : L.S)
    L.Safe s ∧ (∀ v tr, L.Terminates s v tr ↔ v = x ∧ tr = m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨n, hn⟩ := safecc.C.Machine.machine_of_interp hr (by simp)
  simp only [Machine.runMain, hst, bind, Except.bind] at hn
  split at hn
  · rename_i v m1 hrun
    cases hn
    exact LTS.safe_of_run (cLTS_run_of_run hrun rfl) rfl
  · cases hn
  · cases hn

end safecc.Compiler

namespace safecc.Front.Sem

open safecc.C safecc.C.Interp safecc.Front.Elab safecc.Compiler

/-! ## The end-to-end theorem -/

/-- The back end, from a core program that returns from `main` under the
interpreter: the process the executable makes never fails, terminates
with `main`'s value as its exit status and the accesses to devices of
the run as its trace, with no other, and does not run forever. -/
theorem compile_exit_of_runMain {t : Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    {fuel : Nat} {x : Int} {m' : Mem} (ht : t ∈ Target.all) (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    (hrun : runMain t prog (Stk.stackPlatform o.pf o.top) fuel = .ok (.int .int x, m')) :
    let L := Rv.eflts (o.cfg t)
    L.Safe s ∧ (∀ y tr, L.Terminates s y tr ↔ y = x ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hsafe, hterm, hdiv⟩ := cLTS_safe_of_runMain hrun hst
  obtain ⟨hS, hT, hD, -⟩ := compile_correct ht hc hst hsafe hp hs
  refine ⟨hS, fun y tr => ?_, fun h => hdiv (hD.mpr h)⟩
  rw [hT y tr]
  constructor
  · rintro ⟨tr0, h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := (hterm y tr0).mp h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hterm _ _).mpr ⟨rfl, rfl⟩, rfl⟩

/-- `compile_exit_of_runMain`, for every answer of the devices: a core
program that returns from `main` under the interpreter on the platform
whose devices answer by `I` makes the machine of the executable whose
devices answer by `I` (`compile_correct_input`) never fail, terminate
with `main`'s value as its exit status and the accesses to devices of the
run as its trace, with no other, and not run forever. -/
theorem compile_exit_of_runMain_input {t : Target} {prog : Program} {ly : Layout} {o : Compiled}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    {fuel : Nat} {x : Int} {m' : Mem} (ht : t ∈ Target.all) (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s) (I : Rv.Input)
    (hrun : runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) fuel =
      .ok (.int .int x, m')) :
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧ (∀ y tr, L.Terminates s y tr ↔ y = x ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hsafe, hterm, hdiv⟩ :=
    cLTS_safe_of_runMain hrun (Pipeline.startProgram_withInput (pf := Stk.stackPlatform o.pf o.top) I hst)
  obtain ⟨hS, hT, hD, -⟩ := compile_correct_input ht hc hst hp hs I hsafe
  refine ⟨hS, fun y tr => ?_, fun h => hdiv (hD.mpr h)⟩
  rw [hT y tr]
  constructor
  · rintro ⟨tr0, h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := (hterm y tr0).mp h1
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, (hterm _ _).mpr ⟨rfl, rfl⟩, rfl⟩

/-- **The C source to the process, end to end** (§5.1.2.2.3).

Let `tu` be a translation unit on a supported target `t` (RV64 or RV32),
and let the following hold.

1. *The program is in the proved fragment.* Once each declaration has
   one declarator (`Ast.splitUnit`), the surface semantics of the
   fragment reads `tu` as the functions `fs` and the objects of static
   storage duration `os` (`lunit`), with the frame of each function as
   large as the compiler makes it (`o.pf.frame`) and each object where
   the start-up puts it (`ctx.globals`).
2. *`main` has one of the two standard signatures*, `int main(void)` or
   `int main(int argc, char **argv)` (§5.1.2.2.1p1).
3. *The front end succeeds*: the elaborator gives the core program
   `prog` for `tu`.
4. *The back end succeeds*: `compile` gives the executable `o.file` for
   `prog`, with the layout `ly`.
5. *The core program starts*: its start-up (§5.1.2), on the platform
   the compiler compares on (`o.pf`, with the stack below `o.top`), gives
   the program context `ctx`, the memory `m` and `main`'s address `p`.
   It may fail only for a lack of memory (§5.2.4.1).
6. *The executable is loaded*: `o.file` reads as the ELF image `img`,
   and the machine starts in a state `s` a loader makes from it
   (`EmitProof.Loads`): at the entry point, without events, with the
   image's bytes in memory, and any registers and other memory.
7. *The source program returns `v`*: in the surface semantics, `main`,
   started from the memory `m` (with parameters: called with `argc` 0
   and `argv` pointing to the object for the arguments, §5.1.2.2.1p2,
   from a start-up whose frame takes `o.pf.frame ".start"`), returns `v`
   with the memory `m'` (`LProg.Returns`, at some depth of calls).

Then, first, `m` is the memory the surface semantics starts `main`
from: the memory `m0` the program starts with (`InitMem`, defined from
the source and the platform alone, and only one memory is it), in which
each object of `tu`, and the object for the arguments of `main`, is an
allocation of its own with all bytes zero (`ZeroObjs`, §6.7.9p10), is
such that the initializations of the objects (`linitObjs`, §5.1.2p1,
§6.7.9), whenever they succeed, and the placing of the `const` objects
in read-only storage (`lprotect`, §6.7.3p6) make `m` from it
(`elabUnit_compile_exit_src` takes the surface run from `m0` instead).
And, second, `v` is a value of `int`, and, whatever the devices answer
to reads of their registers (every input `I`, §6.7.3p7; one file serves
them all, `compile_withInput`; a device that changes with time is one
such input for each run, `Rv.frun_limit`), the process on the machine
with the exit code, in an execution environment that provides `exit`
(`Rv.eflts`):

* never fails (`Safe`);
* terminates, with exit status `v` (the argument of the `exit` system
  call, all of `int`; the host may report only its low 8 bits) and with
  the accesses of `main` to devices as its trace (§5.1.2.3p6), and
  terminates with no other status or trace;
* does not run forever. -/
theorem elabUnit_compile_exit {t : Target} {tu : Ast.TransUnit} {fs : List (String × LFun)}
    {os : List LObj} {prog : Program} {used : List String} {ly : Layout} {o : Compiled}
    {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image} {s : Rv.State}
    (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {v : SV} {m' : Mem}
    (hr : ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
             startFrame := o.pf.frame ".start" } : LProg).Returns t.dataModel
          ((ctx.globals.lookup ".argv").getD default) m v m') :
    (∃ m0, InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
        (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0 ∧
      ZeroObjs t.dataModel (os ++ argvObjs (fs.lookup "main"))
        (fun x => (ctx.globals.lookup x).getD default) m0 ∧
      ∀ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 →
        m = lprotect (fun x => (ctx.globals.lookup x).getD default) os m1) ∧
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  obtain ⟨m0, hi, hz, hm, -⟩ :=
    elabUnit_runStaticM (pf := Stk.stackPlatform o.pf o.top) hps hdm hu hmain he hst rfl
  obtain ⟨hin, -⟩ :=
    elabUnit_runStart (pf := Stk.stackPlatform o.pf o.top) hps hdm hu hmain he hst rfl hr
  refine ⟨⟨m0, hi, hz, hm⟩, hin, fun I => ?_⟩
  obtain ⟨-, N, hN⟩ :=
    elabUnit_runStart (pf := (Stk.stackPlatform o.pf o.top).withInput I) (ctx := ctx.withInput I)
      hps hdm hu hmain he (Pipeline.startProgram_withInput I hst) rfl hr
  exact compile_exit_of_runMain_input ht hc hst hp hs I (hN N (Nat.le_refl N)).1

/-- **The C source to the process, from the memory the source defines**
(§5.1.2.2.3). As `elabUnit_compile_exit`, with the surface run started
from the memory the program starts with, which the source and the
platform define (`InitMem`; only one memory is it) rather than from the
memory the core start-up gives: when, from it, the program initializes
its objects (§5.1.2p1, §6.7.9), places the `const` ones in read-only
storage (§6.7.3p6) and `main` returns `v` with the memory `m'`
(`LProg.RunsFrom`, at some depth of calls; with parameters, `main` is
called with `argc` 0 and `argv` pointing to the object for the
arguments, §5.1.2.2.1p2), then `v` is a value of `int`, and, whatever the
devices answer (every input `I`, §6.7.3p7), the process the executable
makes never fails, terminates with exit status `v` and the accesses of
`main` to devices as its trace (§5.1.2.3p6), with no other, and does not
run forever. The core start-up (`hst`) is assumed to succeed, which it
may fail to do only for a lack of memory (§5.2.4.1); its memory plays no
part in the statement. That the initializations succeed is part of the
hypothesis `RunsFrom` here; `elabUnit_linitObjs` proves it of every unit
`lunit` accepts, and `elabUnit_compile_exit_init` states this theorem
without it. -/
theorem elabUnit_compile_exit_src {t : Target} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0)
    {v : SV} {m' : Mem}
    (hr : ({ funs := fun g => fs.lookup g, room := o.pf.frameRoom, objs := os,
             startFrame := o.pf.frame ".start" } : LProg).RunsFrom t.dataModel
          (fun x => (ctx.globals.lookup x).getD default) m0 v m') :
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  have key : ∀ I : Rv.Input, t.dataModel.inRange .int v.toInt ∧ ∃ N, ∀ n, N ≤ n →
      runMain t prog ((Stk.stackPlatform o.pf o.top).withInput I) n = .ok (.int .int v.toInt, m') ∧
        runProgram t prog n ((Stk.stackPlatform o.pf o.top).withInput I) = .ok v.toInt := by
    intro I
    obtain ⟨m0', hi', -, -, hrun⟩ :=
      elabUnit_runStaticM (pf := (Stk.stackPlatform o.pf o.top).withInput I)
        (ctx := ctx.withInput I) hps hdm hu hmain he (Pipeline.startProgram_withInput I hst) rfl
    obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
    exact hrun v m' hr
  refine ⟨(key (o.cfg t).platform.input).1, fun I => ?_⟩
  obtain ⟨-, N, hN⟩ := key I
  exact compile_exit_of_runMain_input ht hc hst hp hs I (hN N (Nat.le_refl N)).1

/-- The addresses of a supported target have as many bits as its
pointers. -/
theorem xlen_target {t : Target} (ht : t ∈ Target.all) :
    t.xlen = 8 * t.dataModel.sizeofPointer := by
  simp only [Target.all, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> rfl

/-- **The initializations of a translation unit of the fragment succeed**
(§5.1.2p1, §6.7.9p4). For a unit that `lunit` accepts, with its objects
where the core start-up puts them, the initializations of its objects with
static storage duration in the surface semantics (`linitObjs`) succeed
from the memory the source defines (`InitMem`): `lunit` checks that each
constant initializer is evaluated without an undefined behaviour
(`linitC`: no pointer arithmetic leaves its object, §6.5.6p8, and no
conversion gives a pointer misaligned for its type, §6.3.2.3p7). -/
theorem elabUnit_linitObjs {t : Target} {pf : Platform} {frame : String → Nat}
    {tu : Ast.TransUnit} {fs : List (String × LFun)} {os : List LObj} {prog : Program}
    {used : List String} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hst : startProgram t prog pf = .ok (ctx, m, p)) (hfr : pf.frame = frame)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen pf (os ++ argvObjs (fs.lookup "main"))
      (startFuns fs) m0) :
    ∃ m1, linitObjs t.dataModel (fun x => (ctx.globals.lookup x).getD default) os m0 = .ok m1 := by
  obtain ⟨hps, hdm⟩ := psane_target ht
  obtain ⟨m0', hi', hz, -⟩ := elabUnit_runStaticM hps hdm hu hmain he hst hfr
  obtain rfl : m0' = m0 := Option.some.inj (hi'.symm.trans hi)
  exact linitObjs_init hu (fun g hg => List.mem_append_left _ hg) hi hz
    (fun o ho => List.mem_append_left _ ho)
    (Nat.le_of_eq (xlen_target ht))

/-- **The C source to the process, from the memory the source defines,
with the initializations proved** (§5.1.2.2.3). As
`elabUnit_compile_exit_src`, without the hypothesis that the objects are
initialized: from the memory the source defines (`InitMem`), the
initializations of the objects (§5.1.2p1, §6.7.9) succeed, with the
memory `m1` (`elabUnit_linitObjs`); and when, with the `const` objects
then in read-only storage (§6.7.3p6), `main` returns `v` with the memory
`m'` (`LProg.Returns`, at some depth of calls; with parameters, `main` is
called with `argc` 0 and `argv` pointing to the object for the arguments,
§5.1.2.2.1p2), then `v` is a value of `int`, and, whatever the devices
answer (every input `I`, §6.7.3p7), the process the executable makes
never fails, terminates with exit status `v` and the accesses of `main`
to devices as its trace (§5.1.2.3p6), with no other, and does not run
forever. -/
theorem elabUnit_compile_exit_init {t : Target} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {os : List LObj} {prog : Program} {used : List String}
    {ly : Layout} {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some (fs, os))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {m0 : Mem} (hi : InitMem t.dataModel t.xlen (Stk.stackPlatform o.pf o.top)
      (os ++ argvObjs (fs.lookup "main")) (startFuns fs) m0) :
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
  obtain ⟨m1, h1⟩ := elabUnit_linitObjs ht hu hmain he hst rfl hi
  exact ⟨m1, h1, fun v m' hr =>
    elabUnit_compile_exit_src ht hu hmain he hc hst hp hs hi ⟨m1, h1, hr⟩⟩

/-- **The C source to the process, for programs of functions**
(§5.1.2.2.3). As `elabUnit_compile_exit`, for a translation unit without
objects of its own (its only object is the implementation's,
`scratchObj`), where the surface semantics starts `main` from the memory
the start-up of the core program leaves (`LProg.Returns`; with
parameters, `main` is called with `argc` 0 and `argv` pointing to the
object for the arguments, §5.1.2.2.1p2): if `main` returns `v` with the
memory `m'` there, then `v` is a value of `int`, and, whatever the devices answer (every
input `I`, §6.7.3p7), the process the executable makes never fails,
terminates with exit status `v` and the accesses of `main` to devices as
its trace, with no other, and does not run forever. -/
theorem elabUnit_compile_exit_funs {t : Target} {tu : Ast.TransUnit}
    {fs : List (String × LFun)} {prog : Program} {used : List String} {ly : Layout}
    {o : Compiled} {ctx : Ctx Stmt} {m : Mem} {p : Pointer} {img : Rv.Elf.Image}
    {s : Rv.State} (ht : t ∈ Target.all)
    (hu : lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) =
        some (fs, [scratchObj ((ctx.globals.lookup scratchId).getD default)]))
    (hmain : ∀ f, fs.lookup "main" = some f →
      f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy])
    (he : Elab.elabUnit t.dataModel tu = .ok (prog, used))
    (hc : compile t prog ly = .ok o)
    (hst : startProgram t prog (Stk.stackPlatform o.pf o.top) = .ok (ctx, m, p))
    (hp : Rv.Elf.parse o.file = some img) (hs : EmitProof.Loads img s)
    {v : SV} {m' : Mem}
    (hr : ({ LProg.ofList fs o.pf.frameRoom with startFrame := o.pf.frame ".start" } :
      LProg).Returns t.dataModel ((ctx.globals.lookup ".argv").getD default) m v m') :
    t.dataModel.inRange .int v.toInt ∧ ∀ I : Rv.Input,
    let L := Rv.eflts ((o.cfg t).withInput I)
    L.Safe s ∧
      (∀ x tr, L.Terminates s x tr ↔
        x = v.toInt ∧ tr = deviceEvents o.pf m'.events.reverse) ∧
      ¬ L.Diverges s := by
  obtain ⟨hps, -⟩ := psane_target ht
  obtain ⟨hin, -⟩ :=
    elabUnit_run (pf := Stk.stackPlatform o.pf o.top) hps hu hmain he hst rfl hr
  refine ⟨hin, fun I => ?_⟩
  obtain ⟨-, N, hN⟩ :=
    elabUnit_run (pf := (Stk.stackPlatform o.pf o.top).withInput I) (ctx := ctx.withInput I)
      hps hu hmain he (Pipeline.startProgram_withInput I hst) rfl hr
  exact compile_exit_of_runMain_input ht hc hst hp hs I (hN N (Nat.le_refl N)).1

end safecc.Front.Sem
