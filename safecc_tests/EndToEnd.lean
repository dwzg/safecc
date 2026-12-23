-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Elab.Tactic
import safecc.EndToEndProgram
import safecc.Safe.EndToEnd

/-!
# The end-to-end theorem says something

`elabUnit_compile_exit` and `elabUnit_compile_exit_src` instantiated for
one concrete program, `int main(void) { return 3; }`, with every
hypothesis discharged: the fragment reads it, the elaborator and the
compiler succeed, the core start-up succeeds, the executable reads as an
ELF image, a state loaded from it exists, and `main` returns 3 in the
surface semantics, from the memory the core start-up gives and from the
memory the source defines (`InitMem`). The kernel runs the elaborator,
the compiler, the start-up and the ELF reader (`decide +kernel`). The
conclusion: the process exits with status 3 and does nothing else,
whatever the devices answer.
-/

namespace EndToEndTests

open safecc safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Compiler

/-- Whether a computation succeeded. -/
def okB {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- The result of a computation that succeeded. -/
def getOk {ε α : Type} : (e : Except ε α) → okB e = true → α
  | .ok a, _ => a

theorem eq_getOk {ε α : Type} (e : Except ε α) (h : okB e = true) : e = .ok (getOk e h) := by
  cases e with
  | ok a => rfl
  | error _ => cases h

/-- `int main(void) { return 3; }` -/
def tuH : Ast.TransUnit :=
  [.fn 1 [.prim "int"] (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) []
    [.stmt 1 (.return (some (.const (.int 3 .int))))]]

-- The syntax tree spells the tokens of the source text, as the parser reads it.
#guard match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "main.c"
    "int main(void) { return 3; }\n") with
  | .ok tu => tu.tree.yield == tuH.tree.yield
  | .error _ => false

theorem elab_ok : okB (Elab.elabUnit Target.rv64.dataModel tuH) = true := by decide +kernel

def elabH : Program × List String := getOk _ elab_ok

theorem comp_ok : okB (compile Target.rv64 elabH.1 {}) = true := by decide +kernel

def oH : Compiled := getOk _ comp_ok

theorem start_ok :
    okB (startProgram Target.rv64 elabH.1 (Stk.stackPlatform oH.pf oH.top)) = true := by
  decide +kernel

def stH : Ctx Stmt × Mem × Pointer := getOk _ start_ok

def ptrsH : String → Pointer := fun x => (stH.1.globals.lookup x).getD default

theorem lunit_ok : (lunit Target.rv64.dataModel oH.pf.frame ptrsH { ids := fun _ => none }
    (Ast.splitUnit tuH)).isSome = true := by decide +kernel

def luH : List (String × LFun) × List LObj := Option.get _ lunit_ok

theorem parse_ok : (Rv.Elf.parse oH.file).isSome = true := by decide +kernel

def imgH : Rv.Elf.Image := Option.get _ parse_ok

/-- No page of the executable is both writable and executable
(`compile_wx`), and it has segments of both kinds. -/
theorem wxH : imgH.WX := (compile_wx (eq_getOk _ comp_ok) (Option.some_get parse_ok).symm).1

theorem segsH : imgH.segs.map (·.flags) = [5, 6, 6, 5] := by decide +kernel

/-- A state a loader makes from the image: at the entry point, with the
image's bytes in memory, zero elsewhere and in every register. -/
def sH : Rv.State :=
  { pc := imgH.entry, regs := fun _ => 0, mem := fun a => (imgH.mem a).getD 0, events := [] }

theorem loads : EmitProof.Loads imgH sH :=
  ⟨rfl, rfl, fun a b h => by simp [sH, h]⟩

theorem main_ok : (luH.1.lookup "main").isSome = true := by decide +kernel

def fH : LFun := Option.get _ main_ok

theorem fH_params : fH.params = [] := by
  have : fH.params.isEmpty = true := by decide +kernel
  simpa using this

/-- The meaning of the calls at depth 0: no call returns. -/
def noCall : String → List SV → Mem → Except Err (Option SV × Mem) := fun _ _ _ => .error .unseq

theorem fH_body : fH.body = [.stmt 1 (.return (some (.const (.int 3 .int))))] := rfl

/-- The memory in which the body of `main` starts: the start-up's, with
the frame of `main` taken. -/
def m2H : Mem := { stH.2.1 with frames := stH.2.1.frames + fH.frame }

/-- The program of the surface semantics. -/
def progL : LProg :=
  { funs := fun g => luH.1.lookup g, room := oH.pf.frameRoom, objs := luH.2,
    startFrame := oH.pf.frame ".start" }

theorem ret_ok : okB (ptrConvRun Target.rv64.dataModel (fH.env progL.sigs noCall []).enter
    (fH.env progL.sigs noCall []).enter.ret
    (qty Target.rv64.dataModel (fH.env progL.sigs noCall []).enter (.const (.int 3 .int)))
    (fun m => qval Target.rv64.dataModel (fH.env progL.sigs noCall []).enter m (.const (.int 3 .int)))
    m2H) = true := by
  decide +kernel

def retH : SV × Mem × BFoot := getOk _ ret_ok

/-- The value `main` returns in the surface semantics. -/
def vH : SV := retConv Target.rv64.dataModel fH.ret retH.1

/-- The memory after `main` returns. -/
def mEndH : Mem := lkillM [] { lkillM [] retH.2.1 with frames := (lkillM [] retH.2.1).frames - fH.frame }

theorem vH_eq : vH.toInt = 3 := by decide +kernel

/-- `main` returns 3 in the surface semantics, from the memory the core
start-up gives. -/
theorem returnsH : progL.Returns Target.rv64.dataModel
    ((stH.1.globals.lookup ".argv").getD default) stH.2.1 vH mEndH := by
  refine ⟨0, noCall, fH, (by simp [Justified, noCall]), (Option.some_get main_ok).symm, ?_⟩
  rw [fH_params]
  refine ⟨(by decide +kernel), m2H, [], m2H, lkillM [] retH.2.1, by rw [fH_params]; rfl, rfl,
    .inl ⟨vH, rfl, (by decide +kernel), ?_⟩, rfl⟩
  rw [fH_body]
  refine .run (r0 := .jump (.ret (some (fH.ret, vH))) (lkillM [] retH.2.1)) ?_
    (.pass fun _ _ h => nomatch h)
  refine LExec.block (m1 := m2H) (ps := []) rfl (.run (.stop (.run (.retv
    (eq_getOk _ ret_ok)) (.pass fun _ _ h => nomatch h)) fun _ h => nomatch h)
    (.pass fun _ _ h => nomatch h))

theorem hmainH : ∀ f, luH.1.lookup "main" = some f →
    f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy] := fun f hf => by
  have e : fH = f := Option.some.inj ((Option.eq_some_of_isSome main_ok).symm.trans hf)
  subst e
  exact .inl fH_params

/-- **The end-to-end theorem, instantiated.** For `int main(void) {
return 3; }` on RV64, the process that the compiled executable makes, loaded as
`sH`, never fails, exits with status 3 and an empty trace, exits with no
other status or trace, and does not run forever, whatever the devices
answer. -/
theorem exits_3 : ∀ I : Rv.Input,
    let L := Rv.eflts ((oH.cfg Target.rv64).withInput I)
    L.Safe sH ∧ (∀ x tr, L.Terminates sH x tr ↔
      x = 3 ∧ tr = deviceEvents oH.pf mEndH.events.reverse) ∧ ¬ L.Diverges sH := by
  intro I
  obtain ⟨-, -, h⟩ := elabUnit_compile_exit (t := Target.rv64) (by simp [Target.all])
    (Option.eq_some_of_isSome lunit_ok) hmainH
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ start_ok)
    (Option.eq_some_of_isSome parse_ok) loads returnsH
  obtain ⟨hS, hT, hD⟩ := h I
  rw [vH_eq] at hT
  exact ⟨hS, hT, hD⟩

/-- The same for the machine of the executable as `compile` gives it,
with the devices of the layout (`Rv.Config.withInput_self`). -/
theorem exits_3_own :
    let L := Rv.eflts (oH.cfg Target.rv64)
    L.Safe sH ∧ (∀ x tr, L.Terminates sH x tr ↔
      x = 3 ∧ tr = deviceEvents oH.pf mEndH.events.reverse) ∧ ¬ L.Diverges sH := by
  have h := exits_3 (oH.cfg Target.rv64).platform.input
  rw [Rv.Config.withInput_self] at h
  exact h

/-! ## From the memory the source defines (`elabUnit_compile_exit_src`) -/

/-- The objects of the unit (the implementation's own only): without an
initializer, and not `const`. -/
theorem objsH : luH.2.all (fun o => o.init.isNone && !o.const) = true := by decide +kernel

theorem lprotect_nc (ptrs : String → Pointer) :
    ∀ (os : List LObj) (m : Mem), (∀ o ∈ os, o.const = false) → lprotect ptrs os m = m
  | [], _, _ => rfl
  | o :: os, m, h => by
    simp only [lprotect, List.foldl_cons, h o List.mem_cons_self, Bool.false_eq_true, ite_false]
    exact lprotect_nc ptrs os m fun o' h' => h o' (List.mem_cons_of_mem _ h')

/-- **The end-to-end theorem from the memory the source defines,
instantiated.** The memory the program starts with (`InitMem`), from
which `main` runs (`RunsFrom`): the hypotheses of
`elabUnit_compile_exit_src` are met, and the process exits with 3. -/
theorem exits_3_src : ∀ I : Rv.Input,
    let L := Rv.eflts ((oH.cfg Target.rv64).withInput I)
    L.Safe sH ∧ (∀ x tr, L.Terminates sH x tr ↔
      x = 3 ∧ tr = deviceEvents oH.pf mEndH.events.reverse) ∧ ¬ L.Diverges sH := by
  intro I
  obtain ⟨⟨m0, hi, -, hm⟩, -⟩ := elabUnit_compile_exit (t := Target.rv64) (by simp [Target.all])
    (Option.eq_some_of_isSome lunit_ok) hmainH
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ start_ok)
    (Option.eq_some_of_isSome parse_ok) loads returnsH
  have hl : linitObjs Target.rv64.dataModel ptrsH luH.2 m0 = .ok m0 :=
    linitObjs_none _ _ _ fun o ho => by
      have := List.all_eq_true.1 objsH o ho
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
      exact this.1
  have hp : lprotect ptrsH luH.2 m0 = m0 :=
    lprotect_nc _ _ _ fun o ho => by
      have := List.all_eq_true.1 objsH o ho
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
      exact this.2
  have hm0 : stH.2.1 = m0 := (hm m0 hl).trans hp
  have hr : progL.RunsFrom Target.rv64.dataModel ptrsH m0 vH mEndH :=
    ⟨m0, hl, by
      show progL.Returns _ _ (lprotect ptrsH luH.2 m0) _ _
      rw [hp, ← hm0]; exact returnsH⟩
  obtain ⟨-, h⟩ := elabUnit_compile_exit_src (t := Target.rv64) (by simp [Target.all])
    (Option.eq_some_of_isSome lunit_ok) hmainH
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ start_ok)
    (Option.eq_some_of_isSome parse_ok) loads hi hr
  obtain ⟨hS, hT, hD⟩ := h I
  rw [vH_eq] at hT
  exact ⟨hS, hT, hD⟩

/-- **The end-to-end theorem with the initializations proved,
instantiated.** The hypotheses of `elabUnit_compile_exit_init` are met,
with no hypothesis on the initializations. -/
theorem init_H : ∃ m0 m1, linitObjs Target.rv64.dataModel ptrsH luH.2 m0 = .ok m1 := by
  obtain ⟨⟨m0, hi, -, -⟩, -⟩ := elabUnit_compile_exit (t := Target.rv64) (by simp [Target.all])
    (Option.eq_some_of_isSome lunit_ok) hmainH
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ start_ok)
    (Option.eq_some_of_isSome parse_ok) loads returnsH
  obtain ⟨m1, h1, -⟩ := elabUnit_compile_exit_init (t := Target.rv64) (by simp [Target.all])
    (Option.eq_some_of_isSome lunit_ok) hmainH
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ start_ok)
    (Option.eq_some_of_isSome parse_ok) loads hi
  exact ⟨m0, m1, h1⟩

/-! ## The program that is compiled (`elabProgram_compile_exit_init`,
`driver_compile_exit_init`) -/

theorem used_H : elabH.2 = [] := by
  have : elabH.2.isEmpty = true := by decide +kernel
  simpa using this

theorem elabProgram_ok : okB (Elab.elabProgram Target.rv64 [("", tuH)]) = true := by decide +kernel

/-- The program has no floating type to replace: the kernel evaluates both
sides. -/
theorem coreProgram_H : Elab.Fp.coreProgram elabH.1 = elabH.1 := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (_, a, _) := (← g.getType).eq? | throwError "not an equation"
    g.assign (← Lean.Meta.mkEqRefl a)

/-- What the compiler compiles is here what `elabUnit` gives: the program
has no floating type. -/
theorem elabProgram_eq : Elab.elabProgram Target.rv64 [("", tuH)] = .ok elabH.1 := by
  have h0 : Elab.elabUnit Target.rv64.dataModel tuH = .ok (elabH.1, []) := by
    rw [← used_H]; exact eq_getOk _ elab_ok
  rw [eq_getOk _ elabProgram_ok, (Front.Fp.elabProgram_eq (eq_getOk _ elabProgram_ok) h0).1, Front.Fp.needed_nil]
  exact congrArg _ coreProgram_H

/-- **The end-to-end theorem for the program that is compiled,
instantiated**: its hypotheses are met, and the process exits with 3. -/
theorem exits_3_program : ∀ I : Rv.Input,
    let L := Rv.eflts ((oH.cfg Target.rv64).withInput I)
    L.Safe sH ∧ (∀ x tr, L.Terminates sH x tr ↔
      x = 3 ∧ tr = deviceEvents oH.pf mEndH.events.reverse) ∧ ¬ L.Diverges sH := by
  intro I
  obtain ⟨⟨m0, hi, -, hm⟩, -⟩ := elabUnit_compile_exit (t := Target.rv64) (by simp [Target.all])
    (Option.eq_some_of_isSome lunit_ok) hmainH
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ start_ok)
    (Option.eq_some_of_isSome parse_ok) loads returnsH
  -- the file has some name, and the driver passes the program through `forTarget`
  obtain ⟨m1, h1, h⟩ := driver_compile_exit_init (t := Target.rv64) (path := "dir/main.c")
    (by simp [Target.all]) (Option.eq_some_of_isSome lunit_ok) hmainH elabProgram_eq
    (rfl : Front.forTarget Target.rv64 elabH.1 = .ok elabH.1) (by decide)
    (by rw [← used_H]; exact eq_getOk _ elab_ok :
      Elab.elabUnit Target.rv64.dataModel tuH = .ok (elabH.1, [])) (eq_getOk _ comp_ok) (eq_getOk _ start_ok)
    (Option.eq_some_of_isSome parse_ok) loads (by rw [Front.Fp.needed_nil]; exact hi)
  have hr := returnsH
  have e : stH.2.1 = _ := hm m1 h1
  rw [e] at hr
  obtain ⟨hS, hT, hD⟩ := (h vH mEndH hr).2 I
  rw [vH_eq] at hT
  exact ⟨hS, hT, hD⟩

/-- The trace is empty: the program accesses no device. -/
theorem exits_3_trace : deviceEvents oH.pf mEndH.events.reverse = [] := by decide +kernel

/-! ## The safe profile from the source (`elabUnit_compileBounded`)

The same program, compiled with run-time checks (`compileChecked`),
accepted by the check of the safe profile for no devices, and within its
bound on memory. The frames of the checked executable are its own, so
the fragment is read, and `main` run, with them. -/

theorem compC_ok : okB (compileChecked Target.rv64 elabH.1 {}) = true := by decide +kernel

def oC : Compiled := getOk _ compC_ok

theorem chk_ok : okB (safecc.Safe.check Target.rv64 elabH.1 (fun _ _ => false)) = true := by
  decide +kernel

theorem bnd_ok : safecc.Safe.bounded Target.rv64 elabH.1 oC.pf oC.top = true := by decide +kernel

theorem startC_ok :
    okB (startProgram Target.rv64 elabH.1 (Stk.stackPlatform oC.pf oC.top)) = true := by
  decide +kernel

def stC : Ctx Stmt × Mem × Pointer := getOk _ startC_ok

def ptrsC : String → Pointer := fun x => (stC.1.globals.lookup x).getD default

theorem lunitC_ok : (lunit Target.rv64.dataModel oC.pf.frame ptrsC { ids := fun _ => none }
    (Ast.splitUnit tuH)).isSome = true := by decide +kernel

def luC : List (String × LFun) × List LObj := Option.get _ lunitC_ok

theorem parseC_ok : (Rv.Elf.parse oC.file).isSome = true := by decide +kernel

def imgC : Rv.Elf.Image := Option.get _ parseC_ok

/-- A state a loader makes from the checked image. -/
def sC : Rv.State :=
  { pc := imgC.entry, regs := fun _ => 0, mem := fun a => (imgC.mem a).getD 0, events := [] }

theorem loadsC : EmitProof.Loads imgC sC :=
  ⟨rfl, rfl, fun a b h => by simp [sC, h]⟩

theorem mainC_ok : (luC.1.lookup "main").isSome = true := by decide +kernel

def fC : LFun := Option.get _ mainC_ok

theorem fC_params : fC.params = [] := by
  have : fC.params.isEmpty = true := by decide +kernel
  simpa using this

theorem fC_body : fC.body = [.stmt 1 (.return (some (.const (.int 3 .int))))] := rfl

def m2C : Mem := { stC.2.1 with frames := stC.2.1.frames + fC.frame }

def progC : LProg :=
  { funs := fun g => luC.1.lookup g, room := oC.pf.frameRoom, objs := luC.2,
    startFrame := oC.pf.frame ".start" }

theorem retC_ok : okB (ptrConvRun Target.rv64.dataModel (fC.env progC.sigs noCall []).enter
    (fC.env progC.sigs noCall []).enter.ret
    (qty Target.rv64.dataModel (fC.env progC.sigs noCall []).enter (.const (.int 3 .int)))
    (fun m => qval Target.rv64.dataModel (fC.env progC.sigs noCall []).enter m (.const (.int 3 .int)))
    m2C) = true := by
  decide +kernel

def retC : SV × Mem × BFoot := getOk _ retC_ok

def vC : SV := retConv Target.rv64.dataModel fC.ret retC.1

def mEndC : Mem := lkillM [] { lkillM [] retC.2.1 with frames := (lkillM [] retC.2.1).frames - fC.frame }

theorem vC_eq : vC.toInt = 3 := by decide +kernel

theorem returnsC : progC.Returns Target.rv64.dataModel
    ((stC.1.globals.lookup ".argv").getD default) stC.2.1 vC mEndC := by
  refine ⟨0, noCall, fC, (by simp [Justified, noCall]), (Option.some_get mainC_ok).symm, ?_⟩
  rw [fC_params]
  refine ⟨(by decide +kernel), m2C, [], m2C, lkillM [] retC.2.1, by rw [fC_params]; rfl, rfl,
    .inl ⟨vC, rfl, (by decide +kernel), ?_⟩, rfl⟩
  rw [fC_body]
  refine .run (r0 := .jump (.ret (some (fC.ret, vC))) (lkillM [] retC.2.1)) ?_
    (.pass fun _ _ h => nomatch h)
  refine LExec.block (m1 := m2C) (ps := []) rfl (.run (.stop (.run (.retv
    (eq_getOk _ retC_ok)) (.pass fun _ _ h => nomatch h)) fun _ h => nomatch h)
    (.pass fun _ _ h => nomatch h))

theorem hmainC : ∀ f, luC.1.lookup "main" = some f →
    f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy] := fun f hf => by
  have e : fC = f := Option.some.inj ((Option.eq_some_of_isSome mainC_ok).symm.trans hf)
  subst e
  exact .inl fC_params

theorem objsC : luC.2.all (fun o => o.init.isNone && !o.const) = true := by decide +kernel

/-- **The safe profile from the source, instantiated.** For `int
main(void) { return 3; }` on RV64, compiled with run-time checks, the
hypotheses of `elabUnit_compileBounded` are met; the process never fails,
and, since `main` returns 3 in the surface semantics from the memory the
source defines, it exits with status 3 only, and does not run forever. -/
theorem exits_3_safe :
    let L := Rv.eflts (oC.cfg Target.rv64)
    L.Safe sC ∧ (∀ x tr, L.Terminates sC x tr ↔
      x = 3 ∧ tr = deviceEvents oC.pf mEndC.events.reverse) ∧ ¬ L.Diverges sC := by
  obtain ⟨hps, hdm⟩ := psane_target (t := Target.rv64) (by simp [Target.all])
  obtain ⟨m0, hi, -, hm, -⟩ := elabUnit_runStaticM (pf := Stk.stackPlatform oC.pf oC.top)
    hps hdm (Option.eq_some_of_isSome lunitC_ok) hmainC (eq_getOk _ elab_ok)
    (eq_getOk _ startC_ok) rfl
  have hall := fun o (ho : o ∈ luC.2) => by
    have := List.all_eq_true.1 objsC o ho
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    exact this
  have hl : linitObjs Target.rv64.dataModel ptrsC luC.2 m0 = .ok m0 :=
    linitObjs_none _ _ _ fun o ho => (hall o ho).1
  have hp : lprotect ptrsC luC.2 m0 = m0 := lprotect_nc _ _ _ fun o ho => (hall o ho).2
  have hm0 : stC.2.1 = m0 := (hm m0 hl).trans hp
  have hr : progC.RunsFrom Target.rv64.dataModel ptrsC m0 vC mEndC :=
    ⟨m0, hl, by
      show progC.Returns _ _ (lprotect ptrsC luC.2 m0) _ _
      rw [hp, ← hm0]; exact returnsC⟩
  obtain ⟨hS, -, -, -, h⟩ := safecc.Safe.elabUnit_compileBounded (t := Target.rv64)
    (by simp [Target.all]) (Option.eq_some_of_isSome lunitC_ok) hmainC (eq_getOk _ elab_ok)
    (dev := fun _ _ => false) (eq_getOk _ chk_ok) (fun _ _ h => nomatch h)
    (eq_getOk _ compC_ok) bnd_ok (eq_getOk _ startC_ok) (Option.eq_some_of_isSome parseC_ok)
    loadsC hi
  obtain ⟨-, hT, hD⟩ := h vC mEndC hr
  rw [vC_eq] at hT
  exact ⟨hS, hT, hD⟩

/-- The trace is empty: the program accesses no device. -/
theorem exits_3_safe_trace : deviceEvents oC.pf mEndC.events.reverse = [] := by decide +kernel

end EndToEndTests
