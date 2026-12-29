-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndWide

/-!
# The end-to-end theorem for 64-bit integers on RV32 says something

`driver_compile_exit_wide` instantiated for one program with a
64-bit integer, compiled for RV32, with every hypothesis discharged by
the kernel (`decide +kernel`): the elaborator, the lowering and the
compiler succeed, the program is changed by the lowering and is one for
which that is proved (`Wide.okProg`), the memory the source defines
exists, `main` returns 3 in the surface semantics from it, and the lowered
program does not run out of memory. The conclusion: the process of the
executable exits with status 3 and does nothing else.

`driver_compile_exit_room` is instantiated for the same program (`Room`).
It needs nothing about the run of the lowered program, and gives the
conclusion for all answers of the devices.
-/

namespace EndToEndWideTests

open safecc safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Compiler

def okB {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

def getOk {ε α : Type} : (e : Except ε α) → okB e = true → α
  | .ok a, _ => a

theorem eq_getOk {ε α : Type} (e : Except ε α) (h : okB e = true) : e = .ok (getOk e h) := by
  cases e with
  | ok a => rfl
  | error _ => cases h

abbrev T : Target := Target.rv32

/-- `(0, 21474836483LL)`, where the constant is `5 * 2^32 + 3`. The comma operator (§6.5.17) keeps the lowering from
taking the low word of the constant itself (`Wide.fastE`), so the program needs functions. (The kernel takes minutes to
compile one with the functions for arithmetic.) -/
def big : Ast.Expr := .paren (.comma (.const (.int 0 .int)) (.const (.int 21474836483 .llong)))

/-- `int main(void) { return (0, 21474836483LL); }` -/
def tu : Ast.TransUnit :=
  [.fn 1 [.prim "int"] (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) []
    [.stmt 1 (.return (some big))]]

#guard match Id.run (safecc.Front.parseFile T (fun _ => (none : Option String)) "main.c"
    "int main(void) { return (0, 21474836483LL); }\n") with
  | .ok u => u.tree.yield == tu.tree.yield
  | .error _ => false

theorem elab_ok : okB (Elab.elabUnit T.dataModel tu) = true := by decide +kernel
def el : Program × List String := getOk _ elab_ok

theorem prog_ok : okB (Elab.elabProgram T [("main.c", tu)]) = true := by decide +kernel
def p1 : Program := getOk _ prog_ok

theorem low_ok : okB (Front.forTarget T p1) = true := by decide +kernel
def prog : Program := getOk _ low_ok

/-- The lowering changes the program, and is proved for it. -/
theorem changed : Wide.changes T p1 = true := by decide +kernel
theorem proved : Wide.okProg T.dataModel p1 = true := by decide +kernel
/-- The two words are put together, and the low one is taken for the
conversion to `int` (§6.3.1.3p3), by functions in front of the program. -/
theorem added : (Wide.addedFuns T p1).isEmpty = false := by decide +kernel

theorem comp_ok : okB (compile T prog {}) = true := by decide +kernel
def o : Compiled := getOk _ comp_ok

abbrev pf : Platform := Stk.stackPlatform o.pf o.top

theorem start_ok : okB (startProgram T prog pf) = true := by decide +kernel
def st : Ctx Stmt × Mem × Pointer := getOk _ start_ok

def ptrs : String → Pointer := fun x => (st.1.globals.lookup x).getD default

theorem lunit_ok : (lunit T.dataModel o.pf.frame ptrs { ids := fun _ => none }
    (Ast.splitUnit tu)).isSome = true := by decide +kernel
def lu : List (String × LFun) × List LObj := Option.get _ lunit_ok

theorem parse_ok : (Rv.Elf.parse o.file).isSome = true := by decide +kernel
def img : Rv.Elf.Image := Option.get _ parse_ok

/-- A state a loader makes from the image. -/
def s : Rv.State :=
  { pc := img.entry, regs := fun _ => 0, mem := fun a => (img.mem a).getD 0, events := [] }

theorem loads : EmitProof.Loads img s := ⟨rfl, rfl, fun a b h => by simp [s, h]⟩

theorem main_ok : (lu.1.lookup "main").isSome = true := by decide +kernel
def f : LFun := Option.get _ main_ok

theorem f_params : f.params = [] := by
  have : f.params.isEmpty = true := by decide +kernel
  simpa using this

theorem f_body : f.body = [.stmt 1 (.return (some big))] := rfl

theorem hmain : ∀ g, lu.1.lookup "main" = some g →
    g.params = [] ∨ g.params.map (·.2) = [.int .int, argvParamTy] := fun g hg => by
  have e : f = g := Option.some.inj ((Option.eq_some_of_isSome main_ok).symm.trans hg)
  subst e
  exact .inl f_params

/-! ## The memory the source defines -/

def im := (allocObjs T.dataModel (lu.2 ++ argvObjs (lu.1.lookup "main")) (emptyMem T.xlen pf)).bind
  (allocFuns ((Wide.addedFuns T p1 ++ Front.Fp.needed el.2).map (·.name) ++ startFuns lu.1))
theorem im_some : im.isSome = true := by decide +kernel
def m0 : Mem := im.get im_some
theorem init : InitMem T.dataModel T.xlen pf (lu.2 ++ argvObjs (lu.1.lookup "main"))
    ((Wide.addedFuns T p1 ++ Front.Fp.needed el.2).map (·.name) ++ startFuns lu.1) m0 :=
  (Option.some_get im_some).symm

theorem objs : lu.2.all (fun x => x.init.isNone && !x.const) = true := by decide +kernel

theorem lprotect_nc : ∀ (os : List LObj) (m : Mem), (∀ x ∈ os, x.const = false) → lprotect ptrs os m = m
  | [], _, _ => rfl
  | x :: os, m, h => by
    simp only [lprotect, List.foldl_cons, h x List.mem_cons_self, Bool.false_eq_true, ite_false]
    exact lprotect_nc os m fun y h' => h y (List.mem_cons_of_mem _ h')

theorem obj (x : LObj) (hx : x ∈ lu.2) : x.init = none ∧ x.const = false := by
  have := List.all_eq_true.1 objs x hx
  simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] using this

theorem linit : linitObjs T.dataModel ptrs lu.2 m0 = .ok m0 := linitObjs_none _ _ _ fun x hx => (obj x hx).1

/-! ## `main` returns 3 in the surface semantics -/

/-- No call returns at depth 0. -/
def noCall : String → List SV → Mem → Except Err (Option SV × Mem) := fun _ _ _ => .error .unseq

def m2 : Mem := { m0 with frames := m0.frames + f.frame }

/-- The program of the surface semantics. -/
def P : LProg :=
  { funs := fun g => lu.1.lookup g, room := o.pf.frameRoom, objs := lu.2, startFrame := o.pf.frame ".start" }

theorem ret_ok : okB (ptrConvRun T.dataModel ((f.env P.sigs noCall []).enter.fpAt T.dataModel big)
    (f.env P.sigs noCall []).enter.ret (qty T.dataModel (f.env P.sigs noCall []).enter big)
    (fun m => qval T.dataModel (f.env P.sigs noCall []).enter m big) m2) = true := by
  decide +kernel
def ret : SV × Mem × BFoot := getOk _ ret_ok

def v : SV := retConv T.dataModel f.ret ret.1
def mEnd : Mem := lkillM [] { lkillM [] ret.2.1 with frames := (lkillM [] ret.2.1).frames - f.frame }

theorem v_eq : v.toInt = 3 := by decide +kernel

theorem returns : P.Returns T.dataModel (ptrs ".argv") m0 v mEnd := by
  refine ⟨0, noCall, f, (by simp [Justified, noCall]), (Option.some_get main_ok).symm, ?_⟩
  rw [f_params]
  refine ⟨(by decide +kernel), m2, [], m2, lkillM [] ret.2.1, by rw [f_params]; rfl, rfl,
    .inl ⟨v, rfl, (by decide +kernel), ?_⟩, rfl⟩
  rw [f_body]
  refine .run (r0 := .jump (.ret (some (f.ret, v))) (lkillM [] ret.2.1)) ?_
    (.pass fun _ _ h => nomatch h)
  refine LExec.block (m1 := m2) (ps := []) rfl (.run (.stop (.run (.retv
    (eq_getOk _ ret_ok)) (.pass fun _ _ h => nomatch h)) fun _ h => nomatch h)
    (.pass fun _ _ h => nomatch h))

/-! ## The lowered program stops at no limit -/

/-- The answers of the devices that the layout of the executable has. -/
def input : Rv.Input := (o.cfg T).platform.input

theorem run_ok : okB (runMain T prog (pf.withInput input) 60) = true := by decide +kernel

/-- **The end-to-end theorem for a program with a 64-bit integer on RV32,
instantiated**: the process exits with 3. -/
theorem exits_3 :
    let L := Rv.eflts (o.cfg T)
    L.Safe s ∧ (∀ x tr, L.Terminates s x tr ↔
      x = 3 ∧ tr = deviceEvents o.pf mEnd.events.reverse) ∧ ¬ L.Diverges s := by
  obtain ⟨m1, h1, h⟩ := driver_compile_exit_wide (t := T) (path := "main.c") (by simp [Target.all])
    (Option.eq_some_of_isSome lunit_ok) hmain (eq_getOk _ prog_ok) (eq_getOk _ low_ok) (fun _ => proved)
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ start_ok) (Option.eq_some_of_isSome parse_ok) loads init
  obtain rfl : m0 = m1 := Except.ok.inj (linit.symm.trans h1)
  have hr : P.Returns T.dataModel (ptrs ".argv") (lprotect ptrs lu.2 m0) v mEnd := by
    rw [lprotect_nc _ _ fun x hx => (obj x hx).2]; exact returns
  obtain ⟨hS, hT, hD⟩ := (h v mEnd hr).2 input fun _ => Wide.no_limit (eq_getOk _ run_ok)
  rw [v_eq] at hT
  rw [show (o.cfg T).withInput input = o.cfg T from Rv.Config.withInput_self _] at hS hT hD
  exact ⟨hS, hT, hD⟩

/-! ## With the room for the functions set aside

The same for `driver_compile_exit_room`, which has no condition on the
lowered program: the C program runs with as much less memory as the added
functions may need, and the statement holds for all answers of the
devices. -/

namespace Room

/-- What the functions need: they have a bound, and there is room for it
in frames. -/
theorem need : ((Wide.memNeed pf.frame p1).any fun n => 0 < n.1 && 0 < n.2 && n.2 ≤ pf.frameRoom) = true := by
  decide +kernel

/-- The platform of the C program. -/
abbrev pfU : Platform := Wide.userPlatform T p1 pf

/-- It has less memory than that of the executable. -/
theorem less : pf.floor < pfU.floor ∧ pfU.frameRoom < pf.frameRoom := by decide +kernel

theorem startU_ok : okB (startProgram T prog pfU) = true := by decide +kernel
def stU : Ctx Stmt × Mem × Pointer := getOk _ startU_ok

theorem same_globals : stU.1.globals = st.1.globals := by decide +kernel
theorem same_ptrs : (fun x => (stU.1.globals.lookup x).getD default) = ptrs := by rw [same_globals]; rfl

def imU := (allocObjs T.dataModel (lu.2 ++ argvObjs (lu.1.lookup "main")) (emptyMem T.xlen pfU)).bind
  (allocFuns ((Wide.addedFuns T p1 ++ Front.Fp.needed el.2).map (·.name) ++ startFuns lu.1))
theorem imU_some : imU.isSome = true := by decide +kernel
def mU : Mem := imU.get imU_some
theorem initU : InitMem T.dataModel T.xlen pfU (lu.2 ++ argvObjs (lu.1.lookup "main"))
    ((Wide.addedFuns T p1 ++ Front.Fp.needed el.2).map (·.name) ++ startFuns lu.1) mU :=
  (Option.some_get imU_some).symm

def m2 : Mem := { mU with frames := mU.frames + f.frame }

/-- The program of the surface semantics, with less room for frames. -/
def P : LProg :=
  { funs := fun g => lu.1.lookup g, room := pfU.frameRoom, objs := lu.2, startFrame := o.pf.frame ".start" }

theorem ret_ok : okB (ptrConvRun T.dataModel ((f.env P.sigs noCall []).enter.fpAt T.dataModel big)
    (f.env P.sigs noCall []).enter.ret (qty T.dataModel (f.env P.sigs noCall []).enter big)
    (fun m => qval T.dataModel (f.env P.sigs noCall []).enter m big) m2) = true := by
  decide +kernel
def ret : SV × Mem × BFoot := getOk _ ret_ok

def v : SV := retConv T.dataModel f.ret ret.1
def mEnd : Mem := lkillM [] { lkillM [] ret.2.1 with frames := (lkillM [] ret.2.1).frames - f.frame }

theorem v_eq : v.toInt = 3 := by decide +kernel

theorem returns : P.Returns T.dataModel (ptrs ".argv") mU v mEnd := by
  refine ⟨0, noCall, f, (by simp [Justified, noCall]), (Option.some_get main_ok).symm, ?_⟩
  rw [f_params]
  refine ⟨(by decide +kernel), m2, [], m2, lkillM [] ret.2.1, by rw [f_params]; rfl, rfl,
    .inl ⟨v, rfl, (by decide +kernel), ?_⟩, rfl⟩
  rw [f_body]
  refine .run (r0 := .jump (.ret (some (f.ret, v))) (lkillM [] ret.2.1)) ?_
    (.pass fun _ _ h => nomatch h)
  refine LExec.block (m1 := m2) (ps := []) rfl (.run (.stop (.run (.retv
    (eq_getOk _ ret_ok)) (.pass fun _ _ h => nomatch h)) fun _ h => nomatch h)
    (.pass fun _ _ h => nomatch h))

/-- **The process exits with 3, whatever the devices answer**, and no run
of the lowered program was needed to know it. -/
theorem exits_3 (I : Rv.Input) :
    let L := Rv.eflts ((o.cfg T).withInput I)
    L.Safe s ∧ (∀ x tr, L.Terminates s x tr ↔
      x = 3 ∧ tr = deviceEvents o.pf mEnd.events.reverse) ∧ ¬ L.Diverges s := by
  have hlu : lunit T.dataModel o.pf.frame (fun x => (stU.1.globals.lookup x).getD default)
      { ids := fun _ => none } (Ast.splitUnit tu) = some lu := by
    rw [same_ptrs]; exact Option.eq_some_of_isSome lunit_ok
  obtain ⟨m1, h1, h⟩ := driver_compile_exit_room (t := T) (path := "main.c") (by simp [Target.all])
    hlu hmain (eq_getOk _ prog_ok) (eq_getOk _ low_ok) (fun _ => proved)
    (eq_getOk _ elab_ok) (eq_getOk _ comp_ok) (eq_getOk _ startU_ok) (Option.eq_some_of_isSome parse_ok) loads initU
  have e : ∀ m : Mem, linitObjs T.dataModel ptrs lu.2 m = .ok m := fun m =>
    linitObjs_none _ _ _ fun x hx => (obj x hx).1
  rw [same_ptrs] at h1 h
  obtain rfl : mU = m1 := Except.ok.inj ((e mU).symm.trans h1)
  have hr : P.Returns T.dataModel (ptrs ".argv") (lprotect ptrs lu.2 mU) v mEnd := by
    rw [lprotect_nc _ _ fun x hx => (obj x hx).2]; exact returns
  have hT := (h v mEnd hr).2 I
  rw [v_eq] at hT
  exact hT

end Room

/-- The trace is empty: the program accesses no device. -/
theorem trace : deviceEvents o.pf mEnd.events.reverse = [] := by decide +kernel

end EndToEndWideTests
