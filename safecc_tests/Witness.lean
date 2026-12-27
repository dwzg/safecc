-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.ElabRun

/-!
# The end-to-end theorems of the front end are not vacuous

`elabUnit_runStatic` and `elabUnit_run` say: when the surface semantics
has `main` return `v`, the core program returns `v`. An implication whose
hypothesis no program can satisfy says nothing, so for concrete programs
this file

* discharges every hypothesis of the theorems by computation in the
  kernel (`decide +kernel`, no compiled code, no `native_decide`): the
  elaborator succeeds, the core start-up succeeds, the unit is in the
  fragment (`lunit`), the memory the program starts with exists
  (`InitMem`), and the objects initialize (`linitObjs`);
* derives the surface execution `RunsFrom` (or `Returns`) in which
  `main` returns 42;
* and obtains from the theorem, not by running it, that the core program
  exits with 42.

It also shows that the memory a run starts from cannot be chosen to make
the hypothesis fail: `InitMem` holds of one memory only, whose frames
are not in use (`initMem_frames`).

The programs are written as syntax trees; their sources are in the doc
comments.
-/

namespace WitnessTests

open safecc safecc.C safecc.Front safecc.Front.Sem

abbrev dm : DataModel := Target.rv64.dataModel

theorem ok_of_toOption {ε α : Type} {r : Except ε α} {a : α} (h : r.toOption = some a) :
    r = .ok a := by
  cases r <;> simp_all [Except.toOption]

/-- Whether a value is the integer `x`. -/
def isInt (x : Int) : SV → Bool
  | .int y => decide (y = x)
  | _ => false

theorem eq_int {s : SV} {x : Int} (h : isInt x s = true) : s = .int x := by
  cases s <;> simp_all [isInt]

def c (v : Nat) : Ast.Expr := .const (.int v .int)

/-- A meaning of the calls at depth 0: no call returns. -/
def call0 : String → List SV → Mem → Except Err (Option SV × Mem) := fun _ _ _ => .error .unseq

theorem passR {σ : PEnv} {st : Ast.Stmt} {v : Option (CType × SV)} {m : Mem} :
    LCatch dm σ st (.jump (.ret v) m) (.jump (.ret v) m) :=
  .pass fun _ _ h => by cases h

theorem passRI {σ : PEnv} {ps : List Pointer} {items : List Ast.BlockItem}
    {v : Option (CType × SV)} {m : Mem} :
    LCatchI dm σ ps items (.jump (.ret v) m) (.jump (.ret v) m) :=
  .pass fun _ _ h => by cases h

theorem notNormalR {v : Option (CType × SV)} {m : Mem} :
    ∀ m', LRes.jump (.ret v) m ≠ .ok .normal m' :=
  fun _ h => by cases h

/-- A block without objects that returns. -/
theorem runBlockRet {σ : PEnv} {m m1 : Mem} {items : List Ast.BlockItem}
    {v : Option (CType × SV)} {m' : Mem}
    (hl : lalloc dm (tagsI dm σ.enter items).tags m (blockTys dm σ.enter items) = some (m1, []))
    (h : LItemsRun dm σ.enter [] m1 items none (.jump (.ret v) m')) :
    LRun dm σ m (.compound items) none (.jump (.ret v) m') := by
  have := LExec.block (dm := dm) hl h
  rw [lkill_nil] at this
  exact .run this passR

/-! ## The memory a program starts with is unique, its frames unused -/

theorem alloc_frames {m m' : Mem} {k : AllocKind} {sz al : Nat} {ro : Bool}
    {init : List MemByte} {id : AllocId} (h : m.alloc k sz al ro init = some (m', id)) :
    m'.frames = m.frames := by
  unfold Mem.alloc at h
  dsimp only at h
  split at h
  · cases h; rfl
  · cases h

theorem allocObjs_frames : ∀ (os : List LObj) (m m' : Mem), allocObjs dm os m = some m' →
    m'.frames = m.frames
  | [], m, m', h => by cases h; rfl
  | o :: os, m, m', h => by
    simp only [allocObjs] at h
    split at h
    · split at h
      · rename_i m1 id ha
        rw [allocObjs_frames os m1 m' h, alloc_frames ha]
      · cases h
    · cases h

theorem allocFuns_frames : ∀ (fns : List String) (m m' : Mem), allocFuns fns m = some m' →
    m'.frames = m.frames
  | [], m, m', h => by cases h; rfl
  | f :: fns, m, m', h => by
    simp only [allocFuns] at h
    split at h
    · rename_i m1 id ha
      rw [allocFuns_frames fns m1 m' h, alloc_frames ha]
    · cases h

/-- The memory a program starts with has no call in progress: the
memory the audit of the old statement chose, with its frames past the
room for them, is not one. -/
theorem initMem_frames {xlen : Nat} {pf : Platform} {os : List LObj} {fns : List String}
    {m0 : Mem} (h : InitMem dm xlen pf os fns m0) : m0.frames = 0 := by
  unfold InitMem at h
  cases ha : allocObjs dm os (emptyMem xlen pf) with
  | none => rw [ha] at h; cases h
  | some m1 =>
    rw [ha] at h
    rw [allocFuns_frames _ _ _ h, allocObjs_frames _ _ _ ha]
    rfl

/-- One memory only is the memory a program starts with. -/
theorem initMem_unique {xlen : Nat} {pf : Platform} {os : List LObj} {fns : List String}
    {m0 m0' : Mem} (h : InitMem dm xlen pf os fns m0) (h' : InitMem dm xlen pf os fns m0') :
    m0 = m0' :=
  Option.some.inj (h.symm.trans h')

/-! ## Objects with static storage duration, one of them `const`

```c
int g = 40;
const int k = 2;
int main(void) { return g + k; }
```
-/

def tu1 : Ast.TransUnit :=
  [.decl 1 (.decl [.prim "int"] [⟨.mk [] (.ident "g"), some (.expr (c 40))⟩]),
   .decl 2 (.decl [.qual "const", .prim "int"] [⟨.mk [] (.ident "k"), some (.expr (c 2))⟩]),
   .fn 3 [.prim "int"] (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) []
     [.stmt 3 (.return (some (.binary .add (.ident "g") (.ident "k"))))]]

def pf1 : Platform := {}

def res1 := Elab.elabUnit dm tu1
theorem res1_some : res1.toOption.isSome = true := by decide +kernel
def prog1 : Program := (res1.toOption.get res1_some).1
def used1 : List String := (res1.toOption.get res1_some).2
theorem he1 : Elab.elabUnit dm tu1 = .ok (prog1, used1) :=
  ok_of_toOption (Option.some_get res1_some).symm

def st1 := startProgram Target.rv64 prog1 pf1
theorem st1_some : st1.toOption.isSome = true := by decide +kernel
def ctx1 : C.Ctx C.Stmt := (st1.toOption.get st1_some).1
def mem1 : Mem := (st1.toOption.get st1_some).2.1
def mp1 : Pointer := (st1.toOption.get st1_some).2.2
theorem hst1 : startProgram Target.rv64 prog1 pf1 = .ok (ctx1, mem1, mp1) :=
  ok_of_toOption (Option.some_get st1_some).symm

def ptrs1 : String → Pointer := fun x => (ctx1.globals.lookup x).getD default
def lu1 := lunit dm pf1.frame ptrs1 { ids := fun _ => none } (Ast.splitUnit tu1)
theorem lu1_some : lu1.isSome = true := by decide +kernel
def fs1 : List (String × LFun) := (lu1.get lu1_some).1
def os1 : List LObj := (lu1.get lu1_some).2
theorem hu1 : lunit dm pf1.frame ptrs1 { ids := fun _ => none } (Ast.splitUnit tu1) =
    some (fs1, os1) :=
  (Option.some_get lu1_some).symm
-- the objects: the implementation's, `g` and `k`, which is `const`
#guard os1.map (fun o => (o.name, o.init.isSome, o.const)) ==
  [(".scratch", false, false), ("g", true, false), ("k", true, true)]

theorem main1 : (fs1.lookup "main").map (·.params.isEmpty) = some true := by decide +kernel
theorem hmain1 : ∀ f, fs1.lookup "main" = some f →
    f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy] := by
  intro f hf
  have h := main1
  rw [hf] at h
  exact .inl (List.isEmpty_iff.1 (Option.some.inj h))

def im1 := (allocObjs dm (os1 ++ argvObjs (fs1.lookup "main")) (emptyMem 64 pf1)).bind
  (allocFuns (startFuns fs1))
theorem im1_some : im1.isSome = true := by decide +kernel
def m01 : Mem := im1.get im1_some
theorem init1 :
    InitMem dm Target.rv64.xlen pf1 (os1 ++ argvObjs (fs1.lookup "main")) (startFuns fs1) m01 :=
  (Option.some_get im1_some).symm

def P1 : LProg :=
  { funs := fun g => fs1.lookup g, room := pf1.frameRoom, objs := os1,
    startFrame := pf1.frame ".start" }

def li1 := linitObjs dm ptrs1 os1 m01
theorem li1_some : li1.toOption.isSome = true := by decide +kernel
def mi1 : Mem := li1.toOption.get li1_some
theorem hli1 : linitObjs dm ptrs1 os1 m01 = .ok mi1 :=
  ok_of_toOption (Option.some_get li1_some).symm

theorem f1_some : (fs1.lookup "main").isSome = true := by decide +kernel
def f1 : LFun := (fs1.lookup "main").get f1_some
theorem hf1 : P1.funs "main" = some f1 := (Option.some_get f1_some).symm
theorem hp1 : f1.params = [] := by
  have h := main1
  rw [show fs1.lookup "main" = some f1 from hf1] at h
  exact List.isEmpty_iff.1 (Option.some.inj h)

/-- The memory `main` is called in: the objects initialized, `k` in
read-only storage. -/
def ms1 : Mem := lprotect ptrs1 os1 mi1

/-- `g + k` in the body of `main`. -/
def ev1 := ptrConvRun dm ((f1.env P1.sigs call0 []).enter.fpAt dm (.binary .add (.ident "g") (.ident "k"))) (f1.env P1.sigs call0 []).enter.ret
  (qty dm (f1.env P1.sigs call0 []).enter (.binary .add (.ident "g") (.ident "k")))
  (fun m => qval dm (f1.env P1.sigs call0 []).enter m (.binary .add (.ident "g") (.ident "k")))
  { ms1 with frames := ms1.frames + f1.frame }
theorem ev1_some : ev1.toOption.isSome = true := by decide +kernel
def r1 := ev1.toOption.get ev1_some
theorem r1_v : r1.1 = .int 42 := eq_int (by decide +kernel)
theorem hev1 : ev1 = .ok (.int 42, r1.2.1, r1.2.2) := by
  rw [← r1_v]; exact ok_of_toOption (Option.some_get ev1_some).symm

theorem lcall1 : ∃ m', LCall dm P1 call0 "main" f1 [] ms1 (some (.int 42)) m' :=
  ⟨_, by decide +kernel, _, [], _, _, rfl, rfl,
    .inl ⟨_, rfl, by decide +kernel,
      runBlockRet rfl (.run (.stop (.run (.retv hev1) passR) notNormalR) passRI)⟩,
    rfl⟩

/-- **The surface semantics has `main` return 42**, from the memory the
program starts with. -/
theorem runs1 : ∃ m', P1.RunsFrom dm ptrs1 m01 (.int 42) m' := by
  obtain ⟨m', h⟩ := lcall1
  refine ⟨m', mi1, hli1, 0, call0, f1, ⟨(by intro _ _ _ _ h; cases h), hf1, ?_⟩⟩
  split
  · exact h
  · rename_i h'; rw [hp1] at h'; cases h'

/-- **`elabUnit_runStatic` gives the core result**: the core program
exits with 42, every hypothesis discharged and the surface run above as
the premise. -/
theorem witness1 : ∃ N, ∀ n, N ≤ n → runProgram Target.rv64 prog1 n pf1 = .ok 42 := by
  obtain ⟨m', hr⟩ := runs1
  obtain ⟨-, h⟩ := elabUnit_runStatic psane_lp64 (.inl rfl) hu1 hmain1 he1 hst1 rfl
  obtain ⟨-, N, hN⟩ := (h m01 init1).2 _ _ hr
  exact ⟨N, fun n hn => (hN n hn).2⟩

/-- The same through `elabUnit_runStatic'`, on the unit as written. -/
theorem witness1' : ∃ N, ∀ n, N ≤ n → runProgram Target.rv64 prog1 n pf1 = .ok 42 := by
  have hu : lunit dm pf1.frame ptrs1 { ids := fun _ => none } tu1 = some (fs1, os1) := hu1
  obtain ⟨m', hr⟩ := runs1
  obtain ⟨-, h⟩ := elabUnit_runStatic' psane_lp64 (.inl rfl) hu hmain1 he1 hst1 rfl
  obtain ⟨-, N, hN⟩ := (h m01 init1).2 _ _ hr
  exact ⟨N, fun n hn => (hN n hn).2⟩

/-- The audit's memory, `m01` with its frames past the room, is not the
memory the program starts with, so the theorem says nothing of it. -/
theorem audit1 :
    ¬ InitMem dm Target.rv64.xlen pf1 (os1 ++ argvObjs (fs1.lookup "main")) (startFuns fs1)
      { m01 with frames := pf1.frameRoom + 1 } :=
  fun h => by have := initMem_frames h; simp at this

/-! ## `main` with parameters, and a unit without objects of its own

```c
int main(int argc, char **argv) { return argc + 42; }
```
-/

def tu2 : Ast.TransUnit :=
  [.fn 1 [.prim "int"] (.mk [] (.func (.ident "main")
      [.mk [.prim "int"] (.mk [] (.ident "argc")),
       .mk [.prim "char"] (.mk [[], []] (.ident "argv"))] false)) []
     [.stmt 1 (.return (some (.binary .add (.ident "argc") (c 42))))]]

def pf2 : Platform := {}

def res2 := Elab.elabUnit dm tu2
theorem res2_some : res2.toOption.isSome = true := by decide +kernel
def prog2 : Program := (res2.toOption.get res2_some).1
def used2 : List String := (res2.toOption.get res2_some).2
theorem he2 : Elab.elabUnit dm tu2 = .ok (prog2, used2) :=
  ok_of_toOption (Option.some_get res2_some).symm

def st2 := startProgram Target.rv64 prog2 pf2
theorem st2_some : st2.toOption.isSome = true := by decide +kernel
def ctx2 : C.Ctx C.Stmt := (st2.toOption.get st2_some).1
def mem2 : Mem := (st2.toOption.get st2_some).2.1
def mp2 : Pointer := (st2.toOption.get st2_some).2.2
theorem hst2 : startProgram Target.rv64 prog2 pf2 = .ok (ctx2, mem2, mp2) :=
  ok_of_toOption (Option.some_get st2_some).symm

def ptrs2 : String → Pointer := fun x => (ctx2.globals.lookup x).getD default
def lu2 := lunit dm pf2.frame ptrs2 { ids := fun _ => none } (Ast.splitUnit tu2)
theorem lu2_some : lu2.isSome = true := by decide +kernel
def fs2 : List (String × LFun) := (lu2.get lu2_some).1
def os2 : List LObj := (lu2.get lu2_some).2
theorem hu2 : lunit dm pf2.frame ptrs2 { ids := fun _ => none } (Ast.splitUnit tu2) =
    some (fs2, os2) :=
  (Option.some_get lu2_some).symm
/-- The unit's only object is the implementation's. -/
theorem os2_eq : os2 = [scratchObj ((ctx2.globals.lookup scratchId).getD default)] := rfl

theorem main2 : (fs2.lookup "main").map (fun f => f.params.map (·.2) == [.int .int, argvParamTy]) =
    some true := by decide +kernel
theorem hmain2 : ∀ f, fs2.lookup "main" = some f →
    f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy] := by
  intro f hf
  have h := main2
  rw [hf] at h
  exact .inr (beq_iff_eq.1 (Option.some.inj h))

def im2 := (allocObjs dm (os2 ++ argvObjs (fs2.lookup "main")) (emptyMem 64 pf2)).bind
  (allocFuns (startFuns fs2))
theorem im2_some : im2.isSome = true := by decide +kernel
def m02 : Mem := im2.get im2_some
theorem init2 :
    InitMem dm Target.rv64.xlen pf2 (os2 ++ argvObjs (fs2.lookup "main")) (startFuns fs2) m02 :=
  (Option.some_get im2_some).symm
-- the object for the arguments is allocated, and the start-up function
#guard (os2 ++ argvObjs (fs2.lookup "main")).map (·.name) == [".scratch", ".argv"]
#guard startFuns fs2 == ["main", ".start"]

def P2 : LProg :=
  { funs := fun g => fs2.lookup g, room := pf2.frameRoom, objs := os2,
    startFrame := pf2.frame ".start" }

def li2 := linitObjs dm ptrs2 os2 m02
theorem li2_some : li2.toOption.isSome = true := by decide +kernel
def mi2 : Mem := li2.toOption.get li2_some
theorem hli2 : linitObjs dm ptrs2 os2 m02 = .ok mi2 :=
  ok_of_toOption (Option.some_get li2_some).symm

theorem f2_some : (fs2.lookup "main").isSome = true := by decide +kernel
def f2 : LFun := (fs2.lookup "main").get f2_some
theorem hf2 : P2.funs "main" = some f2 := (Option.some_get f2_some).symm

def ms2 : Mem := lprotect ptrs2 os2 mi2
/-- The memory of the call of `main`, from the start-up, whose frame
takes no room here. -/
def msA : Mem := { ms2 with frames := ms2.frames + 0 }
def la2 := lalloc dm f2.σ.tags { msA with frames := msA.frames + f2.frame } (f2.params.map (·.2))
theorem la2_some : la2.isSome = true := by decide +kernel
def ps2 : List Pointer := (la2.get la2_some).2
def ma2 : Mem := (la2.get la2_some).1
theorem hla2 : la2 = some (ma2, ps2) := (Option.some_get la2_some).symm
def lst2 := lstores dm f2.σ (f2.params.map (·.2)) ps2 [.int 0, .ptr (ptrs2 ".argv")] ma2
theorem lst2_some : lst2.toOption.isSome = true := by decide +kernel
def mb2 : Mem := lst2.toOption.get lst2_some
theorem hlst2 : lst2 = .ok mb2 := ok_of_toOption (Option.some_get lst2_some).symm

/-- `argc + 42` in the body of `main`, `argc` being 0. -/
def ev2 := ptrConvRun dm ((f2.env P2.sigs call0 ps2).enter.fpAt dm (.binary .add (.ident "argc") (c 42))) (f2.env P2.sigs call0 ps2).enter.ret
  (qty dm (f2.env P2.sigs call0 ps2).enter (.binary .add (.ident "argc") (c 42)))
  (fun m => qval dm (f2.env P2.sigs call0 ps2).enter m (.binary .add (.ident "argc") (c 42))) mb2
theorem ev2_some : ev2.toOption.isSome = true := by decide +kernel
def r2 := ev2.toOption.get ev2_some
theorem r2_v : r2.1 = .int 42 := eq_int (by decide +kernel)
theorem hev2 : ev2 = .ok (.int 42, r2.2.1, r2.2.2) := by
  rw [← r2_v]; exact ok_of_toOption (Option.some_get ev2_some).symm

theorem lcall2 (P : LProg) (hfun : P.funs = fun g => fs2.lookup g) (hroom : P.room = 0)
    (hst : P.fst = fun _ _ => none) (hpf : P.pf = {}) :
    ∃ m', LCall dm P call0 "main" f2 [.int 0, .ptr (ptrs2 ".argv")] msA (some (.int 42)) m' :=
  have hs : P.sigs = P2.sigs := by funext g; simp only [LProg.sigs, hfun]; rfl
  ⟨_, by rw [hroom]; decide +kernel, ma2, ps2, mb2, _, hla2, hlst2,
    .inl ⟨_, rfl, by decide +kernel,
      by rw [hs, hst, hpf]; exact runBlockRet rfl (.run (.stop (.run (.retv hev2) passR) notNormalR) passRI)⟩,
    rfl⟩

/-- `main` returns 42 from the memory `ms2`, called with `argc` 0 and
`argv` pointing to the object for the arguments, in each program of the
functions `fs2` with no room for frames, none for the start-up and no devices. -/
theorem returns2 (P : LProg) (hfun : P.funs = fun g => fs2.lookup g) (hroom : P.room = 0)
    (hsf : P.startFrame = 0) (hst : P.fst = fun _ _ => none) (hpf : P.pf = {}) :
    ∃ m', P.Returns dm (ptrs2 ".argv") ms2 (.int 42) m' := by
  obtain ⟨m1, h⟩ := lcall2 P hfun hroom hst hpf
  refine ⟨{ m1 with frames := m1.frames - P.startFrame }, 0, call0, f2,
    ⟨(by intro _ _ _ _ h; cases h), by rw [hfun]; exact hf2, ?_⟩⟩
  split
  · rename_i h'
    have := main2
    rw [show fs2.lookup "main" = some f2 from hf2] at this
    simp [h'] at this
  · rw [hsf]
    exact ⟨m1, h, rfl⟩

/-- **The surface semantics has `main` return 42.** -/
theorem runs2 : ∃ m', P2.RunsFrom dm ptrs2 m02 (.int 42) m' := by
  obtain ⟨m', h⟩ := returns2 P2 rfl rfl rfl rfl rfl
  exact ⟨m', mi2, hli2, h⟩

/-- **`elabUnit_runStatic` gives the core result** for `main` with
parameters. -/
theorem witness2 : ∃ N, ∀ n, N ≤ n → runProgram Target.rv64 prog2 n pf2 = .ok 42 := by
  obtain ⟨m', hr⟩ := runs2
  obtain ⟨-, h⟩ := elabUnit_runStatic psane_lp64 (.inl rfl) hu2 hmain2 he2 hst2 rfl
  obtain ⟨-, N, hN⟩ := (h m02 init2).2 _ _ hr
  exact ⟨N, fun n hn => (hN n hn).2⟩

/-- The core start-up memory is the memory the program starts with
(`elabUnit_run_mem`), where its objects need no initialization. -/
theorem mem2_eq : mem2 = ms2 := by
  have hu : lunit dm pf2.frame ptrs2 { ids := fun _ => none } (Ast.splitUnit tu2) =
      some (fs2, [scratchObj ((ctx2.globals.lookup scratchId).getD default)]) := hu2
  obtain ⟨-, h⟩ := elabUnit_run_mem psane_lp64 (.inl rfl) hu hmain2 he2 hst2 rfl
  rw [h m02 init2]
  have : mi2 = m02 := by
    have := hli2
    rw [linitObjs_none _ _ _ (by rw [os2_eq]; simp [scratchObj])] at this
    exact (Except.ok.inj this).symm
  rw [ms2, this, os2_eq]
  simp [lprotect, scratchObj]

/-- **`elabUnit_run` gives the core result** for `main` with
parameters, from the memory the program starts with. -/
theorem witness2r : ∃ N, ∀ n, N ≤ n → runProgram Target.rv64 prog2 n pf2 = .ok 42 := by
  obtain ⟨m', hr⟩ :=
    returns2 { LProg.ofList fs2 pf2.frameRoom with startFrame := pf2.frame ".start" } rfl rfl rfl rfl rfl
  rw [← mem2_eq] at hr
  obtain ⟨-, N, hN⟩ := elabUnit_run psane_lp64 (hu2.trans (by rw [os2_eq])) hmain2 he2 hst2 rfl hr
  exact ⟨N, fun n hn => (hN n hn).2⟩

/-! ## A unit of functions with `int main(void)`

```c
int main(void) { return 42; }
```
-/

def tu3 : Ast.TransUnit :=
  [.fn 1 [.prim "int"] (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) []
     [.stmt 1 (.return (some (c 42)))]]

def pf3 : Platform := {}

def res3 := Elab.elabUnit dm tu3
theorem res3_some : res3.toOption.isSome = true := by decide +kernel
def prog3 : Program := (res3.toOption.get res3_some).1
def used3 : List String := (res3.toOption.get res3_some).2
theorem he3 : Elab.elabUnit dm tu3 = .ok (prog3, used3) :=
  ok_of_toOption (Option.some_get res3_some).symm

def st3 := startProgram Target.rv64 prog3 pf3
theorem st3_some : st3.toOption.isSome = true := by decide +kernel
def ctx3 : C.Ctx C.Stmt := (st3.toOption.get st3_some).1
def mem3 : Mem := (st3.toOption.get st3_some).2.1
def mp3 : Pointer := (st3.toOption.get st3_some).2.2
theorem hst3 : startProgram Target.rv64 prog3 pf3 = .ok (ctx3, mem3, mp3) :=
  ok_of_toOption (Option.some_get st3_some).symm

def ptrs3 : String → Pointer := fun x => (ctx3.globals.lookup x).getD default
def lu3 := lunit dm pf3.frame ptrs3 { ids := fun _ => none } (Ast.splitUnit tu3)
theorem lu3_some : lu3.isSome = true := by decide +kernel
def fs3 : List (String × LFun) := (lu3.get lu3_some).1
theorem hu3 : lunit dm pf3.frame ptrs3 { ids := fun _ => none } (Ast.splitUnit tu3) =
    some (fs3, [scratchObj ((ctx3.globals.lookup scratchId).getD default)]) :=
  (Option.some_get lu3_some).symm

theorem main3 : (fs3.lookup "main").map (·.params.isEmpty) = some true := by decide +kernel
theorem hmain3 : ∀ f, fs3.lookup "main" = some f →
    f.params = [] ∨ f.params.map (·.2) = [.int .int, argvParamTy] := by
  intro f hf
  have h := main3
  rw [hf] at h
  exact .inl (List.isEmpty_iff.1 (Option.some.inj h))

def os3 : List LObj := [scratchObj ((ctx3.globals.lookup scratchId).getD default)]
def im3 := (allocObjs dm (os3 ++ argvObjs (fs3.lookup "main")) (emptyMem 64 pf3)).bind
  (allocFuns (startFuns fs3))
theorem im3_some : im3.isSome = true := by decide +kernel
def m03 : Mem := im3.get im3_some
theorem init3 :
    InitMem dm Target.rv64.xlen pf3 (os3 ++ argvObjs (fs3.lookup "main")) (startFuns fs3) m03 :=
  (Option.some_get im3_some).symm

theorem f3_some : (fs3.lookup "main").isSome = true := by decide +kernel
def f3 : LFun := (fs3.lookup "main").get f3_some
theorem hf3 : fs3.lookup "main" = some f3 := (Option.some_get f3_some).symm
theorem hp3 : f3.params = [] := by
  have h := main3
  rw [hf3] at h
  exact List.isEmpty_iff.1 (Option.some.inj h)

theorem lcall3 (P : LProg) (hroom : P.room = 0) :
    ∃ m', LCall dm P call0 "main" f3 [] m03 (some (.int 42)) m' :=
  ⟨_, by rw [hroom]; decide +kernel, _, [], _, _, rfl, rfl,
    .inl ⟨_, rfl, by decide +kernel,
      runBlockRet rfl (.run (.stop (.run (.retv (v := .int 42) rfl) passR) notNormalR) passRI)⟩,
    rfl⟩

/-- `main` returns 42 from the memory the program starts with. -/
theorem returns3 : ∃ m', ({ LProg.ofList fs3 pf3.frameRoom with startFrame := pf3.frame ".start" }
    : LProg).Returns dm ((ctx3.globals.lookup ".argv").getD default) m03 (.int 42) m' := by
  obtain ⟨m', h⟩ := lcall3 { LProg.ofList fs3 pf3.frameRoom with startFrame := pf3.frame ".start" } rfl
  refine ⟨m', 0, call0, f3, ⟨(by intro _ _ _ _ h; cases h), hf3, ?_⟩⟩
  split
  · exact h
  · rename_i h'; rw [hp3] at h'; cases h'

/-- **`elabUnit_run` gives the core result**: the core start-up memory
is the memory the program starts with (`elabUnit_run_mem`), from which
`main` returns 42, so the core program exits with 42. -/
theorem witness3 : ∃ N, ∀ n, N ≤ n → runProgram Target.rv64 prog3 n pf3 = .ok 42 := by
  obtain ⟨m', hr⟩ := returns3
  obtain ⟨-, hm⟩ := elabUnit_run_mem psane_lp64 (.inl rfl) hu3 hmain3 he3 hst3 rfl
  rw [← hm m03 init3] at hr
  obtain ⟨-, N, hN⟩ := elabUnit_run psane_lp64 hu3 hmain3 he3 hst3 rfl hr
  exact ⟨N, fun n hn => (hN n hn).2⟩

end WitnessTests
