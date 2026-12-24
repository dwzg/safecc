-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndEval

/-!
# The end-to-end theorem for the program of the paper's overview

`paper/examples/overview.c`: a structure with bit-fields, a pointer to it, a
`switch`, and calls. The kernel (`decide +kernel`, no compiled code) checks
what the end-to-end theorems suppose of the source, for the addresses and the
frames of the executable for RV64: the elaborator takes the program
(`elab_ok`), it is in the fragment (`lunit_ok`), the memory it starts with
exists (`m0_init`), and `main` returns 49 in the surface semantics
(`returns_49`), by the evaluator. All of this takes a few seconds. The
compiler is run by `#guard` only: the kernel did not finish it in minutes.
-/

namespace OverviewTests

open safecc safecc.C safecc.C.Interp safecc.Front safecc.Front.Sem safecc.Compiler

open Ast in
/-- The syntax tree of `paper/examples/overview.c`. -/
def tu : TransUnit :=
  let x (s : String) : Ast.Expr := .ident s
  let c (v : Nat) : Ast.Expr := .const (.int v .int)
  let d (s : String) : Declarator := .mk [] (.ident s)
  let ptr (s : String) : Declarator := .mk [[]] (.ident s)
  let int : List Spec := [.prim "int"]
  let dev : Spec := .suRef false "dev"
  let m (f : String) : Ast.Expr := .member (x "p") true f
  let call (k : Nat) : Ast.Expr := .call (x "step") [.unary "&" (x "d0"), c k]
  let e (e : Ast.Expr) : Ast.Stmt := .expr (some e)
  [.decl 2 (.decl [.su false (some "dev")
      [.field [.prim "unsigned"] [.mk (d "mode") (some (c 3))],
       .field [.prim "unsigned"] [.mk (d "ready") (some (c 1))],
       .field int [.mk (d "count") none]]] []),
   .decl 3 (.decl [dev] [⟨d "d0", none⟩]),
   .fn 4 int (.mk [] (.func (.ident "step") [.mk [dev] (ptr "p"), .mk int (d "k")] false)) []
    [.stmt 5 (.switch (x "k") (.compound
      [.stmt 6 (.case (c 0) (e (.assign "=" (m "ready") (c 1)))), .stmt 6 .break,
       .stmt 7 (.case (c 1) (e (.assign "=" (m "mode") (.binary .add (m "mode") (c 3))))),
       .stmt 7 .break,
       .stmt 8 (.default (e (.assign "+=" (m "count") (x "k"))))])),
     .stmt 10 (.return (some (.binary .add (m "mode") (m "ready"))))],
   .fn 12 int (.mk [] (.func (.ident "main") [.mk [.prim "void"] (.mk [] .none)] false)) []
    [.decl 13 (.decl int [⟨d "s", some (.expr (call 0))⟩]),
     .stmt 14 (e (.assign "+=" (x "s") (call 1))),
     .stmt 15 (e (.assign "+=" (x "s") (call 40))),
     .stmt 16 (.return (some (.binary .add (x "s") (.member (x "d0") false "count"))))]]

-- The tree is the one that the parser gives for the text of the file.
#eval show IO Unit from do
  match Id.run (safecc.Front.parseFile Target.rv64 (fun _ => (none : Option String)) "overview.c"
      (← IO.FS.readFile "paper/examples/overview.c")) with
  | .ok u =>
    unless u.tree.yield == tu.tree.yield do
      throw (IO.userError "the syntax tree is not that of paper/examples/overview.c")
  | .error e => throw (IO.userError e)

/-! ## What the compiler makes of it

The frames and the addresses of the executable for RV64, which the surface
semantics takes from it: as numbers, so that the kernel need not compile the
program for the run below. -/

/-- The room for the frame of each function (`Compiled.pf`). -/
def frame (f : String) : Nat := if f = "main" ∨ f = "step" then 16 else 0

/-- Where the objects with static storage duration are. -/
def ptrs (x : String) : Pointer :=
  if x = "d0" then ⟨.alloc 2, 0x7fffffd0⟩ else if x = Elab.placeName then ⟨.alloc 1, 0x7fffffe0⟩
  else if x = scratchId then ⟨.alloc 0, 0x7ffffff0⟩ else default

/-- The platform: the objects lie below 2^31, and the code starts at
`0x82000000`, above the frames. -/
def pf : Platform := { floor := 2130702336, place := Placement.stack (2 ^ 31) 0x82000000 }

-- They are those of the executable, and the source returns 49 (`runSource`).
#guard match runSource Target.rv64 "overview.c" tu {} 200 5 0 with
  | .ok (o, v, m) =>
    v.toInt == 49 && m.events.isEmpty && ["main", "step", ".start"].all (fun f => o.pf.frame f == frame f) &&
      o.pf.floor == pf.floor && o.top == 2 ^ 31 && o.pf.code == 0x82000000 && o.pf.frameRoom == 2 ^ 24 &&
      match Elab.elabProgram Target.rv64 [("overview.c", tu)] with
      | .ok p => match startProgram Target.rv64 p (Stk.stackPlatform o.pf o.top) with
        | .ok (ctx, _, _) => ctx.globals.all (fun g => decide (g.2 = ptrs g.1)) && ctx.globals.length == 3
        | .error _ => false
      | .error _ => false
  | .error _ => false

/-- The elaborator takes the program (the hypotheses `he` and `hf`). -/
theorem elab_ok : ((Elab.elabProgram Target.rv64 [("overview.c", tu)]).bind (Front.forTarget Target.rv64)).isOk =
    true := by decide +kernel

/-! ## The definition of the structure

`ldefine` is defined by well-founded recursion, which the kernel does not
evaluate. For a structure whose members define no type it is a loop. -/

abbrev dm : DataModel := Target.rv64.dataModel

/-- `lfields`, for member declarations that define no type. -/
def flat (σ : PEnv) : List Ast.StructDecl → Option (List LMem)
  | [] => some []
  | .field specs ds :: rest =>
    match σ.malign dm specs with
    | none => none
    | some (al, ss) =>
      match lsuDef ss with
      | some _ => none
      | none =>
        match lfield al (lsize dm σ.ecs) σ.stags σ.tds (.field ss ds) with
        | none => none
        | some m => if lmemOk dm σ.tags m then (flat σ rest).map (m :: ·) else none
  | .assert .. :: _ => none

theorem flat_eq {σ : PEnv} : ∀ {ds : List Ast.StructDecl} {ms : List LMem}, flat σ ds = some ms →
    lfields dm false σ ds = some (σ, ms)
  | [], _, h => by cases h; simp [lfields]
  | .field specs ds :: rest, ms, h => by
    rw [lfields_cons_eq]
    unfold flat at h
    split at h
    · cases h
    rename_i al ss h1
    split at h
    · cases h
    rename_i h2
    split at h
    · cases h
    rename_i m h3
    split at h
    · rename_i h4
      obtain ⟨ms', h5, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [lfstep, h1, h2, h3, h4, flat_eq h5]
    · cases h
  | .assert .. :: _, _, h => by cases h

/-- The identifiers at file scope at the beginning, where the implementation
has declared its object `.scratch`. -/
def σs : PEnv := withScratch { ids := fun _ => none } (ptrs scratchId)

/-- The declaration of its object `.place`, for the assignments to the
bit-fields of `*p` (`Ast.placeDecls`): the first of the unit. -/
def placeD : Ast.Decl :=
  match Ast.unitDecls (Ast.splitUnit tu) with
  | .decl _ d :: _ => d
  | _ => .decl [] []

/-- The object that it declares. -/
def placeO : Option (PEnv × List (LObj × Bool)) :=
  match lfileDecl (lsizeT dm σs) σs.stags σs.tds placeD with
  | some (x, t, c, init, false) => lobjDecl dm ptrs σs [(scratchObj (ptrs scratchId), true)] x t c init false
  | _ => none

theorem place_ok : placeO.isSome = true := by decide +kernel

/-- The identifiers after it, and the objects. -/
def σ0 : PEnv := (placeO.get place_ok).1
def os0 : List (LObj × Bool) := (placeO.get place_ok).2

/-- The declaration read by `lunitA`. -/
theorem place_step (l : Nat) (tu' : Ast.TransUnit) :
    lunitA dm frame ptrs σs [(scratchObj (ptrs scratchId), true)] (.decl l placeD :: tu') =
      lunitA dm frame ptrs σ0 os0 tu' := by
  have h : placeO = some (σ0, os0) := (Option.some_get place_ok).symm
  have h0 : lprotoOf σs.stags σs.tds placeD = none := rfl
  unfold placeO at h
  split at h
  · rename_i x t c init hf
    rw [lunitA]
    simp only [h0, hf, Bool.false_and, Bool.false_eq_true, ite_false, h]
  · cases h

def members : List Ast.StructDecl :=
  match tu with
  | .decl _ (.decl [.su _ _ ms] _) :: _ => ms
  | _ => []

def σd : Option PEnv :=
  let σ := σ0.openTag "dev" .struct "dev"
  (flat σ members).bind fun ms => σ.defCore dm .struct "dev" "dev" ms

theorem σd_ok : σd.isSome = true := by decide +kernel

def σ1 : PEnv := σd.get σd_ok

theorem define_dev : ldefineT dm σ0 false (some "dev") members = some σ1 := by
  have h : σd = some σ1 := (Option.some_get σd_ok).symm
  unfold σd at h
  obtain ⟨ms, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have hr : σ0.reopen .struct (some "dev") = σ0 := rfl
  have hs : ((σ0.stags "dev").isNone && !("dev" : String).toList.contains '.') = true := by decide +kernel
  unfold ldefineT
  simp only [Bool.false_eq_true, ite_false, hr]
  rw [ldefine]
  simp only [hs, flat_eq h1, Bool.false_eq_true, ite_false, ite_true]
  exact h2

/-! ## The surface semantics reads the unit -/

/-- The declarations after `struct dev`. -/
def rest : Ast.TransUnit := (Ast.unitDecls (Ast.splitUnit tu)).tail.tail

theorem read_ok : (lunitA dm frame ptrs σ1 os0 rest).isSome = true := by decide +kernel

def unit : List (String × LFun) × List LObj := (lunitA dm frame ptrs σ1 os0 rest).get read_ok

theorem unit_ok : lunitOk dm ptrs unit = true := by decide +kernel

theorem scratch_ok : ldeclOk dm (scratchObj (ptrs scratchId)).σ scratchId (.int .ullong) = true := by
  decide +kernel

/-- The unit is in the proved fragment. -/
theorem lunit_ok : lunit dm frame ptrs { ids := fun _ => none } (Ast.splitUnit tu) = some unit := by
  have h : lunitA dm frame ptrs σ1 os0 rest = some unit := (Option.some_get read_ok).symm
  have hd : lunitA dm frame ptrs σs [(scratchObj (ptrs scratchId), true)] (Ast.unitDecls (Ast.splitUnit tu)) =
      some unit := by
    have ht : ltagDecl dm σ0 (.decl [.su false (some "dev") members] []) = some (σ1, none) := by
      simp only [ltagDecl, define_dev]; rfl
    show lunitA dm frame ptrs σs [(scratchObj (ptrs scratchId), true)]
      (.decl 0 placeD :: .decl 2 (.decl [.su false (some "dev") members] []) :: rest) = _
    rw [place_step, lunitA]
    have hf : lfileDecl (lsizeT dm σ0) σ0.stags σ0.tds (.decl [.su false (some "dev") members] []) = none := rfl
    simp only [lprotoOf, hf, ht]
    exact h
  unfold lunit
  rw [ite_eq_left scratch_ok]
  show (lunitA dm frame ptrs σs [(scratchObj (ptrs scratchId), true)] (Ast.unitDecls (Ast.splitUnit tu))).bind _ = _
  rw [hd]
  simp only [Option.bind_some, unit_ok, ite_true]

/-! ## The run -/

/-- The program of the surface semantics, as the end-to-end theorems have it. -/
def P : LProg := { funs := fun g => unit.1.lookup g, room := 2 ^ 24, objs := unit.2, startFrame := frame ".start" }

theorem mem_ok : ((allocObjs dm (unit.2 ++ argvObjs (unit.1.lookup "main")) (emptyMem 64 pf)).bind
    (allocFuns (startFuns unit.1))).isSome = true := by decide +kernel

/-- The memory that the program starts with. -/
def m0 : Mem := Option.get _ mem_ok

theorem m0_init : InitMem dm 64 pf (unit.2 ++ argvObjs (unit.1.lookup "main")) (startFuns unit.1) m0 :=
  (Option.some_get mem_ok).symm

/-- The run by the evaluator, in the kernel. -/
theorem run_ok : (match evalProg dm P 60 3 ptrs m0 with
    | .ok (v, m) => v.toInt == 49 && m.events.isEmpty
    | .error _ => false) = true := by decide +kernel

/-- **`main` of `paper/examples/overview.c` returns 49 in the surface
semantics**, from the memory that the source defines, and makes no
observable access: the last hypothesis of the end-to-end theorems, and those
on the source, for the addresses and the frames of the executable. -/
theorem returns_49 : ∃ v m', P.RunsFrom dm ptrs m0 v m' ∧ v.toInt = 49 ∧ m'.events = [] := by
  have h := run_ok
  split at h
  · rename_i v m' hr
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨v, m', evalProg_sound hr, h.1, h.2⟩
  · cases h

end OverviewTests
