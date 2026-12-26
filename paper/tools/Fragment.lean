-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndWide
import Why

/-!
# Which test programs fall inside the proved fragment

For the paper (`scripts/paper-numbers.sh`). Not part of the verified
library: it reads files, so it uses `IO`.

For each C file on the command line, on RV64, or on RV32 with `--rv32`
first, this checks the hypotheses of the end-to-end theorem
`safecc.Front.Sem.driver_compile_exit_room` that are computable, in the
order the theorem states them (on RV64 it is `driver_compile_exit_init`):

- `parse`: the front end reads the file (`Front.parseFile`);
- `elab`:  the elaborator gives a core program (`Elab.elabProgram`,
  `he`), as the driver takes it for the target (`Front.forTarget`, `hf`);
- `compile`: the back end gives an executable (`compile` with the
  default layout, `hc`);
- `start`: the core start-up succeeds on the platform for the program
  (`Wide.userPlatform`, `hst`), and the lowering of 64-bit integers is
  proved for the program, if it changes it (`Wide.okProg`, `hw`);
- `lunit`: the surface semantics reads the unit, once split, with the
  frame sizes and object addresses of the compiled program (`hu`);
- `main`: `main` is `int main(void)` or `int main(int, char **)`
  (`hmain`).

It also reports `lunit0`: whether `lunit` reads the unit with frames of
size 0 and every object at the default pointer, independently of the
elaborator, to show where the surface semantics accepts programs that
the elaborator rejects.

The remaining hypothesis, that `main` returns in the surface semantics
(`LProg.Returns`), is a relation and is not checked here.

Output: one line per file, tab-separated, `path` followed by `0`/`1`
for `parse elab compile start lunit main lunit0`.

With `--why` first, the output is instead, per file, tab-separated:
`path`, the first hypothesis that fails (`parse`, `elab`, `compile`,
`start`, `lunit`, `main`, or `inside` if none does), a category, the
line of the source and a detail. For `lunit` the category and line come
from the diagnostic twin `Why.why` (paper/tools/Why.lean), run with the
frames and addresses of the compiled program, or of `lunit0` where the
program does not compile.

With `--steps` first, the output is, per file, `path` and `plain`, or which of
the steps of `safecc.Front.Rewrite` (`hoist`, `store`, `pack`, `proto`), and
`literal` for compound literals at file scope, the file has a construct for.
-/

open safecc safecc.C safecc.Front safecc.Front.Sem safecc.Compiler

def readIfExists (path : String) : IO (Option String) := do
  if ← System.FilePath.pathExists path then return some (← IO.FS.readFile path) else return none

def b (x : Bool) : String := if x then "1" else "0"

def mainOk (fs : List (String × LFun)) : Bool :=
  match fs.lookup "main" with
  | none => false
  | some f => f.params.isEmpty || decide (f.params.map (·.2) = [.int .int, argvParamTy])

/-- The program that the driver compiles for the file `path`, and before it
the one that the elaborator gives. -/
def driverProgs (t : Target) (path : String) (tu : Ast.TransUnit) : Except String (Program × Program) := do
  let p1 ← Elab.elabProgram t [(path, tu)]
  return (p1, ← Front.forTarget t p1)

def driverProg (t : Target) (path : String) (tu : Ast.TransUnit) : Except String Program :=
  (·.2) <$> driverProgs t path tu

def check (t : Target) (path : String) : IO String := do
  let src ← IO.FS.readFile path
  match ← Front.parseFile t readIfExists path src with
  | .error _ => return s!"{path}\t0\t0\t0\t0\t0\t0\t0"
  | .ok tu =>
    let tu' := Ast.splitUnit tu
    let l0 := (lunit t.dataModel (fun _ => 0) (fun _ => default) { ids := fun _ => none } tu').isSome
    let rest : Bool × Bool × Bool × Bool × Bool :=
      match driverProgs t path tu with
      | .error _ => (false, false, false, false, false)
      | .ok (p1, prog) =>
        match compile t prog {} with
        | .error _ => (true, false, false, false, false)
        | .ok o =>
          match startProgram t prog (Wide.userPlatform t p1 (Stk.stackPlatform o.pf o.top)) with
          | .error _ => (true, true, false, false, false)
          | .ok (ctx, _, _) =>
            if Wide.changes t p1 && !Wide.okProg t.dataModel p1 then (true, true, false, false, false) else
            match lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
                { ids := fun _ => none } tu' with
            | none => (true, true, true, false, false)
            | some (fs, _) => (true, true, true, true, mainOk fs)
    let (e, c, s, l, m) := rest
    return s!"{path}\t1\t{b e}\t{b c}\t{b s}\t{b l}\t{b m}\t{b l0}"

def clean (s : String) : String :=
  (String.map (fun c => if c == '\t' || c == '\n' then ' ' else c) s).take 160 |>.toString

/-- For planning only (`--why-relaxed`): the unit without the
constructs whose support is being planned, to see what blocks a program
next: `static` at file scope and the typedef of `max_align_t`. -/
def relax (st ma : Bool) (fnOnly : Bool := false) (tu : Ast.TransUnit) : Ast.TransUnit :=
  let noStatic (ss : List Ast.Spec) := if !st then ss else ss.filter fun s => match s with
    | .storage "static" => false
    | _ => true
  tu.filterMap fun e => match e with
    | .fn l specs d kr body => some (.fn l (noStatic specs) d kr body)
    | .decl l (.decl specs ds) =>
      if ma && ds.any (·.d.name? == some "max_align_t") then none
      else if fnOnly then some e else some (.decl l (.decl (noStatic specs) ds))
    | e => some e

def whyLine (t : Target) (path : String) (rs : Bool := false) (rm : Bool := false) (fo : Bool := false) : IO String := do
  let src ← IO.FS.readFile path
  let row (stage cat : String) (line : Nat) (detail : String) : String :=
    s!"{path}\t{stage}\t{cat}\t{line}\t{clean detail}"
  match ← Front.parseFile t readIfExists path src with
  | .error e => return row "parse" "parse" 0 (toString e)
  | .ok tu =>
    let tu := relax rs rm fo tu
    let tu' := Ast.splitUnit tu
    let lun (frame : String → Nat) (ptrs : String → Pointer) (stage : String) (ok : String) : String :=
      match Why.why t.dataModel frame ptrs { ids := fun _ => none } tu' with
      | some r => row stage r.cat r.line r.detail
      | none =>
        match lunit t.dataModel frame ptrs { ids := fun _ => none } tu' with
        | some (fs, _) => if mainOk fs then row ok "inside" 0 "" else row "main" "main:signature" 0 ""
        | none => row stage "twin-mismatch" 0 ""
    match driverProg t path tu with
    | .error e =>
      -- the elaborator rejects it; what would `lunit` say?
      return row "elab" ("elab") 0 (e ++ " | lunit0: " ++
        (match Why.why t.dataModel (fun _ => 0) (fun _ => default) { ids := fun _ => none } tu' with
         | some r => s!"{r.cat} line {r.line}"
         | none => "accepts"))
    | .ok prog =>
      match compile t prog {} with
      | .error e => return row "compile" "compile" 0 (toString e)
      | .ok o =>
        match startProgram t prog (Stk.stackPlatform o.pf o.top) with
        | .error _ => return row "start" "start" 0 ""
        | .ok (ctx, _, _) =>
          return lun o.pf.frame (fun x => (ctx.globals.lookup x).getD default) "lunit" "inside"

/-- The rewritings that a unit has a construct for (`Ast.plainUnit`): the
meaning of any other unit does not depend on them (`Ast.unitDecls_plain`). -/
def stepsLine (t : Target) (path : String) : IO String := do
  match ← Front.parseFile t readIfExists path (← IO.FS.readFile path) with
  | .error _ => return s!"{path}\tparse"
  | .ok tu =>
    let tu := Ast.splitUnit tu
    let steps := [(Ast.threadAny tu, "thread"), (!(Ast.unitLinks tu).isEmpty, "hoist"), (Ast.storeAny tu, "store"),
      (!(Ast.manyParams tu).isEmpty, "pack"), (tu.any Ast.ExtDecl.richPar, "proto"), (Ast.litAny tu, "literal"),
      ((Ast.keepUnit tu).any fun
        | .fn _ _ _ _ body => body.any fun
          | .decl _ (.decl _ [⟨d, _⟩]) => d.name?.any Elab.isKeptName
          | _ => false
        | .decl .. => false, "keep")]
    let ss := steps.filterMap fun (b, s) => if b then some s else none
    return s!"{path}\t{if ss.isEmpty then "plain" else ",".intercalate ss}"

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--steps" then
    for p in args.tail do
      IO.println (← stepsLine Target.rv64 p)
    return 0
  if args.head? == some "--why" then
    for p in args.tail do
      IO.println (← whyLine Target.rv64 p)
    return 0
  if args.head? == some "--why-relaxed" then
    for p in args.tail do
      IO.println (← whyLine Target.rv64 p true true)
    return 0
  if args.head? == some "--why-relax-static" then
    for p in args.tail do
      IO.println (← whyLine Target.rv64 p true false)
    return 0
  if args.head? == some "--why-relax-static-fn" then
    for p in args.tail do
      IO.println (← whyLine Target.rv64 p true false true)
    return 0
  if args.head? == some "--why-relax-maxalign" then
    for p in args.tail do
      IO.println (← whyLine Target.rv64 p false true)
    return 0
  if args.head? == some "--rv32" then
    for p in args.tail do
      IO.println (← check Target.rv32 p)
    return 0
  for p in args do
    IO.println (← check Target.rv64 p)
  return 0
