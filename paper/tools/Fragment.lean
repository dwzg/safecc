-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEnd

/-!
# Which test programs fall inside the proved fragment

For the paper (`scripts/paper-numbers.sh`). Not part of the verified
library: it reads files, so it uses `IO`.

For each C file on the command line, on RV64, this checks the hypotheses
of the end-to-end theorem `safecc.Front.Sem.elabUnit_compile_exit` that
are computable, in the order the theorem states them:

- `parse`: the front end reads the file (`Front.parseFile`);
- `elab`:  the elaborator gives a core program (`Elab.elabUnit`, `he`);
- `compile`: the back end gives an executable (`compile` with the
  default layout, `hc`);
- `start`: the core start-up succeeds on the compiled platform (`hst`);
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
-/

open safecc safecc.C safecc.Front safecc.Front.Sem safecc.Compiler

def readIfExists (path : String) : IO (Option String) := do
  if ← System.FilePath.pathExists path then return some (← IO.FS.readFile path) else return none

def b (x : Bool) : String := if x then "1" else "0"

def mainOk (fs : List (String × LFun)) : Bool :=
  match fs.lookup "main" with
  | none => false
  | some f => f.params.isEmpty || decide (f.params.map (·.2) = [.int .int, argvParamTy])

def check (t : Target) (path : String) : IO String := do
  let src ← IO.FS.readFile path
  match ← Front.parseFile t readIfExists path src with
  | .error _ => return s!"{path}\t0\t0\t0\t0\t0\t0\t0"
  | .ok tu =>
    let tu' := Ast.splitUnit tu
    let l0 := (lunit t.dataModel (fun _ => 0) (fun _ => default) { ids := fun _ => none } tu').isSome
    let rest : Bool × Bool × Bool × Bool × Bool :=
      match Elab.elabUnit t.dataModel tu with
      | .error _ => (false, false, false, false, false)
      | .ok (prog, _) =>
        match compile t prog {} with
        | .error _ => (true, false, false, false, false)
        | .ok o =>
          match startProgram t prog (Stk.stackPlatform o.pf o.top) with
          | .error _ => (true, true, false, false, false)
          | .ok (ctx, _, _) =>
            match lunit t.dataModel o.pf.frame (fun x => (ctx.globals.lookup x).getD default)
                { ids := fun _ => none } tu' with
            | none => (true, true, true, false, false)
            | some (fs, _) => (true, true, true, true, mainOk fs)
    let (e, c, s, l, m) := rest
    return s!"{path}\t1\t{b e}\t{b c}\t{b s}\t{b l}\t{b m}\t{b l0}"

def main (args : List String) : IO UInt32 := do
  for p in args do
    IO.println (← check Target.rv64 p)
  return 0
