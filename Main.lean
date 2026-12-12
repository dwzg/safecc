-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc
/-!
# safecc command-line driver

The driver is part of the trusted base: it does I/O and is not verified, so
keep it as thin as possible. All real work belongs in the `safecc` library.
-/

open safecc

def usage : String :=
  "usage: safecc --version\n" ++
  "       safecc --target-info <rv64|rv32>\n" ++
  "       safecc --lex FILE   (print the preprocessing tokens, one a line)\n" ++
  "       safecc -E FILE [--target rv64|rv32]   (preprocess)\n" ++
  "       safecc --tokens FILE [--target rv64|rv32]   (print the tokens, one a line)\n" ++
  "       safecc --parse FILE [--target rv64|rv32]   (print the derivation of each\n" ++
  "                                                   external declaration)\n" ++
  "       safecc --run FILE [--target rv64|rv32]   (run the program in the interpreter\n" ++
  "                                                 of the C semantics)\n" ++
  "       safecc --run-lowered FILE [--target rv64|rv32]   (run the program as the\n" ++
  "                                                 compiler takes it for the target)\n" ++
  "       safecc FILE -o OUT [--target rv64|rv32]   (compile to an ELF executable)"

def printTargetInfo (t : Target) : IO Unit := do
  let dm := t.dataModel
  IO.println s!"target {t.name} (XLEN={t.xlen})"
  IO.println s!"  CHAR_BIT = {C.DataModel.charBit}, plain char is {if dm.charIsSigned then "signed" else "unsigned"}"
  IO.println s!"  sizeof(void *) = {dm.sizeofPointer}"
  for k in C.IntKind.all do
    IO.println s!"  {k.cName}: size {dm.sizeOf k}, width {dm.width k}, range [{dm.minValue k}, {dm.maxValue k}]"

/-- Read a file, if it exists. -/
def readIfExists (path : String) : IO (Option String) := do
  if ← System.FilePath.pathExists path then return some (← IO.FS.readFile path) else return none

/-- Preprocess a file and print the result (`-E`). -/
def preprocessFile (t : Target) (file : String) : IO UInt32 := do
  match ← Front.preprocess t readIfExists file (← IO.FS.readFile file) with
  | .ok ts => IO.print (Front.render ts); return 0
  | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1

/-- Print the tokens of a file after translation phase 7 (`--tokens`). -/
def tokensFile (t : Target) (file : String) : IO UInt32 := do
  match ← Front.preprocess t readIfExists file (← IO.FS.readFile file) with
  | .ok pp =>
    match Front.tokens t.dataModel pp.toList with
    | .ok ts =>
      for k in ts do IO.println (reprStr k.tok)
      return 0
    | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1
  | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1

/-- Parse a file and print the derivation tree of each external
declaration (`--parse`). -/
def parseFile (t : Target) (file : String) : IO UInt32 := do
  match ← Front.parseFile t readIfExists file (← IO.FS.readFile file) with
  | .ok tu =>
    for d in tu do IO.println d.tree.render
    return 0
  | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1

/-- Run the program of a file in the interpreter of the C semantics
(`--run`): the exit status is `main`'s result (C17 §5.1.2.2.3). Undefined
behaviour, and a run that does not finish, are reported with status 125.
With `lowered`, the program is the one the compiler takes for the target
(`Front.forTarget`, `--run-lowered`). -/
def runFile (t : Target) (file : String) (lowered : Bool := false) : IO UInt32 := do
  let prog ← Front.elabFile t readIfExists file (← IO.FS.readFile file)
  match if lowered then prog >>= Front.forTarget t else prog with
  | .ok prog =>
    match C.runProgram t prog (fuel := 100000000) with
    | .ok v => return v.toNat.toUInt32
    | .error (.ub u) =>
      let name := ((reprStr u).splitOn ".").getLastD ""
      IO.eprintln s!"safecc: {file}: undefined behaviour: {name} (C17 {u.clause})"; return 125
    | .error .outOfFuel => IO.eprintln s!"safecc: {file}: the run did not finish"; return 125
    | .error .outOfMemory => IO.eprintln s!"safecc: {file}: out of memory"; return 125
    | .error (.stuck msg) => IO.eprintln s!"safecc: {file}: stuck: {msg}"; return 125
  | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1

/-- Compile a file to an ELF executable (`Compiler.compile`, which
`Compiler.compile_correct` is about), from the core program as the
compiler takes it for the target (`Front.forTarget`). -/
def compileFile (t : Target) (file out : String) : IO UInt32 := do
  let prog ← Front.elabFile t readIfExists file (← IO.FS.readFile file)
  match prog >>= Front.forTarget t with
  | .ok prog =>
    match Compiler.compile t prog with
    | .ok o =>
      IO.FS.writeBinFile out (ByteArray.mk o.file.toArray)
      let rx : IO.AccessRight := { read := true, execution := true }
      IO.setAccessRights out { user := { rx with write := true }, group := rx, other := rx }
      return 0
    | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1
  | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1

/-- Run `f` for the target named `n`. -/
def withTarget (n : String) (f : Target → IO UInt32) : IO UInt32 :=
  match Target.byName? n with
  | some t => f t
  | none => do IO.eprintln s!"safecc: unknown target '{n}'"; return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println s!"safecc {version}"
    return 0
  | ["--target-info", n] =>
    match Target.byName? n with
    | some t => printTargetInfo t; return 0
    | none => IO.eprintln s!"safecc: unknown target '{n}'"; return 1
  | ["--lex", file] =>
    let src ← IO.FS.readFile file
    match Front.lexFile src.toList with
    | .ok items =>
      for i in items do
        if let .tok _ t := i then IO.println (String.ofList t)
      return 0
    | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1
  | ["-E", file] => preprocessFile Target.rv64 file
  | ["-E", file, "--target", n] => withTarget n (preprocessFile · file)
  | ["--tokens", file] => tokensFile Target.rv64 file
  | ["--tokens", file, "--target", n] => withTarget n (tokensFile · file)
  | ["--parse", file] => parseFile Target.rv64 file
  | ["--parse", file, "--target", n] => withTarget n (parseFile · file)
  | ["--run", file] => runFile Target.rv64 file
  | ["--run", file, "--target", n] => withTarget n (runFile · file)
  | ["--run-lowered", file] => runFile Target.rv64 file true
  | ["--run-lowered", file, "--target", n] => withTarget n (runFile · file true)
  | [file, "-o", out] => compileFile Target.rv64 file out
  | [file, "-o", out, "--target", n] => withTarget n (compileFile · file out)
  | _ =>
    IO.eprintln usage
    return 2
