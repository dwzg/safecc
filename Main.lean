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
  "(no compilation of source files yet: the elaborator is being built)"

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
  | _ =>
    IO.eprintln usage
    return 2
