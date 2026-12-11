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
  "(no compilation pipeline yet: the front end is being built)"

def printTargetInfo (t : Target) : IO Unit := do
  let dm := t.dataModel
  IO.println s!"target {t.name} (XLEN={t.xlen})"
  IO.println s!"  CHAR_BIT = {C.DataModel.charBit}, plain char is {if dm.charIsSigned then "signed" else "unsigned"}"
  IO.println s!"  sizeof(void *) = {dm.sizeofPointer}"
  for k in C.IntKind.all do
    IO.println s!"  {k.cName}: size {dm.sizeOf k}, width {dm.width k}, range [{dm.minValue k}, {dm.maxValue k}]"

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
  | _ =>
    IO.eprintln usage
    return 2
