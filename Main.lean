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
  "       safecc --run FILE... [--target rv64|rv32]   (run the program in the interpreter\n" ++
  "                                                    of the C semantics; with --trace,\n" ++
  "                                                    print its accesses to devices;\n" ++
  "                                                    --reads N is what a device answers\n" ++
  "                                                    a read with, 0 if not given)\n" ++
  "       safecc --run --checked FILE... [--target rv64|rv32]   (run the program in the\n" ++
  "                                                    checked semantics)\n" ++
  "       safecc --run --safe FILE... [--target rv64|rv32]   (run the program of the safe\n" ++
  "                                                    profile in the checked semantics)\n" ++
  "       safecc --run-lowered FILE... [--target rv64|rv32]   (run the program as the\n" ++
  "                                                    compiler takes it for the target)\n" ++
  "       safecc --run-surface FILE [--target rv64|rv32]   (run the program in the surface\n" ++
  "                                                    semantics, the specification of C\n" ++
  "                                                    in the end-to-end theorems, with\n" ++
  "                                                    the addresses and the frames of the\n" ++
  "                                                    executable for the target; --device,\n" ++
  "                                                    --reads and --trace as for --run,\n" ++
  "                                                    --top as for -o)\n" ++
  "       safecc --profile FILE... [--target rv64|rv32]   (say whether the program is in\n" ++
  "                                                    the safe profile, and the bound on\n" ++
  "                                                    its memory if it has one)\n" ++
  "       safecc FILE... -o OUT [--target rv64|rv32] [--checked|--safe|--bounded]   (compile to an\n" ++
  "                                                     ELF executable; each file is a\n" ++
  "                                                     translation unit; with --checked,\n" ++
  "                                                     undefined integer arithmetic ends\n" ++
  "                                                     the program with status 134 (as\n" ++
  "                                                     without it, a theorem says so for\n" ++
  "                                                     programs of the proved fragment\n" ++
  "                                                     only); with\n" ++
  "                                                     --safe, the program must also be\n" ++
  "                                                     in the safe profile, and the\n" ++
  "                                                     indices of arrays are checked;\n" ++
  "                                                     with --bounded, it must also have\n" ++
  "                                                     a bound on its memory: no call\n" ++
  "                                                     through a pointer, no recursion)\n" ++
  "       --device BASE:SIZE[:WIDTH]   (with --run, --run-surface, --profile or -o, as often as needed:\n" ++
  "                                     the platform has a device with SIZE bytes of\n" ++
  "                                     registers at the address BASE, which a volatile\n" ++
  "                                     access through a pointer made from an integer\n" ++
  "                                     reaches, also in the safe profile; with WIDTH, the\n" ++
  "                                     device accepts accesses of WIDTH bytes at multiples\n" ++
  "                                     of WIDTH only)\n" ++
  "       --top ADDR   (with -o or --profile: the objects of static storage duration end\n" ++
  "                     at ADDR, the stack lies below them, and the frames and the code\n" ++
  "                     above; 0x80000000 if not given)"

def printTargetInfo (t : Target) : IO Unit := do
  let dm := t.dataModel
  IO.println s!"target {t.name} (XLEN={t.xlen})"
  IO.println s!"  CHAR_BIT = {C.DataModel.charBit}, plain char is {if dm.charIsSigned then "signed" else "unsigned"}"
  IO.println s!"  sizeof(void *) = {dm.sizeofPointer}"
  for k in C.IntKind.all do
    IO.println s!"  {k.cName}: size {dm.sizeOf k}, width {dm.width k}, range [{dm.minValue k}, {dm.maxValue k}]"

/-- Read a source file. Its characters are encoded in UTF-8 (the mapping of §5.1.1.2p1(1), which the
implementation defines). -/
def readSource (path : String) : IO String := do
  match String.fromUTF8? (← IO.FS.readBinFile path) with
  | some s => return s
  | none => throw (.userError s!"{path}: the file is not encoded in UTF-8 (C17 5.1.1.2p1(1))")

/-- Read a file, if it exists. -/
def readIfExists (path : String) : IO (Option String) := do
  if ← System.FilePath.pathExists path then return some (← readSource path) else return none

/-- Preprocess a file and print the result (`-E`). -/
def preprocessFile (t : Target) (file : String) : IO UInt32 := do
  match ← Front.preprocess t readIfExists file (← readSource file) with
  | .ok ts => IO.print (Front.render ts); return 0
  | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1

/-- Print the tokens of a file after translation phase 7 (`--tokens`). -/
def tokensFile (t : Target) (file : String) : IO UInt32 := do
  match ← Front.preprocess t readIfExists file (← readSource file) with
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
  match ← Front.parseFile t readIfExists file (← readSource file) with
  | .ok tu =>
    for d in tu do IO.println d.tree.render
    return 0
  | .error e => IO.eprintln s!"safecc: {file}: {e}"; return 1

/-- The core program of the files, each a translation unit (C17
§5.1.1.1), and what a message about the program starts with: the name of
the file if it is one. With `guard`, the program is elaborated for the
safe profile: the indices of arrays and of counted pointers are checked,
and the counts of calls (`Front.Elab.guardIndex`, `Front.Elab.guardCount`), and
so are pointers that move, and the numbers of elements that the calls show are added
(`Front.Sizes.elabFiles`, for a platform with the devices `dev`); with the program come the
objects that it sets to 0 (`Front.Zero.putProg`), each with its function.
-/
def elabFiles (t : Target) (files : List String) (guard : Bool := false)
    (dev : Nat → Nat → Bool := fun _ _ => false) :
    IO (Except String (C.Program × List (String × String)) × String) := do
  let mut srcs : List (String × String) := []
  for f in files do srcs := srcs ++ [(f, ← readSource f)]
  let label := match files with
    | [f] => s!"safecc: {f}: "
    | _ => "safecc: "
  let prog ← if guard then Front.Sizes.elabFiles t readIfExists srcs dev
    else return ((← Front.elabFiles t readIfExists srcs).mapError Front.Ast.plainMsg |>.map (·, []), label)
  return (prog.mapError Front.Ast.plainMsg, label)

/-- The name of an object or a function in the source: the core program adds two underscores and a
number to the name of an object that the function has declared before, and a number after a dot
to that of a function with internal linkage in one of several files. -/
def sourceName (x : String) : String :=
  let x := (x.takeWhile (· != '.')).toString
  let ds := (x.toList.reverse.takeWhile (·.isDigit)).length
  let base := (x.toList.reverse.drop ds)
  match base with
  | '_' :: '_' :: c :: cs => if ds = 0 then x else String.ofList (c :: cs).reverse
  | _ => x

/-- Say which objects a program for the safe profile sets to 0 where their declarations are
reached (`Front.Zero`). By Annex J.2 of the standard, which is informative, reading one before it is assigned
is a mistake of the program; the text of §3.19.2 and §6.3.2.1p2 gives it an unspecified value, which 0 is. -/
def noteZeros (label : String) (xs : List (String × String)) (say : String → IO Unit := (IO.eprintln ·)) : IO Unit := do
  for (f, x) in xs do
    say s!"{label}note: {sourceName f}: {sourceName x} may be read before it is assigned; it is set to zero \
      where it is declared (C17 6.7.9p10, J.2)"

/-- Say that the program is not in the safe profile, and why; and which objects of the function in
question have too many scalars to be set to 0. -/
def notSafe (t : Target) (label : String) (prog : C.Program) (e : String) : IO Unit := do
  IO.eprintln s!"{label}not in the safe profile: {e}"
  for (f, x) in Front.Sizes.large t prog do
    if e.startsWith s!"{f}: " then
      IO.eprintln s!"{label}note: {sourceName f}: {sourceName x} has more than {Front.Zero.most} scalars, so it is not \
        set to zero where it is declared"

/-- Whether `prog`, the program of the files with the checks of the safe profile, is shown to be the program without them
with checks put in: `Front.Guard.relProgram`, which the theorems from the source ask for (`driver_compileSafe_src`). With
`loose`, a check may also fire in a run whose `main` would return without it. -/
def related (t : Target) (files : List String) (prog : C.Program) (loose : Bool := true) : IO Bool := do
  match (← elabFiles t files).1 with
  | .ok (q, _) => return Front.Guard.relProgram loose t.dataModel prog q
  | .error _ => return false

/-- Say that the program is rejected because it is not `related`, and what helps, if that is known. -/
def notRelated (label : String) (prog : C.Program) : IO Unit := do
  IO.eprintln s!"{label}the program with the checks of the safe profile could not be shown to be this program with checks \
    put in: a limit or a fault of safecc, not of the program"
  if let some (f, g) := Front.Sizes.charCount prog then
    IO.eprintln s!"{label}note: {sourceName f}: a count of character type is passed directly to {sourceName g}: write n + 0 for \
      the argument n"

/-- A number of the command line: decimal, or hexadecimal after `0x`. -/
def parseNat (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    let ds := (s.toList.drop 2)
    if ds.isEmpty then none
    else ds.foldlM (fun n c =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c ∧ c ≤ 'F' then some (16 * n + (c.toNat - 'A'.toNat + 10))
      else none) 0
  else s.toNat?

/-- A device of the command line (`--device BASE:SIZE[:WIDTH]`): its
region, and the width of the accesses it accepts, if it is particular. -/
structure Device where
  base : Nat
  size : Nat
  width : Option Nat := none

def parseDevice (s : String) : Option Device :=
  match s.splitOn ":" with
  | [b, n] => do some { base := ← parseNat b, size := ← parseNat n }
  | [b, n, w] => do
    let w ← parseNat w
    if w = 0 then none else some { base := ← parseNat b, size := ← parseNat n, width := some w }
  | _ => none

/-- The accesses the devices of the command line accept
(`C.Platform.accepts`): any inside a device without a width, and those of
its width at multiples of it inside one with a width. -/
def acceptsOf (ds : List Device) (addr size : Nat) : Bool :=
  ds.any fun d =>
    d.base ≤ addr && addr + size ≤ d.base + d.size &&
      match d.width with
      | none => true
      | some w => size == w && addr % w == 0

/-- An access to a device as `--trace` prints it. -/
def showEvent : C.Event → String
  | .vread a s v => s!"read {a} {s} {v}"
  | .vwrite a s v => s!"write {a} {s} {v}"

/-- What to add to the report of the undefined behaviour `u`, in a program with devices:
a pointer moves in the region of a device or to its end (`C.Mem.move`), and one that points neither to an object nor to
a device does not move (C17 6.5.6p8). -/
def ubNote (pf : C.Platform) : C.UB → String
  | .arithNoObject =>
    if pf.devices.isEmpty then "" else
      ": arithmetic on a pointer that was made from an integer has a meaning inside the region of a device (--device) \
and one past its end; an address computed as an integer is fine anywhere: *(volatile unsigned *)(BASE + 4 * i)"
  | _ => ""

/-- Run the program of the files in the interpreter of the C semantics
(`--run`): the exit status is the low 8 bits of `main`'s result (C17
§5.1.2.2.3), as a process that returns it has on Linux. Undefined
behaviour, and a run that does not finish, are reported with status 125.
With `lowered`, the program is the one the compiler takes for the target
(`Front.forTarget`, `--run-lowered`). With `checked`, the program runs in
the checked semantics (`Compiler.runChecked`, `--run --checked`): undefined
integer arithmetic ends it with status 134. With `safe`, the program is
elaborated for the safe profile and must be in it (`Front.Sizes.check`, `--run
--safe`). The program runs on the platform `pf` (`--device`, `--reads`),
and with `trace` its accesses to the devices are printed when it has
ended (`--trace`, C17 §5.1.2.3p6): `read` or `write`, the address, the
number of bytes and the value, in decimal. -/
def runFiles (t : Target) (files : List String) (lowered : Bool := false)
    (checked : Bool := false) (safe : Bool := false) (pf : C.Platform := {})
    (trace : Bool := false) : IO UInt32 := do
  let (prog, label) ← elabFiles t files safe (C.Interp.inDevice pf)
  let zeros := (prog.toOption.map (·.2)).getD []
  let prog := prog.map (·.1)
  match if lowered then prog >>= (Front.forTarget t ·) else prog with
  | .ok prog =>
    if safe then
      if let .error e := Front.Sizes.check t prog (C.Interp.inDevice pf) then
        notSafe t label prog e
        return 1
      if !(← related t files prog) then
        notRelated label prog
        return 1
      noteZeros label zeros
    match if checked then Compiler.runCheckedTrace t prog (steps := 4000000000) pf
        else C.runTrace t prog pf (fuel := 100000000) with
    | .ok (v, evs) =>
      if trace then
        for e in C.Interp.deviceEvents pf evs do IO.println (showEvent e)
      return (v % 256).toNat.toUInt32
    | .error (.ub u) =>
      let name := ((reprStr u).splitOn ".").getLastD ""
      IO.eprintln s!"{label}undefined behaviour: {name} (C17 {u.clause}){ubNote pf u}"; return 125
    | .error .outOfFuel => IO.eprintln s!"{label}the run did not finish"; return 125
    | .error .outOfMemory => IO.eprintln s!"{label}out of memory"; return 125
    | .error (.stuck msg) => IO.eprintln s!"{label}stuck: {msg}"; return 125
  | .error e => IO.eprintln s!"{label}{e}"; return 1

/-- Run the program of the file in the surface semantics
(`Front.Sem.runSource`, `--run-surface`). The exit status is the low 8 bits
of the value that `main` returns (C17 §5.1.2.2.3), as a host reports them. By
`Front.Sem.runSource_exit` the executable that `safecc FILE -o OUT` writes
exits with that value; the run has the addresses and the frames of that
executable, as the theorem does. A run without a value is reported with
status 125, as `--run` does, and says why; a program that safecc rejects, or
that is outside the fragment of the surface semantics, with status 1. The
fuel is a bound on how deep the evaluation nests, which no run that ends in a
useful time reaches. The program is compiled with the layout `ly`, whose devices (`--device`) it can access; they answer
`ly.input` (`--reads`). With `trace` its accesses to them are printed as `--run` does, when `main` has returned. -/
def runSurface (t : Target) (file : String) (ly : Compiler.Layout := {}) (trace : Bool := false) : IO UInt32 := do
  let fail (status : UInt32) (msg : String) : IO UInt32 := do
    IO.eprintln s!"safecc: {file}: {msg}"
    return status
  match ← Front.parseFile t readIfExists file (← readSource file) with
  | .error e => fail 1 e
  | .ok tu =>
    let fuel := 1000000000
    match Front.Sem.runSource t file tu ly fuel fuel fuel with
    | .ok (o, v, m) =>
      if trace then
        for e in C.Interp.deviceEvents o.pf m.events.reverse do IO.println (showEvent e)
      return (v.toInt % 256).toNat.toUInt32
    | .error (.reject e) => fail 1 e
    | .error .outside | .error .main => fail 1 "outside the fragment of the surface semantics"
    | .error .wide =>
      fail 1 "outside the fragment of the surface semantics on this target: the lowering is not proved for it"
    | .error .start | .error (.why (.err .room)) => fail 125 "out of memory"
    | .error (.why (.err (.ub u))) =>
      fail 125 s!"undefined behaviour: {((reprStr u).splitOn ".").getLastD ""} (C17 {u.clause}){ubNote { devices := ly.devices } u}"
    | .error (.why (.err .clobbered)) => fail 125 "an object of the implementation was overwritten"
    | .error (.why (.err .unseq)) => fail 125 "undefined behaviour: unsequenced (C17 6.5p2)"
    | .error (.why (.halt .fuel)) => fail 125 "out of fuel"
    | .error (.why (.halt .stuck)) => fail 125 "stuck: no rule of the surface semantics applies"

/-- Whether the objects of static storage duration (§6.2.4p3) can fit below the top of the layout `ly`, with the room for the
stack: asked before the compiler makes their memory, byte by byte, which takes a second for a few megabytes and does not end for a
program with gigabytes. The sum of the sizes leaves out what their alignment needs, so it is a lower bound: a program that this
rejects is one that the compiler rejects later, as start-up has no memory for it or the parts of the executable do not lie apart. -/
def objectsFit (t : Target) (ly : Compiler.Layout) (prog : C.Program) : Except String Unit :=
  let T := (Front.Guard.layouts t.dataModel prog).getD []
  let n := prog.globals.foldl (fun n g => n + ((C.sizeAlign t.dataModel T g.ty).map (·.1)).getD 0) 0
  if n + ly.stackRoom ≤ ly.top then .ok () else
  .error s!"the objects of static storage duration take {n} bytes, and there is room for {ly.top - ly.stackRoom} below the \
    address {ly.top} (--top)"

/-- Compile the core program for the target, without run-time checks or with them, if its objects can fit (`objectsFit`). -/
def compileCore (t : Target) (checked : Bool) (ly : Compiler.Layout) (prog : C.Program) : Except String Compiler.Compiled := do
  objectsFit t ly prog
  let q ← Front.forTarget t prog checked
  if checked then Compiler.compileChecked t q ly else Compiler.compile t q ly

/-- The bound on the memory of a program that is compiled to `o` with run-time checks (`Safe.memBound`), as
`Safe.compileBounded_wide` asks it: of the core program, on RV32 with as much less memory as the functions of the lowering may
need (`Front.Wide.userPlatform`). -/
def memBound (t : Target) (prog : C.Program) (o : Compiler.Compiled) : Except String (Nat × Nat) :=
  Safe.memBound t (Front.Wide.withAdded t prog true)
    (Front.Wide.userPlatform t prog (Compiler.Stk.stackPlatform o.pf o.top) true) o.top

/-- Say whether the program of the files is in the safe profile
(`Front.Sizes.check`, `--profile`), elaborated for the profile, for a platform
with the devices of `ly` (`--device`): status 0 if it is, 1 with the
reason if not. Then what the program with the checks has to do with the one
without them (`Front.Guard.relProgram`): that is what the theorem from the
source, `Safe.driver_compileSafe_src`, asks. Then whether it has a bound on
its memory that the layout `ly` has room for (`--top`). -/
def profileFiles (t : Target) (files : List String) (ly : Compiler.Layout := {}) :
    IO UInt32 := do
  let dev := C.Interp.inDevice (ly.platform fun _ => 0)
  let (checked, label) ← elabFiles t files true (dev := dev)
  let zeros := (checked.toOption.map (·.2)).getD []
  let checked := checked.map (·.1)
  match checked with
  | .ok prog =>
    match Front.Sizes.check t prog dev with
    | .ok () =>
      let sure ← related t files prog false
      if !sure && !(← related t files prog) then
        notRelated label prog
        return 1
      IO.println s!"{label}in the safe profile"
      noteZeros label zeros (IO.println ·)
      if sure then IO.println s!"{label}checks: each fires only in a run whose main would not return without them"
      else IO.println s!"{label}checks: one may fire in a run whose main would return without them"
      match compileCore t true ly prog with
      | .ok o =>
        match memBound t prog o with
        | .ok n =>
          IO.println s!"{label}bounded: at most {n.1} bytes of automatic objects and {n.2} bytes of frames"
        | .error e => IO.println s!"{label}not bounded: {e}"
      | .error e => IO.println s!"{label}not bounded: {e}"
      return 0
    | .error e => notSafe t label prog e; return 1
  | .error e => IO.eprintln s!"{label}{e}"; return 1

/-- Compile the files to an ELF executable (`Compiler.compile`, which
`Compiler.compile_correct` is about), from the core program as the
compiler takes it for the target (`Front.forTarget`). With `checked`, the
compiler is `Compiler.compileChecked`, which `Compiler.compileChecked_correct`
is about. With `safe`, the program is elaborated for the safe profile and
must also be in it (`Front.Sizes.check`), which `Safe.compileSafe_wide` is
about. With `bounded`, it must also have a bound on its memory that the
layout has room for (`memBound`), which `Safe.compileBounded_wide`
is about. The executable is laid out as `ly` says, for a platform with the
devices of `ly` (`--top`, `--device`); the check of the profile allows
accesses to those devices (`inDevice`), which are the devices of the
executable's platform (`Safe.compileChecked_inDevice`). -/
def compileFiles (t : Target) (files : List String) (out : String) (checked : Bool := false)
    (safe : Bool := false) (bounded : Bool := false) (ly : Compiler.Layout := {}) : IO UInt32 := do
  let dev := C.Interp.inDevice (ly.platform fun _ => 0)
  let (prog, label) ← elabFiles t files safe dev
  let zeros := (prog.toOption.map (·.2)).getD []
  match prog.map (·.1) with
  | .ok prog =>
    if safe then
      if let .error e := Front.Sizes.check t prog dev then
        notSafe t label prog e
        return 1
      if !(← related t files prog) then
        notRelated label prog
        return 1
    match compileCore t checked ly prog with
    | .ok o =>
      if bounded then
        if let .error e := memBound t prog o then
          IO.eprintln s!"{label}not bounded: {e}"
          return 1
      noteZeros label zeros
      IO.FS.writeBinFile out (ByteArray.mk o.file.toArray)
      let rx : IO.AccessRight := { read := true, execution := true }
      IO.setAccessRights out { user := { rx with write := true }, group := rx, other := rx }
      return 0
    | .error e => IO.eprintln s!"{label}{e}"; return 1
  | .error e => IO.eprintln s!"{label}{e}"; return 1

/-- The files, the output and the target that the arguments name. -/
structure Opts where
  files : List String := []
  out : Option String := none
  target : String := "rv64"
  checked : Bool := false
  safe : Bool := false
  bounded : Bool := false
  devices : List Device := []
  top : Option Nat := none
  reads : Int := 0
  trace : Bool := false

/-- The platform of the options, for a run. -/
def Opts.platform (o : Opts) : C.Platform :=
  { devices := o.devices.map fun d => (d.base, d.size), accepts := acceptsOf o.devices,
    input := fun _ _ _ => o.reads }

/-- The layout of the options, for a compilation. -/
def Opts.layout (o : Opts) : Compiler.Layout :=
  { top := o.top.getD ({} : Compiler.Layout).top,
    devices := o.devices.map fun d => (d.base, d.size), accepts := acceptsOf o.devices }

/-- Read the arguments of a run or a compilation: files, `-o OUT`,
`--target NAME`, `--checked`, `--safe`, `--bounded`, `--device D`,
`--top ADDR`, `--reads N` and `--trace` in any order. `--safe` asks for
the run-time checks too, and `--bounded` for the safe profile too. -/
def parseOpts : List String → Opts → Option Opts
  | [], o => some o
  | "-o" :: out :: rest, o =>
    if o.out.isSome then none else parseOpts rest { o with out := some out }
  | "--target" :: n :: rest, o => parseOpts rest { o with target := n }
  | "--checked" :: rest, o => parseOpts rest { o with checked := true }
  | "--safe" :: rest, o => parseOpts rest { o with checked := true, safe := true }
  | "--bounded" :: rest, o =>
    parseOpts rest { o with checked := true, safe := true, bounded := true }
  | "--device" :: d :: rest, o =>
    match parseDevice d with
    | some d => parseOpts rest { o with devices := o.devices ++ [d] }
    | none => none
  | "--top" :: a :: rest, o =>
    match parseNat a with
    -- the objects lie at multiples of 16 below it in any case (`Placement.sp`);
    -- the buffers of the compiler start there (`Agg`)
    | some a => if o.top.isSome then none else parseOpts rest { o with top := some (a / 16 * 16) }
    | none => none
  | "--reads" :: v :: rest, o =>
    match parseNat v with
    | some v => parseOpts rest { o with reads := v }
    | none => none
  | "--trace" :: rest, o => parseOpts rest { o with trace := true }
  | a :: rest, o =>
    if a.startsWith "-" then none else parseOpts rest { o with files := o.files ++ [a] }

/-- Run `f` for the target named `n`. -/
def withTarget (n : String) (f : Target → IO UInt32) : IO UInt32 :=
  match Target.byName? n with
  | some t => f t
  | none => do IO.eprintln s!"safecc: unknown target '{n}'"; return 1

def command (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println s!"safecc {version}"
    return 0
  | ["--target-info", n] =>
    match Target.byName? n with
    | some t => printTargetInfo t; return 0
    | none => IO.eprintln s!"safecc: unknown target '{n}'"; return 1
  | ["--lex", file] =>
    let src ← readSource file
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
  | "--run" :: rest =>
    match parseOpts rest {} with
    | some o =>
      match o with
      | { files := f :: fs, out := none, target := n, checked := c, safe := sf, bounded := false,
          top := none, trace := tr, .. } =>
        withTarget n (runFiles · (f :: fs) false c sf o.platform tr)
      | _ => IO.eprintln usage; return 2
    | _ => IO.eprintln usage; return 2
  | "--run-surface" :: rest =>
    match parseOpts rest {} with
    | some o =>
      match o with
      | { files := [f], out := none, target := n, checked := false, safe := false, bounded := false, trace := tr, .. } =>
        withTarget n (runSurface · f { o.layout with input := fun _ _ _ => o.reads } tr)
      | _ => IO.eprintln usage; return 2
    | _ => IO.eprintln usage; return 2
  | "--profile" :: rest =>
    match parseOpts rest {} with
    | some o =>
      match o with
      | { files := f :: fs, out := none, target := n, checked := false, safe := false,
          bounded := false, reads := 0, trace := false, .. } =>
        withTarget n (profileFiles · (f :: fs) o.layout)
      | _ => IO.eprintln usage; return 2
    | _ => IO.eprintln usage; return 2
  | "--run-lowered" :: rest =>
    match parseOpts rest {} with
    | some { files := f :: fs, out := none, target := n, checked := false, safe := false,
             bounded := false, devices := [], top := none, reads := 0, trace := false } =>
      withTarget n (runFiles · (f :: fs) true)
    | _ => IO.eprintln usage; return 2
  | rest =>
    match parseOpts rest {} with
    | some o =>
      match o with
      | { files := f :: fs, out := some out, target := n, checked := c, safe := sf, bounded := b,
          reads := 0, trace := false, .. } =>
        withTarget n (compileFiles · (f :: fs) out c sf b o.layout)
      | _ => IO.eprintln usage; return 2
    | _ => IO.eprintln usage; return 2

/-- The command, and a file that cannot be read as a message. -/
def main (args : List String) : IO UInt32 := do
  try command args
  catch e => IO.eprintln s!"safecc: {e}"; return 1
