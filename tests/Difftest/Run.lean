-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Difftest.Programs

/-!
# Run-time differential test driver

`lake exe difftest-run DIR` runs every corpus program in the reference
interpreter (RV64 data model). It checks the result against the expected
outcome, against the abstract machine and against the flattened program
(compiler pass 1) on the flat machine and its control-flow graph (pass 2),
and, for programs without undefined behaviour, with variables kept in
temporaries (pass 3). It writes each program as `DIR/<name>.c`, and writes
`DIR/expectations.txt` with lines of the form:

* `<name> exit <status mod 256>`;
* `<name> ub <reason> <sanitizer: yes|no>`.

It also writes the RISC-V code of pass 10 as `DIR/<name>.rv64.s` and
`DIR/<name>.rv32.s`, which `scripts/difftest-run.sh` assembles, and the
bytes `Rv.Instr.encode` gives the same instructions, one hexadecimal byte a
line, as `DIR/<name>.rv64.hex` and `DIR/<name>.rv32.hex`, which it compares
with the assembler's, and the ELF executables (`Compiler.Emit.elfFile`) as
`DIR/<name>.rv64.elf` and `DIR/<name>.rv32.elf`, which it runs under
`qemu-riscv64` and `qemu-riscv32` where they are installed.

`scripts/difftest-run.sh` then compiles and runs the C files.

`lake exe difftest-run --objects FILE...` elaborates C files and fails if a program has an object with static storage
duration that is the implementation's: one that keeps a value while an assignment is done would not do for a
function that is interrupted (C17 5.2.3, docs/planning/16-implementation-objects.md). Such are not the object that `argv`
points to, which nothing writes, and those for the literals of the program.
-/

open safecc safecc.C Difftest

/-- The top of the stack for pass 8: below every device, on RV32 too. -/
def stackTop : Nat := 2 ^ 31

/-- The platform of the runs on the stack oracle before frames have a place:
the functions lie 32 MiB above the objects (`Platform.code`). -/
def stackPf : Platform := { code := stackTop + 2 ^ 25 }

/-- The frame budget for pass 9: room for deep recursion. -/
def frameRoom : Nat := 2 ^ 24

/-- Run the program of pass 9 (`Compiler.Frame`) from `fp`, translated from
`gp`, both with its frame sizes charged; the frames start above the
buffers of struct values. Also runs `gp` on that platform. -/
def runFrames (t : Target) (gp fp : Compiler.Stk.Program) :
    Except Stop Int × Except Stop Int :=
  let fb := Compiler.Frame.roundUp 16 (stackTop + Compiler.Frame.bufEnd gp)
  let cb := Compiler.Frame.roundUp 4096 (fb + 2 * frameRoom)
  let pf : Platform := { frame := Compiler.Frame.sizes t gp, frameRoom := frameRoom, code := cb }
  (Compiler.Stk.runProgram t gp stackTop (pf := pf) (strict := true),
    Compiler.Stk.runProgram t fp stackTop (pf := pf) (strict := true) (frames := some fb))

/-- Two hexadecimal digits. -/
def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  String.ofList (if d.length < 2 then '0' :: d else d)

/-- The bytes of the instructions of `listing`, in its order. -/
def hexOf (c : Compiler.Emit.Linked) : String :=
  String.join ((c.text ++ c.tramps.map (·.2)).flatMap fun i =>
    i.bytes.map fun b => hexByte b ++ "\n")

/-- The room below the stack pointer's page for automatic objects whose
address is taken, in the executable. -/
def stackRoom : Nat := 2 ^ 24

/-- Run the RISC-V code of pass 10 (`Compiler.Emit`) for `fp`, the output of
pass 9 for `gp`, on the platform of `runFrames`, with the code on the first
page above the frames and the return addresses, on the machine that fetches
and decodes the code from memory. Compare with `rf`, the run of `fp` on the
stack-pointer machine: the result, and whether they agree (a failing `rf`
puts no obligation on the code). Also gives the listing, the encoded bytes
and the ELF executable (`Compiler.Emit.elfFile`), or why there is none. -/
def runEmit (t : Target) (gp fp : Compiler.Stk.Program) (rf : Except Stop Int) :
    String × Bool × String × String × Except String ByteArray :=
  let fb := Compiler.Frame.roundUp 16 (stackTop + Compiler.Frame.bufEnd gp)
  let cb := Compiler.Frame.roundUp 4096 (fb + 2 * frameRoom)
  let pf : Platform := { frame := Compiler.Frame.sizes t gp, frameRoom := frameRoom, code := cb }
  let be := Compiler.Frame.bufEnd fp
  let (listing, hex, elf) := match Compiler.Emit.linkProgram t fp stackTop be cb pf with
    | .ok (_, m, _, c) =>
      -- the executable: the platform's memory from `lo`, with the start-up
      -- code, which ends where `main` returns to, in the page below it
      let lo := Placement.sp stackTop m.slots / 4096 * 4096 - stackRoom
      let elf := match Compiler.Emit.linkProgram t fp stackTop be cb
          { pf with floor := lo, halt := lo - 2048 } (lo - 2048) with
        | .ok (_, m, mainPtr, c) =>
          (Compiler.Emit.elfFile t m c stackTop fb mainPtr.addr lo).map
            fun f => ByteArray.mk f.toArray
        | .error e => .error e
      (c.listing, hexOf c, elf)
    | .error e => ("", "", .error e)
  match Compiler.Emit.runProgram t fp stackTop be fb cb 100000000 pf, rf with
  | .ok (v, _), .ok w => (s!"exit {v}", v == w, listing, hex, elf)
  | .ok (v, _), .error _ => (s!"exit {v}", true, listing, hex, elf)
  | .error e, .ok _ => (e, false, listing, hex, elf)
  | .error e, .error _ => (e, true, listing, hex, elf)

/-- Write the ELF executable of a program, or report why there is none. -/
def writeElf (path : String) (name : String) (elf : Except String ByteArray) : IO Bool := do
  match elf with
  | .ok b => IO.FS.writeBinFile path b; return true
  | .error e => IO.println s!"elf     FAIL {name}: {e}"; return false

def describe : Except Stop Int → String
  | .ok v => s!"exit {v}"
  | .error (.ub u) => s!"UB {repr u} (C17 {u.clause})"
  | .error .outOfFuel => "out of fuel"
  | .error .outOfMemory => "out of memory"
  | .error (.stuck msg) => s!"stuck: {msg}"

/-- The objects with static storage duration of the program that are the implementation's, but for `.argv`: one of
the program has its identifier in front (`Elab.statName`), a string literal a name with `.lit`, `.static` or
`.str`, and a compound literal outside of functions one with `.compound`. -/
def ownObjects (p : Program) : List String :=
  (p.globals.map (·.name)).filter fun x =>
    (x.startsWith "." || x.startsWith "__safecc_") &&
      !(x == ".argv" || x.startsWith ".lit" || x.startsWith ".static." || x.startsWith ".compound." || x.startsWith ".str.")

/-- `difftest-run --objects`. -/
def checkObjects (files : List String) : IO UInt32 := do
  let read (p : String) : IO (Option String) := do
    if ← System.FilePath.pathExists p then return some (← IO.FS.readFile p) else return none
  let mut n := 0
  for f in files do
    let src ← IO.FS.readFile f
    for t in Target.all do
      for guard in [false, true] do
        match ← Front.elabFiles t read [(f, src)] guard with
        -- not all are for the safe profile, or for this target
        | .error _ => pure ()
        | .ok p =>
          n := n + 1
          unless (ownObjects p).isEmpty do
            IO.println s!"objects FAIL {f}: static objects of the implementation: {ownObjects p}"
            return 1
  if n < 2 * files.length then
    IO.println s!"objects FAIL only {n} programs of {files.length} files"
    return 1
  IO.println s!"objects ok   {files.length} files: no static object of the implementation but .argv"
  return 0

def main (args : List String) : IO UInt32 := do
  if let "--objects" :: files := args then return ← checkObjects files
  let some dir := args.head? | IO.eprintln "usage: difftest-run DIR"; return 2
  IO.FS.createDirAll dir
  let mut failures := 0
  let mut lines : Array String := #[]
  for t in Difftest.all do
    let r := runProgram Target.rv64 t.prog
    let ok := match t.expect, r with
      | .exit c, .ok v => c == v
      | .ub u _, .error (.ub u') => u == u'
      | _, _ => false
    let exp := match t.expect with
      | .exit c => s!"exit {c}"
      | .ub u _ => s!"UB {repr u}"
    if ok then
      IO.println s!"interp  ok   {t.name}: {describe r}"
    else
      IO.println s!"interp  FAIL {t.name}: got {describe r}, expected {exp}"
      failures := failures + 1
    -- the abstract machine must agree with the interpreter
    let rm := Machine.runProgram Target.rv64 t.prog
    if describe rm == describe r then
      IO.println s!"machine ok   {t.name}: {describe rm}"
    else
      IO.println s!"machine FAIL {t.name}: got {describe rm}, interpreter {describe r}"
      failures := failures + 1
    -- so must the flattened program (compiler pass 1)
    let rf := Compiler.Flat.runProgram Target.rv64 (Compiler.Flatten.trProg t.prog)
    if describe rf == describe r then
      IO.println s!"flat    ok   {t.name}: {describe rf}"
    else
      IO.println s!"flat    FAIL {t.name}: got {describe rf}, interpreter {describe r}"
      failures := failures + 1
    -- and the control-flow graph (pass 2)
    let rg := Compiler.Cfg.runProgram Target.rv64
      (Compiler.CfgGen.trProg (Compiler.Flatten.trProg t.prog))
    if describe rg == describe r then
      IO.println s!"cfg     ok   {t.name}: {describe rg}"
    else
      IO.println s!"cfg     FAIL {t.name}: got {describe rg}, interpreter {describe r}"
      failures := failures + 1
    -- and the program with variables kept in temporaries (pass 3), on the
    -- flat machine and as a graph. Pass 3 is only correct for programs
    -- without undefined behaviour: reading an uninitialised variable kept
    -- in a temporary is not detected.
    let fr := Compiler.Registerise.trProg (Compiler.Flatten.trProg t.prog)
    let nreg := Compiler.Registerise.countProg (Compiler.Flatten.trProg t.prog)
    let rr := Compiler.Flat.runProgram Target.rv64 fr
    let rrg := Compiler.Cfg.runProgram Target.rv64 (Compiler.CfgGen.trProg fr)
    let safe := match t.expect with
      | .exit _ => true
      | .ub .. => false
    if !safe then
      IO.println s!"reg     skip {t.name}: undefined behaviour"
    else if describe rr == describe r && describe rrg == describe r then
      IO.println s!"reg     ok   {t.name}: {describe rr} ({nreg} in temporaries)"
    else
      IO.println s!"reg     FAIL {t.name}: got {describe rr} / {describe rrg}, interpreter {describe r}"
      failures := failures + 1
    -- and the program after instruction selection (pass 4), on RV64 and,
    -- where it needs no 64-bit integers in registers, on RV32 (against the
    -- interpreter on RV32)
    let gr := Compiler.CfgGen.trProg fr
    if safe then
      let rs := Compiler.Sel.runProgram Target.rv64 (Compiler.Select.trProg Target.rv64 gr)
      if describe rs == describe r then
        IO.println s!"sel     ok   {t.name}: {describe rs}"
      else
        IO.println s!"sel     FAIL {t.name}: got {describe rs}, interpreter {describe r}"
        failures := failures + 1
      -- and after register allocation (pass 5), checked by its validator
      let sp := Compiler.Select.trProg Target.rv64 gr
      let nslots := sp.funs.foldl (fun n f => n + Compiler.Allocate.spills f.body) 0
      match Compiler.Allocate.trProg sp with
      | .ok lp =>
        let rl := Compiler.Loc.runProgram Target.rv64 lp
        if describe rl == describe r then
          IO.println s!"loc     ok   {t.name}: {describe rl} ({nslots} in stack slots)"
        else
          IO.println s!"loc     FAIL {t.name}: got {describe rl}, interpreter {describe r}"
          failures := failures + 1
        -- and with the calling convention (pass 6)
        match Compiler.CallConv.trProg lp with
        | .ok ap =>
          let ra := Compiler.Abi.runProgram Target.rv64 ap
          if describe ra == describe r then
            IO.println s!"abi     ok   {t.name}: {describe ra}"
          else
            IO.println s!"abi     FAIL {t.name}: got {describe ra}, interpreter {describe r}"
            failures := failures + 1
          -- and on flat memory (pass 7)
          let rw := Compiler.Raw.runProgram Target.rv64 ap
          if describe rw == describe r then
            IO.println s!"raw     ok   {t.name}: {describe rw}"
          else
            IO.println s!"raw     FAIL {t.name}: got {describe rw}, interpreter {describe r}"
            failures := failures + 1
          -- and with objects on a stack (pass 8), against the interpreter
          -- with the stack allocation oracle
          match Compiler.Stack.trProg Target.rv64 ap with
          | .ok kp =>
            let rsi := runProgram Target.rv64 t.prog (pf := Compiler.Stk.stackPlatform stackPf stackTop)
            let rk := Compiler.Stk.runProgram Target.rv64 kp stackTop (pf := stackPf)
            if describe rk == describe rsi && describe rsi == describe r then
              IO.println s!"stack   ok   {t.name}: {describe rk}"
              -- and with struct values out of registers
              match Compiler.Agg.trProg Target.rv64 kp with
              | .ok gp =>
                let rg := Compiler.Stk.runProgram Target.rv64 gp stackTop (pf := stackPf) (strict := true)
                if describe rg == describe rk then
                  IO.println s!"agg     ok   {t.name}: {describe rg}"
                else
                  IO.println s!"agg     FAIL {t.name}: got {describe rg}, stack {describe rk}"
                  failures := failures + 1
                -- and with stack slots in frames (pass 9)
                match Compiler.Frame.trProg Target.rv64 gp with
                | .ok fp =>
                  let (rgf, rf) := runFrames Target.rv64 gp fp
                  if describe rf == describe rgf && describe rgf == describe rg then
                    IO.println s!"frame   ok   {t.name}: {describe rf}"
                    let (re, ok, asm, hex, elf) := runEmit Target.rv64 gp fp rf
                    IO.FS.writeFile s!"{dir}/{t.name}.rv64.s" asm
                    IO.FS.writeFile s!"{dir}/{t.name}.rv64.hex" hex
                    unless ← writeElf s!"{dir}/{t.name}.rv64.elf" t.name elf do
                      failures := failures + 1
                    if ok then IO.println s!"emit    ok   {t.name}: {re}"
                    else
                      IO.println s!"emit    FAIL {t.name}: got {re}, frame {describe rf}"
                      failures := failures + 1
                  else
                    IO.println s!"frame   FAIL {t.name}: got {describe rf}, agg {describe rgf} \
                      (without a budget {describe rg})"
                    failures := failures + 1
                | .error e =>
                  IO.println s!"frame   FAIL {t.name}: {e}"
                  failures := failures + 1
              | .error e =>
                IO.println s!"agg     FAIL {t.name}: {e}"
                failures := failures + 1
            else
              IO.println s!"stack   FAIL {t.name}: got {describe rk}, interpreter {describe rsi} \
                (with the default oracle {describe r})"
              failures := failures + 1
          | .error e =>
            IO.println s!"stack   FAIL {t.name}: {e}"
            failures := failures + 1
        | .error e =>
          IO.println s!"abi     FAIL {t.name}: {e}"
          failures := failures + 1
      | .error e =>
        IO.println s!"loc     FAIL {t.name}: {e}"
        failures := failures + 1
      let r32 := runProgram Target.rv32 t.prog
      let defined32 := match r32 with
        | .ok _ => true
        | .error _ => false
      if !defined32 then
        IO.println s!"sel32   skip {t.name}: {describe r32} on RV32"
      else if Compiler.Select.supported Target.rv32 gr then
        let rs32 := Compiler.Sel.runProgram Target.rv32 (Compiler.Select.trProg Target.rv32 gr)
        if describe rs32 == describe r32 then
          IO.println s!"sel32   ok   {t.name}: {describe rs32}"
        else
          IO.println s!"sel32   FAIL {t.name}: got {describe rs32}, interpreter {describe r32}"
          failures := failures + 1
        match Compiler.Allocate.trProg (Compiler.Select.trProg Target.rv32 gr) with
        | .ok lp =>
          let rl32 := Compiler.Loc.runProgram Target.rv32 lp
          if describe rl32 == describe r32 then
            IO.println s!"loc32   ok   {t.name}: {describe rl32}"
          else
            IO.println s!"loc32   FAIL {t.name}: got {describe rl32}, interpreter {describe r32}"
            failures := failures + 1
          match Compiler.CallConv.trProg lp with
          | .ok ap =>
            let ra32 := Compiler.Abi.runProgram Target.rv32 ap
            if describe ra32 == describe r32 then
              IO.println s!"abi32   ok   {t.name}: {describe ra32}"
            else
              IO.println s!"abi32   FAIL {t.name}: got {describe ra32}, interpreter {describe r32}"
              failures := failures + 1
            let rw32 := Compiler.Raw.runProgram Target.rv32 ap
            if describe rw32 == describe r32 then
              IO.println s!"raw32   ok   {t.name}: {describe rw32}"
            else
              IO.println s!"raw32   FAIL {t.name}: got {describe rw32}, interpreter {describe r32}"
              failures := failures + 1
            match Compiler.Stack.trProg Target.rv32 ap with
            | .ok kp =>
              let rsi32 := runProgram Target.rv32 t.prog
                (pf := Compiler.Stk.stackPlatform stackPf stackTop)
              let rk32 := Compiler.Stk.runProgram Target.rv32 kp stackTop (pf := stackPf)
              if describe rk32 == describe rsi32 && describe rsi32 == describe r32 then
                IO.println s!"stack32 ok   {t.name}: {describe rk32}"
                match Compiler.Agg.trProg Target.rv32 kp with
                | .ok gp =>
                  let rg32 := Compiler.Stk.runProgram Target.rv32 gp stackTop (pf := stackPf) (strict := true)
                  if describe rg32 == describe rk32 then
                    IO.println s!"agg32   ok   {t.name}: {describe rg32}"
                  else
                    IO.println s!"agg32   FAIL {t.name}: got {describe rg32}, stack {describe rk32}"
                    failures := failures + 1
                  match Compiler.Frame.trProg Target.rv32 gp with
                  | .ok fp =>
                    let (rgf, rf) := runFrames Target.rv32 gp fp
                    if describe rf == describe rgf && describe rgf == describe rg32 then
                      IO.println s!"frame32 ok   {t.name}: {describe rf}"
                      let (re, ok, asm, hex, elf) := runEmit Target.rv32 gp fp rf
                      IO.FS.writeFile s!"{dir}/{t.name}.rv32.s" asm
                      IO.FS.writeFile s!"{dir}/{t.name}.rv32.hex" hex
                      unless ← writeElf s!"{dir}/{t.name}.rv32.elf" t.name elf do
                        failures := failures + 1
                      if ok then IO.println s!"emit32  ok   {t.name}: {re}"
                      else
                        IO.println s!"emit32  FAIL {t.name}: got {re}, frame {describe rf}"
                        failures := failures + 1
                    else
                      IO.println s!"frame32 FAIL {t.name}: got {describe rf}, \
                        agg {describe rgf} (without a budget {describe rg32})"
                      failures := failures + 1
                  | .error e =>
                    IO.println s!"frame32 FAIL {t.name}: {e}"
                    failures := failures + 1
                | .error e =>
                  IO.println s!"agg32   FAIL {t.name}: {e}"
                  failures := failures + 1
              else
                IO.println s!"stack32 FAIL {t.name}: got {describe rk32}, \
                  interpreter {describe rsi32} (with the default oracle {describe r32})"
                failures := failures + 1
            | .error e =>
              IO.println s!"stack32 FAIL {t.name}: {e}"
              failures := failures + 1
          | .error e =>
            IO.println s!"abi32   FAIL {t.name}: {e}"
            failures := failures + 1
        | .error e =>
          IO.println s!"loc32   FAIL {t.name}: {e}"
          failures := failures + 1
      else
        IO.println s!"sel32   skip {t.name}: 64-bit integers"
    else
      IO.println s!"sel     skip {t.name}: undefined behaviour"
    IO.FS.writeFile s!"{dir}/{t.name}.c" (Print.program DataModel.lp64 t.prog)
    lines := lines.push <| match t.expect with
      | .exit c => s!"{t.name} exit {c % 256}"
      | .ub u san => s!"{t.name} ub {repr u} {if san then "yes" else "no"}"
  IO.FS.writeFile s!"{dir}/expectations.txt" ("\n".intercalate lines.toList ++ "\n")
  return if failures == 0 then 0 else 1
