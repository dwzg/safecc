-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Compiler.Pipeline
import safecc_tests.Volatile

/-!
# RISC-V code: devices

The UART program of `safecc_tests/Volatile.lean`, compiled by passes 1 to
10, runs on the RISC-V model with the same device trace as in the C
semantics (`Interp.deviceEvents`: every access there reaches the device,
and the values are bytes). The status register is read until the device
is ready, then "Hi" is sent; the exit status is the number of polls.
-/

namespace EmitTests

open safecc safecc.C VolatileTests

def top : Nat := 2 ^ 26
def frameRoom : Nat := 2 ^ 16

/-- Compile `prog` for `t` and run its code with the frame budget of pass 9
on platform `pf`. -/
def runCode (t : Target) (prog : Program) (pf : Platform) : Except String (Int × List Event) := do
  let ga ← Compiler.Pipeline.toAgg t prog
  let fp ← Compiler.Frame.trProg t ga
  let pf := { pf with frame := Compiler.Frame.sizes t ga, frameRoom := frameRoom }
  let fb := Compiler.Frame.roundUp 16 (top + Compiler.Frame.bufEnd ga)
  Compiler.Emit.runProgram t fp top (Compiler.Frame.bufEnd fp) fb
    (Compiler.Frame.roundUp 16 (fb + 2 * frameRoom)) 1000000 pf

#guard match runCode Target.rv64 hello uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

#guard match runCode Target.rv32 hello uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

end EmitTests
