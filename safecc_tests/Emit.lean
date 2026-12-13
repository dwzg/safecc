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

/-- The byte a `_Bool` store of 7 writes at an offset that does not fit in
12 bits: the converted value, 1 (§6.3.1.2), and not a byte of the address. -/
def boolFarStore (t : Target) : Option UInt8 :=
  let cfg : Rv.Config :=
    { xlen := t.xlen, code := fun _ => none, platform := { uart with devices := [] }, halt := 0 }
  let E : Compiler.Emit.Env := ⟨t.dataModel, fun _ => 0, fun _ => 0, 0, 0⟩
  let s0 : Rv.State :=
    ⟨0, fun r => if r.val = 5 then 8192 else if r.val = 6 then 7 else 0, fun _ => 0, []⟩
  match (Compiler.Emit.trOp t.xlen E (.store (.int .bool) 5 4096 6)).foldlM (Rv.exec cfg) s0 with
  | .ok s => some (s.mem (8192 + 4096))
  | .error _ => none

#guard boolFarStore Target.rv64 == some 1
#guard boolFarStore Target.rv32 == some 1

/-! ## Memory that does not start at address 0

A platform whose memory is `[ramLo, ramHi)`, as the main memory of the Sail
model's default platform: the floor of the platform's memory puts every
object there (`Platform.floor`), the layout the rest, and the machine has
no memory elsewhere (`Rv.Config.vacant`). -/

def ramLo : Nat := 2 ^ 31
def ramHi : Nat := 2 ^ 32

/-- Compile `prog` for `t` and run its code with the stack below `top`, on
a platform with floor `floor`, the devices and input of `pf`, and a
machine without memory at the addresses `vacant`. -/
def runAt (t : Target) (prog : Program) (top floor : Nat) (vacant : Nat → Bool)
    (pf : Platform := {}) : Except String (Int × List Event) := do
  let ga ← Compiler.Pipeline.toAgg t prog
  let fp ← Compiler.Frame.trProg t ga
  let pf : Platform :=
    { pf with frame := Compiler.Frame.sizes t ga, frameRoom := frameRoom, floor := floor }
  let fb := Compiler.Frame.roundUp 16 (top + Compiler.Frame.bufEnd ga)
  Compiler.Emit.runProgram t fp top (Compiler.Frame.bufEnd fp) fb
    (Compiler.Frame.roundUp 16 (fb + 2 * frameRoom)) 1000000 pf vacant

def outside (lo hi : Nat) : Nat → Bool := fun a => decide (a < lo) || decide (hi ≤ a)

-- In its memory, the program runs as before.
#guard match runAt Target.rv64 Difftest.gcd.prog (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) with
  | .ok (v, _) => v == 21
  | .error _ => false

#guard match runAt Target.rv64 Difftest.primes.prog (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) with
  | .ok (v, _) => v == 155
  | .error _ => false

-- A stack that starts below the platform's memory is rejected at link time.
#guard match runAt Target.rv64 Difftest.gcd.prog (2 ^ 26) ramLo (outside ramLo ramHi) with
  | .ok _ => false
  | .error _ => true

-- Without the floor nothing keeps the program in the machine's memory: it
-- faults at its first access to a vacant address.
#guard match runAt Target.rv64 Difftest.gcd.prog (2 ^ 26) 0 (outside ramLo ramHi) with
  | .ok _ => false
  | .error _ => true

-- The UART below the memory, as on many boards: the compiled program runs
-- in `[ramLo, ramHi)` and reaches the device with the same trace.
#guard match runAt Target.rv64 hello (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

#guard match runAt Target.rv32 hello (ramLo + 2 ^ 26) ramLo (outside ramLo ramHi) uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

/-! ## From the start-up code

The machine starts at the start-up code (`Emit.startOf`), in the page
below the platform's memory, with registers that hold anything, as after a
reset. It has no data memory there (`Rv.Config.vacant`). It runs to the
address after the start-up code with the results of the runs above. -/

/-- `runAt` from the start-up code, which ends in the page below `floor`,
with the registers `regs`. -/
def runStartAt (t : Target) (prog : Program) (top floor : Nat) (regs : Rv.Reg → Nat)
    (pf : Platform := {}) : Except String (Int × List Event) := do
  let ga ← Compiler.Pipeline.toAgg t prog
  let fp ← Compiler.Frame.trProg t ga
  let pf : Platform :=
    { pf with frame := Compiler.Frame.sizes t ga, frameRoom := frameRoom, floor := floor,
              halt := floor - 2048 }
  let fb := Compiler.Frame.roundUp 16 (top + Compiler.Frame.bufEnd ga)
  Compiler.Emit.runStart t fp top (Compiler.Frame.bufEnd fp) fb
    (Compiler.Frame.roundUp 16 (fb + 2 * frameRoom)) 1000000 pf (floor - 2048)
    (outside floor ramHi) regs

/-- Registers as a reset may leave them. -/
def garbage : Rv.Reg → Nat := fun r => 0xdeadbeef + 4099 * r.val

#guard match runStartAt Target.rv64 Difftest.gcd.prog (ramLo + 2 ^ 26) (ramLo + 4096) garbage with
  | .ok (v, _) => v == 21
  | .error _ => false

#guard match runStartAt Target.rv64 Difftest.primes.prog (ramLo + 2 ^ 26) (ramLo + 4096) garbage with
  | .ok (v, _) => v == 155
  | .error _ => false

#guard match runStartAt Target.rv32 Difftest.gcd.prog (ramLo + 2 ^ 26) (ramLo + 4096) garbage with
  | .ok (v, _) => v == 21
  | .error _ => false

#guard match runStartAt Target.rv64 hello (ramLo + 2 ^ 26) (ramLo + 4096) garbage uart with
  | .ok (v, tr) => v == 3 && tr == expectedTrace
  | .error _ => false

-- `main`'s return address must lie below the platform's memory.
#guard match Compiler.Pipeline.toAgg Target.rv64 Difftest.gcd.prog >>=
    Compiler.Frame.trProg Target.rv64 with
  | .ok fp => match Compiler.Emit.linkProgram Target.rv64 fp top 0 (2 ^ 27) { halt := 8192 } 8192 with
    | .ok _ => false
    | .error _ => true
  | .error _ => false

end EmitTests
