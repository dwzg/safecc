-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Exec
import safecc.Rv.Timed
import safecc.Rv.Exit
import safecc.Rv.Strict

/-!
# The RISC-V machine model

Small programs on the model of `safecc.Rv`, against values from the RISC-V
Unprivileged ISA: the table of results of division by zero and of signed
overflow, sign extension of loads and of `lui`, shifts, `x0`, the link of
`jalr`, little-endian memory, and device accesses.
-/

namespace RvTests

open safecc safecc.C safecc.Rv

/-! ## Operations -/

#guard ROp.eval 64 .div 7 0 = 2 ^ 64 - 1
#guard ROp.eval 64 .divu 7 0 = 2 ^ 64 - 1
#guard ROp.eval 64 .rem 7 0 = 7
#guard ROp.eval 64 .remu 7 0 = 7
-- signed overflow: the most negative number divided by -1
#guard ROp.eval 64 .div (2 ^ 63) (2 ^ 64 - 1) = 2 ^ 63
#guard ROp.eval 64 .rem (2 ^ 63) (2 ^ 64 - 1) = 0
#guard ROp.eval 32 .div (2 ^ 31) (2 ^ 32 - 1) = 2 ^ 31
-- division rounds towards zero; the remainder has the dividend's sign
#guard ROp.eval 32 .div (2 ^ 32 - 7) 2 = 2 ^ 32 - 3
#guard ROp.eval 32 .rem (2 ^ 32 - 7) 2 = 2 ^ 32 - 1
-- shifts use the low bits of the amount
#guard ROp.eval 32 .sll 1 33 = 2
#guard ROp.eval 64 .sra (2 ^ 64 - 8) 1 = 2 ^ 64 - 4
#guard ROp.eval 64 .srl (2 ^ 64 - 8) 1 = 2 ^ 63 - 4
#guard ROp.eval 64 .slt (2 ^ 64 - 1) 0 = 1
#guard ROp.eval 64 .sltu (2 ^ 64 - 1) 0 = 0
#guard ROp.eval 32 .sub 0 1 = 2 ^ 32 - 1
#guard IOp.eval 64 .addi 0 (-1) = 2 ^ 64 - 1
#guard IOp.eval 64 .sltiu 5 (-1) = 1
#guard IOp.eval 64 .andi (2 ^ 64 - 1) (-16) = 2 ^ 64 - 16
#guard IOp.eval 32 .srai (2 ^ 31) 31 = 2 ^ 32 - 1
#guard LdOp.extend 64 .lb 0x80 = 2 ^ 64 - 0x80
#guard LdOp.extend 64 .lbu 0x80 = 0x80
#guard LdOp.extend 32 .lh 0xffff = 2 ^ 32 - 1

/-! ## Programs -/

/-- A machine with code `is` from address 0x1000, halting at 0x2000. -/
def cfgOf (X : Nat) (is : List Instr) (pf : Platform := {}) : Config where
  xlen := X
  code a := if 0x1000 ≤ a ∧ (a - 0x1000) % 4 = 0 then is[(a - 0x1000) / 4]? else none
  platform := pf
  halt := 0x2000

def start (ra : Nat := 0x2000) : State :=
  { pc := 0x1000, regs := fun r => if r = 1 then ra else 0, mem := fun _ => 0, events := [] }

def runOf (X : Nat) (is : List Instr) (pf : Platform := {}) : Except Fault State :=
  run (cfgOf X is pf) 100 (start)

def a0Of (r : Except Fault State) : Option Nat :=
  match r with
  | .ok s => some (s.get 10)
  | .error _ => none

-- `lui` sign-extends on RV64; `x0` ignores writes.
#guard a0Of (runOf 64 [.lui 10 (-1), .opimm .addi 0 10 5, .jalr 0 1 0]) = some (2 ^ 64 - 4096)
#guard a0Of (runOf 32 [.lui 10 (-0x80000), .jalr 0 1 0]) = some (2 ^ 31)
-- the field is 20 bits: 0x80000 does not fit as a signed immediate
#guard (match runOf 32 [.lui 10 0x80000] with | .error _ => true | _ => false)

-- A store and a load, little-endian, with sign extension.
#guard a0Of (runOf 64 [.lui 5 1, .opimm .addi 6 0 (-2), .store .sh 5 6 8,
  .load .lbu 10 5 8, .load .lh 11 5 8, .op .add 10 10 11, .jalr 0 1 0]) =
  some ((0xfe + (2 ^ 64 - 2)) % 2 ^ 64)

-- A load or store at an address that is no multiple of its width: performed
-- by the plain machine, a fault of the strict one (`Config.aligned`).
def strictErr (is : List Instr) : Option String :=
  match run (cfgOf 64 is).strict 100 start with
  | .error (.stuck e) => some e
  | _ => none

def storeAt (off : Int) : List Instr :=
  [.opimm .addi 6 0 7, .store .sw 0 6 off, .load .lb 10 0 off, .jalr 0 1 0]
def loadAt (o : LdOp) (off : Int) : List Instr := [.load o 10 0 off, .jalr 0 1 0]

#guard a0Of (runOf 64 (storeAt 0x102)) = some 7
#guard strictErr (storeAt 0x102) = some "rv: misaligned store"
#guard strictErr (storeAt 0x104) = none
#guard a0Of (runOf 64 (loadAt .ld 0x104)) = some 0
#guard strictErr (loadAt .ld 0x104) = some "rv: misaligned load"
#guard strictErr (loadAt .ld 0x108) = none
#guard strictErr (loadAt .lhu 0x101) = some "rv: misaligned load"
#guard strictErr (loadAt .lbu 0x101) = none

-- Branches compare signed (`blt`) or unsigned (`bltu`).
#guard a0Of (runOf 64 [.opimm .addi 5 0 (-1), .branch .blt 5 0 8, .opimm .addi 10 0 1,
  .branch .bltu 5 0 8, .opimm .addi 10 10 2, .jalr 0 1 0]) = some 2

-- A jump to an address that is not a multiple of 4 is a fault.
#guard (match runOf 64 [.jal 0 2] with | .error _ => true | _ => false)

-- An instruction its width cannot encode is a fault: `ld` on RV32.
#guard (match runOf 32 [.load .ld 10 0 0] with | .error _ => true | _ => false)

-- The exit status is the low 32 bits of `a0`, signed.
#guard (match runOf 64 [.opimm .addi 10 0 (-3), .jalr 0 1 0] with
  | .ok s => exitStatus s == -3
  | _ => false)

/-! ## Devices -/

/-- A device of 8 bytes at `0x10000000` whose register 0 reads 300 (of
which a byte delivers 44) and then the number of device events so far. -/
def dev : Platform where
  devices := [(0x10000000, 8)]
  input evs _ _ := if evs.isEmpty then 300 else evs.length

-- Read a byte, write it back, read again: events are recorded in order, with
-- the bytes of each access.
#guard (match runOf 64 [.lui 5 0x10000, .load .lbu 10 5 0, .store .sb 5 10 1,
    .load .lb 11 5 0, .jalr 0 1 0] dev with
  | .ok s => s.events.reverse == [.vread 0x10000000 1 44, .vwrite 0x10000001 1 44,
      .vread 0x10000000 1 2] && s.get 10 == 44 && s.get 11 == 2
  | _ => false)

/-! ## A device that changes with time

The machine that fetches from memory, with an input for each step
(`trun`): the device's register reads the number of the step, as a clock
would. `oracle` is one input under which `frun` takes the same steps
(`frun_oracle`). -/

/-- A machine with the code `is` in read-only memory from 0x1000 and the
device `dev`. -/
def timedCfg (is : List Instr) : Config where
  xlen := 64
  code _ := none
  platform := dev
  halt := 0x2000
  rom a := decide (0x1000 ≤ a ∧ a < 0x1000 + 4 * is.length)

def timedStart (is : List Instr) : State :=
  { pc := 0x1000, regs := fun r => if r = 1 then 0x2000 else 0, events := []
    mem := fun a => (is[(a - 0x1000) / 4]?.map (·.bytes.getD ((a - 0x1000) % 4) 0)).getD 0 }

/-- The input at step `k`: every register reads `k`. -/
def stepClock : Nat → Input := fun k _ _ _ => k

def twoReads (gap : List Instr) : List Instr :=
  [.lui 5 0x10000, .load .lbu 10 5 0] ++ gap ++ [.load .lbu 11 5 0, .jalr 0 1 0]

def readsOf (r : Except Fault State) : Option (Nat × Nat) :=
  match r with
  | .ok s => some (s.get 10, s.get 11)
  | .error _ => none

-- The reads are at steps 1 and 2, or 1 and 3 with an instruction between.
#guard readsOf (trun (timedCfg (twoReads [])) stepClock 0 100 (timedStart (twoReads []))) = some (1, 2)
#guard readsOf (trun (timedCfg (twoReads [.opimm .addi 0 0 0])) stepClock 0 100
  (timedStart (twoReads [.opimm .addi 0 0 0]))) = some (1, 3)
-- One input gives the same run.
#guard (let is := twoReads [.opimm .addi 0 0 0]
  let I := oracle (timedCfg is) stepClock 0 100 (timedStart is)
  readsOf (frun ((timedCfg is).withInput I) 100 (timedStart is)) = some (1, 3))

/-! ## The environment call

The machine stops at `ecall` (`exec`). In an execution environment with
Linux's `exit` (`eflts`), the state at an `ecall` with 93 in `a7` is
final, and the exit status is the value of `a0`. -/

def exitProg : List Instr := [.opimm .addi 10 0 42, .opimm .addi sysReg 0 sysExit, .ecall]

def exitRun : Except Fault State := frun (timedCfg exitProg) 2 (timedStart exitProg)

def atExit (r : Except Fault State) : Option (Nat × Nat × Int) :=
  match r with
  | .ok s => some (s.pc, s.get sysReg, Rv.exitStatus s)
  | .error _ => none

-- two steps reach the `ecall`, with the system call's number and argument
#guard atExit exitRun = some (0x1008, 93, 42)
#guard (match exitRun with
  | .ok s => decide ((eflts (timedCfg exitProg)).final s = some 42)
  | .error _ => false)
-- before it the state is not final
#guard (match frun (timedCfg exitProg) 1 (timedStart exitProg) with
  | .ok s => decide ((eflts (timedCfg exitProg)).final s = none)
  | .error _ => false)
-- another system call is not `exit`
#guard (match frun (timedCfg exitProg) 2 (timedStart exitProg) with
  | .ok s => decide ((eflts (timedCfg exitProg)).final (s.set sysReg 64) = none)
  | .error _ => false)
-- the machine itself does not execute it
#guard (match frun (timedCfg exitProg) 3 (timedStart exitProg) with
  | .ok _ => false
  | .error _ => true)

end RvTests
