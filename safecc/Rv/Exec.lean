-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Instr
import safecc.Compiler.Behaviour

/-!
# Executing RISC-V instructions

A machine of `XLEN`-bit registers, byte-addressed memory and memory-mapped
devices that runs the instructions of `Rv.Instr`, as the RISC-V
Unprivileged ISA describes them (chapters "RV32I Base Integer Instruction
Set", "RV64I Base Integer Instruction Set" and "M Extension for Integer
Multiplication and Division"), with the Sail model of RISC-V as the
reference.

* **Registers** hold `XLEN`-bit words; `x0` reads as zero and ignores
  writes (chapter "RV32I", "Programmers' Model").
* **Code** is fetched from a read-only map from addresses to decoded
  instructions, apart from the data memory. An address without an
  instruction, an instruction `valid` rejects, and a jump to an address
  that is not a multiple of 4 stop the machine with a fault: they would
  raise an exception, and no handler is modelled. `Rv.Fetch` has the
  machine that fetches and decodes from memory instead, and proves it
  runs as this one.
* **Read-only memory.** A store to memory that reaches a byte of `rom`
  faults (an access fault: the memory does not permit writes). A store
  to a device goes to the device.
* **Memory** is a byte at every address that is not vacant, little-endian
  (chapter "RV32I", "Load and Store Instructions"). What an access at an
  address that is no multiple of its width does, the specification leaves to
  the execution environment (the same section): it may be performed, or raise
  an exception. The model has both (`Config.aligned`): by default such an
  access is performed byte by byte, and the strict machine faults.
* **Vacant addresses.** A platform need not have memory at every address
  (Privileged ISA, "Physical Memory Attributes": regions of the address
  space may be vacant). A load from memory or a store to memory that
  reaches a vacant byte (`vacant`) faults (an access fault). By default
  no address is vacant.
* **Devices.** An access inside a device region of the platform goes to
  the device: a load returns the bytes of the platform's input
  (`Interp.deviceBits`), and both loads and stores record an event, whose
  value is the bytes of the access. The trace is what the hardware can
  observe.
* **The end.** The machine stops when `pc` reaches the address `halt`
  (where `main` returns to); the exit status is the low 32 bits of `a0`,
  as a signed integer.
-/

namespace safecc.Rv

open safecc.C (Event Platform Fault)
open safecc.C.Interp (inDevice deviceBits)

variable (X : Nat)

/-- The `X`-bit word of an integer: its value modulo `2 ^ X`. -/
def trunc (z : Int) : Nat := (z % (2 : Int) ^ X).toNat

/-- The integer an `X`-bit word stands for in two's complement. -/
def asSigned (n : Nat) : Int := if n < 2 ^ (X - 1) then n else (n : Int) - 2 ^ X

/-- A register-register operation on `X`-bit words. Shifts use the low
bits of the second operand; division rounds towards zero, and division by
zero and signed overflow give the results of the specification's table
("Division Operations"). -/
def ROp.eval (o : ROp) (a b : Nat) : Nat :=
  match o with
  | .add => trunc X (a + b)
  | .sub => trunc X ((a : Int) - b)
  | .sll => trunc X (a * 2 ^ (b % X))
  | .slt => if asSigned X a < asSigned X b then 1 else 0
  | .sltu => if a < b then 1 else 0
  | .xor => a ^^^ b
  | .srl => a / 2 ^ (b % X)
  | .sra => trunc X (asSigned X a >>> (b % X))
  | .or => a ||| b
  | .and => a &&& b
  | .mul => trunc X (a * b)
  | .div =>
    if b = 0 then 2 ^ X - 1
    else if asSigned X a = -(2 : Int) ^ (X - 1) ∧ asSigned X b = -1 then a
    else trunc X ((asSigned X a).tdiv (asSigned X b))
  | .divu => if b = 0 then 2 ^ X - 1 else a / b
  | .rem =>
    if b = 0 then a
    else if asSigned X a = -(2 : Int) ^ (X - 1) ∧ asSigned X b = -1 then 0
    else trunc X ((asSigned X a).tmod (asSigned X b))
  | .remu => if b = 0 then a else a % b

/-- A register-immediate operation: the immediate is sign-extended to `X`
bits (or is the shift amount). -/
def IOp.eval (o : IOp) (a : Nat) (imm : Int) : Nat :=
  match o with
  | .addi => trunc X (a + imm)
  | .slti => if asSigned X a < imm then 1 else 0
  | .sltiu => if a < trunc X imm then 1 else 0
  | .xori => a ^^^ trunc X imm
  | .ori => a ||| trunc X imm
  | .andi => a &&& trunc X imm
  | .slli => trunc X (a * 2 ^ imm.toNat)
  | .srli => a / 2 ^ imm.toNat
  | .srai => trunc X (asSigned X a >>> imm.toNat)

/-- Whether a branch is taken. -/
def BrOp.taken (o : BrOp) (a b : Nat) : Bool :=
  match o with
  | .beq => a == b
  | .bne => a != b
  | .blt => decide (asSigned X a < asSigned X b)
  | .bge => decide (asSigned X b ≤ asSigned X a)
  | .bltu => decide (a < b)
  | .bgeu => decide (b ≤ a)

/-- The register value of the bytes `n` a load read. -/
def LdOp.extend (o : LdOp) (n : Nat) : Nat :=
  if o.signed then trunc X (asSigned (8 * o.bytes) n) else n

/-- What the machine runs: the register width, the code, the platform's
devices and input, the address `main` returns to, the read-only bytes
(`rom`): the memory that holds the code, where a store faults, as in an
embedded system whose code is in ROM or flash, or behind a physical memory
protection entry without write permission (Privileged ISA, "Physical
Memory Protection"); and the vacant addresses (`vacant`), where there is
no memory: a load or store that reaches one outside the devices faults
(Privileged ISA, "Physical Memory Attributes").

`aligned` makes the machine stricter: a load or store of `n` bytes at an
address that is no multiple of `n` faults, on a device too. The Unprivileged
ISA (chapter "RV32I", "Load and Store Instructions") lets no naturally
aligned access raise an address-misaligned exception, and leaves the other
ones to the execution environment, which may perform them, or raise that
exception or an access fault. A run of the strict machine has no such access,
so a machine that performs them runs alike (`Rv.strict_run`). -/
structure Config where
  xlen : Nat
  code : Nat → Option Instr
  platform : Platform
  halt : Nat
  rom : Nat → Bool := fun _ => false
  vacant : Nat → Bool := fun _ => false
  aligned : Bool := false

/-- The machine `cfg` with this answer to whether it faults on misaligned
accesses. -/
def Config.withAligned (cfg : Config) (τ : Bool) : Config := { cfg with aligned := τ }

/-- A machine state: the program counter, the registers, the memory and
the observable events, most recent first. -/
structure State where
  pc : Nat
  regs : Reg → Nat
  mem : Nat → UInt8
  events : List Event

namespace State

/-- The value of a register; `x0` reads as zero. -/
def get (s : State) (r : Reg) : Nat := if r = 0 then 0 else s.regs r

/-- Write a register; writes to `x0` are ignored. -/
def set (s : State) (r : Reg) (v : Nat) : State :=
  if r = 0 then s else { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- `n` bytes from address `a`. -/
def read (s : State) (a n : Nat) : List UInt8 := (List.range n).map fun i => s.mem (a + i)

/-- Write bytes from address `a`. -/
def write (s : State) (a : Nat) (bs : List UInt8) : State :=
  { s with mem := fun x => if a ≤ x ∧ x < a + bs.length then bs.getD (x - a) 0 else s.mem x }

end State

variable (cfg : Config)

/-- Continue at `t`, which must be a multiple of 4 (an
instruction-address-misaligned exception otherwise). -/
def jumpTo (s : State) (t : Nat) : Except Fault State :=
  if t % 4 = 0 then .ok { s with pc := t } else .error (.stuck "rv: misaligned jump")

/-- Load `n` bytes at `a`: from the device whose region holds them, or from
memory. -/
def loadBytes (s : State) (a n : Nat) : Nat × State :=
  if inDevice cfg.platform a n then
    let v := deviceBits cfg.platform s.events.reverse a n
    (v, { s with events := .vread a n v :: s.events })
  else (safecc.C.Mem.leValue (s.read a n), s)

/-- Whether one of the `n` bytes from `a` is read-only. -/
def inRom (a n : Nat) : Bool := (List.range n).any fun k => cfg.rom (a + k)

/-- A store of `n` bytes at `a` faults: it goes to memory, and to a
read-only byte. -/
def romStore (a n : Nat) : Bool := !inDevice cfg.platform a n && inRom cfg a n

/-- Whether one of the `n` bytes from `a` is vacant. -/
def inVacant (a n : Nat) : Bool := (List.range n).any fun k => cfg.vacant (a + k)

/-- An access to the `n` bytes at `a` faults: it goes to memory, and to a
vacant byte. -/
def vacantAccess (a n : Nat) : Bool := !inDevice cfg.platform a n && inVacant cfg a n

/-- An access to the `n` bytes at `a` faults, as the machine is strict and `a`
is no multiple of `n` (`Config.aligned`). -/
def misaligned (a n : Nat) : Bool := cfg.aligned && a % n != 0

/-- Store the low `n` bytes of `v` at `a`: to a device, or to memory. -/
def storeBytes (s : State) (a n v : Nat) : State :=
  let v := v % 2 ^ (8 * n)
  if inDevice cfg.platform a n then { s with events := .vwrite a n v :: s.events }
  else s.write a (safecc.C.Mem.leBytes n v)

/-- Execute instruction `i` at `s.pc`. -/
def exec (s : State) (i : Instr) : Except Fault State :=
  let X := cfg.xlen
  let next := trunc X (s.pc + 4)
  match i with
  | .lui rd imm => .ok { s.set rd (trunc X (imm * 4096)) with pc := next }
  | .auipc rd imm => .ok { s.set rd (trunc X (s.pc + imm * 4096)) with pc := next }
  | .jal rd off => jumpTo (s.set rd next) (trunc X (s.pc + off))
  | .jalr rd rs1 off =>
    let t := trunc X (s.get rs1 + off) / 2 * 2
    jumpTo (s.set rd next) t
  | .branch op rs1 rs2 off =>
    if op.taken X (s.get rs1) (s.get rs2) then jumpTo s (trunc X (s.pc + off))
    else .ok { s with pc := next }
  | .load op rd rs1 off =>
    let a := trunc X (s.get rs1 + off)
    if misaligned cfg a op.bytes then .error (.stuck "rv: misaligned load")
    else if vacantAccess cfg a op.bytes then .error (.stuck "rv: load from vacant memory")
    else
      let (v, s') := loadBytes cfg s a op.bytes
      .ok { s'.set rd (op.extend X v) with pc := next }
  | .store op rs1 rs2 off =>
    let a := trunc X (s.get rs1 + off)
    if misaligned cfg a op.bytes then .error (.stuck "rv: misaligned store")
    else if romStore cfg a op.bytes then .error (.stuck "rv: store to read-only memory")
    else if vacantAccess cfg a op.bytes then .error (.stuck "rv: store to vacant memory")
    else .ok { storeBytes cfg s a op.bytes (s.get rs2) with pc := next }
  | .opimm op rd rs1 imm => .ok { s.set rd (op.eval X (s.get rs1) imm) with pc := next }
  | .op op rd rs1 rs2 => .ok { s.set rd (op.eval X (s.get rs1) (s.get rs2)) with pc := next }
  | .ecall => .error (.stuck "rv: environment call")

/-- One step: fetch the instruction at `pc` and execute it. -/
def step (s : State) : Except Fault State :=
  match cfg.code s.pc with
  | none => .error (.stuck "rv: no instruction")
  | some i => if i.valid cfg.xlen then exec cfg s i else .error (.stuck "rv: illegal instruction")

/-- The exit status in `a0` (`x10`): its low 32 bits, signed. -/
def exitStatus (s : State) : Int := asSigned 32 (s.get 10 % 2 ^ 32)

/-- The machine as a transition system. -/
def lts : Compiler.LTS where
  S := State
  step := step cfg
  final := fun s => if s.pc = cfg.halt then some (exitStatus s) else none
  events := fun s => s.events.reverse

/-- Run at most `n` steps: the state reached, or the fault. -/
def run : Nat → State → Except Fault State
  | 0, s => .ok s
  | n + 1, s => if s.pc = cfg.halt then .ok s else
    match step cfg s with
    | .ok s' => run n s'
    | .error f => .error f

end safecc.Rv
