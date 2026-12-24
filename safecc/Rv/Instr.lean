-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Interp

/-!
# RISC-V instructions

The instructions the compiler emits, decoded: a subset of the base
integer instruction sets RV32I and RV64I and of the `M` extension for
integer multiplication and division (RISC-V Unprivileged ISA, chapters
"RV32I Base Integer Instruction Set", "RV64I Base Integer Instruction Set"
and "M Extension for Integer Multiplication and Division"). The Sail
model of RISC-V is the reference for their meaning; `Rv.Exec` gives it.

Immediates are kept as integers; `Instr.valid` says which ones an
instruction can encode, so that a later encoder (and the bridge to the
Sail model) has a total map. The word-sized `W` instructions of RV64 are
not emitted, so they are not here. `ecall` is here for the code that
ends a program by a call of the execution environment.
-/

namespace safecc.Rv

/-- An integer register `x0`–`x31`. -/
abbrev Reg := Fin 32

/-- Conditional branches (chapter "RV32I", "Conditional Branches"). -/
inductive BrOp where
  | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr, Inhabited

/-- Loads (chapter "RV32I", "Load and Store Instructions"; `ld` and `lwu`
from RV64I). -/
inductive LdOp where
  | lb | lh | lw | ld | lbu | lhu | lwu
  deriving DecidableEq, Repr, Inhabited

/-- Stores (`sd` from RV64I). -/
inductive StOp where
  | sb | sh | sw | sd
  deriving DecidableEq, Repr, Inhabited

/-- Register-immediate operations (chapter "RV32I", "Integer
Register-Immediate Instructions"). -/
inductive IOp where
  | addi | slti | sltiu | xori | ori | andi | slli | srli | srai
  deriving DecidableEq, Repr, Inhabited

/-- Register-register operations (chapter "RV32I", "Integer
Register-Register Operations"; `mul`, `div`, `divu`, `rem` and `remu` from
the `M` extension). -/
inductive ROp where
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  | mul | div | divu | rem | remu
  deriving DecidableEq, Repr, Inhabited

/-- An instruction. Offsets of jumps and branches are relative to the
instruction's address. -/
inductive Instr where
  /-- `rd := imm << 12`, sign-extended. -/
  | lui (rd : Reg) (imm : Int)
  /-- `rd := pc + (imm << 12)`. -/
  | auipc (rd : Reg) (imm : Int)
  /-- `rd := pc + 4`; jump to `pc + off`. -/
  | jal (rd : Reg) (off : Int)
  /-- `rd := pc + 4`; jump to `rs1 + off` with its lowest bit cleared. -/
  | jalr (rd rs1 : Reg) (off : Int)
  | branch (op : BrOp) (rs1 rs2 : Reg) (off : Int)
  /-- `rd :=` the bytes at `rs1 + off`, extended. -/
  | load (op : LdOp) (rd rs1 : Reg) (off : Int)
  /-- The bytes at `rs1 + off` `:=` the low bytes of `rs2`. -/
  | store (op : StOp) (rs1 rs2 : Reg) (off : Int)
  | opimm (op : IOp) (rd rs1 : Reg) (imm : Int)
  | op (op : ROp) (rd rs1 rs2 : Reg)
  /-- A service request to the execution environment (chapter "RV32I",
  "Environment Call and Breakpoints"). What it does is the environment's
  to say, so the machine of `Rv.Exec` stops at it. -/
  | ecall
  deriving DecidableEq, Repr, Inhabited

/-- The bytes a load reads. -/
def LdOp.bytes : LdOp → Nat
  | .lb | .lbu => 1
  | .lh | .lhu => 2
  | .lw | .lwu => 4
  | .ld => 8

/-- Whether a load sign-extends. -/
def LdOp.signed : LdOp → Bool
  | .lb | .lh | .lw | .ld => true
  | .lbu | .lhu | .lwu => false

/-- The bytes a store writes. -/
def StOp.bytes : StOp → Nat
  | .sb => 1
  | .sh => 2
  | .sw => 4
  | .sd => 8

/-- Whether `n` fits a signed immediate of `b` bits. -/
def fits (b : Nat) (n : Int) : Bool := -(2 : Int) ^ (b - 1) ≤ n && n < (2 : Int) ^ (b - 1)

/-- `fits` with the bounds of the widths of immediates as numbers, for the
compiled compiler. -/
def fitsFast (b : Nat) (n : Int) : Bool :=
  if b = 12 then -2048 ≤ n && n < 2048
  else if b = 20 then -524288 ≤ n && n < 524288
  else fits b n

@[csimp] theorem fits_eq_fast : @fits = @fitsFast := by
  funext b n
  unfold fitsFast
  split
  · rename_i h; subst h; simp [fits]
  · split
    · rename_i h; subst h; simp [fits]
    · rfl

/-- Whether an instruction exists at width `X` and can encode its
immediates: 20 bits for `lui` and `auipc`, 12 for the others, even
offsets of 21 bits for `jal` and of 13 bits for branches, shift amounts
below `X`, and the doubleword loads and stores and `lwu` on RV64 only. -/
def Instr.valid (X : Nat) : Instr → Bool
  | .lui _ imm | .auipc _ imm => fits 20 imm
  | .jal _ off => fits 21 off && off % 2 == 0
  | .jalr _ _ off => fits 12 off
  | .branch _ _ _ off => fits 13 off && off % 2 == 0
  | .load o _ _ off => fits 12 off && (X == 64 || (o != .ld && o != .lwu))
  | .store o _ _ off => fits 12 off && (X == 64 || o != .sd)
  | .opimm o _ _ imm =>
    (match o with
    | .slli | .srli | .srai => 0 ≤ imm && imm < X
    | _ => fits 12 imm)
  | .op .. => true
  | .ecall => true

end safecc.Rv
