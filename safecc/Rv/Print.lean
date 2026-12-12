-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Rv.Instr

/-!
# RISC-V assembly text

Instructions in the syntax of the GNU and LLVM assemblers, with registers
by number and jump and branch offsets as numbers, relative to the
instruction. The immediate of `lui` and `auipc` is its 20-bit field. The
tests assemble the code of the corpus with `llvm-mc`, which checks that
every instruction `Instr.valid` accepts exists and fits its encoding.
-/

namespace safecc.Rv

def regName (r : Reg) : String := s!"x{r.val}"

def BrOp.name : BrOp → String
  | .beq => "beq" | .bne => "bne" | .blt => "blt" | .bge => "bge"
  | .bltu => "bltu" | .bgeu => "bgeu"

def LdOp.name : LdOp → String
  | .lb => "lb" | .lh => "lh" | .lw => "lw" | .ld => "ld"
  | .lbu => "lbu" | .lhu => "lhu" | .lwu => "lwu"

def StOp.name : StOp → String
  | .sb => "sb" | .sh => "sh" | .sw => "sw" | .sd => "sd"

def IOp.name : IOp → String
  | .addi => "addi" | .slti => "slti" | .sltiu => "sltiu" | .xori => "xori"
  | .ori => "ori" | .andi => "andi" | .slli => "slli" | .srli => "srli" | .srai => "srai"

def ROp.name : ROp → String
  | .add => "add" | .sub => "sub" | .sll => "sll" | .slt => "slt" | .sltu => "sltu"
  | .xor => "xor" | .srl => "srl" | .sra => "sra" | .or => "or" | .and => "and"
  | .mul => "mul" | .div => "div" | .divu => "divu" | .rem => "rem" | .remu => "remu"

/-- The 20-bit field of an upper immediate. -/
def upper (imm : Int) : Nat := (imm % 2 ^ 20).toNat

def Instr.toAsm : Instr → String
  | .lui rd imm => s!"lui {regName rd}, {upper imm}"
  | .auipc rd imm => s!"auipc {regName rd}, {upper imm}"
  | .jal rd off => s!"jal {regName rd}, {off}"
  | .jalr rd rs1 off => s!"jalr {regName rd}, {off}({regName rs1})"
  | .branch o rs1 rs2 off => s!"{o.name} {regName rs1}, {regName rs2}, {off}"
  | .load o rd rs1 off => s!"{o.name} {regName rd}, {off}({regName rs1})"
  | .store o rs1 rs2 off => s!"{o.name} {regName rs2}, {off}({regName rs1})"
  | .opimm o rd rs1 imm => s!"{o.name} {regName rd}, {regName rs1}, {imm}"
  | .op o rd rs1 rs2 => s!"{o.name} {regName rd}, {regName rs1}, {regName rs2}"
  | .ecall => "ecall"

end safecc.Rv
