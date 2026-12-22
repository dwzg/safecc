-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.ImplDefined

/-!
# Compilation targets

safecc currently targets RISC-V only. RV64 is the first target and RV32 the
second. Each target fixes a data model and, later, an ABI and an instruction
set model.
-/

namespace safecc

/-- A compilation target. -/
structure Target where
  /-- Name used on the command line (for example `rv64`). -/
  name : String
  /-- Register width in bits (XLEN). -/
  xlen : Nat
  /-- Implementation-defined data-model parameters. -/
  dataModel : C.DataModel
  /-- A pointer is as wide as a register (the RISC-V psABI's `XLEN`), so it
  represents every address of the machine. -/
  ptr_width : dataModel.sizeofPointer * 8 = xlen := by decide
  deriving Repr

namespace Target

def rv64 : Target := { name := "rv64", xlen := 64, dataModel := .lp64 }
def rv32 : Target := { name := "rv32", xlen := 32, dataModel := .ilp32 }

/-- All supported targets. -/
def all : List Target := [rv64, rv32]

/-- Look up a target by its command-line name. -/
def byName? (n : String) : Option Target := all.find? (·.name == n)

/-- Pointers are XLEN bits wide on both targets. -/
theorem rv64_pointer_width : rv64.dataModel.sizeofPointer * 8 = rv64.xlen := rfl
theorem rv32_pointer_width : rv32.dataModel.sizeofPointer * 8 = rv32.xlen := rfl

end Target
end safecc
