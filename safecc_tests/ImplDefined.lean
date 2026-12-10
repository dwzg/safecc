-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc

/-!
Spot checks of the RISC-V data models against the `<limits.h>` values that
GCC and Clang produce for `riscv64-unknown-elf` (LP64) and
`riscv32-unknown-elf` (ILP32).
-/

open safecc safecc.C

-- LP64
#guard DataModel.lp64.maxValue .char == 255           -- CHAR_MAX (unsigned char)
#guard DataModel.lp64.minValue .char == 0             -- CHAR_MIN
#guard DataModel.lp64.maxValue .int == 2147483647     -- INT_MAX
#guard DataModel.lp64.minValue .int == -2147483648    -- INT_MIN
#guard DataModel.lp64.maxValue .long == 9223372036854775807
#guard DataModel.lp64.maxValue .ulong == 18446744073709551615
#guard DataModel.lp64.sizeOf .long == 8
#guard DataModel.lp64.width .bool == 1

-- ILP32
#guard DataModel.ilp32.maxValue .long == 2147483647   -- LONG_MAX
#guard DataModel.ilp32.maxValue .ulong == 4294967295  -- ULONG_MAX
#guard DataModel.ilp32.maxValue .llong == 9223372036854775807
#guard DataModel.ilp32.sizeOf .llong == 8

-- Targets
#guard (Target.byName? "rv64").map (·.xlen) == some 64
#guard (Target.byName? "rv32").map (·.xlen) == some 32
#guard (Target.byName? "x86_64").isNone

-- The conformance theorems are stated on the definitions we ship.
example : DataModel.lp64.Conforms := DataModel.lp64_conforms
example : DataModel.ilp32.Conforms := DataModel.ilp32_conforms
