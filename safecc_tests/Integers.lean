-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc

/-!
Unit tests for integer conversions and operators on RV64 (LP64). The
expected values are what GCC and Clang produce for `riscv64-unknown-elf`.
-/

open safecc.C

private def dm := DataModel.lp64

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e, .error e' => e == e'
    | _, _ => false

-- §6.3.1.3: conversions
#guard dm.convert .uchar 300 == 44
#guard dm.convert .uchar (-1) == 255
#guard dm.convert .schar 200 == -56          -- implementation-defined: wrap
#guard dm.convert .uint (-1) == 4294967295
#guard dm.convert .bool 42 == 1
#guard dm.convert .bool 0 == 0
#guard dm.convert .int 2147483648 == -2147483648

-- §6.3.1.1: promotions
#guard dm.promote .char == .int
#guard dm.promote .ushort == .int
#guard dm.promote .bool == .int
#guard dm.promote .uint == .uint
#guard dm.promote .long == .long

-- §6.3.1.8: usual arithmetic conversions
#guard dm.commonKind .int .uint == .uint
#guard dm.commonKind .long .uint == .long     -- long can represent all unsigned int (LP64)
#guard DataModel.ilp32.commonKind .long .uint == .ulong  -- but not on ILP32
#guard dm.commonKind .llong .ulong == .ullong   -- long long cannot hold all unsigned long
#guard dm.commonKind .char .short == .int

-- Operators
#guard dm.arith .add .int 2147483647 1 == .error .signedOverflow
#guard dm.arith .add .uint 4294967295 1 == .ok 0
#guard dm.arith .div .int (-7) 2 == .ok (-3)           -- truncation toward zero
#guard dm.arith .rem .int (-7) 2 == .ok (-1)
#guard dm.arith .div .int (-2147483648) (-1) == .error .divOverflow
#guard dm.arith .rem .int (-2147483648) (-1) == .error .divOverflow
#guard dm.arith .div .int 1 0 == .error .divByZero
#guard dm.arith .shl .int 1 31 == .error .shiftOverflow
#guard dm.arith .shl .int 1 30 == .ok 1073741824
#guard dm.arith .shl .int (-1) 1 == .error .shiftOverflow
#guard dm.arith .shl .uint 1 31 == .ok 2147483648
#guard dm.arith .shl .int 1 32 == .error .shiftCount
#guard dm.arith .shr .int (-8) 1 == .ok (-4)           -- arithmetic shift
#guard dm.arith .shr .int (-1) 31 == .ok (-1)
#guard dm.arith .band .int (-1) 12 == .ok 12
#guard dm.arith .bxor .uint 4294967295 1 == .ok 4294967294
#guard dm.bnot .int 0 == -1
#guard dm.bnot .uint 0 == 4294967295
#guard dm.neg .int (-2147483648) == .error .signedOverflow
#guard dm.neg .uint 1 == .ok 4294967295
#guard DataModel.cmp .lt (-1) 0 == 1
