-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.Float

/-!
# The meaning of the operations on floating types

`FOp.val` on the cases where C is easy to get wrong: NaNs, signed zeros,
conversions out of range. The values are those that GCC 14 gives for
AArch64, whose `long double` is binary128 too.
-/

namespace FloatTests

open safecc.C safecc.Front.Sem

def v (o : FOp) : Option FVal := o.val .lp64

def nan : Nat := 0x7ff8000000000000
def one : Nat := 0x3ff0000000000000
def nz : Nat := 0x8000000000000000

-- a NaN is unordered: only `!=` is true (§6.5.8p6, §F.9.3)
#guard [DataModel.CmpOp.lt, .gt, .le, .ge, .eq, .ne].map (fun op => v (.cmp op .double nan one)) =
  [0, 0, 0, 0, 0, 1].map fun x => some (.int x)
-- -0.0 == 0.0, and it is no true condition; a NaN is one
#guard v (.cmp .eq .double nz 0) = some (.int 1) && v (.cmp .lt .double nz 0) = some (.int 0)
#guard v (.test .double nz) = some (.int 0) && v (.test .double nan) = some (.int 1)
-- the signs of zeros
#guard v (.arith .add .double nz 0) = some (.flt .double 0)
#guard v (.arith .add .double nz nz) = some (.flt .double nz)
#guard v (.neg .double 0) = some (.flt .double nz)
-- 1.0 / 3, 1.0 / -0.0
#guard v (.arith .div .double one 0x4008000000000000) = some (.flt .double 0x3fd5555555555555)
#guard v (.arith .div .double one nz) = some (.flt .double 0xfff0000000000000)
-- (float)0.1, (double)0.1f, (float)1e300
#guard v (.conv .double .float 0x3fb999999999999a) = some (.flt .float 0x3dcccccd)
#guard v (.conv .float .double 0x3dcccccd) = some (.flt .double 0x3fb99999a0000000)
#guard v (.conv .double .float 0x7e37e43c8800759c) = some (.flt .float 0x7f800000)
-- (int)-2.9, (signed char)127.9, (unsigned)-0.9, (_Bool)0.5
#guard v (.toInt .double .int 0xc007333333333333) = some (.int (-2))
#guard v (.toInt .double .schar 0x405ff9999999999a) = some (.int 127)
#guard v (.toInt .double .uint 0xbfeccccccccccccd) = some (.int 0)
#guard v (.toInt .double .bool 0x3fe0000000000000) = some (.int 1)
-- undefined (§6.3.1.4p1): (signed char)128.0, (unsigned)-1.0, (int)2147483648.0, (int)NaN
#guard v (.toInt .double .schar 0x4060000000000000) = none
#guard v (.toInt .double .uint 0xbff0000000000000) = none
#guard v (.toInt .double .int 0x41e0000000000000) = none
#guard v (.toInt .double .int nan) = none
-- (float)16777217, (double)-9223372036854775807LL
#guard v (.ofInt .int .float 16777217) = some (.flt .float 0x4b800000)
#guard v (.ofInt .llong .double (-9223372036854775807)) = some (.flt .double 0xc3e0000000000000)
-- 1.0L / 3
#guard v (.arith .div .longDouble 0x3fff0000000000000000000000000000 0x40008000000000000000000000000000) =
  some (.flt .longDouble 0x3ffd5555555555555555555555555555)

/-- A storage that lies about its allocations: that they are live. -/
def liar : FpStore := fun _ _ =>
  some [{ kind := .object, base := 8192, size := 8, live := true, readOnly := false, exposed := false, bytes := [] }]

-- the semantics ends their lifetimes all the same
#guard match fpRun .lp64 liar (.neg .double 0) (Mem.empty 64) with
  | .ok (w, m) => w = .flt .double nz && m.allocs.length == 1 && m.allocs.all (!·.live)
  | .error _ => false

end FloatTests
