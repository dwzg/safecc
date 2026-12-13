-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Fp

/-!
# Floating point: the model

`safecc.C.Ieee` on encodings whose results are known from IEC 60559:
rounding to nearest with ties to even, subnormal numbers, overflow,
infinities and NaN, the conversions, and floating constants
(§6.4.4.2). `scripts/difftest-run.sh` compares the compiled functions
with gcc and clang on the programs of `tests/Exec`; the model was compared
with the arithmetic of a machine on 918,332 test vectors
(`docs/planning/05-frontend.md`, stage 8).
-/

namespace IeeeTests

open safecc.C safecc.C.Ieee safecc.Front.Elab

def d := binary64
def s := binary32

/-! ## Formats (§5.2.4.2.2, §F.2) -/

#guard d.width = 64 ∧ s.width = 32 ∧ d.bias = 1023 ∧ s.bias = 127
#guard d.inf false = 0x7ff0000000000000 ∧ d.inf true = 0xfff0000000000000
#guard s.inf false = 0x7f800000 ∧ s.nan = 0x7fc00000 ∧ d.nan = 0x7ff8000000000000
#guard d.zero true = 0x8000000000000000

/-! ## Arithmetic -/

-- 1 + 1 = 2, 1 + 2 = 3, 0.1 + 0.2 = 0.30000000000000004
#guard add d 0x3ff0000000000000 0x3ff0000000000000 = 0x4000000000000000
#guard add d 0x3ff0000000000000 0x4000000000000000 = 0x4008000000000000
#guard add d 0x3fb999999999999a 0x3fc999999999999a = 0x3fd3333333333334
-- ties to even: 1 + 2^-53 = 1, 1 + 3 * 2^-53 = 1 + 2^-51
#guard add d 0x3ff0000000000000 0x3ca0000000000000 = 0x3ff0000000000000
#guard add d 0x3ff0000000000000 0x3cb8000000000000 = 0x3ff0000000000002
-- just above the tie: rounded up
#guard add d 0x3ff0000000000000 0x3ca0000000000001 = 0x3ff0000000000001
-- x - x is +0; (-0) + (-0) is -0; (+0) + (-0) is +0
#guard sub d 0x3ff0000000000000 0x3ff0000000000000 = 0
#guard add d (d.zero true) (d.zero true) = d.zero true
#guard add d 0 (d.zero true) = 0
-- overflow gives an infinity; inf - inf is a NaN
#guard add d 0x7fefffffffffffff 0x7fefffffffffffff = d.inf false
#guard mul d 0x7fefffffffffffff 0xc000000000000000 = d.inf true
#guard sub d (d.inf false) (d.inf false) = d.nan
#guard mul d (d.inf false) 0 = d.nan
-- subnormal numbers: the smallest, halved, is 0 (a tie, to even);
-- 3 times the smallest, halved, is 2 times the smallest
#guard mul d 1 0x3fe0000000000000 = 0
#guard mul d 3 0x3fe0000000000000 = 2
#guard add d 1 1 = 2
#guard sub d 0x0010000000000000 1 = 0x000fffffffffffff
-- division: 1 / 3, 1 / 0, 0 / 0, x / inf
#guard div d 0x3ff0000000000000 0x4008000000000000 = 0x3fd5555555555555
#guard div d 0x3ff0000000000000 0 = d.inf false
#guard div d 0xbff0000000000000 0 = d.inf true
#guard div d 0 0 = d.nan
#guard div d 0x3ff0000000000000 (d.inf true) = d.zero true
-- binary32: 1 / 3, 16777216 + 1 = 16777216, 0.1f * 10 = 1
#guard div s 0x3f800000 0x40400000 = 0x3eaaaaab
#guard add s 0x4b800000 0x3f800000 = 0x4b800000
#guard mul s 0x3dcccccd 0x41200000 = 0x3f800000
#guard neg d 0 = d.zero true ∧ neg s 0x3f800000 = 0xbf800000

/-! ## Comparisons (§6.5.8, §6.5.9) -/

#guard lt d 0x3ff0000000000000 0x4000000000000000
#guard lt d 0xc000000000000000 0xbff0000000000000
#guard eq d 0 (d.zero true) ∧ !lt d (d.zero true) 0
#guard !eq d d.nan d.nan ∧ !lt d d.nan 0 ∧ !le d 0 d.nan
#guard lt d (d.inf true) 0xffefffffffffffff ∧ le d (d.inf false) (d.inf false)
#guard nonzero d 1 ∧ !nonzero d (d.zero true) ∧ nonzero d d.nan

/-! ## Conversions (§6.3.1.4, §6.3.1.5) -/

#guard ofInt d 1 = 0x3ff0000000000000 ∧ ofInt d (-2) = 0xc000000000000000 ∧ ofInt d 0 = 0
-- 2^53 + 1 is a tie: to even
#guard ofInt d 9007199254740993 = 0x4340000000000000
#guard ofInt d 9007199254740995 = 0x4340000000000002
#guard ofInt s 16777217 = 0x4b800000 ∧ ofInt s 16777219 = 0x4b800002
-- to an integer: towards zero
#guard toInt d 0x400c000000000000 = some 3 ∧ toInt d 0xc00c000000000000 = some (-3)
#guard toInt d 0x3fefffffffffffff = some 0 ∧ toInt d (d.zero true) = some 0
#guard toInt d d.nan = none ∧ toInt d (d.inf false) = none
#guard toInt d 0x43e0000000000000 = some (2 ^ 63)
-- between the formats: exact one way, rounded the other
#guard convert s d 0x3dcccccd = 0x3fb99999a0000000
#guard convert d s 0x3fb999999999999a = 0x3dcccccd
#guard convert d s 0x47efffffefffffff = 0x7f7fffff ∧ convert d s 0x47effffff0000000 = 0x7f800000
-- 2^-150 is halfway to the smallest value: to even, and just above it, up
#guard convert d s 0x3690000000000000 = 0 ∧ convert d s 0x3690000000000001 = 1
#guard convert s d s.nan = d.nan ∧ convert d s (d.inf true) = s.inf true
#guard convert s d 1 = 0x36a0000000000000

/-! ## Constants (§6.4.4.2) -/

def lit (x : String) : Option (FloatKind × Nat) := (Fp.literal x).toOption

#guard lit "1.0" = some (.double, 0x3ff0000000000000)
#guard lit "0.1" = some (.double, 0x3fb999999999999a)
#guard lit "0.1f" = some (.float, 0x3dcccccd)
#guard lit "1e0F" = some (.float, 0x3f800000)
#guard lit ".5" = some (.double, 0x3fe0000000000000) ∧ lit "5." = some (.double, 0x4014000000000000)
#guard lit "1E2" = some (.double, 0x4059000000000000) ∧ lit "25e-2" = some (.double, 0x3fd0000000000000)
#guard lit "0x1p0" = some (.double, 0x3ff0000000000000)
#guard lit "0x1.8p1" = some (.double, 0x4008000000000000)
#guard lit "0X.8P+1F" = some (.float, 0x3f800000)
#guard lit "0x1.fffffep127f" = some (.float, 0x7f7fffff)
-- the largest and the smallest values, and beyond
#guard lit "1.7976931348623157e308" = some (.double, 0x7fefffffffffffff)
#guard lit "4.9406564584124654e-324" = some (.double, 1)
#guard lit "2.4703282292062327e-324" = some (.double, 0)
#guard lit "2.4703282292062329e-324" = some (.double, 1)
#guard lit "1e400" = some (.double, 0x7ff0000000000000) ∧ lit "1e-400" = some (.double, 0)
-- halfway between two values of binary64: to even
#guard lit "9007199254740993.0" = some (.double, 0x4340000000000000)
#guard lit "9007199254740993.000000000000000000001" = some (.double, 0x4340000000000001)
#guard lit "1.0l" = none ∧ lit "1.0e" = none ∧ lit "0x1.0" = none ∧ lit "1.0e+" = none

/-! ## The functions on constants -/

#guard Fp.eval "add64" [0x3ff0000000000000, 0x3ff0000000000000] = some (.ullong, 0x4000000000000000)
#guard Fp.eval "mul32" [0x40000000, 0x40400000] = some (.uint, 0x40c00000)
#guard Fp.eval "lt64" [0x3ff0000000000000, 0x4000000000000000] = some (.int, 1)
#guard Fp.eval "ne32" [0x7fc00000, 0x7fc00000] = some (.int, 1)
#guard Fp.eval "d2i" [0xc00c000000000000] = some (.llong, -3)
#guard Fp.eval "d2u" [0x43e0000000000000] = some (.ullong, 2 ^ 63)
-- §6.3.1.4p1: no value, the behaviour is undefined
#guard Fp.eval "d2i" [0x43e0000000000000] = none
#guard Fp.eval "d2u" [0xbff0000000000000] = none
#guard Fp.eval "f2i" [0x7fc00000] = none
#guard Fp.eval "i2d" [-1] = some (.ullong, 0xbff0000000000000)
#guard Fp.eval "round" [1, 2] = none

-- every function a function mentions is among the functions
#guard (Fp.closure Fp.pre Fp.helpers ["add64"]).map (·.1) ⊆ Fp.helpers.map (·.1)
#guard ((Fp.closure Fp.pre Fp.helpers ["add64"]).map (·.1)).contains "round"
#guard !((Fp.closure Fp.pre Fp.helpers ["nz32"]).map (·.1)).contains "round"

end IeeeTests
