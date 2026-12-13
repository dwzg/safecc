-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Preprocess

/-!
# Preprocessing

Translation phase 4 (`safecc.Front.preprocess`): the built-in freestanding
headers agree with each target's data model, and the constraint
violations and undefined behaviour of §6.10 that the preprocessor can see
are reported. `scripts/difftest-run.sh` compares the output with clang's
on `tests/Preprocess`.
-/

namespace PreprocessTests

open safecc safecc.Front

/-- The spellings of a preprocessed text, with one file `inc.h`. -/
def pp (t : Target) (src : String) : Option (List String) :=
  let read : String → Id (Option String) := fun p => if p = "inc.h" then some "#define I 7\n" else none
  match Id.run (preprocess t read "main.c" src) with
  | .ok ts => some (ts.toList.map (·.s))
  | .error _ => none

/-- The last `k` spellings. -/
def lastN (k : Nat) (o : Option (List String)) : Option (List String) :=
  o.map fun l => l.drop (l.length - k)

def rv64 := Target.rv64
def rv32 := Target.rv32

-- the headers' limits and types
#guard lastN 1 (pp rv64 "#include <limits.h>\n#include <stdint.h>\n#include <stddef.h>\n\
  #if INT_MAX == 2147483647 && LONG_MAX == 9223372036854775807 && CHAR_MIN == 0 && \
  SIZE_MAX == 18446744073709551615u && INTPTR_MAX == LONG_MAX && UINT32_MAX == 4294967295\n\
  ok\n#endif\n") = some ["ok"]
#guard lastN 1 (pp rv32 "#include <limits.h>\n#include <stdint.h>\n\
  #if LONG_MAX == 2147483647 && SIZE_MAX == 4294967295 && INTMAX_MAX == LLONG_MAX && \
  INT64_MIN == -9223372036854775807 - 1\nok\n#endif\n") = some ["ok"]
#guard lastN 4 (pp rv64 "#include <stdint.h>\nINT64_C(5) UINT64_C(6) UINT32_C(7) INT8_C(8)\n") =
  some ["5L", "6UL", "7U", "8"]
#guard lastN 2 (pp rv32 "#include <stdint.h>\nINT64_C(5) UINTMAX_C(6)\n") = some ["5LL", "6ULL"]
#guard pp rv64 "#include <stdbool.h>\n#include <iso646.h>\nbool true false and not_eq\n" =
  some ["_Bool", "1", "0", "&&", "!="]
#guard pp rv64 "#include <float.h>\nFLT_MAX DBL_MANT_DIG\n" = some ["0x1.fffffep+127F", "53"]
#guard (pp rv64 "#include <stdarg.h>\n#include <stdalign.h>\n#include <stdnoreturn.h>\n").isSome
-- a quoted include, and the predefined macros
#guard pp rv64 "#include \"inc.h\"\nI __riscv_xlen\n" = some ["7", "64"]
#guard pp rv32 "__riscv_xlen __STDC_HOSTED__ __STDC__\n" = some ["32", "0", "1"]
#guard pp rv64 "#include <stdio.h>\n" = none
-- constraint violations (§6.10.3p2–p6, §6.10.3.2p1, §6.10.3.3p1, §6.10.8p2)
#guard pp rv64 "#define A 1\n#define A 2\n" = none
#guard pp rv64 "#define A 1\n#define A  1\nA\n" = some ["1"]
#guard pp rv64 "#define F(x) # y\n" = none
#guard pp rv64 "#define F(x) ## x\n" = none
#guard pp rv64 "#define F(x, x) x\n" = none
#guard pp rv64 "#define A __VA_ARGS__\n" = none
#guard pp rv64 "#define defined 1\n" = none
#guard pp rv64 "#undef __FILE__\n" = none
#guard pp rv64 "#define A+1\n" = none
-- arguments (§6.10.3p4)
#guard pp rv64 "#define F(x) x\nF(1, 2)\n" = none
#guard pp rv64 "#define F(x, ...) x\nF(1)\n" = none
#guard pp rv64 "#define F(x) x\nF(1\n" = none
#guard pp rv64 "#define F() 1\nF() F( )\n" = some ["1", "1"]
-- undefined behaviour (§6.10.3.2p2, §6.10.3.3p3, §6.10.1p4) and #if errors
#guard pp rv64 "#define C(a, b) a ## b\nC(/, /)\n" = none
#guard pp rv64 "#define S(x) #x\nS(\\)\n" = none
#guard pp rv64 "#define D defined\n#if D(X)\n#endif\n" = none
#guard pp rv64 "#if 1 / 0\n#endif\n" = none
#guard pp rv64 "#if 9223372036854775807 + 1\n#endif\n" = none
#guard pp rv64 "#if 1 << 64\n#endif\n" = none
#guard pp rv64 "#if 18446744073709551616\n#endif\n" = none
#guard pp rv64 "#if\n#endif\n" = none
#guard pp rv64 "#if 1 +\n#endif\n" = none
-- unbalanced conditionals and other directives
#guard pp rv64 "#if 1\n" = none
#guard pp rv64 "#endif\n" = none
#guard pp rv64 "#if 1\n#else\n#else\n#endif\n" = none
#guard pp rv64 "#error stop\n" = none
#guard pp rv64 "#pragma STDC FP_CONTRACT ON\n#\nx\n" = some ["x"]
#guard pp rv64 "#unknown\n" = none
-- §6.10.9: the _Pragma operator, also from a macro's replacement (as in
-- the example of §6.10.9p2), and over lines
#guard pp rv64 "a _Pragma(\"STDC FP_CONTRACT OFF\") b\n" = some ["a", "b"]
#guard pp rv64 "#define LISTING(x) PRAGMA(listing on #x)\n#define PRAGMA(x) _Pragma(#x)\nLISTING(../listing.dir) x\n" = some ["x"]
#guard pp rv64 "_Pragma\n(\n\"once\"\n)\ny _Pragma(L\"wide\")\n" = some ["y"]
#guard pp rv64 "_Pragma(once)\n" = none
#guard pp rv64 "_Pragma \"once\"\n" = none
#guard pp rv64 "x _Pragma(\"once\"\n" = none
#guard pp rv64 "#if 0\n#unknown\n#error no\n#endif\n" = some []

-- `<safecc.h>`: `__counted_by` is a keyword of safecc, which says so with
-- `__safecc__`; the header leaves it alone here
#guard pp rv64 "__safecc__\n" = some ["1"]
#guard pp rv32 "#include <safecc.h>\nint *__counted_by(n) p\n" =
  some ["int", "*", "__counted_by", "(", "n", ")", "p"]
#guard pp rv64 "#undef __safecc__\n#include <safecc.h>\nint *__counted_by(n) p\n" =
  some ["int", "*", "p"]

end PreprocessTests
