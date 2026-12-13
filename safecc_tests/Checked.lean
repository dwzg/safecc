-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc_tests.Elab

/-!
# Run-time checks

The checked semantics (`safecc.Compiler.runChecked`) and the pass that
inserts the checks (`safecc.Compiler.Harden`) on small translation units.
A program whose arithmetic is defined exits as in the plain semantics; one
that applies an arithmetic operator to operands on which it is undefined
(C17 6.5p5, 6.5.5p5, 6.5.5p6, 6.5.7p3, 6.5.7p4) exits with status 134,
both in the checked semantics and when its hardened graphs run
(`Cfg.runProgram` on `Pipeline.toCfgChecked`). Other undefined behaviour
stays undefined. `tests/Run/trap` has the programs that
`scripts/difftest-run.sh` also runs as executables.
-/

namespace CheckedTests

open safecc safecc.Front safecc.C

/-- What a result is: `exit N`, `UB name`, or the error. -/
def outcome (r : Except Stop Int) : String :=
  match r with
  | .ok v => s!"exit {v}"
  | .error (.ub u) => s!"UB {((reprStr u).splitOn ".").getLastD ""}"
  | .error e => s!"stop: {reprStr e}"

/-- What `main` with the body `b` gives in the checked semantics. -/
def chk (b : String) (pre : String := "") (t : Target := Target.rv64) : String :=
  match ElabTests.core (ElabTests.mainOf b pre) t >>= forTarget t with
  | .error e => s!"error: {e}"
  | .ok prog => outcome (Compiler.runChecked t prog 100000)

/-- What the graphs with the checks give for `main` with the body `b`. -/
def hard (b : String) (pre : String := "") (t : Target := Target.rv64) : String :=
  match ElabTests.core (ElabTests.mainOf b pre) t >>= forTarget t with
  | .error e => s!"error: {e}"
  | .ok prog => outcome (Compiler.Cfg.runProgram t (Compiler.Pipeline.toCfgChecked t prog) 100000)

/-- Both of them, when they agree. -/
def both (b : String) (pre : String := "") (t : Target := Target.rv64) : String :=
  let c := chk b pre t
  if c == hard b pre t then c else "the semantics and the graphs differ"

/-! ## Defined arithmetic is unchanged -/

#guard both "int x = 2147483647; return (x - 1 + 1 == x) + (-x < 0) + (x / -1 < 0);" = "exit 3"
#guard both "int x = -2147483647 - 1; return (x + 1 < 0) + (x % 2 == 0) + (x >> 31 == -1);" = "exit 3"
#guard both "unsigned x = 4294967295u; x += 2; return x + (1u << 31 != 0) + (-x != 0);" = "exit 3"
#guard both "int s = 0; for (int i = 0; i < 10; i++) s += i * i; return s % 200;" = "exit 85"
#guard both "int x = 2147483647; return (x - 1 + 1 == x) + (-x < 0);" "" Target.rv32 = "exit 2"
#guard both "long long a = 1; a <<= 62; return (int)(a >> 60);" "" Target.rv32 = "exit 4"

/-! ## Undefined arithmetic ends the program with status 134 -/

-- §6.5p5: the result is not representable
#guard both "int x = 2147483647; return x + 1;" = "exit 134"
#guard both "int x = -2147483647; return x - 2 != 0;" = "exit 134"
#guard both "int x = 65536; return x * x;" = "exit 134"
#guard both "int x = -2147483647 - 1; return -x != 0;" = "exit 134"
#guard both "int x = 2147483647; x++; return 0;" = "exit 134"
#guard both "int x = 2147483647; x += 1; return 0;" = "exit 134"
#guard both "long x = 9223372036854775807; return x + 1 != 0;" = "exit 134"
#guard both "long x = 2147483647; return x + 1 != 0;" "" Target.rv32 = "exit 134"
-- §6.5.5p5, §6.5.5p6
#guard both "int z = 0; return 1 / z;" = "exit 134"
#guard both "int z = 0; return 1 % z;" = "exit 134"
#guard both "unsigned z = 0; return 1u / z;" = "exit 134"
#guard both "int x = -2147483647 - 1, y = -1; return x / y != 0;" = "exit 134"
#guard both "int x = -2147483647 - 1, y = -1; return x % y;" = "exit 134"
-- §6.5.7p3, §6.5.7p4
#guard both "int n = 32; return 1 << n;" = "exit 134"
#guard both "int n = -1; return 1 >> n;" = "exit 134"
#guard both "int x = -1; return x << 1;" = "exit 134"
#guard both "int x = 1; return x << 31;" = "exit 134"
#guard both "int z = 0; return 1 / z;" "" Target.rv32 = "exit 134"
#guard both "int n = 32; return 1 << n;" "" Target.rv32 = "exit 134"

-- the plain semantics says which behaviour is undefined
#guard ElabTests.val "int x = 2147483647; return x + 1;" = "UB signedOverflow"
#guard ElabTests.val "int z = 0; return 1 / z;" = "UB divByZero"

-- the check comes when the operator is applied, after the side effects of
-- the operands
#guard both "return (g = 5, g) + (g / z);" "int g, z;" = "exit 134"
#guard both "return z && 1 / z;" "int z;" = "exit 0"
#guard both "return z ? 1 / z : 7;" "int z;" = "exit 7"

/-! ## Other undefined behaviour stays undefined -/

#guard chk "int a[2]; int *p = a + 3; return 0;" = "UB outOfBounds"
#guard chk "int x; return x;" = "UB uninitialized"

/-! ## Compilation (`Compiler.compileChecked`) -/

/-- Whether a source text compiles with run-time checks to a file that
starts as an ELF file does. -/
def compiles (src : String) (t : Target) : Bool :=
  match ElabTests.core src t >>= forTarget t with
  | .ok prog =>
    match Compiler.compileChecked t prog with
    | .ok o => o.file.take 4 == [0x7f, 0x45, 0x4c, 0x46]
    | .error _ => false
  | .error _ => false

#guard compiles "int main(void) { int x = 2147483647; return x + 1; }" Target.rv64
#guard compiles "int main(void) { int x = 2147483647; return x + 1; }" Target.rv32
#guard compiles "int g(int a, int b) { return a / b + (a << b); } int main(void) { return g(6, 3); }" Target.rv64
#guard compiles "int g(int a, int b) { return a / b + (a << b); } int main(void) { return g(6, 3); }" Target.rv32
#guard compiles "int main(void) { long long x = 1; return (int)(x * x / x); }" Target.rv32

end CheckedTests
