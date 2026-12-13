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
  match ElabTests.core (ElabTests.mainOf b pre) t >>= (forTarget t · true) with
  | .error e => s!"error: {e}"
  | .ok prog => outcome (Compiler.runChecked t prog 100000)

/-- What the graphs with the checks give for `main` with the body `b`. -/
def hard (b : String) (pre : String := "") (t : Target := Target.rv64) : String :=
  match ElabTests.core (ElabTests.mainOf b pre) t >>= (forTarget t · true) with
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

/-! ## 64-bit integers on RV32 (`Front.Wide.checks`)

The program on the target with 32-bit registers, where arithmetic on
`long long` is calls of functions on two words: with checks, it exits
with status 134 exactly when the interpreter reports undefined
arithmetic for the core program, and otherwise as the core program
does. -/

/-- Whether the checked semantics of the program lowered for RV32 agrees
with the plain semantics of the core program: the same exit status, or
134 for undefined arithmetic. -/
def wide (b : String) (pre : String := "") : Bool :=
  let c := both b pre Target.rv32
  match ElabTests.val b pre Target.rv32 with
  | "UB signedOverflow" | "UB divByZero" | "UB divOverflow" | "UB shiftCount"
  | "UB shiftOverflow" => c == "exit 134"
  | r => c == r && (r.splitOn "exit ").length == 2

/-- `a op b` on `long long` objects, and `-a`; the result folded to a
status below 128. -/
def wideOp (op : String) (a b : String) : Bool :=
  wide s!"long long r = a {op} b; return (int)((r ^ (r >> 32)) & 127);"
    s!"long long a = {a}, b = {b};"

def wideU (op : String) (a b : String) : Bool :=
  wide s!"unsigned long long r = a {op} b; return (int)((r ^ (r >> 32)) & 127);"
    s!"unsigned long long a = {a}, b = {b};"

def llMax : String := "9223372036854775807LL"
def llMin : String := "(-9223372036854775807LL - 1)"

-- §6.5p5: sums and differences at the ends of the range
#guard wideOp "+" llMax "0" && wideOp "+" llMax "1" && wideOp "+" llMin "-1" && wideOp "+" llMin llMax
#guard wideOp "+" "4294967295LL" "1" && wideOp "+" "-1" "1" && wideOp "+" llMin llMin
#guard wideOp "-" llMin "1" && wideOp "-" llMin "0" && wideOp "-" "0" llMin && wideOp "-" "-1" llMin
#guard wideOp "-" llMax "-1" && wideOp "-" llMax llMax && wideOp "-" "-2" llMax && wideOp "-" "-1" llMax
-- products around 2^63
#guard wideOp "*" "3037000499LL" "3037000499LL" && wideOp "*" "3037000500LL" "3037000500LL"
#guard wideOp "*" "4294967296LL" "2147483647LL" && wideOp "*" "4294967296LL" "2147483648LL"
#guard wideOp "*" "4294967296LL" "-2147483648LL" && wideOp "*" "4294967296LL" "-2147483649LL"
#guard wideOp "*" llMin "1" && wideOp "*" llMin "-1" && wideOp "*" "-1" llMin && wideOp "*" llMax "-1"
#guard wideOp "*" "4611686018427387904LL" "-2" && wideOp "*" "4611686018427387904LL" "2"
#guard wideOp "*" "-4611686018427387905LL" "2" && wideOp "*" "0" llMin && wideOp "*" "-3" "-5"
-- §6.5.5p5, §6.5.5p6
#guard wideOp "/" "7" "0" && wideOp "%" "7" "0" && wideOp "/" llMin "-1" && wideOp "%" llMin "-1"
#guard wideOp "/" llMin "1" && wideOp "%" llMin "2" && wideOp "/" llMax "-1" && wideOp "/" "-7" "2"
#guard wideU "/" "7" "0" && wideU "%" "7" "0" && wideU "/" "18446744073709551615ULL" "3"
#guard wideU "+" "18446744073709551615ULL" "1" && wideU "*" "18446744073709551615ULL" "18446744073709551615ULL"
-- §6.5.7p3, §6.5.7p4
#guard wideOp "<<" "1" "62" && wideOp "<<" "1" "63" && wideOp "<<" "1" "64" && wideOp "<<" "1" "-1"
#guard wideOp "<<" "-1" "0" && wideOp "<<" "0" "63" && wideOp "<<" "4294967295LL" "31"
#guard wideOp "<<" "4294967295LL" "32" && wideOp "<<" "1" "4294967296LL" && wideOp "<<" llMax "0"
#guard wideOp ">>" llMin "63" && wideOp ">>" llMin "64" && wideOp ">>" "-1" "-1" && wideOp ">>" "5" "4294967297LL"
#guard wideU "<<" "18446744073709551615ULL" "63" && wideU "<<" "1" "64" && wideU ">>" "1" "64"
#guard wideU ">>" "18446744073709551615ULL" "63" && wideU "<<" "1" "18446744073709551615ULL"
-- §6.5.3.3p3, §6.5.16.2p3, §6.5.2.4p2
#guard wide "long long r = -a; return (int)(r & 1);" s!"long long a = {llMin};"
#guard wide "long long r = -a; return (int)(r & 1);" s!"long long a = {llMax};"
#guard wide "unsigned long long r = -a; return (int)(r & 1);" "unsigned long long a = 1;"
#guard wide "a += 1; return (int)(a & 1);" s!"long long a = {llMax};"
#guard wide "a -= 1; return (int)(a & 1);" s!"long long a = {llMax};"
#guard wide "a++; return (int)(a & 1);" s!"long long a = {llMax};"
#guard wide "--a; return (int)(a & 1);" s!"long long a = {llMin};"
#guard wide "x *= b; return x & 1;" "int x = 2147483647; long long b = 4294967298LL;"
#guard wide "x *= b; return x & 1;" "int x = 2147483647; long long b = 4294967299LL;"
-- a count that is a 64-bit integer, for an operand in a register
#guard wide "return x << n;" "int x = 1; long long n = 4;"
#guard wide "return x << n;" "int x = 1; long long n = 4294967296LL;"
#guard wide "return x >> n;" "int x = 1; long long n = -1;"
#guard wide "return x >> n;" "int x = 1; unsigned long long n = 2147483648ULL;"
#guard wide "x <<= n; return x;" "int x = 1; long long n = 4294967298LL;"
#guard wide "x <<= n; return x;" "int x = 1; long long n = 2;"
-- without checks the lowered program has some defined behaviour there
#guard (match ElabTests.core "long long a = 9223372036854775807LL; int main(void) { a += 1; return a < 0; }"
      Target.rv32 >>= forTarget Target.rv32 with
  | .ok prog => outcome (Compiler.runChecked Target.rv32 prog 100000) == "exit 1"
  | .error _ => false)

/-! ## Other undefined behaviour stays undefined -/

#guard chk "int a[2]; int *p = a + 3; return 0;" = "UB outOfBounds"
#guard chk "int x; return x;" = "UB uninitialized"

/-! ## Compilation (`Compiler.compileChecked`) -/

/-- Whether a source text compiles with run-time checks to a file that
starts as an ELF file does. -/
def compiles (src : String) (t : Target) : Bool :=
  match ElabTests.core src t >>= (forTarget t · true) with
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
