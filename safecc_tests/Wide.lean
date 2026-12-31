-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc

/-!
# Tests of 64-bit integers on RV32 (`safecc.Front.Wide`)

The lowered program, in the interpreter of the C semantics, must give
what the core program gives. (`scripts/difftest-run.sh` runs the
executables of the lowered programs of `tests/Run`.)
-/

namespace WideTests

open safecc safecc.Front safecc.C

/-- The core program of a source text for RV32. -/
def core (src : String) : Except String Program :=
  Id.run (elabFile Target.rv32 (fun _ => (none : Option String)) "main.c" (src ++ "\n"))

def outcome (r : Except Stop Int) : String :=
  match r with
  | .ok v => s!"exit {v}"
  | .error (.ub u) => s!"UB {((reprStr u).splitOn ".").getLastD ""}"
  | .error e => s!"stop: {reprStr e}"

/-- Whether what the added functions need has a bound (`Wide.memNeed`),
here for frames of 100 bytes. -/
def bounded (prog : Program) : Bool := (Wide.memNeed (fun _ => 100) prog).isSome

/-- What the core program of `main` with body `b` gives on RV32, if the
lowered program gives the same, the compiler takes it and the lowering is proved for
the program (`Wide.okProg`). -/
def val (b : String) (pre : String := "") : String :=
  match core (pre ++ " int main(void) { " ++ b ++ " }") with
  | .error e => s!"error: {e}"
  | .ok prog =>
    match Wide.lower Target.rv32 prog with
    | .error e => s!"error: {e}"
    | .ok low =>
      let r := outcome (runProgram Target.rv32 prog)
      let r' := outcome (runProgram Target.rv32 low)
      if r != r' then s!"the core program: {r}, the lowered program: {r'}"
      else if !Compiler.Select.supported Target.rv32 (Compiler.Pipeline.toCfgReg low) then
        "the lowered program has 64-bit integers in registers"
      else if !Wide.okProg .ilp32 prog then "okProg is false"
      else if !bounded prog then "no bound on the memory of the added functions"
      else r

/-- Whether lowering fails with a message that contains `frag`. -/
def rejects (src frag : String) : Bool :=
  match core src >>= Wide.lower Target.rv32 with
  | .error e => (e.splitOn frag).length > 1
  | .ok _ => false

/-! ## Constants, conversions (§6.3.1.3), the unary operators (§6.5.3.3) -/

#guard val "long long x = 0x123456789LL; return (int)(x >> 32) + (int)(x & 0xff);" = "exit 138"
#guard val "long long x = -1; unsigned long long y = (unsigned long long)x; return y == 0xffffffffffffffffULL;"
  = "exit 1"
#guard val "int i = -2; long long x = i; unsigned u = 4000000000u; long long y = u; \
            return x == -2 && y == 4000000000LL && (int)(y >> 31) == 1;" = "exit 1"
#guard val "signed char c = -3; unsigned short h = 65535; _Bool b = 1; long long x = c; \
            unsigned long long y = h; return (int)(x + (long long)y + b);" = "exit 65533"
#guard val "long long x = 0x1ff00000080LL; return (unsigned char)x + (_Bool)x + (short)(x >> 32);"
  = "exit 640"
#guard val "long long x = 5; return (int)-x + (int)~x + !x + 12;" = "exit 1"
#guard val "long long x = 0; return !x + (int)(-x == 0);" = "exit 2"

/-! ## Arithmetic (§6.5.5, §6.5.6), shifts (§6.5.7), bits (§6.5.10–§6.5.12) -/

#guard val "unsigned long long x = 0xffffffffULL; x = x + 1; return (int)(x >> 32) + (int)x;" = "exit 1"
#guard val "long long x = 0x100000000LL; x = x - 1; return (int)(x >> 28);" = "exit 15"
#guard val "unsigned long long x = 0xfedcba987ULL, y = 0x123456789ULL; x = x * y; \
            return (int)(x % 1000);" = "exit 367"
#guard val "long long x = -1000000000000LL, y = 7; return (int)(x / y % 1000) + (int)(x % y) + 900;"
  = "exit 42"
#guard val "unsigned long long x = 0xffffffffffffffffULL, y = 0x100000001ULL; \
            return (int)(x / y == 0xffffffffULL) + (int)(x % y);" = "exit 1"
#guard val "long long x = 1; x = x << 40; return (int)(x >> 38) + (int)(-x >> 62);" = "exit 3"
#guard val "unsigned long long x = 0x8000000000000000ULL; return (int)(x >> 63) + (int)(x >> 32 >> 30);"
  = "exit 3"
#guard val "unsigned long long x = 0xf0f0f0f0f0f0f0f0ULL, y = 0x00ff00ff00ff00ffULL; \
            return (int)((x & y) >> 56) + (int)((x | y) >> 60) + (int)((x ^ y) >> 48 & 0xff);" = "exit 30"

/-! ## Comparisons (§6.5.8, §6.5.9) -/

#guard val "long long a = -1, b = 1; unsigned long long c = a, d = b; \
            return (a < b) + 2 * (c < d) + 4 * (a <= b) + 8 * (c >= d) + 16 * (a != b) + 32 * (a == b);"
  = "exit 29"
#guard val "long long a = 0x100000000LL, b = 0xffffffffLL; return (a > b) + 2 * (a >= b) + 4 * (b > a);"
  = "exit 3"

/-! ## On words, without a call (`Wide.fastE`) -/

#guard val "unsigned long long x = 0xffffffffULL, y = 1; return (int)((x + y) >> 32) + 2 * ((x + y) > x) + \
            4 * ((y - x) > y) + 8 * (int)((y - x) >> 63);" = "exit 15"
#guard val "long long x = -5; int n = 40, k = 3; return (int)(x >> n) + (int)((x * 8) >> k) + 10 + \
            (int)((unsigned long long)x >> n >> 23) + (x >> 63 == -1);" = "exit 6"
#guard val "int i = -1; unsigned u = 0xffffffffu; long long x = -1; return (x == i) + 2 * (x == u) + 4 * (i < x + 1) + \
            8 * ((unsigned long long)u < (unsigned long long)i);" = "exit 13"
#guard val "unsigned long long x = 1ULL << 35; int r = 0; if (x >> 32) r += 1; if (!(x << 29)) r += 2; \
            while (x & 0xffffffff00000000ULL) { x >>= 1; r += 4; } return r + ((x ^ x) || (_Bool)(x >> 31)) * 32;" = "exit 51"

/-! ## Compound assignment (§6.5.16.2), increment and decrement -/

-- the left operand is evaluated once
#guard val "long long a[2] = { 1, 2 }; *f(a) += 5; *f(a + 1) <<= 33; \
            return n * 100 + (int)a[0] + (int)(a[1] >> 33);"
  "int n; long long *f(long long *p) { n++; return p; }" = "exit 208"
#guard val "long long x = 7; long long y = x++; long long z = --x; return (int)(x + y + z);" = "exit 21"
#guard val "int i = 3; i += 0x100000004LL; unsigned char c = 250; c += 0x100000007ULL; return i + c;"
  = "exit 8"
#guard val "unsigned long long u = 0; u--; u >>= 60; u *= 3; u /= 2; u %= 20; return (int)u;" = "exit 2"
#guard val "int i = 1; i <<= 3LL; i >>= 1ULL; return i << 2LL;" = "exit 16"

/-! ## Controlling expressions, `switch` (§6.8.4.2), pointers (§6.5.6p8) -/

#guard val "long long x = 0x100000000LL; int r = 0; if (x) r += 1; while (x) { x >>= 16; r += 2; } \
            return r + (x ? 100 : 0) + (x || r) + (x && r);" = "exit 8"
#guard val "return f(0) + f(0x100000000LL) + f(-1) + f(1) + f(2) + f(77);"
  "int f(long long x) { switch (x) { case 0: return 1; case 0x100000000LL: return 2; \
     case -1: return 3; case 1: case 2: return 5; default: return 6; } }" = "exit 22"
-- no default: no label matches
#guard val "long long x = 9; int r = 1; switch (x) { case 8: r = 2; } return r;" = "exit 1"
#guard val "int t[4] = { 1, 2, 3, 4 }; int *p = t; long long i = 2; p += i; \
            return p[-1LL] + *(t + i) + t[i + 1];" = "exit 9"
#guard val "int x = 5; unsigned long long u = (unsigned long long)&x; int *p = (int *)u; return *p;"
  = "exit 5"

/-! ## Objects: initializers (§6.7.9), structures, unions, calls -/

#guard val "return (int)(g >> 32) + (int)t[1] + (int)(s.v >> 40) + (int)(s.v & 0xf);"
  "long long g = 0x700000000LL; unsigned long long t[2] = { 1, 0xffffffff00000002ULL }; \
   struct { char c; long long v; } s = { 1, 0x30000000005LL };" = "exit 17"
#guard val "union { unsigned long long u; unsigned w[2]; unsigned char b[8]; } p; \
            p.u = 0x0102030405060708ULL; return p.b[0] + p.b[7] + (p.w[1] == 0x01020304u);" = "exit 10"
#guard val "return (int)(f(3, 0x100000000LL, -1) >> 32) + (int)g(f)(0, 1, 2);"
  "long long f(int a, long long b, short c) { return a + b + c; } \
   long long (*g(long long (*h)(int, long long, short)))(int, long long, short) { return h; }" = "exit 4"
#guard val "return sizeof(long long) + _Alignof(long long) + sizeof(struct s);"
  "struct s { char c; long long v; };" = "exit 32"

/-! ## Volatile objects of 64 bits (§6.7.3p7): two accesses, the low word first -/

#guard val "volatile long long v = 0x100000002LL; v += 0x300000001LL; return (int)(v >> 32) * 10 + (int)v;" = "exit 43"
#guard val "volatile unsigned long long v = 5, *p = &v; (*p)++; *p *= 3; return (int)v + (v == 18);" = "exit 19"
/- A pointer that becomes an integer, and a copy of a structure whose
alignment is below that of a word: the lowering is proved for both. -/
#guard val "struct { short a[2]; } s = {{1, 2}}, t; t = s; long long v = (unsigned long)&s != 0; \
  return (int)v + t.a[1];" = "exit 3"
/- A left operand of character type (§6.5.16.2p3), whose old value is the
result of a postfix operator (§6.5.2.4p2). -/
#guard val "signed char c = 5; int r = c++; c += 0x100000002LL; return r * 10 + c;" = "exit 58"

/-! ## Undefined behaviour stays that of the core program -/

-- the lowered program has some behaviour: only the core program is asked
#guard outcome (match core "int main(void) { long long x = 0x7fffffffffffffffLL; x = x + 1; return 0; }" with
  | .ok p => runProgram Target.rv32 p
  | .error _ => .ok 0) = "UB signedOverflow"

/-! ## With checks at run time

`Wide.lowered` with checks, in the checked semantics (`Compiler.runChecked`): it ends as the core program does there,
with the status 134 where an operator is undefined on its operands. The theorem is `Wide.lowered_behaves`. -/

/-- An event with its address counted from that of the first event: the functions that the lowering adds have addresses
too, so the objects are elsewhere in the lowered program. -/
def fromFirst (es : List Event) : List Event :=
  let a0 := match es.head? with
    | some (.vread a ..) | some (.vwrite a ..) => a
    | none => 0
  es.map fun
    | .vread a s x => .vread (a + 0x100000 - a0) s x
    | .vwrite a s x => .vwrite (a + 0x100000 - a0) s x

/-- What the core program gives with checks, and the number of its volatile accesses, if the program lowered with checks
gives the same status and the same accesses (`fromFirst`). -/
def chk (b : String) (pre : String := "") : String :=
  match core (pre ++ " int main(void) { " ++ b ++ " }") with
  | .error e => s!"error: {e}"
  | .ok prog =>
    let r := Compiler.runCheckedTrace Target.rv32 prog
    let r' := Compiler.runCheckedTrace Target.rv32 (Wide.lowered .ilp32 true prog)
    let out := outcome (r.map (·.1)) ++ (match r with
      | .ok (_, es) => if es.isEmpty then "" else s!", {es.length} events"
      | .error _ => "")
    let evs := fun (r : Except Stop (Int × List Event)) => reprStr (r.toOption.map (fromFirst ·.2))
    if outcome (r.map (·.1)) != outcome (r'.map (·.1)) || evs r != evs r' then
      s!"the core program: {out}, the lowered program: {outcome (r'.map (·.1))}, {evs r'}"
    else if !Wide.okProg .ilp32 prog then "okProg is false"
    else out

-- a volatile access of 64 bits is two of words in both programs, the low one first (§6.7.3p7): here a store,
-- a read, a store and a read; and one of 32 bits is one
#guard chk "volatile long long v = 0x100000002LL; v += 1; return (int)v;" = "exit 3, 8 events"
#guard chk "volatile int v = 2; v += 1; return v;" = "exit 3, 4 events"
#guard chk "volatile unsigned long long a[2]; int i = 0; a[i++] = 7; a[i--] = 0x500000000ULL; return (int)(a[1] >> 32) + (int)a[0] + i;" = "exit 12, 8 events"
#guard chk "volatile double d = 1.5; d *= 2; return (int)d;" = "exit 3, 8 events"
#guard (match core "int main(void) { volatile long long v = -2; return (int)v + 2; }" with
  | .ok p => (Compiler.runCheckedTrace Target.rv32 (Wide.lowered .ilp32 true p)).toOption.map fun r => r.2.map fun
    | .vread a s x => (false, a % 8, s, x)
    | .vwrite a s x => (true, a % 8, s, x)
  | .error _ => none) == some [(true, 0, 4, 4294967294), (true, 4, 4, 4294967295),
    (false, 0, 4, 4294967294), (false, 4, 4, 4294967295)]

/-- The two functions for `max` and `min`, and values that the compiler cannot know. -/
def lims : String := "long long max = 0x7fffffffffffffffLL, min = -0x7fffffffffffffffLL - 1, one = 1, zero = 0; "

-- additive and multiplicative operators, at the limits and one past them (§6.5p5, §6.5.5p5, §6.5.5p6)
#guard chk "return (int)((max - one + one) >> 60);" lims = "exit 7"
#guard chk "return (int)(max + one);" lims = "exit 134"
#guard chk "return (int)(min + one >> 60) + 9;" lims = "exit 1"
#guard chk "return (int)(min - one);" lims = "exit 134"
#guard chk "return (int)(zero - min);" lims = "exit 134"
#guard chk "return (int)((min / 2 * 2) >> 60) + 9;" lims = "exit 1"
#guard chk "return (int)((max / 3) * 4);" lims = "exit 134"
#guard chk "return (int)(min * -one);" lims = "exit 134"
#guard chk "return (int)((0x100000000LL * one) * (0x80000000LL * one));" lims = "exit 134"
#guard chk "return (int)(((0x100000000LL * one) * (-0x80000000LL * one)) >> 60) + 9;" lims = "exit 1"
#guard chk "return (int)(one / zero);" lims = "exit 134"
#guard chk "return (int)(one % zero);" lims = "exit 134"
#guard chk "return (int)(min / -one);" lims = "exit 134"
#guard chk "return (int)(min % -one);" lims = "exit 134"
#guard chk "unsigned long long u = 7, z = zero; return (int)(u / z);" lims = "exit 134"
#guard chk "unsigned long long u = 7, z = zero; return (int)(u % z);" lims = "exit 134"
-- also where no word of the value needs the quotient
#guard chk "return ((unsigned long long)(unsigned)((int)one / (int)zero) >> 32) == 0;" lims = "exit 134"
#guard chk "unsigned long long u = 7; return (int)((u - 8) >> 60) + (int)(u * u);" lims = "exit 64"
-- `-` (§6.5.3.3p3)
#guard chk "return (int)-min;" lims = "exit 134"
#guard chk "return (int)(-max >> 60) + 9 + (int)-zero;" lims = "exit 1"
#guard chk "unsigned long long u = min; return (int)(-u >> 60);" lims = "exit 8"
-- shifts (§6.5.7p3, §6.5.7p4), also by a count of 64 bits whose low word is one that is defined
#guard chk "return (int)(one << 62 >> 60);" lims = "exit 4"
#guard chk "return (int)(one << 63 >> 60);" lims = "exit 134"
#guard chk "return (int)(-one << 1);" lims = "exit 134"
#guard chk "return (int)(one << 64);" lims = "exit 134"
#guard chk "return (int)(one >> -1);" lims = "exit 134"
#guard chk "return (int)(one >> (0x100000001LL * one));" lims = "exit 134"
#guard chk "return (int)((unsigned long long)one << (0x100000001LL * one));" lims = "exit 134"
#guard chk "return 1 << (0x100000001LL * one);" lims = "exit 134"
#guard chk "return 1 << (one + 2);" lims = "exit 8"
#guard chk "unsigned u = 1; u <<= 0x100000001LL * one; return u;" lims = "exit 134"
-- compound assignment (§6.5.16.2) in both forms, and `++` and `--` (§6.5.2.4p2)
#guard chk "max += one; return 1;" lims = "exit 134"
#guard chk "max -= one; return (int)(max & 0xff);" lims = "exit 254"
#guard chk "min -= one; return 1;" lims = "exit 134"
#guard chk "one <<= 62; return (int)(one >> 60);" lims = "exit 4"
#guard chk "one <<= 63; return 1;" lims = "exit 134"
#guard chk "min <<= zero; return 1;" lims = "exit 134"
#guard chk "one >>= 64; return 1;" lims = "exit 134"
#guard chk "min >>= 0x100000001LL * one; return 1;" lims = "exit 134"
#guard chk "min >>= 60; return (int)min + 9;" lims = "exit 1"
#guard chk "unsigned long long u = max; u <<= 1; u >>= 61 * one; return (int)u;" lims = "exit 7"
#guard chk "unsigned long long u = 1; u >>= -one; return 1;" lims = "exit 134"
#guard chk "long long x; x <<= one / zero; return 1;" lims = "exit 134"
#guard chk "long long *p = &max; *p += 1; return 1;" lims = "exit 134"
#guard chk "unsigned long long u = 0xffffffff, *p = &u; *p += one; *p -= 2; return (int)(u >> 28);" lims = "exit 15"
#guard chk "unsigned long long u = 0, *p = &u; *p -= one; return (int)(u >> 60);" lims = "exit 15"
#guard chk "long long *p = &max; *p ^= -1; *p |= 5; *p &= 0xff; return (int)max;" lims = "exit 5"
#guard chk "long long *p = &min; *p -= 1; return 1;" lims = "exit 134"
#guard chk "long long *p = &max; return (int)(*p)++;" lims = "exit 134"
#guard chk "long long *p = &max, x = (*p)--; return (int)(x - *p) * 10 + (int)(max & 15);" lims = "exit 24"
#guard chk "long long *p = &one; *p /= zero; return 1;" lims = "exit 134"
#guard chk "int i = 5; i *= max; return i;" lims = "exit 134"
#guard chk "int i = 5; i += one; i -= 3 * one; return i;" lims = "exit 3"
-- the right operand comes before the old value: the program ends in it, though the object has no value (§6.5.16.2p3)
#guard chk "long long x; x += one / zero; return 1;" lims = "exit 134"
#guard chk "int x; x += one / zero; return 1;" lims = "exit 134"
#guard chk "max -= set(); return (int)max;" (lims ++ "int set(void) { max = 9; return 2; }") = "exit 7"
-- the events until then
#guard chk "v = 3; v = v + 1; x = max + v; v = 9; return 1;" (lims ++ "volatile int v; long long x;") =
  "exit 134, 4 events"
-- in a condition, a call and a `switch`
#guard chk "if (max + one) return 1; return 2;" lims = "exit 134"
#guard chk "return (int)f(max, one);" (lims ++ "long long f(long long a, long long b) { return a + b; }") = "exit 134"
#guard chk "switch (min - one) { case 0: return 1; default: return 2; }" lims = "exit 134"

/-! ## The functions that are added -/

-- a program without 64-bit integers gets no function
#guard (match core "int main(void) { return 3; }" >>= Wide.lower Target.rv32 with
  | .ok p => p.funs.length
  | .error _ => 0) = 1

/-- Whether `lower` leaves the program as it is (`Wide.narrowProg`). -/
def narrow (src : String) : Bool :=
  match core src with
  | .ok p => Wide.narrowProg Target.rv32.dataModel p
  | .error _ => false

-- an object or a member of 64 bits is no reason to lower, an access or a constant is
#guard narrow "struct s { long long x; int y; } a, b; long long g; int main(void) { a = b; return a.y; }"
#guard !narrow "long long g; int main(void) { g = 5; return 0; }"
#guard !narrow "long long g = 5; int main(void) { return 0; }"
#guard !narrow "int main(void) { return 1LL != 2; }"
#guard !narrow "int f(long long x) { return 0; } int main(void) { return 0; }"

/-! ## The safe profile

What the theorems `Safe.compileSafe_wide` and `Safe.compileBounded_wide` ask of a program, by computation. The check is
asked of the core program with the empty functions in front, not of the lowered one. -/

/-- Whether the lowering changes the program, and all hypotheses about it hold. -/
def profile (src : String) : Bool :=
  let T := Target.rv32
  match core src with
  | .error _ => false
  | .ok p =>
    let low := Wide.lowered .ilp32 true p
    let q := Wide.withAdded T p true
    Wide.changes T p && Wide.okProg .ilp32 p && p.composites.all (·.tag != Wide.tag) &&
      decide (low.funs.map (·.name)).Nodup && (Safe.check T q).isOk &&
      match Compiler.compileChecked T low with
      | .ok o =>
        let U := Wide.userPlatform T p (Compiler.Stk.stackPlatform o.pf o.top) true
        (startProgram T low U).isOk && Safe.bounded T q U o.top
      | .error _ => false

#guard profile "int main(void) { long long x = 5; x = x * 3; return (int)(x / 2); }"
#guard profile "static unsigned long long s = 3; static unsigned long long f(unsigned long long p) { return p + 1; } int main(void) {
  s <<= 4; s = f(s); return (int)s; }"
-- the hypotheses can fail: an uninitialized object, a function that calls itself (no bound), a volatile object
#guard !profile "int main(void) { long long x; return (int)x; }"
#guard !profile "static long long f(long long x) { return x > 0 ? f(x - 1) : 0; } int main(void) { return (int)f(3); }"
#guard !profile "volatile long long v; int main(void) { return (int)v; }"

/-! ## Refused -/

#guard rejects "int __safecc_ll_add(int x) { return x; } int main(void) { return __safecc_ll_add(1); }"
  "are reserved"

end WideTests
