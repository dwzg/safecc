-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.EndToEndEval

/-!
# The evaluator of the surface semantics

What `runSource` says of small programs: the value, or the reason why there
is none, in `main` and in a call, whose meaning has no reason for a lack of
fuel or depth (`evalProg`). `scripts/difftest-surface.sh` runs it on whole
programs.
-/

namespace SurfaceTests

open safecc safecc.Front safecc.Front.Sem

/-- What the program `src` gives with the fuel `fuel` and the depth `d`. -/
def run (src : String) (t : Target := Target.rv64) (fuel : Nat := 1000) (d : Nat := 20) : String :=
  match Id.run (safecc.Front.parseFile t (fun _ => (none : Option String)) "t.c" src) with
  | .error e => s!"syntax: {e}"
  | .ok tu =>
    match runSource t "t.c" tu {} fuel d 100000 with
    | .ok (_, v, _) => toString v.toInt
    | .error (.reject e) => s!"rejected: {e}"
    | .error .start => "start"
    | .error .outside => "outside"
    | .error .wide => "wide"
    | .error .main => "main"
    | .error (.why (.err (.ub u))) => s!"undefined: {u.clause}"
    | .error (.why (.err .unseq)) => "undefined: unsequenced"
    | .error (.why (.err .room)) => "room"
    | .error (.why (.err .clobbered)) => "clobbered"
    | .error (.why (.halt .fuel)) => "fuel"
    | .error (.why (.halt .stuck)) => "stuck"

def fact : String :=
  "int f(int n) { return n < 2 ? 1 : n * f(n - 1); } int main(void) { return f(10) - 3628000; }\n"

#guard run fact == "800"
#guard run fact Target.rv32 == "800"
-- too little depth, or fuel, for the calls: not a lack of room, nor undefined
#guard run fact (d := 9) == "fuel"
#guard run fact (d := 10) == "800"
#guard run fact (fuel := 3) == "fuel"
#guard run "int main(void) { for (;;) ; }\n" == "fuel"
#guard run "int f(void) { return f() + 1; } int main(void) { return f(); }\n" == "fuel"
-- the frames of the calls do not fit
#guard run "int f(int n) { int a[1000000]; a[0] = n; return f(n + 1) + a[0]; } int main(void) { return f(0); }\n"
  == "room"
-- undefined behaviour, in a call and in main
#guard run "int f(int x) { return x + 1; } int main(void) { return f(2147483647); }\n" == "undefined: 6.5p5"
#guard run "int main(void) { int i = 1; return i++ + i; }\n" == "undefined: unsequenced"
#guard run "int f(int x) { if (x) return 1; } int main(void) { return f(0); }\n" == "undefined: 6.9.1p12"
-- `main` without a return statement (§5.1.2.2.3p1), and with parameters (§5.1.2.2.1p2)
#guard run "int main(void) { }\n" == "0"
#guard run "int main(int argc, char **argv) { return argc + (argv[0] == 0) + 5; }\n" == "6"
-- floating types: the storage of the operations is computed (`fpStore`)
#guard run "double d = 0.5; int main(void) { d = d * 3 + 1; return d * 2; }\n" == "5"
-- `offsetof` (§7.19p3) in an expression that is evaluated and in a `static`
-- initializer: an element of an array has an offset, although the null
-- pointer is not moved there (§6.5.6p8)
def offRun (e : String) : String :=
  "#include <stddef.h>\nstruct s { char c; int x[3]; }; " ++ e ++ "\n"
#guard run (offRun "int main(void) { return offsetof(struct s, x[2]); }") == "12"
#guard run (offRun "int main(void) { return offsetof(struct s, x[2]); }") Target.rv32 == "12"
#guard run (offRun "int f(int n) { return n + (int)offsetof(struct s, x[1]); } int main(void) { return f(1); }") == "9"
#guard run (offRun "size_t n = offsetof(struct s, x[2]); int main(void) { return n; }") == "12"
-- another pointer made from the null pointer has no value
#guard run (offRun "int main(void) { return (int)(long)&((struct s *)0)->x[2]; }") == "undefined: 6.5.6p8"
-- a floating value compared with 0 before the program starts (§6.5.3.3p5,
-- §6.5.13p3, §6.5.14p3, §6.5.15p4, §6.6p8): a zero of either sign is 0, a NaN is not
#guard run ("static double a = !0.0; static int b = !-0.0f + 2 * !0.5, c = (0.0 / 0.0 && 1e-300L) + 4 * (0.0 || 0), d = 0.5 ? 7 : 9;\n" ++
  "static float e = 0.0L ? 1 : 2.5; int main(void) { return (a == 1) + 10 * b + 100 * c + 1000 * d + 10000 * (e == 2.5f); }\n") == "17111"

-- the lvalue of a compound assignment is evaluated once (§6.5.16.2p3), so its
-- `p++` is no second access to `p`; with the right operand it is unsequenced
#guard run "double a[2] = {1, 2}; int main(void) { double *p = a; *p++ += 2.5; return a[0] * 10 + (p - a); }\n" == "36"
#guard run "int a[2] = {3, 4}; int main(void) { int i = 0; a[i++] *= 2.5; a[i--] -= 0.5; return a[0] * 10 + a[1] + i; }\n"
  == "73"
#guard run "double y[2] = {1, 2}, x[2] = {3, 4}; int main(void) { double *p = y, *q = x; *p++ += *q++ -= 2; return y[0] * 10 + x[0]; }\n"
  == "21"
#guard run "double a[2]; int main(void) { int i = 0; a[i++] += i; return 0; }\n" == "undefined: unsequenced"
#guard run "double a[2]; int main(void) { double *p = a; *p++ += p - a; return 0; }\n" == "undefined: unsequenced"
#guard run "double a[2]; int main(void) { double *p = a; *p++ += a[0]++ ? 1 : 2; return 0; }\n" == "undefined: unsequenced"
#guard run "double a[3]; double *f(void) { return a + 1; } int main(void) { *f() += 2; (*f())++; double r = a[1]--; return r * 10 + a[1]; }\n"
  == "32"
-- calls in both operands: their addresses are kept in objects of the function
#guard run "double a[2], b[2]; int f(void) { return 1; } int main(void) { a[f()] += b[f()] += f(); return a[1] * 10 + b[1]; }\n" == "11"
#guard run "double a[2]; int main(void) { double *p = a; *p++ += a[0] = 1; return 0; }\n" == "undefined: unsequenced"
-- a bit-field in what its lvalue reads (§6.5.16p3)
#guard run "struct t { unsigned n : 12; } v[2]; int main(void) { v[v[0].n].n = 257; return v[0].n * 10 + v[1].n; }\n"
  == "2570"
#guard run "struct t { unsigned n : 12; } v[2]; int main(void) { v[v[0].n].n = v[0].n++; return 0; }\n"
  == "undefined: unsequenced"
-- 64-bit integers on RV32: from less memory than the executable has
-- (`Wide.userPlatform`)
def square : String := "int main(void) { long long x = 3000000000; return x * x / 1000000000000000000; }\n"
#guard run square == "9"
#guard run square Target.rv32 == "9"
#guard run "volatile long long x = 7; int main(void) { return x; }\n" == "7"
#guard run "volatile long long x = 7; int main(void) { return x; }\n" Target.rv32 == "7"
-- outside the fragment
#guard run "int main(void) { register int a[2]; return 0; }\n" == "outside"

/-! ## Devices (§5.1.2.3p6, §6.7.3p7)

The registers answer something else after each access, so a program that gets the history wrong gets other values. Each program
gives its value and its accesses; `C.runTrace`, the interpreter of the core language, has to give the same. -/

open safecc.C in
/-- Ten bytes of registers at 0x10000000 and sixteen of 32-bit registers at 0x10001000. An answer is made of the number of accesses
before, the value last written, the address and the size. -/
def board : Compiler.Layout :=
  { devices := [(0x10000000, 10), (0x10001000, 16)]
    accepts := fun a n => if a < 0x10001000 then n == 1 else n == 4 && a % 4 == 0
    input := fun evs a n => evs.length + 3 * a + n + 10 * ((evs.reverse.findSome? fun e => match e with
      | .vwrite _ _ v => some v
      | _ => none).getD 0) }

/-- The value and the accesses to devices in the surface semantics. -/
def drive (t : Target) (src : String) : Except String (Int × List C.Event) :=
  match Id.run (safecc.Front.parseFile t (fun _ => (none : Option String)) "t.c" src) with
  | .error e => .error s!"syntax: {e}"
  | .ok tu =>
    match runSource t "t.c" tu board 1000 20 100000 with
    | .ok (o, v, m) => .ok (v.toInt, C.Interp.deviceEvents o.pf m.events.reverse)
    | .error (.why (.err (.ub u))) => .error s!"undefined: {u.clause}"
    | .error (.why (.err .unseq)) => .error "undefined: unsequenced"
    | .error .outside => .error "outside"
    | .error _ => .error "no value"

/-- The same in the core language. -/
def driveCore (t : Target) (src : String) : Except String (Int × List C.Event) :=
  match Id.run (safecc.Front.parseFile t (fun _ => (none : Option String)) "t.c" src) with
  | .error e => .error s!"syntax: {e}"
  | .ok tu =>
    match Elab.elabProgram t [("t.c", tu)] with
    | .error e => .error e
    | .ok p =>
      let pf := board.platform fun _ => 0
      match C.runTrace t p pf (fuel := 100000) with
      | .ok (v, evs) => .ok (v, C.Interp.deviceEvents pf evs)
      | .error _ => .error "no value"

def drivers : List String := [
  -- reads and writes, with values that depend on the order
  "#define R(i) (*(volatile unsigned char *)(0x10000000 + (i)))
int main(void) { int a = R(5); R(0) = 7; int b = R(5); R(1) = a + b; return a * 256 + b + R(1); }\n",
  -- `op=`, `++` and `--`: one read, one write (§6.5.16.2p3)
  "#define W(i) (*(volatile unsigned *)(0x10001000 + 4 * (i)))
int main(void) { W(0) = 5; W(1) |= 2; W(2)++; int r = W(3)--; r += (W(0) += 3) & 255; return r & 0xffff; }\n",
  -- the members of a structure, and its bit-fields by their unit
  "struct r { volatile unsigned en : 1, : 3, mode : 4; volatile unsigned data; };
int main(void) { struct r *p = (struct r *)0x10001000; p->data = 9; p->mode = 3; p->en ^= 1; int m = p->mode++; return m * 100 + (p->data & 63); }\n",
  -- a signed type, `_Bool`-valued tests, a call and a loop whose way depends on the answers
  "static int get(unsigned a) { return *(volatile signed char *)a; }
int main(void) { int n = 0; unsigned a = 0x10000003; while (get(a) & 3) { n++; if (get(a + 1) < 0) n += 10; } return n * 2 + (get(a) != 0); }\n",
  -- an array of registers: by index, by a pointer that walks through it, and in a structure
  "struct g { volatile unsigned r[4]; }; static unsigned sum(volatile unsigned *p, volatile unsigned *e) { unsigned s = 0; while (p < e) s += *p++; return s; }
int main(void) { volatile unsigned *p = (volatile unsigned *)0x10001000; for (int i = 0; i < 4; i++) p[i] = i; ((struct g *)p)->r[2] += 1; return sum(p, p + 4) & 0x7fff; }\n",
  -- an object of the program next to a register, and a pointer kept at file scope
  "static volatile unsigned *const uart = (volatile unsigned *)0x10001004; static volatile int x = 4;
int main(void) { x += 1; *uart = x; x = *uart & 15; return x + (*uart & 7); }\n"]

#guard drivers.all fun p => [Target.rv64, Target.rv32].all fun t =>
  match drive t p, driveCore t p with
  | .ok (v, l), .ok (w, k) => v == w && l == k && l.length ≥ 3
  | _, _ => false
-- what is undefined: another size than the register has, no register, an address that is not aligned, an access that is not
-- volatile, arithmetic on the address that leaves the region or goes past its end by an access (§6.5.3.2p4, §6.3.2.3p7,
-- §6.5.6p8); and two unsequenced accesses to one register (§6.5p2)
#guard ["*(volatile unsigned short *)0x10001000", "*(volatile unsigned char *)0x10000100", "*(volatile unsigned *)0x10001002",
  "*(unsigned *)0x10001000", "((volatile unsigned *)0x10001000)[4]", "((volatile unsigned *)0x10001000)[5]",
  "((volatile unsigned *)0x10001000)[-1]",
  "*(volatile unsigned *)0x10001000 + *(volatile unsigned *)0x10001000"].all fun e =>
  match drive .rv64 s!"int main(void) \{ return {e}; }\n" with
  | .error e => e.startsWith "undefined"
  | .ok _ => false
/-- What the expression `e` over the first 32-bit register `p`, and `u` of the other region, gives in both semantics, without an
access. -/
def onRegion (t : Target) (e : String) : Option Int :=
  let src := s!"int main(void) \{ volatile unsigned *p = (volatile unsigned *)0x10001000; volatile unsigned char *u =
    (volatile unsigned char *)0x10000000; int x = 0; (void)u; (void)x; return {e}; }\n"
  match drive t src, driveCore t src with
  | .ok (v, []), .ok (w, []) => if v == w then some v else none
  | _, _ => none

-- a region of a device is like an array: arithmetic inside it and to one past its end, distance and order (§6.5.6p8, p9, §6.5.8p5)
#guard [Target.rv64, Target.rv32].all fun t =>
  [("(unsigned long)(p + 4) - 0x10001000", 16), ("p + 4 - p", 4), ("p - (p + 3)", -3), ("(p + 4) - 4 == p", 1), ("p < p + 1", 1),
    ("p + 4 <= p", 0), ("&p[2] > &p[1]", 1), ("(++p, p++, p--, p -= 1, (unsigned long)p & 15)", 0), ("(int)(&u[10] - u)", 10)].all
    fun (e, v) => onRegion t e == some v
-- it is undefined to leave the region, also where the address computed modulo the address space lies in it, and to compare or
-- subtract across regions, or with an object; and a distance that is no whole number of elements
#guard [Target.rv64, Target.rv32].all fun t =>
  ["p + 5 != p", "p - 1 != p", "p < (volatile unsigned *)u", "(volatile unsigned *)u - p", "(void *)p < (void *)&x",
    "p + 0x40000000u != p", "p - 0x80000000u != p", "(volatile unsigned *)0x10001002 - p", "(volatile unsigned *)0 + 1 != p"].all
    fun e => onRegion t e == none
-- two registers are two objects
#guard (drive .rv64 "int main(void) { return *(volatile unsigned *)0x10001000 + *(volatile unsigned *)0x10001004; }\n").isOk

/-! ## Volatile objects with an initializer in a block (§6.7.9, §6.7.3p7)

The accesses to all volatile objects, in the surface semantics and in the core language: `volInits` of
`safecc_tests/Sem.lean` says which they are in the core language. -/

/-- The accesses, each with its address as the number of the object among those accessed before. -/
def numbered (evs : List C.Event) : List (Bool × Nat × Nat × Int) :=
  let l := evs.map fun e => match e with
    | .vread a n v => (false, a, n, v)
    | .vwrite a n v => (true, a, n, v)
  let as := l.foldl (fun as e => if as.contains e.2.1 then as else as ++ [e.2.1]) []
  l.map fun (w, a, n, v) => (w, as.idxOf a, n, v)

/-- The value and the accesses in the surface semantics, if the core language has the same. -/
def accesses (t : Target) (src : String) : Option (Int × List (Bool × Nat × Nat × Int)) :=
  match Id.run (safecc.Front.parseFile t (fun _ => (none : Option String)) "t.c" src) with
  | .error _ => none
  | .ok tu =>
    match runSource t "t.c" tu {} 1000 20 100000, Elab.elabProgram t [("t.c", tu)] with
    | .ok (_, v, m), .ok p =>
      match C.runTrace t p (fuel := 100000) with
      | .ok (w, evs) =>
        let r := (v.toInt, numbered m.events.reverse)
        if r == (w, numbered evs) then some r else none
      | .error _ => none
    | _, _ => none

/-- Programs, with the value and the number of accesses on RV64 and on RV32. -/
def volInits : List (String × Int × Nat × Nat) := [
  ("int main(void) { volatile int a = 1; return a; }\n", 1, 2, 2),
  -- the zeros of the elements and members that a list leaves out are stored too (§6.7.9p21)
  ("int main(void) { volatile short a[3] = {[1] = 7}; return a[2]; }\n", 0, 4, 4),
  ("struct s { int x; unsigned char y; long z; }; int main(void) { volatile struct s a = {300}; return a.y; }\n", 0, 4, 4),
  ("int main(void) { volatile double d[2] = {1}; volatile long long q[2] = {-1}; return q[0] + 1; }\n", 0, 5, 10),
  ("struct s { int x; int b : 3; }; int main(void) { volatile struct s a = {1}; return a.x; }\n", 1, 6, 6),
  -- a string literal, an initializer that is overridden, a union, volatile objects in the list
  ("int main(void) { volatile char s[5] = \"ab\"; return s[1]; }\n", 98, 6, 6),
  ("int main(void) { volatile int a[1] = {1, [0] = 2}; return a[0]; }\n", 2, 3, 3),
  ("union u { short a; int b; }; int main(void) { volatile union u x = {.b = 5}; return x.b; }\n", 5, 2, 2),
  ("static volatile int v = 3; int main(void) { volatile int a[2] = {v, v}; return a[1]; }\n", 3, 5, 5),
  -- a structure as a whole (§6.7.9p13), and an object that is not volatile
  ("struct s { int x; }; static struct s g = {4}; int main(void) { volatile struct s a = g; int b[2] = {1}; return a.x + b[1]; }\n",
    4, 1, 1)]
#guard volInits.all fun (src, v, n, k) =>
  (accesses .rv64 src).map (fun r => (r.1, r.2.length)) == some (v, n) &&
    (accesses .rv32 src).map (fun r => (r.1, r.2.length)) == some (v, k)

/-! ## Volatile objects of type `long double` (§6.7.3p7)

Each read and each store is two accesses of 8 bytes, the low half first, and on RV32 each of them two of 4. -/

/-- Programs, with the value and the accesses on RV64: whether it is a store, the number of the half among those
accessed before, the size and the bits. -/
def volLds : List (String × Int × List (Bool × Nat × Nat × Int)) := [
  ("volatile long double g = 3; int main(void) { return g; }\n", 3,
    [(false, 0, 8, 0), (false, 1, 8, 0x4000800000000000)]),
  -- the value of an assignment is not read back (§6.5.16p3)
  ("volatile long double g; int main(void) { return (g = 1.1L) == 1.1L; }\n", 1,
    [(true, 0, 8, 0x999999999999999a), (true, 1, 8, 0x3fff199999999999)]),
  ("volatile long double g = 1, h; int main(void) { h = g; return 0; }\n", 0,
    [(false, 0, 8, 0), (false, 1, 8, 0x3fff000000000000), (true, 2, 8, 0), (true, 3, 8, 0x3fff000000000000)]),
  -- `op=` and `++` read the object once and store it once (§6.5.16.2p3, §6.5.3.1p2), whatever the right operand does
  ("struct s { int x; volatile long double q; }; struct s a[2]; int i; int f(void) { i = 1; return 2; }\n\
    int main(void) { a[i].q += f(); ++a[1].q; return i; }\n", 1,
    [(false, 0, 8, 0), (false, 1, 8, 0), (true, 0, 8, 0), (true, 1, 8, 0x4000000000000000),
      (false, 0, 8, 0), (false, 1, 8, 0x4000000000000000), (true, 0, 8, 0), (true, 1, 8, 0x4000800000000000)]),
  -- the store of the first half changes the pointer that the lvalue reads
  ("union u { volatile long double q; union u *self; }; int main(void) { union u v, *p = &v; v.self = &v; p->self->q = 2; return 0; }\n",
    0, [(true, 0, 8, 0), (true, 1, 8, 0x4000000000000000)])]
#guard volLds.all fun (src, r) => accesses .rv64 src == some r
#guard volLds.all fun (src, v, evs) => (accesses .rv32 src).map (fun r => (r.1, r.2.length)) == some (v, 2 * evs.length)
#guard (accesses .rv32 "volatile long double g = 1.1L; int main(void) { return g; }\n") ==
  some (1, [(false, 0, 4, 0x9999999a), (false, 1, 4, 0x99999999), (false, 2, 4, 0x99999999), (false, 3, 4, 0x3fff1999)])

/-- Whether the program is outside the fragment of the surface semantics, and compiled all the same. -/
def compiledOnly (src : String) : Bool := (accesses .rv64 src).isNone &&
  match Id.run (safecc.Front.parseFile .rv64 (fun _ => (none : Option String)) "t.c" src) with
  | .ok tu => (Elab.elabProgram .rv64 [("t.c", tu)]).isOk
  | .error _ => false
-- an lvalue with a side effect or a volatile access, and the value before
#guard ["*p++ = 1", "*p++ += 1", "return p[n]", "g++", "g--"].all fun e =>
  compiledOnly ("volatile long double g, *p = &g; volatile int n; int main(void) { " ++ e ++ "; return 0; }\n")

/-! ## Pointers to functions without a prototype (§6.7.6.3p14) -/

/-- The value of a program without accesses to volatile objects. -/
def value (src : String) : Option Int := (accesses .rv64 src).map (·.1)

-- called without arguments; the function may have a parameter that is its own promotion, if it is not called so
#guard value "int f(void) { return 7; } int main(void) { int (*p)() = f; return p(); }\n" == some 7
#guard value "int f(int x) { return x; } int main(void) { int (*p)() = f; return p != 0; }\n" == some 1
#guard value "int f(int x) { return x; } int main(void) { int (*p)() = f; return p(); }\n" == none
#guard value "typedef int T(); int f(void) { return 7; } T *t[2] = { 0, f }; int main(void) { return t[1](); }\n" == some 7
-- called with arguments, which are promoted (§6.5.2.2p6): a `char` to `int`, a `float` to `double`
#guard value "int f(int x, int y) { return x - y; } int main(void) { int (*p)() = f; char c = 9; return p(c, 2); }\n" == some 7
#guard value "int f(double x) { return 2 * x; } int main(void) { int (*p)() = f; float x = 3.5f; return p(x); }\n" == some 7
#guard value "struct s { int a, b; }; int f(struct s x, int *y) { return x.b + *y; }\n\
  int main(void) { int (*p)() = f; struct s v = { 1, 3 }; int n = 4; return p(v, &n); }\n" == some 7
#guard value "int n; void f(int x) { n += x; } int main(void) { void (*p)() = f; p(3); p(4), p(0); return n; }\n" == some 7
-- undefined where their number or the type of one is another than that of a parameter (§6.5.2.2p6)
#guard ["p(1)", "p(1, 2, 3)", "p(1, 2L)", "p(1, 2u)", "p(1, 2.0)", "p(0, (void *)0)"].all fun c =>
  value ("int f(int x, int y) { return x; } int main(void) { int (*p)() = f; return " ++ c ++ "; }\n") == none
-- also where a `float` or `char` is the type of the parameter (§6.5.2.2p9), to which the pointer was converted
#guard ["float", "char", "_Bool", "unsigned"].all fun t => value ("int f(" ++ t ++ " x) { return 1; }\n\
  int main(void) { int (*p)() = (int (*)())f; " ++ t ++ " x = 1; return p((signed char)x); }\n") == none
-- a `char` is not its own promotion (§6.7.6.3p15)
#guard value "int f(char x) { return x; } int main(void) { int (*p)() = f; return p != 0; }\n" == none
-- a function address converted in a constant initializer (§6.3.2.3p8)
#guard value "int f(int x) { return x; } void (*const v[])(void) = { (void (*)(void))f };\n\
  int main(void) { return ((int (*)(int))v[0])(7); }\n" == some 7

/-! ## Functions that get a prototype later (`Ast.lateUnit`) -/

-- before it, the arguments are promoted (§6.5.2.2p6); from it on, they are converted (§6.5.2.2p7)
#guard value "int f(); int main(void) { char c = 7; return f(c); } int f(int x) { return x; }\n" == some 7
#guard value "int f(); int f(int x) { return x; } int main(void) { return f(7.5); }\n" == some 7
#guard value "int f(); int main(void) { return f(7.5); } int f(int x) { return x; }\n" == none
#guard value "int f(); int main(void) { return f(7, 1); } int f(int x) { return x; }\n" == none
#guard value "int f(); int main(void) { return f(7L); } int f(int x) { return x; }\n" == none
#guard value "int f(); int f(int x) { return x; } int f(); int main(void) { return f(7.5); }\n" == some 7
-- a parameter whose type a typedef names, its own promotion or not (§6.7.6.3p15), and a member of what a call returns
#guard value "typedef long T; typedef T U; int f(); int main(void) { return f(7L); } int f(U x) { return x; }\n" == some 7
#guard value "typedef short T; int f(); int main(void) { return f(7); } int f(T x) { return x; }\n" == none
#guard value "struct s { int a, b; }; struct s f(); int main(void) { return f(7).b; }\n\
  struct s f(int x) { struct s r = { 0, x }; return r; }\n" == some 7
-- a character array for a pointer to `const char`, which is not the promoted type
#guard value "int f(); int main(void) { return f(\"a\"); } int f(const char *s) { return s[1]; }\n" == none
-- as more than what is called, the function has the type without the prototype: not rewritten
#guard value "int f(); int g(void) { return _Generic(f, int (*)(double): 2, default: 1); } int f(int x) { return x; }\n\
  int main(void) { return g(); }\n" == none
-- a name that the function with the call gives another meaning: not rewritten
#guard value "typedef long T; T f(); int main(void) { typedef char T; return f(7) + (int)sizeof(T) - 1; } T f(int x) { return x; }\n" == none

/-! ## The order of declaration specifiers (§6.7.2p2, `Ast.orderUnit`) -/

-- an object that a block declares with `static` keeps its value (§6.2.4p3), wherever the specifier stands
#guard ["static int n;", "int static n;", "unsigned static long n;", "struct { int a; } static s; int static n;"].all fun d =>
  value ("int f(void) { " ++ d ++ " n += 3; return (int)n; } int main(void) { f(); return f(); }\n") == some 6
#guard value "int typedef I; int extern g; I const static k = 2; int main(void) { I x = 5; return x + k + g; } int g;\n" == some 7

/-! ## Functions defined with an identifier list after a prototype (§6.7.6.3p15, `Ast.defUnit`) -/

-- the calls have the prototype: the arguments are converted (§6.5.2.2p7)
#guard value "int f(int, long); int main(void) { return f(3.5, 4); } int f(a, b) long b; int a; { return a + (int)b; }\n" == some 7
#guard value "int f(); int f(int); int f(a) int a; { return a; } int main(void) { return f(7.5); }\n" == some 7
-- a parameter whose type is not its own promotion is compatible with no type but that (§6.7.6.3p15)
#guard value "int f(short); int main(void) { return f(7); } int f(a) short a; { return a; }\n" == none
#guard value "typedef char T; int f(T); int main(void) { return f(7); } int f(a) T a; { return a; }\n" == none
#guard value "int f(int, int); int main(void) { return f(7, 1); } int f(a) int a; { return a; }\n" == none

/-! ## Calls through pointers to functions with an ellipsis (§6.5.2.2p7, `Ast.Rets.more`) -/

-- members with one name in two structures, only one of which points to such a function: a call of the other
-- passes all arguments to parameters
#guard ["struct a { int (*put)(int, ...); }; struct b { int (*put)(int, int); };",
    "struct b { int (*put)(int, int); }; struct a { int (*put)(int, ...); };"].all fun d =>
  value (d ++ "\nint f(int x, int y) { return x - y; } int main(void) { struct b b = { f }; return b.put(9, 2); }\n") == some 7
-- a block declares the name again (§6.2.1p4)
#guard value "#include <stdarg.h>\nint one(int n, ...) { va_list a; int r; va_start(a, n); r = va_arg(a, int); va_end(a); return r; }\n\
  int two(int n, int k) { return n + k; }\n\
  int main(void) { int (*p)(int, ...) = one; int s = p(0, 3); { int (*p)(int, int) = two; s += p(1, 3); } return s; }\n" == some 7
-- the types differ (§6.7.6.3p15), so that the call is undefined (§6.5.2.2p9)
#guard value "int f(int x, int y) { return x; } int main(void) { int (*p)(int, ...) = (int (*)(int, ...))f; return p(7, 1); }\n" == none

/-! ## A variable with the name of a tag (§6.2.3p1, `Ast.namesId`) -/

#guard value "struct s { int a; }; struct s f(struct s x) { x.a++; return x; }\n\
  int main(void) { struct s s = f((struct s){ 6 }); return s.a; }\n" == some 7
#guard value "struct s { int a; }; struct s *s = &(struct s){ 7 }; int main(void) { return s->a; }\n" == some 7
-- a literal that names the variable it initializes, which is in scope there (§6.2.1p7), and not the one outside
#guard value "int main(void) { int x = 7; { int x = (int){ sizeof x }; return x; } }\n" == none
#guard value "int main(void) { int x = 7; { int x = *(int[]){ x }; return x; } }\n" == none

/-- The value of the compiled program, in the semantics of the core. -/
def coreValue (src : String) : Option Int :=
  match Id.run (safecc.Front.parseFile .rv64 (fun _ => (none : Option String)) "t.c" src) with
  | .error _ => none
  | .ok tu => (Elab.elabProgram .rv64 [("t.c", tu)]).toOption.bind fun p => (safecc.C.runProgram .rv64 p).toOption
#guard coreValue "int f(); int g(void) { return _Generic(f, int (*)(double): 2, default: 1); } int f(int x) { return x; }\n\
  int main(void) { return g(); }\n" == some 2

/-! ## Functions defined with an empty list (§6.7.6.3p14, p15, `lnoProto`, `lcompV`)

`inRun` of `safecc_tests/Sem.lean` has the value of the compiled program; these are the values of the semantics. -/

-- the type has no prototype, so it is compatible with one that has a parameter
#guard value "int f() { return 1; } int main(void) { return _Generic(f, int (*)(int): 2, default: 1); }\n" == some 2
#guard value "int f() { return 1; } int main(void) { int (*p)(int) = f; return p != 0; }\n" == some 1
#guard value "int f(void) { return 1; } int main(void) { return _Generic(f, int (*)(int): 2, default: 1); }\n" == some 1
#guard value "int f(void) { return 1; } int main(void) { int (*p)(int) = f; return p != 0; }\n" == none
-- also that of a function that returns a pointer to a function
#guard value "int (*f())(void) { return 0; } int main(void) { return _Generic(f, int (*(*)(int))(void): 2, default: 1); }\n" == some 2
-- unless a declaration in scope before, or this one, has a prototype (§6.2.7p3, p4)
#guard value "int f(void); int f() { return 1; } int main(void) { return _Generic(f, int (*)(int): 2, default: 1); }\n" == some 1
#guard value "int f() { return 1; } int f(void); int main(void) { return _Generic(f, int (*)(int): 2, default: 1); }\n" == some 1
#guard value "int f(); int g(void) { return _Generic(f, int (*)(int): 2, default: 1); } int f(void) { return 0; }\n\
  int main(void) { return g(); }\n" == some 2

/-- Whether the program has a meaning in the surface semantics, which the elaborator has no part in. -/
def meaning (src : String) : Bool :=
  match Id.run (safecc.Front.parseFile .rv64 (fun _ => (none : Option String)) "t.c" src) with
  | .error _ => false
  | .ok tu => (runSource .rv64 "t.c" tu {} 1000 20 100000).isOk

-- a parameter that is declared as such a function is a pointer to one (§6.7.6.3p8), also in a declaration
#guard value "int g(void) { return 7; } int f(int p()) { return p(); } int main(void) { return f(g); }\n" == some 7
#guard value "int g(int x) { return x; } int f(int p()) { return _Generic(p, int (*)(int): 2, default: 1); }\n\
  int main(void) { return f(g); }\n" == some 2
#guard value "int g(int x) { return x; } int f(int p(void)) { return 1; } int main(void) { return f(g); }\n" == none
#guard value "int f(int p()); int g(void) { return 7; } int main(void) { return f(g); } int f(int p()) { return p(); }\n" == some 7
-- and what a function returns may point to one (§6.7.6.3p5), in its definition and in another declaration
#guard value "int g(void) { return 7; } int (*f(int i))() { return i ? g : 0; } int main(void) { return f(1)(); }\n" == some 7
#guard value "int g(int x) { return x; } int (*f(void))() { return g; }\n\
  int main(void) { return _Generic(f(), int (*)(int): 2, default: 1); }\n" == some 2
#guard value "int g(int x) { return x; } int (*f(void))(void) { return g; } int main(void) { return 0; }\n" == none
#guard value "int (*f())(); int g() { return 7; } int main(void) { return f()(); } int (*f())() { return g; }\n" == some 7
-- `==` and `!=` compare pointers to compatible types (§6.5.9p2), and no others
#guard value "int f() { return 1; } int main(void) { int (*p)() = f, (*q)(void) = f; return (p == q) + 2 * (q != p); }\n" == some 1
#guard value "int a[2]; int main(void) { int (*p)[2] = &a, (*q)[] = &a; return (p == q) + 2 * (p != q); }\n" == some 1
#guard meaning "int main(void) { int a; int *q = 0; return &a == q; }\n"
#guard !meaning "int f(int x) { return x; } int main(void) { int (*p)(int) = f, (*q)(void) = 0; return p == q; }\n"
#guard !meaning "int main(void) { int a; unsigned *q = 0; return &a == q; }\n"

end SurfaceTests
