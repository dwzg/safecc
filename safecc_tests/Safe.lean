-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc_tests.Elab
import safecc.Front.Sizes

/-!
# The safe profile

The check of the safe profile (`safecc.Safe.check`) on small translation
units, elaborated for the profile (the indices of arrays are checked,
`Front.Elab.guardIndex`, and pointers that move, `Front.Moves.program`) and as the compiler with run-time checks takes
them for the target (`Front.forTarget`): what is in the profile, and the
reason for what is not. `safecc.Safe.checked_fault` is the theorem about the programs it
accepts; `tests/Run/safe` has the programs that `scripts/difftest-run.sh`
also compiles with `--safe` and runs.
-/

namespace SafeTests

open safecc safecc.Front safecc.C

/-- The core program of a source text, elaborated for the profile if
`guard`, without setting objects to 0. -/
def core (src : String) (t : Target := Target.rv64) (guard : Bool := true) :
    Except String Program :=
  if guard then (Id.run (Sizes.elabFiles t (fun _ => (none : Option String)) [("main.c", src ++ "\n")] (zero := false))).map (·.1)
  else Id.run (elabFile t (fun _ => (none : Option String)) "main.c" (src ++ "\n"))

/-- `in` if the program is in the profile, else the reason. Without
`guard`, the program is elaborated as for the plain compiler. -/
def prof (src : String) (t : Target := Target.rv64) (guard : Bool := true) : String :=
  match core src t guard >>= fun p => (forTarget t p true).map fun _ => p with
  | .error e => s!"error: {e}"
  | .ok p =>
    match Sizes.check t p (fun _ _ => false) with
    | .ok () => "in"
    | .error e => e

/-- The same for `main` with the body `b`. -/
def body (b : String) (pre : String := "") (t : Target := Target.rv64) : String :=
  prof (ElabTests.mainOf b pre) t

/-- Whether the program is outside the profile for a reason that contains
`frag`. -/
def out (src frag : String) (t : Target := Target.rv64) : Bool :=
  let r := prof src t
  r != "in" && (r.splitOn frag).length > 1

/-- The same for `main` with the body `b`. -/
def outBody (b frag : String) (pre : String := "") : Bool := out (ElabTests.mainOf b pre) frag

/-! ## In the profile -/

#guard body "return 0;" = "in"
-- reaching the closing brace of `main` returns 0 (C17 5.1.2.2.3)
#guard body "int x = 1; x++;" = "in"
#guard body "int x; x = 2; return x;" = "in"
#guard body "int x; int n = 3; if (n > 2) x = 1; else x = 2; return x;" = "in"
#guard body "int x; int y = ((x = 2) && 1); return x + y;" = "in"
#guard body "int x; for (;;) { x = 1; break; } return x;" = "in"
#guard body "int x; do { x = 1; } while (x < 0); return x;" = "in"
#guard body "int s = 0; for (int i = 0; i < 9; i++) { if (i == 2) continue; s += i; } return s;" = "in"
#guard body "unsigned char c = 250; c += 10; short s = (short)c; long l = s; return (int)l;" = "in"
#guard body "_Bool b = 3; unsigned u = ~0u; return b + (u >> 31) + (1 << 3) + (-b);" = "in"
#guard body "int n = 0; return n != 0 && 1 / n > 0 ? 1 : 2;" = "in"
#guard body "return f(3) + g();" "static int g(void) { return 1; } static int f(int a) { return a + g(); }" = "in"
#guard body "nop(1); return 0;" "static void nop(int a) { if (a) return; a = 2; }" = "in"
#guard body "return fib(10);" "static int fib(int n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }" = "in"
#guard body "long long x = 1; x <<= 40; return (int)(x >> 40);" = "in"
#guard body "int x = 2147483647; return x + 1;" = "in"
#guard body "int s = 0; for (int i = 0; i < 9; i++) s += i; return s;" "" Target.rv32 = "in"

-- objects of static storage duration of integer type (C17 6.2.4p3), zero
-- without an initialiser (C17 6.7.9p10)
#guard prof "int g; int main(void) { return g; }" = "in"
#guard body "static int s; s = 1; return s;" = "in"
#guard prof "static int g = 3; unsigned char c = 200; long l = -1; _Bool b = 1;
  static void bump(void) { g++; c += 100; }
  int main(void) { bump(); return g + c + (int)l + b; }" = "in"
#guard prof "static int next(void) { static int n = 10; return n++; }
  int main(void) { next(); return next(); }" = "in"
-- an automatic object hides one of static storage duration (C17 6.2.1p4)
#guard prof "int g; int main(void) { int g = 2; return g; }" = "in"
#guard prof "extern int g; int main(void) { return g; } int g = 4;" = "in"
#guard prof "int g = 1; int main(void) { return g; }" Target.rv32 = "in"

-- `switch` (C17 6.8.4.2): control enters at a label or passes the body
#guard body "int x = 1; switch (x) { case 1: return 0; } return 1;" = "in"
#guard body "int x = 2; int r; switch (x) { case 1: r = 1; break; default: r = 2; } return r;" = "in"
#guard body "int x = 2; int r = 0; switch (x) { case 3: r++; case 2: r++; case 1: r++; } return r;" = "in"
#guard body "int x = 2; int r; switch (x) { case 1: { int t = 5; r = t; break; } default: r = 0; } return r;" = "in"
#guard body "int s = 0; for (int i = 0; i < 5; i++) { switch (i) { case 1: continue; case 3: break; default: s++; } s += 10; } return s;" = "in"
#guard body "unsigned char c = 'a'; switch (c) { case 'a': case 'b': return 1; } return 0;" = "in"
#guard body "int x = 1; switch (x) { case 1: switch (x + 1) { case 2: return 5; } default: return 7; }" = "in"
#guard body "int x = 1; switch (x) { } switch (x) { default: ; } return x;" = "in"
#guard body "int x = 1; l: x++; return x;" = "in"

/-! ## Outside the profile -/

-- C17 6.3.2.1p2: an object is read before it is assigned
#guard outBody "int x; return x;" "x may be read before it is assigned"
#guard outBody "int x; int n = 3; if (n > 2) x = 1; return x;" "may be read before"
#guard outBody "int x; x += 1; return x;" "may be read before"
#guard outBody "int x; x++; return x;" "may be read before"
#guard outBody "int x; int n = 0; int y = (n && (x = 2)); return x + y;" "may be read before"
#guard body "int x; for (int i = 0; i < 3; i++) x = i; return x;" = "in"
#guard outBody "int x; int n = 3; for (int i = 0; i < n; i++) x = i; return x;" "may be read before"
#guard outBody "int x; for (int i = 0; i < 0; i++) x = i; return x;" "may be read before"
#guard outBody "int x; int n = 2; while (n > 0) { x = n; n--; } return x;" "may be read before"
#guard out "static int f(void) { int x; return x; } int main(void) { return f(); }" "f: x may be read"
-- C17 6.9.1p12: the value of a call that reached the closing brace
#guard out "static int f(int a) { if (a) return 1; } int main(void) { return f(0); }"
  "f: control may reach the end"
-- a path through a `switch` that leaves an object unassigned: no label
-- matches, a label after the assignment, or a jump past a declaration
-- (C17 6.8.4.2p7)
#guard outBody "int x = 2; int r; switch (x) { case 1: r = 1; break; case 2: r = 2; break; } return r;"
  "r may be read before"
#guard outBody "int x = 2; int r; switch (x) { case 1: r = 1; default: ; } return r;" "r may be read before"
#guard outBody "int x = 2; int r = 0; switch (x) { int y = 4; case 1: y = 1; r = y; break; case 2: r = y; } return r;"
  "y may be read before"
#guard outBody "int x = 2; int r; switch (x) { case 1: r = 1; break; default: break; } return r;"
  "r may be read before"
-- a label of a `switch` inside a loop or a selection statement of its body
#guard outBody "int x = 2; int r = 0; switch (x) { case 1: r = 1; while (r < 5) { case 2: r += 2; } } return r;"
  "a case label inside a loop"
#guard outBody "int x = 2; int r = 0; switch (x) { case 1: if (r) { default: r = 2; } } return r;"
  "a case label inside a loop"
-- what the profile does not have yet
-- `const` objects of static storage duration (C17 6.7.3p6): read, not assigned
#guard prof "const int k = 5; int main(void) { return k; }" = "in"
#guard prof "static const unsigned char t[4] = {1, 2, 3}; const long big = 1L << 40; int main(void) { int s = 0; for (int i = 0; i < 4; i++) s += t[i]; return s + (int)(big >> 40); }" = "in"
#guard prof "int main(void) { static const short k[2] = {7, 8}; const int c = k[1]; return c + k[0]; }" = "in"
-- arrays of integers of static storage duration (C17 6.2.5p20), subscripted
-- with a checked index
#guard prof "int a[3]; int main(void) { return 0; }" = "in"
#guard prof "int a[3] = {1, 2}; int main(void) { a[2] = a[0] + a[1]; return a[2]; }" = "in"
#guard prof "unsigned char b[8]; int main(void) { for (int i = 0; i < 8; i++) b[i] = (unsigned char)i; return b[7]; }" = "in"
#guard prof "long t[4] = {[2] = 5}; int main(void) { unsigned u = 2; t[u] += 3; t[u - 1]++; return (int)t[2]; }" = "in"
-- the index read and the object it names modified, unsequenced (C17 6.5p2)
#guard out "int a[3]; int main(void) { int i = 0; a[i] = (i = 2); return a[a[0]]; }" "i is modified"
#guard out "int a[3]; int main(void) { int i = 0; a[i] = (a[1] = 2); return a[a[0]]; }" "a is modified"
#guard prof "int a[2]; int main(void) { static short s[5] = {1}; return s[a[1]] + a[s[0]]; }" = "in"
#guard prof "int a[3]; int main(void) { unsigned long long i = 1; return a[i]; }" = "in"
#guard prof "int a[3]; int main(void) { long i = 1; return a[i]; }" Target.rv32 = "in"
-- the same program elaborated without the checks is outside the profile
#guard prof "int a[3]; int main(void) { int i = 1; return a[i]; }" (guard := false) != "in"
#guard out "int a[3]; int main(void) { int i = 1; return *(a + i); }" "an index of a that is not checked"
#guard out "int a[3]; int main(void) { int i = 1; return i[a]; }" "an index of a that is not checked"
-- an index that is a constant inside the array needs no check
#guard prof "int a[3]; int main(void) { return a[1]; }" (guard := false) = "in"
#guard prof "int a[3]; int main(void) { return *(a + 1) + 2[a]; }" = "in"
#guard prof "int a[3]; int main(void) { return *a; }" = "in"
#guard prof "int a[3]; int main(void) { a[2] = 1; a[0] += a[2]; return a[0]; }" Target.rv32 = "in"
#guard ((prof "int a[3]; int main(void) { return a[3]; }" (guard := false)).splitOn "may be outside the array").length > 1
#guard ((prof "int a[3]; int main(void) { return a[-1]; }" (guard := false)).splitOn "is not checked").length > 1
#guard prof "int a[3]; int main(void) { return a[3]; }" = "in"
-- an index of 64 bits, also on RV32: the check of the profile runs before the index becomes a pair of words
#guard prof "int a[3]; int main(void) { long long i = 1; return a[i]; }" Target.rv32 = "in"
-- an array of static storage duration converted to a pointer (C17 6.2.4p3)
#guard prof "int a[3]; int main(void) { int *p = a; return 0; }" = "in"
#guard prof "int a[3]; int main(void) { return (int)sizeof a + a[0]; }" = "in"
#guard prof "int m[2][2]; int main(void) { return m[1][1]; }" = "in"
-- an integer object that hides an array (C17 6.2.1p4)
#guard prof "int a[2]; int main(void) { int a = 1; return a; }" = "in"
#guard prof "int a[2]; int main(void) { int a = 1; { extern int a[2]; a[0] = 5; } return a; }" = "in"
#guard prof "int *q[2]; int main(void) { return 0; }" = "in"

/-- The check of the program of `src` after its arrays of static storage
duration were given `n` elements: the indices are still checked for the
lengths in the source. -/
def shrunk (src : String) (n : Nat) : String :=
  match core src with
  | .error e => s!"error: {e}"
  | .ok prog =>
    let gs := prog.globals.map fun g =>
      match g.ty with
      | .array t _ => { g with ty := .array t n }
      | _ => g
    match Safe.check Target.rv64 { prog with globals := gs } with
    | .ok () => "in"
    | .error e => e

/-- The check of the program of `src` after its objects of static storage
duration were made `const`. -/
def frozen (src : String) : String :=
  match core src with
  | .error e => s!"error: {e}"
  | .ok prog =>
    match Safe.check Target.rv64
        { prog with globals := prog.globals.map fun g => { g with readOnly := true } } with
    | .ok () => "in"
    | .error e => e

-- the check does not rely on the elaborator for the constraint that a
-- `const` object is not assigned (C17 6.5.16p2)
#guard frozen "int g = 1; int a[2]; int main(void) { return g + a[1]; }" = "in"
#guard ((frozen "int g; int main(void) { g = 1; return g; }").splitOn "g is const and is assigned").length > 1
#guard ((frozen "int g; int main(void) { g += 1; return g; }").splitOn "g is const and is assigned").length > 1
#guard ((frozen "int g; int main(void) { g++; return g; }").splitOn "g is const and is assigned").length > 1
#guard ((frozen "int a[2]; int main(void) { a[1] = 1; return 0; }").splitOn "a is const and is assigned").length > 1
#guard ((frozen "int a[2]; int main(void) { a[1] |= 1; return 0; }").splitOn "a is const and is assigned").length > 1
#guard ((frozen "int a[2]; int main(void) { --a[0]; return 0; }").splitOn "a is const and is assigned").length > 1

-- the check does not rely on the elaborator: an index checked for a longer
-- array is outside the profile, one checked for a shorter array is in it
#guard shrunk "int a[4]; int main(void) { return a[3]; }" 4 = "in"
#guard shrunk "int a[4]; int main(void) { return a[0]; }" 9 = "in"
#guard ((shrunk "int a[4]; int main(void) { int i = 0; return a[i]; }" 3).splitOn "may be outside the array").length > 1
#guard ((shrunk "int a[4]; int main(void) { int i = 0; a[i] = 1; return 0; }" 3).splitOn "may be outside the array").length > 1
#guard ((shrunk "int a[4]; int main(void) { int i = 0; a[i] += 1; return 0; }" 3).splitOn "may be outside the array").length > 1
#guard shrunk "int a[4]; int main(void) { a[2] = 1; return a[2]; }" 3 = "in"
#guard ((shrunk "int a[4]; int main(void) { return a[3]; }" 3).splitOn "may be outside the array").length > 1
#guard ((shrunk "int a[4]; int main(void) { a[3] = 1; return 0; }" 3).splitOn "may be outside the array").length > 1
#guard ((shrunk "int a[4]; int main(void) { a[3]++; return 0; }" 3).splitOn "may be outside the array").length > 1
#guard prof "int *p; int **q = &p; int main(void) { return 0; }" = "in"
#guard out "int g; int main(void) { int x; g = x; return 0; }" "x may be read before"
#guard prof "long long g = 5; int main(void) { return (int)g; }" Target.rv32 = "in"
-- arrays of automatic storage duration (C17 6.2.4p6): an element is read
-- once it has been assigned, by an initialiser (6.7.9p19, p21) or by an
-- assignment to it that the check knows; an element whose index is not a
-- constant once every element has been assigned
#guard body "int a[2] = {1, 2}; return a[0] + a[1];" = "in"
#guard body "int a[4] = {0}; for (int i = 0; i < 4; i++) a[i] = i; return a[3];" = "in"
#guard body "unsigned char s[] = \"abc\"; int i = 2; return s[i] + (int)sizeof s;" = "in"
#guard body "long t[3] = {[1] = 5}; t[2] += t[1]; t[0]++; return (int)t[2];" = "in"
#guard body "int a[3]; a[0] = 1; a[2] = 3; a[1] = 2; return a[1] + a[2];" = "in"
#guard body "int a[2]; int n = 1; a[0] = n ? 4 : 5; a[1] = n && a[1 - n]; return a[1];" != "in"
#guard body "int a[2]; int n = 1; a[0] = n ? 4 : 5; a[1] = n && n; return a[1];" = "in"
#guard body "int a[3]; a[0] = 1; a[1] = a[0]; a[2] = 3; return a[1];" = "in"
#guard body "int a[2]; a[1] = (a[0] = 3) + 1; return a[0] + a[1];" = "in"
#guard body "int n = 0; while (n < 3) { int a[2] = {n, n + 1}; n = a[1]; } return n;" = "in"
#guard body "int a[2] = {1, 2}; { int a[3] = {4, 5, 6}; a[2] = 7; } return a[1];" = "in"
#guard body "int x = 1; int a[2]; if (x) { a[0] = 1; a[1] = 2; } else { a[1] = 3; a[0] = 4; } return a[0];" = "in"
#guard body "int a[2]; a[0] = 1; int x = 3; if (x) a[1] = 2; else a[1] = 5; return a[0] + a[1];" = "in"
#guard body "int a[2]; a[0] = 1; return a[0];" = "in"
#guard outBody "int a[2]; a[0] = 1; return a[1];" "a may be read before it is assigned"
#guard outBody "int a[2]; int i = 0; a[0] = 1; return a[i];" "a may be read before it is assigned"
#guard outBody "int a[2]; int i = 0; a[i] = 1; a[1] = 2; return a[0];" "a may be read before it is assigned"
#guard body "int a[3]; for (int i = 0; i < 3; i++) a[i] = i; return a[1];" = "in"
#guard outBody "int a[3]; for (int i = 0; i < 2; i++) a[i] = i; return a[2];" "a may be read before it is assigned"
#guard body "int a[3]; for (int i = 2; i >= 0; i--) a[i] = i; return a[0];" = "in"
#guard body "int a[4]; for (int i = 0; i < 4; i += 2) { a[i] = 0; a[i + 1] = i; } return a[3];" = "in"
#guard body "int a[2][3]; for (int i = 0; i < 2; i++) for (int j = 0; j < 3; j++) a[i][j] = i + j; return a[1][2];" = "in"
#guard body "int a[3]; int i; for (i = 0; i < 3; i++) { a[i] = 0; if (i == 1) continue; a[i] = i; } return a[2] + i;" = "in"
#guard outBody "int a[3]; for (int i = 0; i < 3; i++) { if (i == 1) continue; a[i] = 0; } a[1] = 1; return a[2];" "a may be read before it is assigned"
#guard outBody "int a[3]; for (int i = 0; i < 3; i++) { if (i == 1) break; a[i] = 0; } return a[2];" "a may be read before it is assigned"
#guard outBody "int a[3]; for (int i = 0; i < 3; i++) { a[i] = i; i = i; } return a[2];" "a may be read before it is assigned"
#guard outBody "int a[2000]; for (int i = 0; i < 2000; i++) a[i] = i; return a[1];" "a may be read before it is assigned"
#guard outBody "int a[2]; a[0] = 1; a[0] = 2; return a[1];" "a may be read before it is assigned"
#guard outBody "int a[2]; a[0]++; a[1] = 1; return a[1];" "a may be read before it is assigned"
#guard outBody "int x = 1; int a[2]; a[0] = 1; if (x) a[1] = 2; return a[1];" "a may be read before it is assigned"
#guard outBody "int x = 1; int a[2]; if (x) { a[0] = 1; } else { a[1] = 3; } a[1] = 0; return a[0];" "a may be read before it is assigned"
#guard outBody "int a[2]; int n = 2; while (n > 0) { a[n - 1] = n; n--; } return a[0];" "a may be read before it is assigned"
-- arrays of arrays (C17 6.5.2.1p3): each index is checked for its array
#guard body "int a[2][2] = {{1, 2}, {3, 4}}; return a[1][1];" = "in"
#guard body "int m[2][3] = {{1, 2, 3}, {4, 5, 6}}; int i = 1; int j = 2; m[i][j] = m[0][j] + m[i][0]; return m[i][j];" = "in"
#guard body "int m[2][2]; m[0][0] = 1; m[0][1] = 2; m[1][0] = 3; return m[1][0] + m[0][1];" = "in"
#guard outBody "int m[2][2]; m[0][0] = 1; m[0][1] = 2; m[1][0] = 3; return m[1][1];" "m may be read before it is assigned"
#guard prof "int m[2][2]; int main(void) { int i = 1; return m[i][i]; }" Target.rv32 = "in"
#guard ((prof "int m[2][3]; int main(void) { int i = 1; return m[i][0]; }" (guard := false)).splitOn "is not checked").length > 1
#guard ((prof "int m[2][3]; int main(void) { return m[0][3]; }" (guard := false)).splitOn "may be outside the array").length > 1
#guard ((shrunk "int m[2][3]; int main(void) { int i = 1; return m[i][2]; }" 1).splitOn "may be outside the array").length > 1
#guard out "int m[2][3]; int main(void) { return **m; }" "an lvalue that is not in the profile"
-- structures (C17 6.7.2.1, 6.5.2.3): the members that are integers, and
-- arrays and structures of them
#guard body "struct s { int a; } v; v.a = 1; return v.a;" = "in"
#guard body "struct s { int a; int b[3]; } v; v.a = 1; v.b[0] = 2; return v.a + v.b[0];" = "in"
#guard outBody "struct s { int a; int b[3]; } v; v.a = 1; v.b[0] = 2; return v.b[1];" "v may be read before it is assigned"
#guard outBody "struct s { int a; char c; } v; v.a = 1; return v.a + v.c;" "v may be read before it is assigned"
#guard body "struct s { int a; char c; } v; v.a = 1; v.c = 2; return v.a + v.c;" = "in"
#guard body "struct s { int a; int b[3]; } v = {1, {2, 3, 4}}; int i = 2; return v.b[i];" = "in"
#guard body "struct s { int a; int b[3]; } v = {1, {2, 3, 4}}; return (v.b)[1] + *(v.b + 2) + (int)sizeof v;" = "in"
#guard body "struct s { int a; struct { int x; int y[2]; } in; } v = {1, {2, {3, 4}}}; return v.in.y[1];" = "in"
#guard body "struct p { int x, y; }; struct p t[2] = {{1, 2}, {3, 4}}; int i = 1; t[i].x += t[0].y; return t[i].x;" = "in"
#guard prof "struct s { int a; long b[2]; }; struct s g = {1, {2, 3}}; const struct s h = {4, {5, 6}}; struct s z[2]; int main(void) { int i = 1; g.b[i] += h.b[0]; z[i].a = (int)g.b[i]; return z[1].a + z[0].a; }" = "in"
#guard prof "struct s { int a; long b[2]; }; struct s h = {4, {5, 6}}; int main(void) { return (int)h.b[2]; }" Target.rv32 = "in"
#guard ((frozen "struct s { int a; long b[2]; }; struct s h = {4, {5, 6}}; int main(void) { h.b[0] = 1; return 0; }").splitOn "h is const and is assigned").length > 1
#guard ((prof "struct s { int a; long b[2]; }; struct s h; int main(void) { int i = 0; return (int)h.b[i]; }" (guard := false)).splitOn "an index of h that is not checked").length > 1
#guard ((prof "struct s { int a; long b[2]; }; struct s h; int main(void) { return (int)h.b[2]; }" (guard := false)).splitOn "an index of h that may be outside the array").length > 1
-- bit-fields (C17 6.7.2.1p10) are bits of members of character type
#guard body "struct s { int a; unsigned b : 3; } v = {1, 2}; v.b = 5; return v.b + v.a;" = "in"
-- pointers to objects as parameters (C17 6.5.3.2, 6.5.2.3p4, 6.9.1p10): the
-- address of an assigned object, of a member or of an element is passed,
-- or the pointer a parameter holds
#guard prof "static void set(int *p, int v) { *p = v; } int main(void) { int x = 0; set(&x, 3); return x; }" = "in"
#guard prof "static void set(int *p, int v) { *p = v; } int main(void) { int x = 0; set(&x, 3); return x; }" Target.rv32 = "in"
#guard prof "static int get(const int *p) { return *p; } int main(void) { int x = 2; return get(&x); }" = "in"
#guard prof "struct s { int a; int b[3]; }; static void f(struct s *p, int i) { p->a += p->b[i]; p->b[0] = p->a; } int main(void) { struct s v = {1, {2, 3, 4}}; f(&v, 2); return v.a + v.b[0]; }" = "in"
#guard prof "static void set(int *p, int v) { *p = v; } static void two(int *p) { set(p, 4); } int main(void) { int x = 0; two(&x); return x; }" = "in"
#guard prof "static void set(int *p, int v) { *p = v; } int main(void) { int a[3] = {1, 2, 3}; int i = 1; set(&a[i], 7); return a[1]; }" = "in"
#guard prof "struct s { int a; int b[3]; }; static const struct s k = {1, {2, 3, 4}}; static int g(const struct s *p) { return p->a + p->b[2]; } int main(void) { return g(&k); }" = "in"
#guard prof "struct s { int a; int b[3]; }; static int rd(const int *p) { return *p; } static int g(struct s *p) { return rd(&p->b[1]) + rd(&p->a); } int main(void) { struct s v = {1, {2, 3, 4}}; return g(&v); }" Target.rv32 = "in"
-- the object is assigned where the function is called, after the arguments
#guard prof "static int get(const int *p, int v) { return *p + v; } int main(void) { int x; return get(&x, x = 3); }" = "in"
-- two pointers to one object
#guard prof "static void sw(long *a, long *b) { long t = *a; *a = *b; *b = t; } int main(void) { long x = 1; sw(&x, &x); return (int)x; }" = "in"
-- the object must be assigned as a whole (C17 6.3.2.1p2)
#guard out "static int get(const int *p) { return *p; } int main(void) { int x; return get(&x); }" "the address of an object that may be unassigned"
#guard out "struct s { int a; int b[3]; }; static int get(const struct s *p) { return p->a; } int main(void) { struct s v; v.a = 1; return get(&v); }" "the address of an object that may be unassigned"
#guard out "static void inc(int *p) { *p += 1; } int main(void) { int a[2]; a[0] = 1; inc(&a[0]); return a[0]; }" "the address of an object that may be unassigned"
-- out-parameters (`Var.out`): a function that assigns the object a
-- parameter points to as a whole on every path before it reads it, and
-- before it returns, may be passed the address of an object that is not
-- assigned; the caller may read the object after the call (C17 6.3.2.1p2,
-- 6.5.2.2p4)
#guard prof "static void set(int *p, int v) { *p = v; } int main(void) { int a[2]; a[0] = 1; set(&a[0], 2); return a[0]; }" = "in"
#guard prof "static void get(int *p) { *p = 5; } int main(void) { int x; get(&x); return x; }" = "in"
#guard prof "struct S { int a; long b; }; static void init(struct S *s) { s->a = 1; s->b = 2; } int main(void) { struct S s; init(&s); return s.a + (int)s.b; }" = "in"
#guard prof "struct S { int a; int b; }; struct T { struct S s; int c; }; static void init(struct S *s) { s->a = 1; s->b = 2; } int main(void) { struct T t; init(&t.s); t.c = 3; return t.s.a + t.c; }" = "in"
#guard prof "static void get(int *p, int c) { if (c) { *p = 1; return; } *p = 2; } int main(void) { int x; get(&x, 1); return x; }" = "in"
#guard prof "static void get(int *p) { *p = 5; } int main(void) { int a[2]; get(&a[0]); get(&a[1]); return a[0] + a[1]; }" = "in"
#guard prof "static int get(int *p) { *p = 5; return *p + 1; } int main(void) { int x; int y = get(&x); return x + y; }" = "in"
#guard prof "static void get(int *p, int *q) { *p = 1; *q = 2; } int main(void) { int x; int y; get(&x, &y); return x + y; }" = "in"
#guard prof "static void cp(int *d, const int *s) { *d = *s; } int main(void) { int x; int y = 3; cp(&x, &y); return x; }" = "in"
#guard prof "static void get(int *p) { *p = 5; } int main(void) { int x; get(0); x = 1; return x; }" = "in"
-- an element at an index the check does not know is not known to be filled
#guard out "static void get(int *p) { *p = 5; } int main(void) { int a[2]; int i = 1; get(&a[0]); get(&a[i]); return a[1]; }" "may be read before it is assigned"
-- not an out-parameter: the object is read before it is assigned, or not
-- assigned on a path, or the pointer is used as a value
#guard out "static void inc(int *p) { *p = *p + 1; } int main(void) { int x; inc(&x); return x; }" "the address of an object that may be unassigned"
#guard out "static void get(int *p) { int y = *p; *p = 5; } int main(void) { int x; get(&x); return x; }" "the address of an object that may be unassigned"
#guard out "static void get(int *p, int c) { if (c) { return; } *p = 2; } int main(void) { int x; get(&x, 1); return x; }" "the address of an object that may be unassigned"
#guard out "static void get(int *p) { if (p) *p = 5; } int main(void) { int x; get(&x); return x; }" "only an out-parameter"
#guard out "static void cp(int *d, const int *s) { *d = *s; } int main(void) { int x; cp(&x, &x); return x; }" "the address of an object that may be unassigned"
-- an out-parameter passed on (`argLoad`, `outPlace`): the call fills what
-- it points to, or the part of it whose address is passed
#guard prof "static void get(int *p) { *p = 5; } static void two(int *p) { get(p); } int main(void) { int x; two(&x); return x; }" = "in"
#guard prof "static void get(int *p) { *p = 5; } static void two(int *p) { get(p); *p += 1; } int main(void) { int x; two(&x); return x; }" = "in"
#guard prof "struct s { int a; int b; }; static void get(int *p) { *p = 5; } static void two(struct s *p) { get(&p->a); get(&p->b); } int main(void) { struct s x; two(&x); return x.a + x.b; }" = "in"
#guard prof "static void get(int *p, int n) { if (n > 0) { get(p, n - 1); } else { *p = 1; } } int main(void) { int x; get(&x, 3); return x; }" = "in"
#guard prof "static void get(int *p) { *p = 5; } static void two(int *p, int *q) { get(p); get(q); } int main(void) { int x; int y; two(&x, &y); return x + y; }" = "in"
-- a pointer that is not an out-parameter, as for any other parameter
#guard prof "struct s { int a; int b; }; static void get(int *p) { *p = 5; } static int two(struct s *p) { get(&p->a); return p->b; } int main(void) { struct s x = {1, 2}; return two(&x); }" = "in"
-- what an out-parameter passed on fills is all that is assigned
#guard out "struct s { int a; int b; }; static void get(int *p) { *p = 5; } static void two(struct s *p) { get(&p->a); } int main(void) { struct s x; two(&x); return x.a; }" "the address of an object that may be unassigned"
#guard out "static void get(int *p) { *p = 5; } static void two(int *p) { *p += 1; get(p); } int main(void) { int x; two(&x); return x; }" "the address of an object that may be unassigned"
-- a const object is not assigned through a pointer (C17 6.7.3p6): a
-- conversion of an argument does not take const away (C17 6.3.2.3p2)
#guard out "static const int c = 1; static void set(int *p, int v) { *p = v; } int main(void) { set((int *)&c, 2); return c; }" "the conversion takes const away"
#guard out "static void set(int *p, int v) { *p = v; } int main(void) { const int c = 1; set((int *)&c, 2); return c; }" "the conversion takes const away"
#guard out "static int set(int *p) { *p = 1; return 0; } static int f(const int *p) { return set((int *)p); } int main(void) { int x = 1; return f(&x); }" "the conversion takes const away"
#guard out "struct s { int a; }; static const struct s k = {1}; static void set(int *p) { *p = 1; } static void f(const struct s *p) { set((int *)&p->a); } int main(void) { f(&k); return 0; }" "the conversion takes const away"
#guard prof "static int get(const int *p) { return *p; } int main(void) { const int c = 4; int x = 1; return get(&c) + get((const int *)&x); }" = "in"
#guard out "static int f(const int *p) { *(int *)p = 2; return *p; } int main(void) { int x = 1; return f(&x); }" "an lvalue that is not in the profile"
-- an object is accessed with its type (C17 6.5p7)
#guard out "static int f(long *p) { return (int)*p; } int main(void) { int x = 1; return f((long *)&x); }" "for a pointer to another type"
#guard out "static int f(unsigned char *p) { return *p; } int main(void) { int x = 1; return f((unsigned char *)&x); }" "for a pointer to another type"
-- a pointer points to one object, or to as many as every call passes (C17 6.5.6p8)
#guard prof "static int f(int *p) { return p[1]; } int main(void) { int a[2] = {1, 2}; return f(&a[0]); }" = "in"
#guard out "static int f(int *p) { return p[1]; } int main(void) { int a[2] = {1, 2}; return f(&a[1]); }" "a subscript of the pointer p that is not in the profile"
#guard prof "static int f(int *p) { return *(p + 1); } int main(void) { int a[2] = {1, 2}; return f(&a[0]); }" = "in"
#guard prof "static int f(int *p) { p++; return *p; } int main(void) { int a[2] = {1, 2}; return f(&a[0]); }" = "in"
#guard out "static int f(int *p) { p++; p++; return *p; } int main(void) { int a[2] = {1, 2}; return f(&a[0]); }" "an element that it points to"
-- objects of pointer type of a function (C17 6.2.4p6), assigned by a
-- statement a pointer the function holds or a null pointer (6.5.16.1)
#guard prof "static int f(int *p) { int *q = p; return *q; } int main(void) { int x = 1; return f(&x); }" = "in"
#guard prof "static int f(int *p, int *q) { p = q; return *p; } int main(void) { int x = 1; return f(&x, &x); }" = "in"
#guard prof "static int f(const int *p, int *q, int c) { const int *r = 0; if (c) r = p; else r = q; return *r; } int main(void) { int x = 1; return f(&x, &x, 1); }" Target.rv32 = "in"
#guard prof "struct s { int a; }; static void f(struct s *p, struct s *q) { struct s *t; t = p; t->a = 2; t = q; t->a = 3; } int main(void) { struct s x = {1}, y = {1}; f(&x, &y); return x.a + y.a; }" = "in"
#guard prof "static int f(const int *p) { int s = 0; for (int i = 0; i < 2; i++) { const int *q; q = p; s += *q; } return s; } int main(void) { int x = 1; return f(&x); }" = "in"
#guard prof "int main(void) { int x = 1; int *p = &x; return *p; }" = "in"
#guard out "static int f(const int *q) { const int *p; return *p; } int main(void) { int x = 1; return f(&x); }" "p is not a pointer to an object of the profile"
#guard out "static int f(int c, const int *q) { const int *p; if (c) p = q; return *p; } int main(void) { int x = 1; return f(1, &x); }" "p is not a pointer to an object of the profile"
-- an assignment to a pointer inside an expression is not in the profile, where the pointer may
-- point to an object of a function
#guard out "static int f(const int *q) { const int *p; if ((p = q) != 0) return *p; return 0; } int main(void) { int x = 1; return f(&x); }" "a pointer compared that is not in the profile"
#guard out "static int f(const int *q) { const int *p; int r = (p = q, 1); return r + *p; } int main(void) { int x = 1; return f(&x); }" "assigned inside an expression"
#guard out "static void f(const int *q) { int *p = (int *)q; *p = 4; } int main(void) { int x = 1; f(&x); return x; }" "takes const away"
#guard out "static int f(int *__counted_by(n) p, int n, int *q) { p = q; return n; } int main(void) { int a[2] = {1, 2}; int x = 3; return f(a, 2, &x); }" "declared with __counted_by"
#guard out "static int f(int *p, int *q) { const int *r = p; int *s = r; return *s; } int main(void) { int x = 1; return f(&x, &x); }" "discards qualifiers"
#guard out "static int f(int *p) { long *q = (long *)p; return (int)*q; } int main(void) { int x = 1; return f(&x); }" "a pointer that is not in the profile is assigned"
-- the address of an object of static storage duration, which lives as
-- long as the program (C17 6.2.4p3), or of a part of one, or of a part of
-- what a pointer of the function points to (6.5.3.2p3)
#guard prof "struct p { int x; int y; }; static struct p g = {1, 2}; static const int t[3] = {1, 2, 3}; int main(void) { const char *s = \"abc\"; struct p *q = &g; const int *r = t; const int *u = &g.y; return q->x + *s + *r + *u; }" = "in"
#guard prof "static int g; int main(void) { int *p = &g; *p = 3; return g; }" Target.rv32 = "in"
#guard prof "static const int k = 4; int main(void) { const int *p = &k; return *p; }" = "in"
#guard prof "static int t[4]; int main(void) { int i = 2; int *p = &t[i]; *p = 5; return t[2]; }" = "in"
#guard prof "struct s { int a; int b; }; static int f(struct s *p) { int *q = &p->b; *q = 7; return p->b; } int main(void) { struct s x = {1, 2}; return f(&x); }" = "in"
-- an object of a block declared static has static storage duration too
#guard prof "static int f(void) { static int s = 1; int *p = &s; return *p; } int main(void) { return f(); }" = "in"
#guard prof "static int t[2][3]; static int f(void) { const int *r = t[1]; return *r; } int main(void) { t[1][0] = 4; return f(); }" = "in"
-- not const taken away; the `g` declared in the block is an object of
-- the function, which the pointer points to (stage 29)
#guard prof "static int g; int main(void) { int g = 1; int *p = &g; return *p; }" = "in"
#guard out "static const int k = 4; int main(void) { int *p = (int *)&k; return *p; }" "takes const away"
#guard out "struct s { int a; int b; }; static int f(const struct s *p) { const int *q = &p->b; int *r = (int *)q; return *r; } int main(void) { struct s x = {1, 2}; return f(&x); }" "takes const away"
-- a function returns a null pointer or a pointer to an object of static
-- storage duration (C17 6.8.6.4p3, 6.2.4p3), which its caller may hold
-- (stage 25)
#guard prof "struct d { int id; }; static struct d ds[2]; static struct d *get(int i) { if (i < 0 || i >= 2) return 0; return &ds[i]; } int main(void) { struct d *p = get(1); if (p) { p->id = 3; return p->id; } return 0; }" = "in"
#guard prof "static const int t[3] = {1, 2, 3}; static const int *row(void) { return t; } static const int *again(void) { return row(); } int main(void) { const int *p = again(); return *p; }" Target.rv32 = "in"
#guard prof "static int g; static int *f(void) { return &g; } int main(void) { const int *p = f(); int *q = f(); *q = 2; return *p; }" = "in"
#guard prof "static int *f(void) { static int s; return &s; } int main(void) { int *p = f(); *p = 4; return *p; }" = "in"
#guard prof "static int g; static int *f(void) { return &g; } int main(void) { f(); return g; }" = "in"
-- not a pointer the function was given or holds, which may point to an
-- object of its caller (6.2.4p2), not the address of its own object, and
-- not const taken away
#guard out "static int *f(int *p) { return p; } int main(void) { int x = 1; return *f(&x); }" "the pointer p is returned"
#guard prof "static int g; static int *f(void) { int *p = &g; return p; } int main(void) { int *q = f(); return *q; }" = "in"
#guard prof "static int g; static int *f(int *p) { return p; } int main(void) { int *q = f(&g); return *q; }" = "in"
#guard out "static int *f(void) { int x = 1; return &x; } int main(void) { int *p = f(); return 0; }" "x is not an object of static storage duration"
#guard out "struct s { int a; }; static int *f(struct s *p) { return &p->a; } int main(void) { struct s x = {1}; int *q = f(&x); return *q; }" "is not an object of static storage duration"
#guard out "static const int k = 1; static const int *f(void) { return &k; } int main(void) { int *q = (int *)f(); return *q; }" "takes const away"
#guard out "static const int k = 1; static int *f(void) { return (int *)&k; } int main(void) { return 0; }" "takes const away"
#guard out "static int g; static int *f(void) { return &g; } int main(void) { long *q = (long *)f(); return 0; }" "changes the type it points to"
-- what a call returns is passed for a pointer parameter, or compared with
-- a pointer the function holds (stage 27): null or to an object of static
-- storage duration, which is live (6.2.4p2)
#guard prof "static int g; static int *f(void) { return &g; } static int h(int *p) { return *p; } int main(void) { return h(f()); }" = "in"
#guard prof "static int g = 3; static int *f(void) { return &g; } static int h(const int *p) { return *p; } int main(void) { return h(f()) + h((const int *)f()); }" Target.rv32 = "in"
#guard prof "static int *n(void) { return 0; } static int h(const int *p) { return p ? *p : 0; } int main(void) { return h(n()); }" = "in"
#guard prof "static int g, k; static int *f(int c) { if (c) return &g; return &k; } int main(void) { int *p = f(1); return (p == f(1)) + 2 * (f(0) != p); }" = "in"
-- not for elements (__counted_by), nor with const taken away, nor of
-- another type, nor dereferenced at once
#guard out "static int g; static int *f(void) { return &g; } static int h(int *__counted_by(n) p, int n) { return n ? p[0] : 0; } int main(void) { return h(f(), 1); }" "or for elements (__counted_by)"
#guard out "static const int k = 1; static const int *f(void) { return &k; } static int h(int *p) { return *p; } int main(void) { return h((int *)f()); }" "takes const away"
#guard out "static int g; static int *f(void) { return &g; } static int h(long *p) { return (int)*p; } int main(void) { return h((long *)f()); }" "changes the type it points to"
#guard out "static int g; static int *f(void) { return &g; } int main(void) { return *f(); }" "the pointer that a call returns is dereferenced"
#guard out "static int g; static int f(void) { return 0; } static int h(int *p) { return p == f(); } int main(void) { return h(&g); }" "error"
-- pointers compared with each other for equality (C17 6.5.9p6), not by
-- < (6.5.8p5)
#guard prof "static int f(int *p, int *q) { return p == q; } int main(void) { int x = 1; return f(&x, &x); }" = "in"
#guard prof "static int f(int *p, const int *q) { return (p != q) + (q == p) * 2; } int main(void) { int x = 1, y = 2; return f(&x, &y) + f(&y, &y); }" Target.rv32 = "in"
#guard prof "struct s { int a; }; static int f(struct s *p, const struct s *q) { if (p == q) return 0; return p->a; } int main(void) { struct s x = {1}; return f(&x, 0); }" = "in"
#guard out "static int f(int *p, int *q) { return p < q; } int main(void) { int x = 1; return f(&x, &x); }" "a relational comparison of pointers"
#guard out "static int f(int *p, int *q) { return p >= q; } int main(void) { int x = 1; return f(&x, &x); }" "a relational comparison of pointers"
-- compared with the address of an object of static storage duration, of a
-- part of one, or of a part of what a pointer of the function points to
-- (stage 24): it is live, so neither pointer is indeterminate (6.2.4p2)
#guard prof "static int x; static int f(int *p) { return p == &x; } int main(void) { return f(&x); }" = "in"
#guard prof "static const int t[3] = {1, 2, 3}; static int f(const int *p) { return (p == t) + (&t[1] != p) * 2; } int main(void) { return f(t) + f(&t[1]); }" = "in"
#guard prof "struct s { int a; int b; }; static struct s g; static int f(const int *p, struct s *q) { return (&g.b == p) + (p != &q->a); } int main(void) { struct s y = {1, 2}; return f(&y.a, &y); }" Target.rv32 = "in"
#guard prof "static int f(const char *s) { return s == \"ab\"; } int main(void) { return f(0); }" = "in"
#guard prof "static int g[2]; static int f(int *p) { int i = 1; return p == &g[i]; } int main(void) { return f(g); }" = "in"
-- not the address of an object of the function, whose lifetime ends
-- (6.2.4p2), nor two addresses, nor by <
#guard out "static int f(int *p) { int x = 1; return p == &x; } int main(void) { int y = 0; return f(&y); }" "x is not an object of static storage duration"
#guard out "static int g; int main(void) { return &g == &g; }" "neither of which the function holds"
#guard out "static int g; static int f(int *p) { return p < &g; } int main(void) { return f(&g); }" "a relational comparison of pointers"
#guard out "static int g; static int f(int *p) { return &g >= p; } int main(void) { return f(&g); }" "a relational comparison of pointers"
#guard out "static int f(int *p) { return p == (int *)4; } int main(void) { int y = 0; return f(&y); }" "a pointer compared that is not in the profile"
#guard prof "static int f(int **p) { return 1; } int main(void) { return f(0); }" = "in"
#guard out "static int f(volatile int *p) { return *p; } int main(void) { int x = 1; return f(&x); }" "is not in the profile"
-- an array is passed as a pointer to its first element (C17 6.3.2.1p3)
#guard prof "int a[3]; static int first(int *p) { return *p; } int main(void) { return first(a); }" = "in"
#guard prof "struct s { int v[2]; }; static int first(const int *p) { return *p; } int main(void) { struct s x = {{4, 5}}; return first(x.v); }" Target.rv32 = "in"
#guard out "static int first(int *p) { return *p; } int main(void) { int a[3]; a[0] = 1; return first(a); }" "may be unassigned"
#guard out "static const int a[3] = {1, 2, 3}; static void set(int *p) { *p = 1; } int main(void) { set((int *)a); return 0; }" "the conversion takes const away"
-- counted pointers: a parameter declared with `__counted_by(n)` points to
-- the first of n elements, and `p[i]` is checked against n
#guard prof "static int f(int *__counted_by(n) p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" Target.rv32 = "in"
#guard prof "static void fill(int *__counted_by(n) p, int n, int v) { for (int i = 0; i < n; i++) p[i] = v; } int main(void) { int a[3] = {1, 2, 3}; fill(a, 3, 7); return a[2]; }" = "in"
#guard prof "static long f(const long *__counted_by(n) p, unsigned char n) { long s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; } int main(void) { long a[3] = {1, 2, 3}; return (int)f(a, 3); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n, int i) { return p[i++]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3, 1); }" = "in"
-- the count of the call is checked where the function is called: these
-- are in the profile and stop when they run
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 4); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[3] = {1, 2, 3}; int k = 2; return f(a, k); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, -1); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, unsigned n) { return p[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, -1); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { p[n] = 1; return 0; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" = "in"
-- a counted pointer is passed on with a count that is no larger; the
-- array of a member; one object for one element
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } static int g(int *__counted_by(m) p, int m) { return f(p, m); } int main(void) { int a[3] = {1, 2, 3}; return g(a, 3); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } static int g(int *__counted_by(m) p, int m) { return f(p, m + 1); } int main(void) { int a[3] = {1, 2, 3}; return g(a, 3); }" = "in"
#guard prof "struct s { int v[4]; int k; }; static int f(const int *__counted_by(n) p, int n) { return p[n - 1]; } static int g(const struct s *q) { return f(q->v, 4); } int main(void) { struct s x = {{1, 2, 3, 4}, 5}; return g(&x); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int x = 1; return f(&x, 1); }" = "in"
-- a pointer parameter is passed for the elements that every call shows it has
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } static int g(int *p) { return f(p, 1); } int main(void) { int a[3] = {1, 2, 3}; return g(a); }" = "in"
#guard out "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int x = 1; return f(&x, 2); }" "the address of one object is passed for more elements than one"
#guard prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } static int g(int *p) { return f(p, 2); } int main(void) { int a[3] = {1, 2, 3}; return g(a); }" = "in"
#guard out "static int f(int *__counted_by(n) p, int n) { return p[0]; } static int g(int *p) { return f(p, 4); } int main(void) { int a[3] = {1, 2, 3}; return g(a); }" "g: p is passed for more elements than it is known to point to"
-- elements that are structures; the address of an element is a pointer
-- to one object
#guard prof "struct r { int x; int y; }; static int f(struct r *__counted_by(n) p, int n) { int s = 0; for (int i = 0; i < n; i++) { p[i].x += 1; s += p[i].x + p[i].y; } return s; } int main(void) { struct r a[2] = {{1, 2}, {3, 4}}; return f(a, 2); }" = "in"
#guard prof "static void set(int *q) { *q = 9; } static int g(const int *__counted_by(n) q, int n) { return q[0]; } static int f(int *__counted_by(n) p, int n) { set(&p[1]); return g(&p[1], 1); } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" Target.rv32 = "in"
-- a counted pointer moved on by a constant is passed for the elements
-- left (C17 6.5.6p8)
#guard prof "static int g(const int *__counted_by(n) q, int n) { return q[0]; } static int f(int *__counted_by(n) p, int n) { return g(p + 1, n - 1); } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" = "in"
#guard prof "static int g(const int *__counted_by(n) q, int n) { return q[0]; } static int f(int *__counted_by(n) p, int n) { return g(p + 2, n - 3); } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" = "in"
#guard prof "static int sum(const int *__counted_by(n) p, int n) { if (n == 0) return 0; return p[0] + sum(p + 1, n - 1); } int main(void) { int a[4] = {1, 2, 3, 4}; return sum(a, 4); }" Target.rv32 = "in"
-- the pointer itself, for fewer elements than its count
#guard prof "static int g(const int *__counted_by(n) q, int n) { return n > 0 ? q[0] : 0; } static int f(int *__counted_by(n) p, int n) { return g(p, n - 1); } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" = "in"
-- more elements than are left after the move
#guard out "static int g(const int *__counted_by(n) q, int n) { return q[0]; } static int f(int *__counted_by(n) p, int n) { return g(p + 1, n); } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" "p + 1 is passed for more elements than are left"
#guard out "static int g(const int *__counted_by(n) q, int n) { return q[0]; } static int f(int *__counted_by(n) p, int n) { return g(p + 2, n - 1); } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" "p + 2 is passed for more elements than are left"
-- a move by a value that is not a constant
#guard out "static int g(const int *__counted_by(n) q, int n) { return q[0]; } static int f(int *__counted_by(n) p, int n, int k) { return g(p + k, n - 1); } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3, 1); }" "p is moved on by a value that is not a constant"
-- the array has to be assigned, and a const array stays const
#guard out "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[2]; a[0] = 1; return f(a, 1); }" "may be unassigned"
#guard prof "static int f(const char *__counted_by(n) p, int n) { return p[n - 1]; } static const int k[2] = {1, 2}; static int g(const int *__counted_by(n) p, int n) { return p[0]; } int main(void) { return f(\"ab\", 3) + g(k, 2); }" = "in"
-- an object of the function with the name of the count is another object
#guard prof "static int f(int *__counted_by(n) p, int n) { { int n = 100; return p[n - 1]; } } int main(void) { int a[2] = {1, 2}; return f(a, 2); }" = "in"
-- a count of 64 bits, also on RV32: the value is checked in `long long`
#guard prof "static int f(int *__counted_by(n) p, long long n) { return p[0]; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }" Target.rv32 = "in"
#guard prof "static int f(int *__counted_by(n) p, long long n) { return p[0]; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }" = "in"
-- the program elaborated as for the plain compiler has no checked index
#guard ((prof "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }" Target.rv64 false).splitOn "the index is not checked").length > 1
-- the count stays what it was when the function was called
#guard out "static int f(int *__counted_by(n) p, int n) { n = 5; return p[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" "a subscript of p that is not checked"
#guard out "static int f(int *__counted_by(n) p, int n) { n++; return p[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" "__counted_by"
#guard out "static void g(int *q) { *q = 1; } static int f(int *__counted_by(n) p, int n) { g(&n); return p[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" "the address of n is passed, and n says how many elements a parameter points to"
#guard out "static void g(int *q) { *q += 1; } static int f(int *__counted_by(n) p, int n) { g(&n); return p[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" "the address of n is passed, and n says how many elements a parameter points to"
-- structures as values: assigned as a whole (C17 6.5.16.1p1, p2), passed
-- (6.5.2.2p4), returned (6.8.6.4p3); a member of the value of a call
-- (6.5.2.3p3)
#guard body "struct s { int a; int b[3]; } v = {1, {2, 3, 4}}; struct s w; w = v; return w.a;" = "in"
#guard body "struct s { int a; int b[3]; } v = {1, {2, 3, 4}}; struct s w; w = v; return w.a;" (t := Target.rv32) = "in"
#guard body "struct s { int a; int b[3]; } v = {1, {2, 3, 4}}, w, x; x = w = v; return x.b[2];" = "in"
#guard body "struct p { int x, y; }; struct q { struct p a; struct p t[2]; } v; struct p k = {1, 2}; v.a = k; v.t[0] = v.a; v.t[1] = k; struct q w = v; return w.t[1].y;" = "in"
#guard body "struct p { int x, y; }; struct p t[3] = {{1, 2}}; int i = 2; t[i] = t[i - 2]; return t[2].y;" = "in"
#guard prof "struct p { int x, y; }; static struct p mk(int x, int y) { struct p r; r.x = x; r.y = y; return r; } static int sum(struct p v) { v.x += 1; return v.x + v.y; } int main(void) { struct p a = mk(1, 2); return sum(a) + sum(mk(3, 4)) + mk(5, 6).y; }" = "in"
#guard prof "struct p { int x, y; }; static struct p mk(int x, int y) { struct p r; r.x = x; r.y = y; return r; } static int sum(struct p v) { v.x += 1; return v.x + v.y; } int main(void) { struct p a = mk(1, 2); return sum(a) + sum(mk(3, 4)) + mk(5, 6).y; }" Target.rv32 = "in"
#guard prof "struct p { int x, y; }; static struct p g; static void set(struct p *q, struct p v) { *q = v; } static struct p get(const struct p *q) { return *q; } int main(void) { struct p a = {1, 2}; set(&g, a); a = get(&g); return a.y; }" = "in"
#guard prof "struct p { int x, y; }; static struct p f(int k) { struct p r; if (k) { r.x = 1; r.y = 2; } else { r.y = 3; r.x = 4; } return r; } int main(void) { int k = 1; struct p a = k ? f(0) : f(1); return a.x; }" = "in"
-- the value of a structure that is not assigned on every path, or not as
-- a whole (C17 6.3.2.1p2)
#guard outBody "struct p { int x, y; } a, b; a.x = 1; b = a; return b.x;" "a structure of a may be read before it is assigned"
#guard out "struct p { int x, y; }; static struct p f(int k) { struct p r; if (k) { r.x = 1; r.y = 2; } return r; } int main(void) { return f(1).x; }" "a structure of r may be read before it is assigned"
#guard out "struct p { int x, y; }; static int sum(struct p v) { return v.x + v.y; } int main(void) { struct p a; a.y = 1; return sum(a); }" "a structure of a may be read before it is assigned"
#guard outBody "struct p { int x, y; }; struct q { struct p a; struct p b; } v; struct p k = {1, 2}; v.a = k; struct q w = v; return w.a.x;" "a structure of v may be read before it is assigned"
#guard body "struct p { int x, y; }; struct q { struct p a; struct p b; } v; struct p k = {1, 2}; v.a = k; k = v.a; return k.x;" = "in"
-- the object a pointer to a const type points to is not assigned as a whole
#guard out "struct p { int x, y; }; static void set(const struct p *q, struct p v) { *(struct p *)q = v; } int main(void) { struct p a = {1, 2}; set(&a, a); return a.y; }" "not in the profile"
-- a structure of another type
#guard out "struct p { int x, y; }; struct r { int x, y; }; static int f(struct p v) { return v.x; } int main(void) { struct r a = {1, 2}; return f(*(struct p *)&a); }" "not in the profile"
-- not in the profile yet: unions as values, members that point to objects of the function
#guard out "union u { int a; unsigned b; }; static union u f(union u v) { return v; } int main(void) { union u v; v.a = 1; return f(v).a; }" "is not in the profile"
#guard out "struct s { int a; int *p; }; static int f(struct s v) { return v.a; } int main(void) { struct s v; v.a = 1; v.p = &v.a; return f(v); }" "the address of a part of v is stored or returned"
#guard body "struct s { int a; int *p; } v; v.a = 1; return v.a;" = "in"
-- `*&v` is `v` (C17 6.5.3.2p3), also for a member of the value of a call
#guard body "struct s { int a; int b[3]; } v = {1, {2, 3, 4}}; return (&v)->a;" = "in"
#guard prof "struct in { int x, y; }; struct s { struct in in; int a[2]; }; static struct s f(int i) { struct s v = {{i, i + 1}, {i}}; return v; } int main(void) { return f(4).in.y + f(1).a[f(0).in.y]; }" = "in"
-- a compound literal with several members as a value (C17 6.5.2.5p5)
#guard prof "struct c { int re, im; }; static struct c add(struct c a, struct c b) { return (struct c){a.re + b.re, a.im + b.im}; } static void set(struct c *p) { *p = (struct c){1, 2}; } int main(void) { struct c x; set(&x); x = add(x, (struct c){3, x.re}); return x.im + (struct c){4, 5}.im; }" = "in"
#guard outBody "struct c { int re, im; } x; int y; x = (struct c){1, y}; return x.re;" "y may be read before it is assigned"
#guard body "struct s { int a; int b[3]; } v = {1, {2, 3, 4}}; return *v.b;" = "in"
#guard outBody "int a[2] = {1, 2}; int *p = a; return *p;" "a is not an object of static storage duration"
#guard prof "static int f(int a[2]) { return 0; } int main(void) { return f(0); }" = "in"
#guard body "int a[300] = {0}; return a[299];" = "in"
#guard body "int x = 1; int *p = &x; return *p;" = "in"
#guard body "long double d = 1.5; return (int)d;" = "in"
#guard body "int x = 0; l: x++; if (x < 3) goto l; return x;" = "in"
-- goto (stage 15): a label is checked from what every jump to it brings
#guard body "int x; if (1) goto l; x = 1; l: x = 2; return x;" = "in"
#guard outBody "int c = 1; int x; if (c) goto l; x = 1; l: return x;" "x may be read before it is assigned"
#guard body "int s = 0; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { s += i * j; if (s > 10) goto done; } done: return s;" = "in"
#guard body "int x = 0; if (x) { l: return x + 1; } else { x = 2; goto l; } return 0;" = "in"
#guard body "goto in; { int x; in: x = 2; return x; } return 0;" = "in"
#guard outBody "goto in; { int x = 5; in: x++; return x; } return 0;" "x may be read before it is assigned"
#guard outBody "int x = 1; switch (x) { case 1: l: return 1; } goto l;" "a named label in the body of a switch"
#guard body "int i = 0; goto mid; while (i < 10) { i += 2; mid: i++; } return i;" = "in"
-- unions (stage 16): members at the start, overlapping ones at one offset
-- and of one size, no _Bool; a member is read where any member of the
-- same offset was stored
#guard body "union u { int a; unsigned b; } v; v.a = 1; return v.a;" = "in"
#guard body "union u { int a; unsigned b; } v; v.a = -1; return v.b == 4294967295u;" = "in"
#guard body "struct s { int a; int b; }; union u { struct s s; int x; } v; v.x = 4; return v.s.a;" = "in"
#guard outBody "struct s { int a; int b; }; union u { struct s s; int x; } v; v.x = 4; return v.s.b;" "may be read before it is assigned"
#guard outBody "union u { int a; unsigned b; } v; return v.b;" "may be read before it is assigned"
#guard outBody "union u { unsigned char c; _Bool b; } v; v.c = 2; return v.b;" "object v of type union u is not in the profile"
#guard outBody "union u { long long l; int i; } v; v.i = 1; return (int)v.l;" "object v of type union u is not in the profile"
#guard outBody "union u { int i; unsigned char c[4]; } v; v.i = 1; return v.c[0];" "object v of type union u is not in the profile"
#guard body "union u { int a; unsigned b; }; struct t { int k; union u v; } x, y; x.k = 0; x.v.b = 3; y = x; return y.v.a;" = "in"
#guard prof "union u { int a; unsigned b; }; union u g; int main(void) { return g.a; }" = "in"
#guard prof "union u { int a; unsigned b; }; static int f(union u *p) { return p->a; } int main(void) { union u v; v.b = 2; return f(&v); }" = "in"
#guard outBody "volatile int x = 1; return x;" "that is not of a device register: a volatile object"
#guard prof "static int f(int *p) { return 0; } int main(void) { return f(0); }" = "in"
-- null pointers (stage 17): a pointer parameter may be null; `*p` is
-- checked (`Front.Elab.nullGuard`), and the pointer is compared with null
#guard prof "static int f(int *p) { if (p) return *p; return -1; } int main(void) { int x = 3; return f(&x) + f(0); }" = "in"
#guard prof "static int f(const int *p) { return !p ? 0 : *p; } int main(void) { int x = 3; return f(&x) + f((void *)0); }" = "in"
#guard prof "static int f(int *p) { return p != (void *)0 && 0 != p && !(p == 0); } int main(void) { return f(0); }" = "in"
#guard prof "static int f(int *p) { return *p; } int main(void) { return f(0); }" = "in"
#guard prof "struct s { int a; int b; }; static int f(struct s *p) { if (p == 0) return 0; p->b = 2; return p->a + p->b; } int main(void) { struct s v = {1, 2}; return f(&v) + f(0); }" = "in"
#guard prof "static int g(int *p) { return p ? *p : 0; } static int f(int *p) { return g(p); } int main(void) { return f(0); }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { return n ? p[0] : 0; } int main(void) { return f(0, 0); }" = "in"
#guard out "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { return f(0, 1); }" "a null pointer is passed for a parameter that points to elements"
-- on RV32 a 64-bit integer is a pair of words (`Front.Wide`): a structure
-- that the functions on it take and return as values
#guard prof "int main(void) { long long x = 1; return (int)x; }" Target.rv32 = "in"
#guard prof "static long long g = -5; static unsigned long long f(unsigned long long a, long long b) { a += (unsigned long long)b; a *= 3; a <<= 5; return a / 7 + a % 9; } int main(void) { long long x = 100000; x = x * x - g; g += x / 3; x++; --g; return (int)(f(1, x) >> 3) + (x < g) + (x == g); }" Target.rv32 = "in"
#guard prof "static long long t[3] = {1, 2, 3}; int main(void) { int i = 1; t[i] += t[i - 1]; t[2]++; return (int)(t[1] + t[2]); }" Target.rv32 = "in"

/-! ## Device registers

A volatile access through a pointer made from an integer constant is an
access to a device register (C17 6.3.2.3p5, 6.7.3p7): in the profile if
the platform has a device there that accepts it (`inDevice`), aligned for
the type. -/

/-- `in` if the program is in the profile for a platform with a device of
`n` bytes at `base` that accepts accesses of `w` bytes at multiples of
`w` (any if `w` is 0), else the reason. -/
def profDev (src : String) (base n : Nat) (w : Nat := 0) (t : Target := Target.rv64) : String :=
  match core src t >>= fun p => (forTarget t p true).map fun _ => p with
  | .error e => s!"error: {e}"
  | .ok p =>
    let acc : Nat → Nat → Bool := fun a s => w == 0 || (s == w && a % w == 0)
    let pf : Platform := { devices := [(base, n)], accepts := acc }
    match Sizes.check t p (Interp.inDevice pf) with
    | .ok () => "in"
    | .error e => e

/-- The same for `main` with the body `b`, a UART of 8 bytes at
0x10000000. -/
def devBody (b : String) (pre : String := "") (w : Nat := 0) (t : Target := Target.rv64) :
    String :=
  profDev (ElabTests.mainOf b pre) 0x10000000 8 w t

def uartPre : String :=
  "struct uart { unsigned char thr, ier, fcr, lcr, mcr, lsr, msr, scr; };\n" ++
  "#define UART ((volatile struct uart *)0x10000000)\n" ++
  "#define THR (*(volatile unsigned char *)0x10000000)\n"

def devOut (b frag : String) (w : Nat := 0) : Bool :=
  let r := devBody b uartPre w
  r != "in" && (r.splitOn frag).length > 1

#guard devBody "THR = 'h'; return 0;" uartPre = "in"
#guard devBody "unsigned char c = *(volatile unsigned char *)0x10000005; return c;" uartPre = "in"
#guard devBody "UART->thr = 'a'; return UART->lsr;" uartPre = "in"
#guard devBody "UART->scr = UART->lsr; return 0;" uartPre = "in"
#guard devBody "while (!(UART->lsr & 0x20)) { } UART->thr = 'x'; return 0;" uartPre = "in"
#guard devBody "*(volatile unsigned int *)0x10000004 = 1u; return 0;" uartPre = "in"
#guard devBody "return *(volatile unsigned long *)0x10000000 != 0;" uartPre = "in"
#guard devBody "return *(volatile unsigned long *)0x10000000 != 0;" uartPre (t := Target.rv32) = "in"
-- an access of 64 bits is one on RV64 only
#guard devBody "return *(volatile unsigned long long *)0x10000000 != 0;" uartPre = "in"
#guard ((devBody "return *(volatile unsigned long long *)0x10000000 != 0;" uartPre (t := Target.rv32)).splitOn
  "no larger than a register of the processor").length == 2
#guard profDev ("static void put(int c) { *(volatile unsigned char *)0x10000000 = (unsigned char)c; }\n" ++
  "int main(void) { put('a'); put('b'); return 0; }") 0x10000000 8 = "in"
-- the program is checked for the platform: without the device, or
-- outside it, the access is not in the profile
#guard outBody "THR = 'h'; return 0;" "not of a device register of the platform" uartPre
#guard devOut "*(volatile unsigned char *)0x10000008 = 1; return 0;" "at 0x10000008 that is not of a device register"
#guard devOut "return *(volatile unsigned int *)0x10000006;" "that is not of a device register"
#guard devOut "*(volatile unsigned char *)0x0 = 1; return 0;" "a volatile write that is not of a device register"
-- aligned for the type (C17 6.2.8p1), and as the device accepts it
#guard devOut "*(volatile unsigned short *)0x10000001 = 1; return 0;" "aligned for its type"
#guard devOut "return *(volatile unsigned int *)0x10000000;" "not of a device register" (w := 1)
#guard devBody "return THR;" uartPre (w := 1) = "in"
-- a register read as _Bool may hold another value than 0 or 1
#guard devOut "_Bool b = *(volatile _Bool *)0x10000000; return b;" "_Bool"
#guard devBody "*(volatile _Bool *)0x10000000 = 1; return 0;" uartPre = "in"
-- registers are reached by *(volatile T *)ADDRESS and members only: not
-- by a subscript, not through a pointer object, and not as an object
#guard devOut "((volatile unsigned char *)0x10000000)[1] = 1; return 0;" "is not of a device register"
#guard devOut "volatile unsigned char *u = (volatile unsigned char *)0x10000000; *u = 1; return 0;" "not in the profile"
#guard devOut "volatile int x = 1; return x;" "a volatile object"
-- the value written is an integer
#guard devOut "THR = (void)0; return 0;" "void"

/-! ## No unsequenced side effects (stage 26)

A side effect on an object unsequenced with another one on it or with a
read of it is undefined (C17 6.5p2): not in the profile, though the
semantics gives such a program the meaning of the order it evaluates in. -/

#guard outBody "int i = 0; i = i++ + 1; return i;" "i is modified and also read or modified"
#guard outBody "int i = 0; int j = i++ + i; return j;" "unsequenced (C17 6.5p2)"
#guard outBody "int a[2] = {0, 0}; int i = 0; a[i] = i++; return a[0];" "unsequenced"
#guard outBody "int i = 0, j = 0; j = (i = 1) + (i = 2); return j;" "unsequenced"
#guard outBody "int i = 0; i = i++; return i;" "unsequenced"
-- the value of the left operand of a compound assignment is read, also
-- beside a side effect in an argument
#guard out "static int f(int x) { return x; } int main(void) { int i = 0; i += f(i++); return i; }" "unsequenced"
#guard prof "static int f(int x) { return x; } int main(void) { int i = 0; i = f(i++); return i; }" = "in"
-- the elements at two unknown indices may be one, their members are not
#guard outBody "struct { int x, y; } a[3] = {0}; int i = 0, j = 1; a[i].x = a[j].x = 1; return a[0].x;" "unsequenced"
#guard body "struct { int x, y; } a[3] = {0}; int i = 0, j = 1; a[i].x = a[j].y = 1; return a[0].x;" = "in"
-- an assignment to a bit-field is several in the core program, the first of
-- which keeps the value of the right operand
#guard outBody "struct { unsigned f : 11; } v[3] = {0}; int i = 0; v[i].f = i++; return v[0].f;" "unsequenced"
#guard outBody "struct { unsigned f : 11; int n; } v[3] = {0}; v[v[0].n].f = (v[0].n = 1); return v[1].f;" "unsequenced"
#guard outBody "struct { unsigned f : 11; } s = {0}; s.f = s.f++ + 1; return s.f;" "unsequenced"
#guard outBody "struct { unsigned f : 11; } s = {0}; s.f += s.f++; return s.f;" "unsequenced"
#guard body "struct { unsigned f : 3, g : 11; } s = {0}; s.f = s.g = 5; s.f = s.g++; return s.f;" = "in"
#guard body "struct { unsigned f : 3, g : 11; } s = {0}; return (s.f = 5) + s.g;" = "in"
#guard outBody "struct { unsigned f : 3, g : 11; } s = {0}; return (s.f = 5) + s.f;" "unsequenced"
-- 64-bit operators on RV32 are calls of functions
#guard [Target.rv64, Target.rv32].all fun t =>
  out "int main(void) { long long x = 1; x = x++ + 1; return (int)x; }" "unsequenced" t &&
  out "int main(void) { long long x = 1; x += x++; return (int)x; }" "unsequenced" t &&
  out "static long long a[3]; int main(void) { int i = 0; a[i] += i++; return (int)a[0]; }" "unsequenced" t &&
  prof "static long long f(long long x) { return x; } int main(void) { long long x = 1; x = f(x++) + 1; return (int)x; }" t = "in"
#guard out "static int f(int a, int b) { return a + b; } int main(void) { int i = 0; return f(i++, i); }" "unsequenced"
#guard out "static int f(int x) { return x; } int main(void) { int i = 0; return f(i++) + i; }" "unsequenced"
#guard outBody "short v[4] = {0}; int i = 2; return v[2]++ + v[i];" "v is modified"
#guard outBody "struct s { int a; int b; } x = {1, 2}; return x.a++ + x.a;" "x is modified"
#guard outBody "union u { int a; int b; } x; x.a = 1; return x.a++ + x.b;" "x is modified"
-- through pointers: two pointers may point to one object, or to an object
-- of static storage duration
#guard out "struct s { int a; int b; }; static void f(struct s *p) { p->a = p->a++; } int main(void) { struct s x = {1, 2}; f(&x); return x.a; }" "the object p points to"
#guard out "struct s { int a; int b; }; static void f(struct s *p, struct s *q) { p->a = q->b++; } int main(void) { struct s x = {1, 2}; f(&x, &x); return x.a; }" "the object p points to"
#guard out "static int g; static void f(int *p) { *p = g++; } int main(void) { int x = 0; f(&x); return x; }" "the object p points to"
-- sequenced, or of distinct objects
#guard body "int i = 0, j = 0; i = i + 1; i++; j = (i++, i); j += i; return j && i++;" = "in"
#guard body "int i = 0, j = 0; i = j++ ? i : 2; int a[2] = {0, 0}; a[i] = i; a[j++] = 1; return a[0];" = "in"
#guard body "short v[4] = {0}; return v[2]++ + v[3];" = "in"
#guard body "struct s { int a; int b; } x = {1, 2}; return x.a++ + x.b;" = "in"
#guard prof "static int f(int x) { return x + 1; } int main(void) { int i = 0; i = f(i++); return i; }" = "in"
#guard prof "struct s { int a; int b; }; static void f(struct s *p) { p->a = p->b++; } int main(void) { struct s x = {1, 2}; f(&x); return x.a; }" = "in"
#guard prof "static void f(int *p, int x) { *p = x++; } int main(void) { int y = 0; f(&y, 1); return y; }" = "in"
-- an access to a device register is a side effect (5.1.2.3p2): two to one
-- register are unsequenced; a register read and written back is not
#guard devOut "return UART->lsr + UART->lsr;" "a device register is accessed twice"
#guard devBody "THR = THR | 1; return UART->lsr & UART->scr;" uartPre = "in"

-- parameters that are pointers to functions (stage 28): called (6.5.2.2p1)
-- or passed on, never assigned or copied
#guard prof "static int twice(int x) { return 2 * x; } static int inc(int x) { return x + 1; } static int app(int (*f)(int), int x) { return f(x) + (*f)(x); } int main(void) { return app(twice, 1) + app(&inc, 2); }" = "in"
#guard prof "static int inc(int x) { return x + 1; } static int app(int (*f)(int), int x) { return f(x); } static int app2(int (*g)(int), int x) { return app(g, x); } int main(void) { return app2(inc, 3); }" = "in"
#guard prof "static int inc(int x) { return x + 1; } static int app(int (*const f)(int), int x) { return f(x); } int main(void) { return app(inc, 1); }" = "in"
#guard prof "static int app(int (*f)(int), int x) { return x > 0 ? app(f, x - 1) + f(x) : 0; } static int sq(int x) { return x * x; } int main(void) { return app(sq, 3); }" = "in"
#guard out "static int inc(int x) { return x + 1; } static int app(int (*f)(int), int x) { f = inc; return f(x); } int main(void) { return app(inc, 3); }" "a pointer to a function is assigned to a parameter"
#guard prof "static int inc(int x) { return x + 1; } static int app(int (*f)(int), int x) { int (*h)(int) = f; return h(x); } int main(void) { return app(inc, 3); }" = "in"
#guard prof "static int inc(int x) { return x + 1; } int main(void) { int (*f)(int) = inc; return f(1); }" = "in"
#guard out "static int inc(int x) { return x + 1; } int main(void) { int (*f)(int) = inc, (**g)(int) = &f; return (*g)(1); }" "the address of f is assigned to a pointer"
#guard out "static int inc(int x) { return x + 1; } static int app(int (*f)(int), int x) { return f == f; } int main(void) { return app(inc, 3); }" "f is not a pointer that has been assigned"
#guard out "static int app(int (*f)(int), int x) { return f(x); } int main(void) { return app(0, 1); }" "not the name of a function or a pointer to a function the function was given"
-- the parameters of a function called through a pointer are not declared
-- with __counted_by: the type of the pointer does not say the count
#guard out "static int sum(int n, int *__counted_by(n) p) { return n; } static int app(int (*f)(int, int *), int x) { return x; } int main(void) { return app(sum, 3); }" "has a parameter declared with __counted_by"
-- an out-parameter of a function called through a pointer is passed an
-- object that is assigned
#guard out "static void set(int *p) { *p = 1; } static int app(void (*f)(int *)) { int x; f(&x); return x; } int main(void) { return app(set); }" "is passed through a pointer to a function"
#guard prof "static void set(int *p) { *p = 1; } static int app(void (*f)(int *)) { int x = 0; f(&x); return x; } int main(void) { return app(set); }" = "in"

-- pointers to objects of the function (stage 29): `p = &y` for an object
-- `y` declared before `p`, in its block or one around it, so that `y`
-- lives as long as `p` (6.2.4p2, p6); the scope records which object `p`
-- points to, and `*p` is that object (6.5.3.2p4): read, assigned, or
-- passed as its address
#guard body "int x = 1; int *p = &x; *p = 2; return x;" = "in"
#guard body "int x = 1; int *p = &x; *p += 2; return *p;" = "in"
#guard body "int x = 1; int *p = &x; x = 5; return *p;" = "in"
#guard body "int x = 1; const int *c = &x; return *c;" = "in"
#guard body "int x = 1; int *p = &x; int *r; r = p; *r = 5; return x;" = "in"
#guard body "int x = 1, y = 2; int *p = &x; *p = 3; p = &y; *p = 4; return x + y;" = "in"
#guard body "int s = 0; int *p = &s; for (int i = 0; i < 4; i++) *p += i; return s;" = "in"
#guard body "struct s { int a; int b; } v = {1, 2}; struct s *q = &v; q->a = 3; return v.a + q->b;" = "in"
#guard body "struct s { int a; int b[2]; } v = {1, {2, 3}}; struct s *q = &v; q->b[1] = 5; return v.b[1] + q->a;" = "in"
#guard body "int x = 1; int *p = &x; p = 0; return x;" = "in"
#guard prof "static void set(int *p) { *p = 7; } int main(void) { int x = 0; int *p = &x; set(p); return x; }" = "in"
#guard prof "static int f(int *__counted_by(n) p, int n) { return n; } int main(void) { int x = 3; int *p = &x; return f(p, 1); }" = "in"
#guard prof "static int f(int x) { int *p = &x; *p = 2; return x; } int main(void) { return f(1); }" = "in"
-- not an object that may be unassigned, not one whose lifetime ends
-- before the pointer's, not one of two the pointer may point to, not a
-- const object through a pointer that is not const
#guard prof "static void set(int *p) { *p = 7; } int main(void) { int x; int *p = &x; set(p); return x; }" ≠ "in"
#guard outBody "int x; int *p = &x; return *p;" "x may be read before it is assigned"
#guard outBody "int *p; { int x = 1; p = &x; } return *p;" "nor an object of the function declared before the pointer"
#guard outBody "int x = 1, y = 2; int *p = &x; if (y) p = &y; return *p;" "p is not a pointer to an object of the profile"
#guard outBody "const int x = 1; int *p = (int *)&x; *p = 2; return x;" "takes const away"
#guard outBody "int x = 1; int *p = &x; return p == &x;" "p is not a pointer that has been assigned"
-- `*p` is `x`, so `x++ + *p` reads `x` unsequenced with its change (6.5p2)
#guard outBody "int x = 1; int *p = &x; return x++ + *p;" "unsequenced"
#guard prof "static int f(int x) { int *p = &x; return x++ + *p; } int main(void) { return f(1); }" ≠ "in"
#guard body "int x = 1, y = 2; int *p = &x; return y++ + *p;" = "in"

-- objects of static storage duration of pointer type (stage 30): no
-- initialiser or a null pointer (6.7.9p10), or the address of an object of
-- static storage duration, or of a part of one, of the type the pointer
-- points to (6.6p9, 6.7.9p11); the program reads them and what they point
-- to, and does not assign them
#guard prof "static int g = 3; static int *gp = &g; int main(void) { return *gp; }" = "in"
#guard prof "static int t[4] = {5, 6, 7, 8}; static int *gq = &t[2]; int main(void) { *gq = 1; return t[2]; }" = "in"
#guard prof "struct s { int a; int b[3]; }; static struct s v; static int *gr = &v.b[1]; int main(void) { return *gr; }" = "in"
#guard prof "static int t[4]; static int *gp = t; int main(void) { *gp = 1; return t[0]; }" = "in"
#guard prof "static const char *gs = \"abc\"; int main(void) { return *gs; }" = "in"
#guard prof "static const int k = 2; static const int *gk = &k; int main(void) { return *gk; }" = "in"
#guard prof "static const int *gn; int main(void) { return gn == 0; }" = "in"
#guard prof "static int *gz = 0; int main(void) { if (gz) return *gz; return 0; }" = "in"
#guard prof "static int *gz = 0; int main(void) { if (gz) return *gz; return 0; }" Target.rv32 = "in"
#guard prof "static int g; static int *gp = &g; static void set(int *p) { *p = 4; } int main(void) { set(gp); return g; }" = "in"
#guard prof "static int g; static int *gp = &g; static void bump(void) { *gp += 1; } int main(void) { bump(); return g; }" = "in"
#guard prof "static int g; static int *gp = &g; int main(void) { int *q = gp; *q = 2; return (gp == &g) + g; }" = "in"
-- assigned, const, returned (stage 38)
#guard prof "static int g; static int *gp = &g; int main(void) { gp = 0; return 0; }" = "in"
#guard prof "static int g, h; static int *gp = &g; int main(void) { gp = &h; return *gp; }" = "in"
#guard prof "static int g; static int *const gp = &g; int main(void) { return *gp; }" = "in"
#guard prof "static int g; static int *gp = &g; static int *f(void) { return gp; } int main(void) { int *p = f(); return *p; }" = "in"
-- not the address of a const object through a pointer that
-- is not const, nor of an object of another type
#guard out "static const int k = 1; static int *gp = (int *)&k; int main(void) { return *gp; }" "is initialised with an address that is not"
#guard out "static char *gs = \"abc\"; int main(void) { return *gs; }" "is initialised with an address that is not"
#guard out "static int g; static long *gp = (long *)&g; int main(void) { return (int)*gp; }" "is initialised with an address that is not"
#guard out "struct s { char c; int i; }; static struct s v; static char *gc = (char *)&v.i; int main(void) { return *gc; }" "is initialised with an address that is not"
#guard out "static int g; static int *gp = &g; int main(void) { return gp[0]; }" "a subscript of the pointer gp"

/-! ## Floating types (stage 31)

`float` and `double` wherever an integer type may stand, on both targets. A
conversion to an integer type is checked, unless the value is a constant
that the type has (C17 6.3.1.4p1). -/

/-- In the profile for both targets. -/
def both (src : String) : Bool := [Target.rv64, Target.rv32].all fun t => prof src t = "in"

#guard both (ElabTests.mainOf "double d = 1.5; return (int)(d * 2);" "")
#guard both "static float g; static double f(double x, float y) { return x / y; } int main(void) { g += f(g, 2); g++; return g < 3; }"
#guard both "struct s { float a; double b[2]; }; static void set(struct s *p, int i, double x) { p->b[i] += x; p->a *= x; } int main(void) { struct s v = {1, {2}}; set(&v, 1, 0.5); return !v.b[1]; }"
#guard both "static double t[3] = {1, 2, 3}; int main(void) { double s = 0; for (int i = 0; i < 3; i++) s += t[i]; return s == 6 ? 1 : 0; }"
#guard both "static void out(double *p) { *p = 1; } int main(void) { double d; out(&d); return d > 0; }"
#guard both "#include <safecc.h>\nstatic double sum(const double *__counted_by(n) p, int n) { double s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }\nint main(void) { double a[2] = {1, 2}; return sum(a, 2) > 2; }"
-- read before it is assigned (C17 6.3.2.1p2)
#guard outBody "double d; return d > 1;" "d"
-- no side effects unsequenced with each other or with a read: an operator is
-- a call in the core program, and a compound assignment is two
#guard outBody "double x = 1; x += x++; return x > 1;" "unsequenced"
#guard outBody "double x = 1; x = x++ * 2; return x > 1;" "unsequenced"
#guard outBody "double a[2] = {1, 2}; a[0] = a[0]++ * 2; return a[0] > 1;" "unsequenced"
#guard outBody "double a[2] = {1, 2}; int i = 0; a[i++] += a[1]--; return a[0] > 1;" "unsequenced"
#guard outBody "double x = 1; return x++ < x;" "unsequenced"
#guard outBody "double a[2] = {1, 2}; int i = 0; a[i] -= i++; return a[0] > 1;" "unsequenced"
#guard out "static double f(double x) { return x; } int main(void) { double x = 1; x += f(x++); return x > 1; }" "unsequenced"
#guard both "static double f(double x, double y) { return x + y; } int main(void) { double x = 1, y = 2; x = f(x++, y += 1); x = (y = 2) + 1; return x > y; }"
-- `long double` too
#guard prof "int main(void) { long double d = 1; return d > 0; }" = "in"
#guard prof "struct s { long double v[2]; }; static struct s g; static long double f(const long double *p, int i) { g.v[i] += *p; return g.v[i]--; } int main(void) { long double x = 2; return (int)f(&x, 1) + (unsigned char)x; }" = "in"
#guard prof "struct s { long double v[2]; }; static struct s g; static long double f(const long double *p, int i) { g.v[i] += *p; return g.v[i]--; } int main(void) { long double x = 2; return (int)f(&x, 1) + (unsigned char)x; }" Target.rv32 = "in"
#guard outBody "long double d; return d > 0;" "may be read before it is assigned"
#guard outBody "long double d = 1; d = d++; return 0;" "unsequenced"

-- elaborated without the checks of the profile too, for which
-- `Safe.driver_compileBounded_fp` is stated
#guard prof "static double g; static float half(double x) { return x / 2; } int main(void) { double d = 3; g = half(d) + 1; d *= g; return d > 7; }" Target.rv64 false = "in"

/-- The functions for floating-point arithmetic in the program of `main` with
the body `b`, elaborated for the profile if `guard`. -/
def fps (b : String) (guard : Bool := true) : List String :=
  match core (ElabTests.mainOf b "") Target.rv64 guard with
  | .ok p => (p.funs.map (·.name)).filterMap fun f => (f.dropPrefix? "__safecc_fp_").map (·.toString)
  | .error _ => []

#guard (fps "double d = 1; return (int)d;").contains "d2ic"
#guard (fps "float d = 1; unsigned long long u = d; return u != 0;").contains "f2uc"
-- the plain compiler calls the same functions: where they would divide by
-- zero the behaviour is undefined (6.3.1.4p1)
#guard fps "double d = 1; return (int)d;" false == fps "double d = 1; return (int)d;"
#guard (fps "return (int)2147483647.9;").isEmpty
#guard (fps "return (int)2147483648.0;").contains "d2ic"
#guard !(fps "double d = 1; _Bool b = d; return b;").contains "d2ic"

/-! ## Elements of an array from one on, and one past the last

A parameter declared with `__counted_by` takes the pointer where the count is a
constant that the array has the elements for (C17 6.5.6p8). -/

/-- `f(e)` for `int a[4]` and `f` with a counted parameter. -/
def tail (e : String) : String :=
  "static int f(const int *__counted_by(n) p, int n) { return n ? p[n - 1] : 0; } static int g(const int *p) { return *p; } int main(void) { static int a[4]; int i = 4; return " ++ e ++ "; }"

#guard both (tail "f(&a[4], 0) + f(a + 4, 0) + f(a + 1, 3) + f(&a[2], 2) + f(a + 2, 1) + f(a + (sizeof a / sizeof *a), 0) + i")
#guard both (tail "g(&a[3]) + g(a + 3) + g(a + 0) + i")
#guard out (tail "f(&a[4], 1) + i") "for more elements than it has"
#guard out (tail "f(a + 2, 3) + i") "for more elements than it has"
#guard out (tail "f(a + 5, 0) + i") "for more elements than it has"
#guard out (tail "f(a - 1, 1) + i") "points before the array"
#guard out (tail "f(a + 1, i)") "for more elements than it has"
#guard out (tail "g(&a[4]) + i") "one past the last element"
#guard out (tail "g(a + 4) + i") "one past the last element"
-- which is compared (C17 6.5.9p6)
#guard prof (tail "(&a[4] == &a[0]) + i") = "in"
#guard out "static int a[3]; int main(void) { const int *p = &a[3]; return p == 0; }" "one past the last element"
-- an index that is not a constant ends the program when it runs, and so does an
-- element that is read
#guard both (tail "g(&a[i])")
#guard both (tail "a[4] + i")

-- an object of the program is one, whatever its name; the names of the implementation's own cannot be declared (7.1.3p2)
#guard out "int main(void) { int __x = 1; return __x++ + __x; }" "unsequenced"
#guard (core "int main(void) { int __safecc_value = 1; return __safecc_value++ + __safecc_value; }") matches .error _

/-! ## The address of a bit-field that is stored in several steps

`p->f = 1` keeps the address of the bytes in an object of the elaborator,
`.place`, the one pointer that an expression of the profile assigns
(`Var.adr`). -/

#guard both "struct s { unsigned a : 9; int b; }; static void f(struct s *p, int i) { p[0].a = (unsigned)i; } int main(void) { struct s x = {0}; f(&x, 2); return 0; }"
#guard both "struct s { unsigned a : 9; int b; }; static void f(struct s *p, int i) { p[1].a = (unsigned)i; } int main(void) { struct s x = {0}; f(&x, 2); return 0; }" == false
#guard both "struct s { unsigned a : 9; int b; }; static unsigned f(struct s *p) { return p->a = 300; } int main(void) { struct s x = {0}; return f(&x) == 300 && x.a++ == 300 && (x.a = 1) + x.b; }"
#guard both "struct s { unsigned a : 9; int b; }; int main(void) { struct s x[2]; for (int i = 0; i < 2; i++) { x[i].a = 0; x[i].b = i; } return (int)x[1].b; }"

/-- The core program of `struct s x[2]; ... x[i].a = f();` with `h` applied to
its assignment `(.place = l, e)`: to the assignment of `.place` and to `e`. -/
def placed (h : Expr → Expr → Expr) : Except String Unit := do
  let p ← core "struct s { unsigned a : 9; int b; }; static unsigned f(void) { return 3; } static struct s x[2]; int main(void) { int i = 1; x[i].a = f(); return (int)x[1].a; }"
  let rec go : Expr → Expr
    | .comma (.assign t (.var x) l) e => if x == Safe.adrName then h (.assign t (.var x) l) e else .comma (.assign t (.var x) l) (go e)
    | .comma a b => .comma a (go b)
    | e => e
  let rec st : Stmt → Stmt
    | .seq a b => .seq (st a) (st b)
    | .block ds b => .block ds (st b)
    | .expr e => .expr (go e)
    | s => s
  Safe.check Target.rv64 { p with funs := p.funs.map fun fd => { fd with body := st fd.body } }

/-- Whether `placed h` is rejected with a message that has `frag` in it. -/
def placedOut (frag : String) (h : Expr → Expr → Expr) : Bool :=
  match placed h with
  | .ok () => false
  | .error e => (e.splitOn frag).length > 1

/-- A call that is no quiet function (`Safe.quietOf`). -/
def callF : Expr := .call (.function (.int .uint) [] false) (.funcAddr "f") []

#guard placed .comma matches .ok ()
-- also while a function is called, which has an object of its own (it was one for the program before)
#guard placed (fun p e => .comma callF (.comma p e)) matches .ok ()
#guard placed (fun p e => .comma p (.comma callF e)) matches .ok ()
-- not twice, and not read after the expression or without it
#guard placedOut "assigned inside an expression" fun p e => .comma p (.comma p e)
#guard placed (fun p e => .comma (.comma p e) (.comma p e)) matches .ok ()
#guard placedOut "not checked not to be a null pointer" fun p e => .comma (.comma p e) e
#guard placedOut "not checked not to be a null pointer" fun _ e => e
-- an operator that is a call leaves it alone, with 64-bit integers on RV32 too
#guard both "struct s { unsigned long long w : 40; unsigned a : 9; }; static void f(struct s *p, double x) { p->w += 1ull << 33; p->w *= 3; p->a += x; } int main(void) { struct s x = {1, 2}; f(&x, 1.5); return (int)x.a; }"
-- the side effect of the lvalue is one operand of the assignment (6.5p2)
#guard both "struct s { unsigned a : 9; int b; }; static struct s g[4]; int main(void) { int i = 0; g[i++].a = 3; g[i].b = 1; g[g[i].b++].a |= 1; return i; }"
#guard out "struct s { unsigned a : 9; int b; }; static struct s g[4]; int main(void) { int i = 0; g[i++].a = i; return i; }" "unsequenced"
#guard out "struct s { unsigned a : 9; int b; }; static struct s g[4]; int main(void) { int i = 0; g[i].a += i++; return i; }" "unsequenced"
#guard out "struct s { unsigned a : 9; int b; }; static void f(struct s *p) { p->a = p->a++; } int main(void) { struct s x = {1}; f(&x); return 0; }" "unsequenced"

/-! ## Pointers that move (C17 6.5.6p8, 6.5.8p5) -/

/-- A function `f` over the elements of a counted parameter, with the body `b`, in the
profile on both targets. -/
def moves (b : String) (n : String := "int") : Bool :=
  let src := s!"static int f(const int *__counted_by(n) p, {n} n) \{ int s = 0; {b} return s; } int main(void) \{ int a[4] = \{1, 2, 3, 4}; return f(a, 4); }"
  prof src = "in" && prof src Target.rv32 = "in"

-- an array that the function names, from its start and from its end
#guard body "int s = 0; for (int *p = a; p != a + 4; p++) s += *p; return s;" "static int a[4];" = "in"
#guard body "int a[4] = {1, 2, 3, 4}; int s = 0; const int *e = a + 4; for (const int *p = a; p < e; ++p) s += *p; return s;" = "in"
#guard body "int a[4] = {1, 2, 3, 4}; int s = 0; for (const int *p = a + 4; p > a; ) s += *--p; return s;" = "in"
#guard body "const char *s = \"abc\"; char b[4] = {0}; char *d = b; while ((*d++ = *s++)) ; return (int)(d - b);" = "in"
#guard body "struct s x = {1, {2, 3}}; int s = 0; for (int *p = x.v; p < x.v + 2; p++) s += *p; return s;" "struct s { int n; int v[2]; };" = "in"
#guard body "int s = 0; for (const int *p = m[1]; p < m[1] + 3; p++) s += *p; return s;" "static int m[2][3];" = "in"
-- one past the last element is formed and compared, also by the step after the last
#guard body "static int a[2]; int *p = a; p++; p++; return p == a + 2;" = "in"
-- the elements of a counted parameter
#guard moves "for (const int *q = p; q != p + n; q++) s += *q;"
#guard moves "const int *e = p + n; while (p < e) s += *p++;"
#guard moves "const int *q = p + n; while (q > p) s += *--q;"
#guard moves "while (n--) s += *p++;"
#guard moves "while (n--) s += *p++;" "unsigned long"
#guard moves "for (int i = 0; i < n; i++) s += *p++;"
#guard moves "for (; n >= 2; n -= 2) { s += p[1]; p += 2; }"
#guard moves "return *p;"
#guard moves "if (n > 0) return *p + f(p + 1, n - 1);"
#guard moves "for (int i = 0; i <= n; i++) s += n ? f(p + i, n - i) : 0;"
-- how far a pointer has come from the first element (C17 6.5.6p9), while the count goes down
#guard moves "const int *q = p; while (n && *q) { q++; n--; } s = (int)(q - p);"
#guard moves "const int *q; for (q = p; q < p + n && *q; q++) ; s = (int)(q - p) - (int)(p - q);" "unsigned long"
#guard moves "const int *q = p + n; while (p < q) p++; s = (int)(q - p);"
-- back to an element that a pointer before this one tells of: the condition says that there is one
#guard moves "const int *e = p + n; while (p < e && *p) p++; while (e > p && e[-1]) e--; s = (int)(e - p);"
#guard moves "const int *e = p + n; if (p != e) p++; while (e != p) { e--; s += *e; }"
-- also after a move that no comparison with the end of the array was needed for
#guard moves "const int *e = p + n; p++; while (p != e) s += *p++;"

/-- As `moves`, outside the profile for a reason that contains `frag`. -/
def noMoves (b frag : String) : Bool :=
  out s!"static int f(const int *__counted_by(n) p, int n) \{ int s = 0; {b} return s; } int main(void) \{ int a[4] = \{1, 2, 3, 4}; return f(a, 4); }" frag

-- nothing is known to be before the pointer, or after it
#guard noMoves "p++; p--;" "stay in its array"
#guard noMoves "p += n;" "stay in its array"
#guard noMoves "const int *e = p + n; p++; e--; p++; e--;" "stay in its array"
-- a check against a pointer that may be before the end of the array could end a program that
-- has a meaning, so there is none
#guard noMoves "if (n < 1) return 0; const int *q = p + (n - 1); while (p < q) { s += *p++ - *q--; }" "pointers"
#guard prof "static void f(int *p) { *p = 1; *p++; } int main(void) { int x = 1; f(&x); return x; }" = "in"
#guard out "static void f(int *p) { p++; *p = 1; } int main(void) { int x = 1; f(&x); return x; }" "an element that it points to"
-- a fact ends when what it speaks of changes
#guard noMoves "const int *e = p + n; e++; e = p; n = 7; p++; return *e;" "stay in its array"
#guard outBody "static int a[2], b[2]; int *p = a, *q = b; p++; q++; return p < q;" "6.5.8p5"
#guard outBody "static int a[2], b[2]; int *p = a, *q = b; p++; q++; return (int)(p - q);" "6.5.6p9"
/-! ## Constant numbers of elements (C17 6.5.6p8, 6.7.6.3p7) -/

/-- A function `f` with the parameter `p` and the body `b`, called by `main` with the body `m`. -/
def sizes (p b m : String) (pre : String := "") : String :=
  let src := s!"{pre} static int f({p}, int i) \{ {b} } int main(void) \{ {m} }"
  let r := prof src
  if prof src Target.rv32 = r then r else "differs"

-- the elements that every call passes, for an index that is checked, or has side effects
#guard sizes "const int *p" "return p[i];" "int a[4] = {1}, b[4] = {2}; return f(a, 1) + f(b, 2);" = "in"
#guard sizes "int *p" "int k = 0; p[k++] = i; return p[p[0]];" "int a[4] = {1}; return f(a, 1);" = "in"
#guard sizes "const int *p" "return i < 1 ? p[0] : p[i] + f(p, i - 1);" "int a[4] = {1}; return f(a, 1);" = "in"
#guard sizes "const struct s *p" "return p[i].x + p->x;" "static struct s m[3]; return f(m, 1);" "struct s { int x; };" = "in"
#guard sizes "const int *p" "return p[i];" "static int m[2][3]; int x = 1; return f(m[1], 2);" = "in"
-- the smallest number for a constant index, and for no other
#guard sizes "const int *p" "return p[1] + i;" "int a[4] = {1}, b[2] = {2}; return f(a, 1) + f(b, 2) + f(a + 2, 1);" = "in"
#guard ((sizes "const int *p" "return p[2] + i;" "int a[4] = {1}, b[2] = {2}; return f(a, 1) + f(b, 2);").splitOn "a subscript of the pointer p").length = 2
#guard ((sizes "const int *p" "return p[i];" "int a[4] = {1}, b[2] = {2}; return f(a, 1) + f(b, 1);").splitOn "a subscript of the pointer p").length = 2
-- the rest of an array: an index before its first element would have a meaning
#guard ((sizes "const int *p" "return p[i];" "int a[4] = {1}; return f(a + 1, -1);").splitOn "a subscript of the pointer p").length = 2
-- only the function itself says how many elements there are: nothing is known
#guard ((sizes "const int *p" "return p[i] + f(p, i);" "return 0;").splitOn "a subscript of the pointer p").length = 2
#guard ((sizes "const int *p" "return p[1] + (i ? f(p + 1, i - 1) : 0);" "int a[4] = {1}; return f(a, 1);").splitOn "a subscript of the pointer p").length = 2
-- a function that is called through a pointer
#guard ((sizes "const int *p" "return p[i];" "int a[4] = {1}; return g(f, a) + f(a, 1);" "static int g(int (*h)(const int *, int), const int *a) { return h(a, 1); } static int f(const int *p, int i);").splitOn "a subscript of the pointer p").length = 2
-- `static` in the brackets asks each call for the elements
#guard sizes "const int p[static 3]" "return p[i];" "int a[4] = {1}; return f(a, 1) + f(a + 1, 2);" = "in"
#guard sizes "const int p[static K + 1]" "return p[2];" "int a[3] = {1}; return f(a, 1);" "enum { K = 2 };" = "in"
#guard ((sizes "const int p[static 3]" "return p[0] + i;" "int a[2] = {1}; return f(a, 1);").splitOn "for more elements than it has").length = 2
#guard ((sizes "const int p[static 3]" "return p[0] + i;" "int a[4] = {1}; return f(a + 2, 1);").splitOn "elements").length = 2
#guard ((sizes "const int p[static 3]" "return p[0] + i;" "return f(0, 1);").splitOn "a null pointer is passed").length = 2
#guard ((sizes "const int p[static 3]" "return p[0] + i;" "static int x; return f(&x, 1);").splitOn "the address of one object is passed").length = 2
-- also where it stands in a declaration that is not the definition
#guard ((sizes "const int *p" "return p[0] + i;" "int a[2] = {1}; return f(a, 1);" "static int f(const int p[static 3], int i);").splitOn "for more elements than it has").length = 2

-- an array that only a pointer assigns (C17 6.3.2.1p2), in a loop whose condition compares
-- pointers at places that the check knows
#guard body "int a[4]; for (int *p = a; p < a + 4; p++) *p = 1; return a[3];" = "in"
#guard body "int a[4]; int *p = a; int *e = a + 4; while (p != e) *p++ = 1; return a[3];" = "in"
#guard body "int a[4]; int *p = a + 4; while (p > a) *--p = 1; return a[3];" = "in"
#guard body "struct s a[2]; for (struct s *p = a; p != a + 2; ++p) { p->x = 1; if (p == a) { p->y = 2; continue; } p->y = 3; } return a[1].y;" "struct s { int x, y; };" = "in"
#guard outBody "int a[4]; for (int *p = a; p < a + 3; p++) *p = 1; return a[3];" "may be read before it is assigned"
#guard outBody "int a[4]; for (int *p = a; p < a + 4; p++) { if (p == a + 2) break; *p = 1; } return a[3];" "may be read before it is assigned"
#guard outBody "int a[4]; for (int *p = a + 1; p < a + 4; p++) *p = 1; return a[0];" "may be read before it is assigned"
-- the lifetime of the array (C17 6.2.4p2)
#guard outBody "static int g[2]; int *p = g; { int a[2] = {1, 2}; p = a; p++; } return *p;" "a is not an object of static storage duration"
-- const is not taken away (C17 6.5.16.1p1)
#guard outBody "static const int g[2] = {1, 2}; int *p; const int *q = g; q++; p = (int *)q; *p = 1; return 0;" "takes const away"

/-! ## Stored pointers (stage 38)

Members, elements and objects of static storage duration of pointer type (C17 6.7.2.1p3, 6.2.4p3): null, or to
an object of static storage duration. -/

/-- A list node, a pool of them, and what holds pointers to them. -/
def nodes : String := "struct node { int key; struct node *next, *to[2]; struct { int v[3]; } in; };
static struct node pool[4], *head, *const first = &pool[0]; static const struct node *view;
"

/-- `prof` for a program with `nodes` and what it declares, and the body of `main`. -/
def list (decls main : String) (t : Target := Target.rv64) : String :=
  prof (nodes ++ decls ++ "\nint main(void) { " ++ main ++ " }") t

/-- Whether such a program is outside the profile for a reason that contains `frag`. -/
def outList (decls main frag : String) : Bool := out (nodes ++ decls ++ "\nint main(void) { " ++ main ++ " }") frag

/-- Functions, and what holds pointers to them. -/
def ops : String := "typedef int (*op)(int); static int inc(int x) { return x + 1; } static int dec(int x) { return x - 1; }
struct s { op f; int k; }; static const op table[3] = {inc, dec}; static struct s now = {&dec, 1};
"

-- what may be stored, and where
#guard list "" "head = &pool[1]; head->next = 0; pool[2].next = head; pool[2].to[1] = pool[2].next; return head->next == 0;" = "in"
#guard list "" "int i = 2; head = &pool[i]; head->to[i - 1] = first; head = head->to[1]; return head == first;" Target.rv32 = "in"
#guard list "" "struct node *n = pool; n->next = n->to[0] = &pool[1]; head = n; return head->next->key;" = "in"
#guard list "" "view = head; view = &pool[1]; int c = 1; head = c ? &pool[0] : 0; return view == head;" = "in"
#guard list "static int *spot = &pool[1].in.v[2];" "*spot = 3; spot = &pool[0].key; *spot += 1; spot = pool[1].in.v; return *spot;" = "in"
#guard list "" "struct node *t[2] = {&pool[0]}; t[1] = t[0]; struct node n = {1, 0}; n.next = t[1]; pool[1] = n; return n.next->key;" = "in"
-- what a stored pointer leads to: read, assigned, passed on
#guard list "static void set(int *p) { *p = 1; } static int get(const struct node *p) { return p->key; }"
  "head = &pool[0]; head->next = head; set(&head->next->key); set(&head->in.v[1]); int i = 1; head->in.v[i]++; return get(head->next) + head->next->in.v[i];" = "in"
#guard list "" "head = first; *head = pool[1]; pool[1] = *head->next; return 0;" = "in"
-- objects of the function and parameters that hold such pointers (`Safe.cellsIn`, `Safe.statsOf`)
#guard list "static void push(struct node *n) { n->next = head; head = n; }" "push(&pool[0]); push(head); push(first); return 0;" = "in"
#guard list "static struct node *pop(void) { struct node *n = head; if (n) head = n->next; return n; }" "struct node *p = pop(); return p != 0;" = "in"
#guard list "static int len(const struct node *n) { int k = 0; for (; n; n = n->next) k++; return k; }" "return len(head) + len(view);" = "in"
#guard list "static struct node *f(struct node *n, int k) { return k ? f(n->next, k - 1) : n; }" "head = f(first, 0); return 0;" = "in"
#guard list "" "struct node *p; while ((p = head) != 0) head = p->next; return 0;" = "in"
-- a function that keeps nothing takes other pointers too
#guard list "static int key(const struct node *n) { return n->next ? n->next->key : n->key; }" "struct node n = {1, 0}; return key(&n) + key(head);" = "in"
-- not the address of an object of a function (6.2.4p2)
#guard outList "" "struct node n = {1}; head = &n; return 0;" "is not an object of static storage duration"
#guard outList "static void push(struct node *n) { head = n; }" "struct node n = {1}; push(&pool[0]); push(&n); return 0;" "the pointer n may point to an object of a function"
#guard outList "static struct node *id(struct node *n) { return n; }" "struct node n = {1}; id(&n); return 0;" "the pointer n is returned"
#guard outList "" "int x = 1; struct { int *p; } s = {&x}; return *s.p;" "the address of x is stored or returned"
-- not const taken away (6.7.3p6), not another type
#guard outList "" "view = first; head = (struct node *)view; return 0;" "takes const away"
#guard outList "static int t[2]; static long *q;" "q = (long *)t; return 0;" "takes const away or changes the type"
#guard outList "static const int k = 1; static const int *q = &k; static int *r = (int *)&k;" "return *q;" "r is initialised with an address"
-- read before it is assigned (6.3.2.1p2)
#guard outList "" "struct { int n; struct node *p; } s; s.n = 1; return s.p != 0;" "a pointer in s may be read before it is assigned"
#guard outList "" "struct node *t[2]; t[0] = 0; return t[1] == 0;" "a pointer in t may be read before it is assigned"
-- `first` is const (6.5.16p2); the elaborator rejects the assignment
#guard outList "" "first = 0; return 0;" "error"
-- a pointer to a pointer is stored as another
#guard list "static struct node **link = &head;" "*link = first; link = &(*link)->next; *link = 0; return head->next == 0;" = "in"
-- pointers to pointers as objects of a function and as parameters (6.7.6.1), to links and to objects of the
-- function that hold static pointers; a call may fill such an object
#guard list "static void put(struct node **p, struct node *n) { while (*p) p = &(*p)->next; *p = n; }" "put(&head, &pool[1]); put(&head, first); return head->next == first;" = "in"
#guard list "static int pop(struct node **out) { *out = head; if (head) head = head->next; return head != 0; }" "struct node *n; pop(&n); return n == 0;" = "in"
#guard list "static int f(struct node **p, struct node **q) { return p == q ? 0 : (*p)->key; } struct list { struct node *a; }; static int g(struct list *l) { return f(&l->a, &l->a); }" "static struct list l; return g(&l);" Target.rv32 = "in"
#guard outList "static struct node *t; static void put(struct node **p) { t = *p; }" "struct node n = {1}; struct node *m = &n; put(&m); return 0;" "the address of the pointer m is passed"
#guard outList "static int pop(int c, struct node **out) { if (c) *out = head; return c; }" "struct node *n; pop(0, &n); return n == 0;" "may be unassigned"
-- pointers to functions in objects of static storage duration (6.3.2.1p4, 6.7.9p4): in tables, assigned, from a
-- parameter, in objects of a function that hold them; a call checks them for null (6.5.2.2p1)
#guard prof (ops ++ "int main(void) { int s = 0; for (int i = 0; i < 3; i++) if (table[i]) s += table[i](i); return s + now.f(1); }") = "in"
#guard prof (ops ++ "static void set(op f) { now.f = f; } int main(void) { set(dec); now.f = &inc; now.f = table[1]; return now.f == dec; }") Target.rv32 = "in"
#guard prof (ops ++ "static op get(int k) { return k ? now.f : inc; } int main(void) { now.f = get(0); struct s x = now; return x.f(2); }") = "in"
-- not a function that keeps what it is given, nor one with a count, nor one of another type (6.5.2.2p9)
#guard out "static const int *last; static void keep(const int *p) { last = p; } static void (*const t[1])(const int *) = {keep}; int main(void) { int a = 3; t[0](&a); return 0; }" "keep, which has the type of a function called through a pointer, stores or returns the pointer p"
#guard out "static int f(int *__counted_by(n) p, int n) { return p[0]; } static int (*const t[1])(int *, int) = {f}; int main(void) { return 0; }" "t is initialised with an address that is not"
#guard out (ops ++ "static int (*const u[1])(void) = {(int (*)(void))inc}; int main(void) { return u[0](); }") "u is initialised with an address that is not"
-- not passed on, for it may be null
#guard out (ops ++ "static int app(op f) { return f(1); } int main(void) { return app(now.f); }") "an argument for a pointer to a function"
-- the pointer is evaluated once
#guard out (ops ++ "static int i; int main(void) { return table[i++](2); }") "whose evaluation changes an object"
-- `<` (6.5.8p5), and subscripts of a stored pointer
#guard outList "" "return head < first;" "a relational comparison of pointers"
#guard outList "static int t[4], *q = t;" "return q[1];" "q"
-- initialisers (6.7.9p11, 6.6p9)
#guard prof "struct s { const char *name; int *p; }; static int a[2]; static struct s t[2] = {{\"x\", &a[1]}, {0}}; int main(void) { return *t[0].name + (t[1].p == 0); }" = "in"
#guard prof "static int a, b; static int *const t[2] = {&a, &b}; int main(void) { *t[1] = 2; return b; }" Target.rv32 = "in"

end SafeTests
