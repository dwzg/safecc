-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide
import safecc.Compiler.Compile
import safecc.C.Print

/-!
# Elaboration

The elaborator (`safecc.Front.Elab`) on small translation units: the core
program it gives for a source text, run in the interpreter of the
semantics (`safecc.C.runProgram`), and the constraint violations it
reports. `tests/Run` has longer programs, which `scripts/difftest-run.sh`
also compiles with gcc and clang and runs as executables under qemu.

The checks are on what the standard fixes: the types of expressions
(through `sizeof`), the conversions, the meaning of initializers, scopes,
and which programs are rejected with which clause.
-/

namespace ElabTests

open safecc safecc.Front safecc.C

/-- The core program of a source text. -/
def core (src : String) (t : Target := Target.rv64) : Except String Program :=
  Id.run (elabFile t (fun _ => (none : Option String)) "main.c" (src ++ "\n"))

/-- What running a source text gives: `exit N`, `UB name`, or the error. -/
def run (src : String) (t : Target := Target.rv64) : String :=
  match core src t with
  | .error e => s!"error: {e}"
  | .ok prog =>
    match runProgram t prog with
    | .ok v => s!"exit {v}"
    | .error (.ub u) => s!"UB {((reprStr u).splitOn ".").getLastD ""}"
    | .error e => s!"stop: {reprStr e}"

/-- `main` with the body `b`, after the declarations `pre`. -/
def mainOf (b : String) (pre : String := "") : String := pre ++ " int main(void) { " ++ b ++ " }"

/-- The exit status of `main` with body `b`. -/
def val (b : String) (pre : String := "") (t : Target := Target.rv64) : String :=
  run (mainOf b pre) t

/-- Whether the program is rejected with a message that contains `frag`. -/
def rejects (src frag : String) : Bool :=
  match core src with
  | .error e => (e.splitOn frag).length > 1
  | .ok _ => false

/-! ## The types of expressions (§6.3.1.1, §6.3.1.8, §6.4.4, §6.5) -/

#guard val "return 1 + 2 * 3;" = "exit 7"
#guard val "char c = 1; short s = 2; return sizeof(c + c) + sizeof(s + s) + sizeof(+c);" = "exit 12"
#guard val "int i = 0; long l = 0; return sizeof(i + l);" = "exit 8"
#guard val "int i = 0; long l = 0; return sizeof(i + l);" "" Target.rv32 = "exit 4"
#guard val "return sizeof(void *) + sizeof(long) + sizeof(long long);" = "exit 24"
#guard val "return sizeof(void *) + sizeof(long) + sizeof(long long);" "" Target.rv32 = "exit 16"
#guard val "return sizeof 'a' + sizeof 1u + sizeof 1l + sizeof 1ll;" = "exit 24"
-- §6.4.4.1p5: the first type of the list that represents the value
#guard val "return sizeof 2147483647 + sizeof 2147483648 + sizeof 0x80000000;" = "exit 16"
#guard val "return sizeof 2147483648;" "" Target.rv32 = "exit 8"
#guard val "unsigned char c = 200; return (c + c) / 4;" = "exit 100"
#guard val "unsigned char c = 200; c += c; return c;" = "exit 144"
#guard val "int i = -1; unsigned u = 1; return (i < u) + 2 * (i < 1);" = "exit 2"
#guard val "unsigned u = 0; return u - 1 == 4294967295u;" = "exit 1"
#guard val "return (1 ? -1 : 1u) > 0;" = "exit 1"
#guard val "_Bool b = 256; return b + (_Bool)0.5f;" = "exit 2"
#guard val "_Bool b = 256; int x = 0; _Bool p = &x; return b + p;" = "exit 2"
#guard val "return (unsigned char)300 + (signed char)200 + 100;" = "exit 88"
#guard val "return -7 / 2 + 10 + (-7 % 2 + 10) * 16;" = "exit 151"
#guard val "return (1 << 3) + (256 >> 4) + (5 & 3) + (5 | 3) * 2 + (5 ^ 3);" = "exit 45"
#guard val "int x = 5; int a = x++; int b = ++x; int c = x--; return a + b * 2 + c * 3 + x * 4;" =
  "exit 64"
#guard val "int a, b; a = (b = 3, b + 1); return a * 10 + b;" = "exit 43"
#guard val "int a = 0; return (0 && (a = 1)) + (1 || (a = 2)) + a;" = "exit 1"
#guard val "int a = 0; return sizeof(a = 5) + a;" = "exit 4"

/-! ## Pointers and arrays (§6.3.2.1, §6.5.2.1, §6.5.3.2, §6.5.6) -/

#guard val "int a[4] = {1, 2, 3, 4}; int *p = a; return *(p + 2) + p[1] + 3[a] + (&a[3] - p);" = "exit 12"
#guard val "int a[4]; return sizeof a / sizeof a[0] + sizeof(&a[0] - a);" = "exit 12"
#guard val "int a[4]; return sizeof(&a[0] - a);" "" Target.rv32 = "exit 4"
#guard val "int a[2][3] = {{1, 2, 3}, {4, 5, 6}}; int (*r)[3] = a + 1; return (*r)[1] * 10 + a[0][2];" =
  "exit 53"
#guard val "const char *s = \"abc\"; return s[1] + sizeof \"abc\" + *\"x\";" = "exit 222"
#guard val "return f(3) + (*f)(4) + (&f)(5) + g(f, 6);"
  "static int f(int x) { return x * 2; } static int g(int (*h)(int), int x) { return h(x); }" =
  "exit 36"
#guard val "int x = 1; int *p = &x, **q = &p; **q = 7; return x + (p == &x) + (q != 0);" = "exit 9"
#guard val "int *p = 0; void *v = 0; char *c = (void *)0; return (p == 0) + (v == p) + !c;" = "exit 3"
#guard val "int a[3] = {5, 6, 7}; int *p = a; p++; p += 1; return *p-- + *p;" = "exit 13"

/-! ## Structures, unions and enumerations (§6.7.2) -/

#guard val "struct p a = {1, 2}, b; b = a; b.x = 5; return a.x + b.x * 10 + b.y * 100;"
  "struct p { int x, y; };" = "exit 251"
#guard val "struct n b = {2, 0}, a = {1, &b}; return a.next->v + a.v * 10;"
  "struct n { int v; struct n *next; };" = "exit 12"
#guard val "return sizeof(struct s) + _Alignof(struct s);" "struct s { char c; int i; char d; };" =
  "exit 16"
#guard val "union u v; v.i = 0x0102; return v.c[0] + v.c[1] * 10 + sizeof v;"
  "union u { int i; unsigned char c[4]; };" = "exit 16"
-- §6.5.2.3p3: a member of a structure value that is not an lvalue
#guard val "return f(g(3)).y;" "struct p { int x, y; }; static struct p g(int v) { struct p r = {v, v + 1}; return r; } \
  static struct p f(struct p a) { a.y += a.x; return a; }" = "exit 7"
#guard val "struct p a = {1, 2}, b = {3, 4}; int n = 0; return (n ? a : b).x + (a = b).y * 10 + (n, a).x * 100;"
  "struct p { int x, y; };" = "exit 343"
#guard val "return g().a[1] + *g().a + g().in.y;"
  "struct q { int a[2]; struct { int x, y; } in; }; static struct q g(void) { struct q r = {{5, 6}, {7, 8}}; return r; }" =
  "exit 19"
#guard rejects (mainOf "g().x = 1; return 0;" "struct p { int x, y; }; struct p g(void);") "not an lvalue (C17 6.5.16p2)"
#guard rejects (mainOf "int *q = &g().x; return 0;" "struct p { int x, y; }; struct p g(void);")
  "not an lvalue (C17 6.5.3.2p1)"
#guard val "struct p r = f(g(3)); return r.y;" "struct p { int x, y; }; static struct p g(int v) { struct p r = {v, v + 1}; return r; } \
  static struct p f(struct p a) { a.y += a.x; return a; }" = "exit 7"
#guard val "enum e v = C; return A + B * 10 + v * 2 + sizeof v;" "enum e { A, B = 4, C };" = "exit 54"
#guard val "return d.ctrl + d.data;" "struct dev { volatile int ctrl; const short data; }; static struct dev d = {10, 20};" =
  "exit 30"

/-! ## Initializers (§6.7.9) -/

#guard val "return a[0] + a[1] + a[4] + sizeof a / sizeof a[0];" "static int a[] = {1, 2, [4] = 9};" = "exit 17"
#guard val "int a[] = {1, 2, [4] = 9}; return a[0] + a[1] + a[3] + a[4] + sizeof a / sizeof a[0];" = "exit 17"
#guard val "int a[2][2] = {1, 2, 3}; return a[0][1] * 10 + a[1][0] + a[1][1];" = "exit 23"
#guard val "struct l v = {.b = {.y = 7}, 3}; return v.a.x + v.b.y + v.w;"
  "struct p { int x, y; }; struct l { struct p a, b; int w; };" = "exit 10"
#guard val "char s[] = \"ab\", t[2] = \"ab\", u[4] = \"ab\"; return sizeof s + sizeof t * 10 + u[2] + u[3];" =
  "exit 23"
#guard val "int a[3] = {[2] = 1, [0] = 2, [2] = 3}; return a[0] + a[1] + a[2];" = "exit 5"
#guard val "return *p + q[1] + (r == &a[3]);"
  "static int a[4] = {1, 2, 3, 4}; static int *p = &a[2], *q = a + 1, *r = a + 3;" = "exit 7"
#guard val "return s[0][1] + s[1][0];" "static const char *s[] = {\"ab\", \"cd\"};" = "exit 197"
#guard val "int n = 3; struct p a = {n, n + 1}, b = a; return b.x * b.y;" "struct p { int x, y; };" = "exit 12"
#guard val "return x;" "static int x = {5};" = "exit 5"
#guard val "return f() + f() + f();" "static int f(void) { static int n = 3; return n++; }" = "exit 12"

/-! ## Statements and scopes (§6.8, §6.2.1) -/

#guard val "int s = 0; for (int i = 0; i < 5; i++) { if (i == 3) continue; s += i; } return s;" = "exit 7"
#guard val "int i = 0; do i += 3; while (i < 10); while (i) { if (i-- == 8) break; } return i;" = "exit 7"
#guard val "return f(0) + f(1) * 10 + f(2) * 100;"
  "static int f(int c) { switch (c) { case 0: c = 5; case 1: c++; break; default: c = 1; } return c; }" =
  "exit 126"
#guard val "int x = 1; { int x = 2; { int x = 3; } x += 10; } return x;" = "exit 1"
#guard val "int r = 0; goto in; { int x; again: x = 2; r += x; in: if (r < 5) goto again; } return r;" = "exit 6"
#guard val "T T = 3; return T + sizeof(T);" "typedef char T;" = "exit 4"
#guard val "enum { A = 7 }; struct s { char c; } v; v.c = A; return v.c + sizeof(struct s);"
  "enum { A = 1 }; struct s { int a, b; };" = "exit 8"
#guard val "return x + y;" "int x; int x = 4; extern int y; int y; int y;" = "exit 4"
-- a selection or an iteration statement is a block, with its expressions, and so is each
-- of its substatements (§6.8.4p3, §6.8.5p5; tests/Run/scope_statements.c)
#guard val "enum { x = 1 }; { while (sizeof(enum { x = 2 }) == 4) break; return x; }" = "exit 1"
#guard val "enum { x = 1 }; if (sizeof(enum { x = 2 }) == 4) return x; else return 9;" = "exit 2"
#guard val "do ; while (sizeof(struct s { int a, b; }) == 0); return sizeof(struct s);" "struct s { char c; };" = "exit 1"
-- the scope of what the parameters of a definition declare is that of the body (§6.2.1p4;
-- tests/Run/scope_parameters.c), in one with an identifier list too, where clang differs
#guard val "return f(0);" "struct s { char c; }; int f(struct s { int a, b; } *p) { return sizeof(struct s); }" = "exit 8"
#guard val "return f(0) * 10 + A;" "int f(e) enum { A = 7 } e; { return A; } enum { A = 3 };" = "exit 73"
-- a parameter is in scope in the rest of its list (§6.2.1p7), so `[n]` below has no
-- constant size; a prototype has its scope to its end
#guard val "return f(0, 0);" "char T; int f(int T, char (*p)[sizeof T]) { return sizeof *p; }" = "exit 4"
#guard val "return f((char (*)[4])0, 1);" "int f(p, n) int n; char (*p)[sizeof n]; { return sizeof *p + n; }" = "exit 5"
#guard val "return f(0, 0);" "int f(int, char (*)[4]); int f(int U, char (*p)[sizeof U]); int f(int n, char (*p)[4]) { return sizeof *p; }" = "exit 4"
#guard rejects "enum { n = 2 }; int f(int n, int a[n]) { return a[n - 1]; } int main(void) { return 0; }"
  "variable length arrays are not supported"

/-! ## The core program -/

/-- The body of `main` in the core program, printed as C. -/
def body (src : String) : String :=
  match core src with
  | .ok prog =>
    (prog.funs.find? (·.name == "main")).elim "" fun f =>
      " ".intercalate (((Print.stmt 0 f.body).splitOn "\n").map
        (fun l => String.ofList (l.toList.dropWhile (· == ' '))) |>.filter (· != ""))
  | .error e => e

-- §6.3.1.1p2: the operand of `+` is promoted, and the result converted back by the assignment
#guard body "unsigned char c; int main(void) { c = c + 1; return 0; }" =
  "{ (c = ((unsigned char)((((int)(c)) + ((int)1ULL))))); return ((int)0ULL); }"
-- §6.3.1.8: the usual arithmetic conversions; §6.5.7p3: a shift promotes each operand
#guard body "int i; unsigned u; long l; short s; int main(void) { l = i + u; l = s << i; return i < l; }" =
  "{ (l = ((long)((((unsigned int)(i)) + u)))); (l = ((long)((((int)(s)) << i)))); \
    return (((long)(i)) < l); }"
-- §6.5.16.1: conversion as if by assignment, of arguments and results too
#guard body "char c; static long f(short s) { return s; } int main(void) { c = f(c); return c; }" =
  "{ (c = ((char)(((&f))(((short)(c)))))); return ((int)(c)); }"
-- an unnamed object of a condition is one of that block (§6.5.2.5p5, §6.8.4p3)
#guard body "int main(void) { if ((int){ 1 }) return 2; return 3; }" =
  "{ { int lit; ; if ((*((lit = ((int)1ULL)), (&lit)))) { return ((int)2ULL); } else { ; } } return ((int)3ULL); }"
-- an object of an inner scope gets its own name; a static object and the array of a
-- string literal one that is no identifier, after the elaborator's own object; the
-- arrays of the string literals are declared before the unit's own (`Ast.strDecls`), and
-- the static object where its block declares it (`Elab.newStat`)
#guard (core "int main(void) { int x = 1; { int x = 2; static int y; return x + y + *\"a\"; } }").toOption.map
    (fun p => (p.globals.map (·.name), p.funs.map fun f => match f.body with
      | .block ds _ => ds.map (·.1)
      | _ => [])) ==
  some ([".scratch", ".lit.97", "y.0"], [["x"]])
-- globals: read-only for const, and tentative definitions are zero-initialised; the
-- elaborator's own object `.scratch` (`Elab.scratchVar`) is the first of each program
#guard (core "const int k = 3; int t; extern int unused; static char s[] = \"hi\"; int main(void) { return k + t; }").toOption.map
    (fun p => p.globals.map fun g => (g.name, g.readOnly, g.init.length)) ==
  some [(".scratch", false, 0), (".lit.104.105", true, 3), ("k", true, 1), ("t", false, 0), ("s", false, 3)]

/-! ## Undefined behaviour is that of the semantics -/

#guard val "int x = 2147483647; return x + 1 > 0;" = "UB signedOverflow"
#guard val "int a[2] = {1, 2}; return a[2];" = "UB outOfBounds"
#guard val "int x; return x;" = "UB uninitialized"
#guard val "int *p = 0; return *p;" = "UB invalidDeref"
#guard val "char *s = \"abc\"; s[0] = 'x'; return 0;" = "UB writeReadOnly"
#guard val "int z = 0; return 1 / z;" = "UB divByZero"

/-! ## Constraint violations -/

#guard rejects (mainOf "return x;") "'x' is not declared (C17 6.5.1p2)"
#guard rejects (mainOf "const int k = 1; k = 2; return k;") "const-qualified type (C17 6.5.16p2)"
#guard rejects (mainOf "int *p; p = 5; return 0;") "an integer is converted to the pointer type"
-- §6.3.2.3p3: a null pointer constant is an integer constant expression
-- (§6.6p6) with the value 0, or one cast to `void *`. An expression with an
-- object among its operands is none, even where it is not evaluated and its
-- value is 0. `offsetof` (§7.19p3), an integer constant expression, is
-- folded from `(size_t)&((type *)0)->member`, and so is an integer cast from
-- an address constant with no object (§6.6p10).
#guard val "int *p = 1 - 1; char *q = (void *)(2 * 0); return (p == 0) + (q == (char)256) + !p;" = "exit 3"
#guard val "int *p; p = sizeof(int) - 4; return p == (1 ? 0 : 1);" = "exit 1"
#guard val "int *p = (long)&((struct s { int a, b; } *)0)->a; return !p;" = "exit 1"
#guard rejects (mainOf "int z = 0; int *p = 1 ? 0 : z; return 0;")
  "an integer is converted to the pointer type"
#guard rejects (mainOf "int z = 0; int *p = 0 && z; return 0;")
  "an integer is converted to the pointer type"
#guard rejects (mainOf "int z = 0; int *p = (long)(char *)(1 ? 0 : z); return 0;")
  "an integer is converted to the pointer type"
#guard val "return (long)&((struct s { int a, b; } *)0)->b + (long)(char *)16 + (_Bool)(char *)2;" = "exit 21"
#guard val "int z = 0; return (long)(char *)(1 ? 0 : z) + (long)(char *)(z ? 3 : 5);" = "exit 5"
#guard rejects (mainOf "int i; long *p = &i; return 0;") "are not compatible (C17 6.5.16.1p1)"
#guard rejects (mainOf "const int k = 1; int *p = &k; return 0;") "discards qualifiers (C17 6.5.16.1p1)"
#guard rejects (mainOf "void *v = 0; int (*g)(void) = v; return 0;") "are not compatible (C17 6.5.16.1p1)"
#guard !rejects (mainOf "int (*g)(void) = (void *)0; return g == 0;") ""
#guard rejects (mainOf "return f(1);" "static int f(int a, int b) { return a + b; }")
  "wrong number of arguments (C17 6.5.2.2p2)"
#guard rejects (mainOf "int x; long x; return 0;") "declared twice in a scope (C17 6.7p3)"
#guard rejects "extern int x; long x; int main(void) { return 0; }" "(C17 6.7p4)"
#guard rejects "int f(void) { return 1; } int f(void) { return 2; } int main(void) { return 0; }"
  "defined twice (C17 6.9p3)"
#guard rejects (mainOf "struct s v; return 0;" "struct s;") "incomplete type struct s (C17 6.7p7)"
#guard rejects (mainOf "int a[2] = {1, 2, 3}; return 0;") "too many initializers (C17 6.7.9p2)"
#guard rejects (mainOf "int a[][2] = {[0][5] = 1}; return 0;") "(C17 6.7.9p6)"
#guard rejects "static int f(void) { return 1; } static int x = f(); int main(void) { return x; }"
  "not a constant expression (C17 6.7.9p4)"
#guard rejects (mainOf "switch (1) { case 1: case 2 - 1: ; } return 0;") "appears twice (C17 6.8.4.2p3)"
#guard rejects (mainOf "break; return 0;") "(C17 6.8.6.3p1)"
#guard rejects (mainOf "switch (1) { default: continue; } return 0;") "(C17 6.8.6.2p1)"
#guard rejects (mainOf "goto l; return 0;") "is not defined (C17 6.8.6.1p1)"
#guard rejects "_Static_assert(sizeof(int) == 3, \"three\"); int main(void) { return 0; }"
  "static assertion failed: three"
#guard rejects (mainOf "struct s v = {1}; v = v; return 0;" "struct s { const int x; };")
  "has a const member (C17 6.5.16p2)"
#guard rejects (mainOf "return f();" "int f(void);") "'f' is used but not defined"
-- §5.1.2.2.1: main with parameters is started with argc 0 and argv[0] null;
-- §5.1.2.2.3: reaching its end returns 0
#guard run "int main(int argc, char **argv) { return argc + (argv[0] == 0) + 4; }" = "exit 5"
#guard run "int main(int argc, char *argv[]) { if (argc < 2) return main(argc + 1, argv) + 1; }" = "exit 2"
#guard rejects "int main(int argc) { return 0; }" "int main(void) or int main(int, char **)"
#guard rejects "int f(void) { return 0; }" "no function 'main'"

-- a message names the line of the block item or external declaration, and the function
#guard run "int f(void) {\n  int x = 1;\n  return y;\n}\nint main(void) { return f(); }" =
  "error: line 3: in function 'f': 'y' is not declared (C17 6.5.1p2)"
#guard run "int x;\n\nlong x;\nint main(void) { return 0; }" =
  "error: line 3: 'x' is declared with the types int and long (C17 6.7p4)"

/-! ## Compound literals (§6.5.2.5) -/

#guard val "return ((struct p){1, 2}).y + (int){3} + (int[]){4, 5, 6}[2];" "struct p { int x, y; };" = "exit 11"
#guard val "int *p = (int[3]){1}; p[1] = 5; return p[0] + p[1] + p[2] + sizeof (char[]){\"ab\"};" = "exit 9"
-- outside a function the object has static storage duration (§6.5.2.5p5)
#guard val "q[1] += 1; return q[0] + q[1] + s->y;"
  "struct p { int x, y; }; int *q = (int[]){1, 2}; struct p *s = &(struct p){.y = 4};" = "exit 8"
-- in a function it is an object of the enclosing block, initialized each
-- time the literal is evaluated
#guard val "int r = 0; for (int i = 0; i < 3; i++) { int *p = (int[]){i, 0}; p[1] += 5; r += p[0] + p[1]; } return r;" = "exit 18"
#guard val "int *p; { p = &(int){1}; } return *p;" = "UB deadObject"
#guard rejects (mainOf "static int *p = (int[]){1}; return 0;") "not a constant expression (C17 6.7.9p4)"
#guard rejects (mainOf "return sizeof (struct s){0};" "struct s;") "incomplete type struct s (C17 6.5.2.5p1)"
#guard rejects (mainOf "return (int[1]){1, 2}[0];") "too many initializers (C17 6.7.9p2)"

/-! ## Generic selections (§6.5.1.1) -/

#guard val "char c = 0; const long l = 0; int a[2]; return _Generic(c, char: 1, default: 0) + \
  _Generic(l, long: 2, const long: 100) + _Generic(a, int *: 4, int[2]: 100) + \
  _Generic('a', char: 100, int: 8) + _Generic(main, int (*)(void): 16) + _Generic(&a, int (*)[2]: 32);" = "exit 63"
-- the controlling expression and the other associations are not evaluated
#guard val "int i = 1; return _Generic(i++, long: i++, default: i) + _Generic(i, int: 0, default: \"s\"[5]);" = "exit 1"
#guard val "int i = 1; _Generic(i, int: i, default: 0) = 7; return i;" = "exit 7"
#guard rejects (mainOf "return _Generic(1L, int: 1, char: 2);") "no generic association for the type long"
#guard rejects (mainOf "return _Generic(1, int: 1, signed: 2);") "compatible types: int (C17 6.5.1.1p2)"
#guard rejects (mainOf "return _Generic(1, default: 1, default: 2);") "two default generic associations"
#guard rejects (mainOf "return _Generic(1, void: 1, default: 2);") "not a complete object type (C17 6.5.1.1p2)"
#guard rejects (mainOf "int x = 0; return _Generic(x, int: 1, long: *x);") "the operand of *"

/-! ## Anonymous structures and unions (§6.7.2.1p13) -/

#guard val "struct v v = {1, {{2, 3}}, 4}; v.y += v.a[0]; return v.t + v.x + v.y * 10 + v.z * 20 + sizeof v;"
  "struct v { int t; union { struct { int x, y; }; int a[2]; }; int z; };" = "exit 149"
#guard val "struct v v = {.y = 2, .t = 1}; struct v *p = &v; return p->t + p->y + p->x + p->z;"
  "struct v { int t; union { struct { int x, y; }; int a[2]; }; int z; };" = "exit 3"
#guard val "return (unsigned long)&((struct v *)0)->y;"
  "struct v { int t; union { struct { int x, y; }; int a[2]; }; int z; };" = "exit 8"
#guard rejects "struct s { int a; struct { int b; int a; }; }; int main(void) { return 0; }"
  "the member 'a' is declared twice (C17 6.7.2.1p13)"
#guard rejects "struct s { int a; int; }; int main(void) { return 0; }" "declares no member (C17 6.7.2.1p2)"
#guard rejects (mainOf "struct s v = {0}; return v.c;" "struct s { int a; struct { int b; }; };") "has no member 'c'"
#guard rejects (mainOf "struct s v = {0}; v.b = 1; return 0;" "struct s { int a; const struct { int b; }; };")
  "const-qualified type (C17 6.5.16p2)"

/-! ## Declarations in a block with `extern` (§6.2.2p4) -/

#guard run "int f(void); int main(void) { extern int n; n += 2; return n + f(); } \
  int n = 1; int f(void) { return n * 10; }" = "exit 33"
-- an object of the function does not take the name of the object of the program
#guard run "int f(void); int main(void) { int n = 5; { extern int n; n += 1; } return n + f(); } \
  int n = 1; int f(void) { return n * 10; }" = "exit 25"
#guard rejects (mainOf "extern int x = 1; return x;") "has an initializer (C17 6.7.9p5)"
#guard rejects (mainOf "int x = 0; extern int x; return x;") "declared twice in a scope (C17 6.7p3)"
#guard rejects (mainOf "extern int x; return x;" "long x;") "with the types long and int (C17 6.7p4)"
#guard rejects (mainOf "for (static int i = 0; i < 2; i++) { } return 0;") "(C17 6.8.5p3)"

/-! ## Bit-fields (§6.7.2.1) -/

-- layout as the psABI has it: from the least significant bit, inside a
-- unit of the declared type; the structure is aligned as the declared types
#guard val "return sizeof(struct s) + 10 * _Alignof(struct s);" "struct s { char c; int b : 3; };" = "exit 44"
#guard val "return sizeof(struct s) + 10 * (unsigned long)&((struct s *)0)->d;"
  "struct s { char c; int a : 20; int b : 20; char d; };" = "exit 78"
#guard val "return sizeof(struct s);" "struct s { char c; int : 0; char d; };" = "exit 5"
#guard val "return sizeof(struct s) + sizeof(union u);"
  "struct s { long long a : 33; char c; }; union u { int a : 9; char c; };" = "exit 12"
#guard (val "return sizeof(struct s);" "struct s { long a : 33; char c; };" Target.rv32).startsWith "error"
-- signed and unsigned, _Bool, storing wraps (§6.3.1.3), the value of an assignment
#guard val "struct s v; v.u = 9; v.i = 5; v.b = 4; return v.u + (v.i == -3) * 10 + v.b * 20 + ((v.i = 7) == -1) * 40;"
  "struct s { unsigned u : 3; int i : 3; _Bool b : 1; };" = "exit 71"
-- the bits are in the bytes where the ABI has them
#guard val "struct s v = {5, 1, 0x1ff}; unsigned char *p = (unsigned char *)&v; return p[0] - p[1];"
  "struct s { unsigned a : 3, b : 1, c : 9; };" = "exit 222"
-- §6.3.1.1p2: a bit-field narrower than int promotes to int
#guard val "struct s v = {0, 0}; return (v.a - 1 < 0) + 2 * (v.w - 1 < 0) + 4 * (sizeof(v.a + 0) == 4);"
  "struct s { unsigned a : 3; unsigned w : 32; };" = "exit 5"
-- compound assignment, ++ and --: the lvalue is evaluated once
#guard val "struct s a[2] = {{1, 2}, {3, 4}}; int i = 0; a[i++].x += 6; a[i].y--; return a[0].x + a[1].y * 10 + i * 100 + (a[1].x++ == 3) * 50;"
  "struct s { unsigned x : 3; int y : 4; };" = "exit 187"
-- through a pointer, evaluated again for each byte; postfix ++ and -- keep the
-- value before in the elaborator's own object (a _Bool, whose ++ gives 1, too)
#guard val "struct s v = {7, 2}; struct s *p = &v; int a = p->x++; p->y += 3; int b = p->y--; \
            p->x = p->x + 5; w.b++; int c = w.b++; int d = ++p->y; \
            return v.x + v.y * 10 + (a == 7) * 100 + (b == 5) * 50 + (c == 1) * 8 + (d == 5) * 2;"
  "struct s { unsigned x : 3; int y : 4; }; struct t { _Bool b : 1; } w;" = "exit 215"
#guard val "struct s v = {0, -8}; struct s *p = &v; p->y--; v.x--; return v.y + v.x;"
  "struct s { unsigned x : 3; int y : 4; };" = "exit 14"
-- initializers: unnamed bit-fields take none (§6.7.9p9), the rest is zero
#guard val "struct s v = {1, 2}; struct s w = {.c = 3}; return v.a + v.c * 10 + w.a + w.c * 20 + g.c;"
  "struct s { int a : 4; int : 3; int c : 5; }; struct s g = {7, -9};" = "exit 72"
#guard val "union u v = {0x1ff}; int r = v.c; v.b = 2; return (r == 255) + v.c;"
  "union u { unsigned a : 9; unsigned char c; int b : 4; };" = "exit 243"
-- a structure with bit-fields as a value
#guard val "struct s v = f(5); struct s w; w = v; return w.a + w.b + f(1).b;"
  "struct s { int a : 4; unsigned b : 7; }; static struct s f(int n) { struct s r; r.a = -n; r.b = n * 20; return r; }" = "exit 115"
#guard rejects (mainOf "return &v.b != 0;" "struct s { int b : 3; } v;") "the operand of & is a bit-field (C17 6.5.3.2p1)"
#guard rejects (mainOf "return sizeof v.b;" "struct s { int b : 3; } v;") "sizeof a bit-field (C17 6.5.3.4p1)"
#guard rejects (mainOf "return 0;" "struct s { int b : 33; };") "the width 33 of a bit-field of type int (C17 6.7.2.1p4)"
#guard rejects (mainOf "return 0;" "struct s { _Bool b : 2; };") "the width 2 of a bit-field of type _Bool"
#guard rejects (mainOf "return 0;" "struct s { int a; int b : 0; };") "width 0 with a declarator (C17 6.7.2.1p4)"
#guard rejects (mainOf "return 0;" "struct s { int *b : 3; };") "not an integer type (C17 6.7.2.1p5)"
#guard rejects (mainOf "v.b = 1; return 0;" "struct s { const int b : 3; } v;") "const-qualified type (C17 6.5.16p2)"
#guard rejects (mainOf "v = w; return 0;" "struct s { const int b : 3; int c; } v, w;") "has a const member (C17 6.5.16p2)"
#guard rejects (mainOf "return 0;" "struct s { int : 3; };") "has no named member (C17 6.7.2.1p8)"

/-! ### Volatile bit-fields (§6.7.3p7, implementation-defined)

One access of the unit of the declared type that holds the bit-field, or of a narrower
one (docs/planning/10-volatile.md). An assignment evaluates its right operand, loads
the unit and stores it; `op=`, `++` and `--` load it once. The values are computed by
hand: `g` below is 1 + 2 * 8 + 3 * 1024 = 3089. -/

/-- The exit status and the observable events of a source text. -/
def events (src : String) : Option (Int × List Event) :=
  match core src with
  | .error _ => none
  | .ok prog => (runTrace Target.rv64 prog).toOption

def bfSrc : String := "struct r { unsigned a : 3; volatile unsigned b : 7; unsigned c : 14; }; struct r g = { 1, 2, 3 };"

-- `b` is in bits 3 to 9 of a unit of 4 bytes, the last of which is padding
#guard events (mainOf "return g.b;" bfSrc) = some (2, [.vread 4108 4 3089])
#guard events (mainOf "g.b = 5; return 0;" bfSrc) = some (0, [.vread 4108 4 3089, .vwrite 4108 4 3113])
-- (with `op=` the elaborator has one more object of its own before `g`)
#guard events (mainOf "g.b += 5; return 0;" bfSrc) = some (0, [.vread 4124 4 3089, .vwrite 4124 4 3129])
#guard events (mainOf "return g.b++ + g.a + g.c;" bfSrc) = some (6, [.vread 4124 4 3089, .vwrite 4124 4 3097])
-- a volatile structure
#guard events (mainOf "g.b = 5; g.c = 1; return g.b++;"
    "volatile struct r { unsigned a : 8; unsigned b : 16; unsigned c : 4; } g = { 1, 2, 3 };")
  = some (5, [.vread 4124 4 50332161, .vwrite 4124 4 50332929, .vread 4124 4 50332929, .vwrite 4124 4 16778497,
              .vread 4124 4 16778497, .vwrite 4124 4 16778753])
-- a bit-field of a whole unit is written without a read
#guard events (mainOf "g.b = 5; g.c = 1; return g.b++;"
    "volatile struct r { unsigned a : 8; unsigned : 0; unsigned b : 32; unsigned c : 4; } g = { 1, 2, 3 };")
  = some (5, [.vwrite 4128 4 5, .vread 4132 4 3, .vwrite 4132 4 1, .vread 4128 4 5, .vwrite 4128 4 6])
#guard val "struct s { volatile int b : 3; volatile long long w : 40; } v = { -3, 5 }; \
            v.b++; v.w -= 1LL << 39; return v.b + 2 + (v.w == 5 - (1LL << 39)) * 10 + (v.w < 0) * 20;" = "exit 30"
#guard val "struct s { volatile int b : 3; volatile long long w : 40; } v = { -3, 5 }; \
            v.b++; v.w -= 1LL << 39; return v.b + 2 + (v.w == 5 - (1LL << 39)) * 10 + (v.w < 0) * 20;" "" Target.rv32 = "exit 30"

/-! ## Variable arguments and more than eight parameters (§6.5.2.2, §7.16) -/

/-- A source text after `<stdarg.h>`. -/
def va (src : String) : String := "#include <stdarg.h>\n" ++ src

def sumSrc : String :=
  "int sum(int n, ...) { va_list ap; int s = 0; va_start(ap, n); \
   while (n--) s += va_arg(ap, int); va_end(ap); return s; } "

#guard run (va (mainOf "return sum(0) + sum(1, 5) + sum(4, 1, 2, 3, 4);" sumSrc)) = "exit 15"
#guard run (va (mainOf "return sum(2, 1, 2);" sumSrc)) Target.rv32 = "exit 3"
-- nine arguments after the named one: all are in the block of arguments
#guard run (va (mainOf "return sum(9, 1, 2, 3, 4, 5, 6, 7, 8, 9);" sumSrc)) = "exit 45"
-- the default argument promotions (§6.5.2.2p6): char and short arrive as int
#guard run (va (mainOf "signed char c = -3; unsigned short h = 65535; _Bool b = 1; \
                        return sum(3, c, h, b) == 65533;" sumSrc)) = "exit 1"
-- a call through a pointer, and an argument that is itself such a call
#guard run (va (mainOf "int (*p)(int, ...) = sum; return p(2, sum(1, 4), p(2, 1, 2));" sumSrc))
  = "exit 7"
-- pointers, long long and structures as arguments; va_copy
#guard run (va (mainOf "struct s v = { 1, 2 }; int i = 4; return f(0, &i, 8LL, v);"
  "struct s { char a; long long b; }; \
   int f(int n, ...) { va_list ap, aq; va_start(ap, n); va_copy(aq, ap); \
     int *p = va_arg(ap, int *); long long l = va_arg(ap, long long); \
     struct s v = va_arg(ap, struct s); va_end(ap); \
     n = *va_arg(aq, int *); va_end(aq); return *p + (int)l + v.a + (int)v.b + n; }")) = "exit 19"
-- the list goes on in another function (§7.16p3)
#guard run (va (mainOf "return f(0, 4, 2);"
  "int g(va_list *ap) { return va_arg(*ap, int); } \
   int f(int n, ...) { va_list ap; va_start(ap, n); n = g(&ap); n = 10 * n + g(&ap); \
     va_end(ap); return n; }")) = "exit 42"
-- more named parameters than registers, then variable arguments
#guard run (va (mainOf "return f(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11);"
  "int f(int a, int b, int c, int d, int e, int g, int h, int i, int j, ...) { \
     va_list ap; va_start(ap, j); int x = va_arg(ap, int); int y = va_arg(ap, int); \
     va_end(ap); return a + i + j + x * y; }")) = "exit 128"
-- va_arg without a next argument, and with another type (§7.16.1.1p2)
#guard run (va (mainOf "return sum(2, 1);" sumSrc)) = "UB outOfBounds"
#guard run (va (mainOf "return sum(1);" sumSrc)) = "UB arithNoObject"
#guard run (va (mainOf "return f(0, 1);"
  "int f(int n, ...) { va_list ap; va_start(ap, n); long l = va_arg(ap, long); \
     va_end(ap); return (int)l; }")) = "UB uninitialized"
#guard rejects (va (mainOf "return 0;" "int f(int n) { va_list ap; va_start(ap, n); return n; }"))
  "va_start in a function without a variable number of arguments (C17 7.16.1.4)"
#guard rejects (mainOf "return f();" "int f(int n, ...) { return n; }")
  "wrong number of arguments (C17 6.5.2.2p2)"
#guard rejects (mainOf "return 0;" "int f(void, ...);")
  "a parameter type list of void and an ellipsis (C17 6.7.6.3p10)"
#guard rejects (mainOf "int (*p)(int) = f; return p(1);" "int f(int n, ...) { return n; }")
  "the pointer types int(int, ...) * and int(int) * are not compatible"
#guard rejects (mainOf "return 0;" "int f(int n, ...); int f(int n) { return n; }")
  "is declared with the types"
#guard rejects (mainOf "int (*p)(int) = f; return p(0);" "int f(int n, ...) { return n; }")
  "are not compatible (C17 6.5.16.1p1)"

/-- A function of nine `int` parameters that gives the weighted sum. -/
def nineSrc : String :=
  "int f(int a, int b, int c, int d, int e, int g, int h, int i, int j) { \
     return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * g + 7 * h + 8 * i + 9 * j; } "

#guard val "return f(1, 1, 1, 1, 1, 1, 1, 1, 1) + f(0, 0, 0, 0, 0, 0, 0, 1, 2);" nineSrc = "exit 71"
#guard val "return f(0, 0, 0, 0, 0, 0, 0, 1, 2);" nineSrc Target.rv32 = "exit 26"
-- parameters in the block are objects of the function (§6.9.1p9)
#guard val "return f(1, 2, 3, 4, 5, 6, 7, 8, 9, 10);"
  "int f(int a, int b, int c, int d, int e, int g, int h, int i, int j, int k) { \
     int *p = &k; *p += j; i = 3; return k + i + h; }" = "exit 29"
-- structures among them, by value: the caller's object does not change
#guard val "struct s v = { 1, { 2, 3, 4 } }; int r = f(0, 0, 0, 0, 0, 0, 0, 0, v, 5); \
            return r + v.a;"
  "struct s { char a; int b[3]; }; \
   int f(int a, int b, int c, int d, int e, int g, int h, int i, struct s v, int k) { \
     v.a = 9; return v.a + v.b[2] + k; }" = "exit 19"
#guard rejects (mainOf "return f(1, 2, 3, 4, 5, 6, 7, 8);" nineSrc)
  "wrong number of arguments (C17 6.5.2.2p2)"
-- functions whose types differ only in the block keep different types
-- in the core language (§6.5.2.2p9)
#guard val "int (*p)(int, int, int, int, int, int, int, int, long) = \
              (int (*)(int, int, int, int, int, int, int, int, long))f; \
            return p(1, 2, 3, 4, 5, 6, 7, 8, 9);" nineSrc = "UB callMismatch"
#guard val "int (*p)(int, int, int, int, int, int, int, ...) = \
              (int (*)(int, int, int, int, int, int, int, ...))f; \
            return p(1, 2, 3, 4, 5, 6, 7, 8, 9);" nineSrc = "UB callMismatch"

-- §6.5.3.2p1: no address of an object declared with register, or of a member of one
#guard rejects (mainOf "register int r = 1; return *&r;") "declared with register (C17 6.5.3.2p1)"
#guard rejects (mainOf "register struct { int a; } v = { 1 }; return *&v.a;") "declared with register (C17 6.5.3.2p1)"
#guard rejects "int f(register int a) { return *&a; } int main(void) { return f(0); }" "declared with register"
#guard val "register int r = 1; int q = 2; { int r = 5; q += *&r; } return q + r + sizeof r;" = "exit 12"
#guard val "_Pragma(\"STDC FP_CONTRACT OFF\") return 7;" = "exit 7"

/-! ## Not supported yet: an error, never a wrong program -/

#guard rejects (mainOf "int n = 2; int a[n]; return 0;") "variable length arrays are not supported"
-- floating types can be named: they have a size and an alignment
#guard val "return sizeof(double) + sizeof(float) + _Alignof(long double);" = "exit 28"

/-! ## Floating types (§6.2.5p10, §6.3.1.4, §6.3.1.5, §6.3.1.8, §6.4.4.2)

A value is the integer of its encoding and an operation is a call
(`safecc.Front.Elab.Fp`); on constants the call is evaluated by the model
(`safecc.C.Ieee`). `safecc_tests/Ieee.lean` has the arithmetic. -/

-- §6.4.4.2p4: the type of a constant; §6.3.1.8: the common type
#guard val "return sizeof 1.0 + sizeof 1.0f + sizeof(1.0f + 1) + sizeof(1.0f + 1.0) + sizeof(1 + 1.0);" = "exit 32"
#guard val "return _Generic(1.0f * 2, float: 1, double: 2, default: 3) + _Generic(1 ? 1 : 2.0, double: 10, default: 20);" = "exit 11"
#guard val "float f = 1; return _Generic(+f, float: 1, default: 2) + _Generic(-f, float: 4, default: 8);" = "exit 5"
-- §6.6: arithmetic constant expressions; a cast of one to an integer type
-- is an integer constant expression (§6.6p6)
#guard val "return (int)(1.5 + 2.25) + (int)3.99 + (int)-3.99 + (0.1 + 0.2 != 0.3) + (1.0 / 3 < 0.34);" = "exit 5"
#guard val "return sizeof(char[(int)2.5 + 1]) + (int)(0.1f * 10) + (2.5f == 2.5) + (0.1f == 0.1);" = "exit 5"
#guard val "static double d = 1.5 * 4; static float f = 3 / 2 + 0.5; return (int)d + (int)(f * 2);" = "exit 9"
#guard val "enum { A = (int)1e2 }; switch (100) { case (int)100.9: return A; } return 0;" = "exit 100"
-- §6.3.1.4p1: the value is truncated towards zero; §6.3.1.2: to _Bool
#guard val "double d = 7.9; return (int)d + (unsigned char)-0.5 + (_Bool)0.1 + (_Bool)0.0;" = "exit 8"
-- at run time: the operators, the conversions, the tests
#guard val "double a = 1.5, b = 2.25; float f = a + b; return (int)(f * 4) + (a < b) + (a / b > 0.6);" = "exit 17"
#guard val "double a = 0.0; int n = 0; if (a) n = 1; if (!a) n += 2; n += a ? 4 : 8; return n + (a || 0.5) + (a && 1);" = "exit 11"
#guard val "float f = 1; f += 1.5; f *= 2; f -= 1; f /= 2; int i = 5; i += 2.9; i *= 1.5; return (int)(f * 10) + i;" = "exit 30"
#guard val "double d = 1; return (int)(d++ + ++d + d-- + --d);" = "exit 8"
#guard val "long long big = 9007199254740993; double d = big; return d == 9007199254740992.0;" = "exit 1"
#guard val "long long big = 9007199254740993; double d = big; return d == 9007199254740992.0;" "" Target.rv32 = "exit 1"
-- functions, structures, arrays and pointers of floating types
#guard run "double half(double x) { return x / 2; } float inc(float x) { return x + 1; }
  int main(void) { return (int)half(5) + (int)inc(2.5f) + (int)(half(1) * 2); }" = "exit 6"
#guard run "struct p { float x; double y; } g = { 1.5f, .y = 2.5 }; double a[3] = { 1, 2 };
  int main(void) { double *q = &a[1]; return (int)(g.x + g.y) + (int)*q + (a[2] == 0) + sizeof g; }" = "exit 23"
-- §6.5.2.2p6: a float argument of the variable part is passed as double
#guard run "#include <stdarg.h>
  int f(int n, ...) { va_list ap; va_start(ap, n); double d = va_arg(ap, double); va_end(ap); return (int)(d * 2); }
  int main(void) { float x = 2.5f; return f(1, x); }" = "exit 5"
-- long double (binary128, RISC-V ELF psABI): a structure of the two
-- halves of the encoding in the core program, aligned to 16 bytes
#guard val "return (int)1.0L + sizeof(1.0L) + _Alignof(long double) + sizeof(1.0L + 1.0) + sizeof(1.0f * 1.0l);" = "exit 65"
#guard val "long double x = 1; x += 0.5L; x *= 3; return (int)(x * 2) + (x == 4.5L) + (x > 4.4) + !x;" = "exit 11"
#guard val "long double x = 1; x += 0.5L; x *= 3; return (int)(x * 2) + (x == 4.5L) + (x > 4.4) + !x;" "" Target.rv32 = "exit 11"
#guard val "static long double a[2] = { 0.1L + 0.2L, -3 }; long double z = 0.3L; \
            return (a[0] != z) + (a[0] > z) * 2 + (int)-a[1] * 4 + ((double)a[0] == 0.3) * 16 + (0.1L != 0.1) * 32;" = "exit 63"
#guard val "long double x = 2; return (int)(x++ + ++x + x-- + --x) + (int)-x + (x ? 100 : 0);" = "exit 110"
#guard val "volatile long double v = 1; v += 0.5L; v++; return (int)(v * 4);" = "exit 10"
#guard val "unsigned long long u = (unsigned long long)1e19L; long double x = u; return (x == 1e19L) + (u == 10000000000000000000ULL);" = "exit 2"
#guard run "struct s { char c; long double v; }; long double g = 1.25L;
  long double f(int a, int b, int c, int d, int e, int f6, int g7, long double x, struct s y) { return x + y.v + a; }
  int main(void) { struct s y = { 1, 2.5L }; return (int)(f(1, 0, 0, 0, 0, 0, 0, g, y) * 4) + sizeof y; }" = "exit 51"
#guard run "#include <stdarg.h>
  long double f(int n, ...) { va_list ap; va_start(ap, n); int i = va_arg(ap, int); long double x = va_arg(ap, long double);
    double d = va_arg(ap, double); long double y = va_arg(ap, long double); va_end(ap); return i + x + d + y; }
  int main(void) { return (int)(f(0, 1, 2.5L, 0.25, 4.0L) * 4); }" = "exit 31"
#guard rejects (mainOf "return 5.0L % 2;") "an operator on integers has operands of the types long double and int"
#guard rejects (mainOf "long double x = 1; switch (x) { default: return 0; }")
  "the expression of a switch statement has type long double"
#guard val "volatile double v = 1; v += 0.5; v++; return (int)(v * 4);" = "exit 10"
-- constraints: integer operands only (§6.5.5p2, §6.5.7p2, §6.5.3.3p1, §6.5.2.1p1)
#guard rejects (mainOf "return 5.0 % 2;") "an operator on integers has operands of the types double and int"
#guard rejects (mainOf "return 1 << 2.0;") "an operator on integers"
#guard rejects (mainOf "return ~1.0;") "the operand of ~ has type double"
#guard rejects (mainOf "int a[2]; return a[1.0];") "invalid operands of +: int * and double"
#guard rejects (mainOf "double d = 0; int *p = (int *)d; return 0;") "a cast from double to int *"
#guard rejects (mainOf "struct { float f : 3; } s; return 0;") "a bit-field of type float"
/-! ## Volatile objects that are not integers (§6.7.3p7, implementation-defined)

A volatile pointer is read and written once as an integer, the observable
access, and then as a pointer, which keeps its provenance; a structure as
a whole is read and written by its bytes. -/

#guard val "int *volatile p = x; p++; p += 1; return *p-- + *p + (p == &x[1]);" "int x[3] = {1, 2, 3};" = "exit 6"
#guard val "int (*volatile fp)(int) = twice; return fp(4) + (*fp)(1);" "int twice(int v) { return 2 * v; }" = "exit 10"
#guard val "int *q = &y; int *volatile *pp = (int *volatile *)&q; **pp = 4; return y + (*pp == &y);" "int y;" = "exit 5"
#guard val "struct r l = g; volatile struct r v; v = l; v.a++; l = v; return l.a + l.b + v.c[1];"
  "struct r { volatile int a; int b; volatile char c[2]; }; struct r g = { 1, 2, { 3, 4 } };" = "exit 8"

/-! ## Declarations: _Thread_local, _Alignas, flexible array members, array parameters -/

-- §6.2.4p4: there is one thread; its objects have static storage duration
#guard run "_Thread_local int t = 3; static _Thread_local int u; extern _Thread_local int t;
  int main(void) { static _Thread_local int n = 1; extern _Thread_local int t; u = n + t; return u; }" = "exit 4"
#guard rejects (mainOf "_Thread_local int x; return 0;") "neither static nor extern (C17 6.7.1p3)"
#guard rejects (mainOf "return 0;" "int x; _Thread_local int x;") "with _Thread_local and without it (C17 6.7.1p3)"
#guard rejects (mainOf "return 0;" "_Thread_local int f(void);") "(C17 6.7.1p4)"
#guard rejects (mainOf "return 0;" "typedef _Thread_local int T;") "more than one storage-class specifier"
#guard rejects (mainOf "return 0;" "void f(_Thread_local int a);") "in a parameter declaration"
-- §6.7.5: the alignment of objects and members
#guard run "#include <stddef.h>
  struct s { char c; _Alignas(8) char d; char e; _Alignas(int) char f; }; _Alignas(16) char g = 1; char h;
  int main(void) { _Alignas(8) char l = 2; char m; static _Alignas(16) short n;
    return sizeof(struct s) + _Alignof(struct s) + offsetof(struct s, f)
      + ((unsigned long)&g % 16 == 0) + ((unsigned long)&l % 8 == 0) + ((unsigned long)&n % 16 == 0)
      + sizeof l + g + l; }" = "exit 43"
#guard val "return _Alignof(union u) + sizeof(union u) + sizeof(struct t);"
  "union u { _Alignas(8) char c; short s; }; struct t { _Alignas(16) int x; char y; };" = "exit 32"
#guard rejects (mainOf "return 0;" "_Alignas(3) int x;") "the alignment 3"
#guard rejects (mainOf "return 0;" "_Alignas(2) int x;") "less than the 4 of its type (C17 6.7.5p4)"
#guard rejects (mainOf "return 0;" "typedef _Alignas(8) int T;") "(C17 6.7.5p2)"
#guard rejects (mainOf "return 0;" "void f(_Alignas(8) int a);") "an alignment specifier for a parameter"
#guard rejects (mainOf "return 0;" "struct s { _Alignas(8) int b : 3; };") "an alignment specifier for a bit-field"
#guard rejects (mainOf "return sizeof(_Alignas(8) int);") "an alignment specifier in a type name"
-- §6.7.2.1p18: a flexible array member
#guard run "struct m { int n; char tag; short d[]; }; union b { struct m m; char raw[32]; } b;
  int main(void) { struct m *p = &b.m; p->d[2] = 7; b.m.n = 2; struct m c = *p;
    return sizeof(struct m) + b.raw[10] + (int)((char *)p->d - b.raw) + c.n
      + _Generic(p->d, short *: 1, default: 0); }" = "exit 24"
#guard val "return sizeof(struct d) + offsetof(struct d, v) + _Alignof(struct d);"
  "#include <stddef.h>\nstruct d { char c; double v[]; };" = "exit 24"
#guard rejects (mainOf "return 0;" "struct s { int a[]; };") "no other named member (C17 6.7.2.1p18)"
#guard rejects (mainOf "return 0;" "struct s { int n; int a[]; int m; };") "not the last member"
#guard rejects (mainOf "return 0;" "struct s { int n; int a[]; }; struct t { struct s s; };") "(C17 6.7.2.1p3)"
#guard rejects (mainOf "return 0;" "struct s { int n; int a[]; }; struct s arr[2];") "(C17 6.7.2.1p3)"
#guard rejects (mainOf "return 0;" "union u { int n; int a[]; };") "incomplete or function type"
#guard rejects (mainOf "return sizeof(((struct s *)0)->a);" "struct s { int n; int a[]; };") "incomplete"
#guard rejects (mainOf "return 0;" "struct s { int n; int a[]; } x = { 1, { 2 } };") "too many initializers"
-- §6.7.6.3p7: qualifiers and static in the array declarator of a parameter
#guard run "int f(int a[static const 2], int n) { return a[1] + n; }
  int main(void) { int x[2] = { 1, 2 }; return f(x, _Generic(&f, int (*)(int *, int): 3, default: 0)); }" = "exit 5"
#guard rejects (mainOf "return 0;" "int f(int a[const 2]) { a = 0; return 0; }") "const"
#guard rejects (mainOf "return 0;" "int a[static 3];") "(C17 6.7.6.2p1)"
#guard rejects (mainOf "return 0;" "void f(int (*a)[static 3]);") "(C17 6.7.6.2p1)"
#guard rejects (mainOf "return 0;" "void f(int a[2][const 3]);") "(C17 6.7.6.2p1)"
-- §6.7.6.3p14, §6.5.2.2p6, §6.9.1p6: functions without a prototype
#guard run "int add(); int old(a, b, c) char a; short b; float c; { return a + b + (int)(c * 2); }
  int add(a, b) int a, b; { return a + b; }
  int main() { char c = 3; float f = 1.5f; int (*p)() = add; return old(c, 4, f) + add(2, 3) + p(1, 1); }" = "exit 17"
#guard run "int f(); int f(int a, long b) { return a + (int)b; } int main(void) { return f(1, 2); }" = "exit 3"
#guard run "int main(argc, argv) int argc; char **argv; { return argc + 6; }" = "exit 6"
-- a call that does not fit the definition is undefined (§6.5.2.2p6)
#guard run "int f(); int main(void) { return f(1); } int f(a, b) int a, b; { return a + b; }" = "UB callMismatch"
#guard run "int f(); int main(void) { return f(1.0); } int f(a) int a; { return a; }" = "UB callMismatch"
#guard run "int f() { return 1; } int main(void) { return f(3); }" = "UB callMismatch"
-- §6.7.6.3p15: with a prototype, the parameters are their own promotions
#guard rejects (mainOf "return 0;" "int f(); int f(char c) { return c; }") "(C17 6.7p4)"
#guard rejects (mainOf "return 0;" "int f(); int f(int a, ...) { return a; }") "(C17 6.7p4)"
#guard rejects (mainOf "return 0;" "int f(char); int f(c) char c; { return c; }") "int(char) and int()"
#guard rejects (mainOf "return 0;" "int f(a) int b; { return 0; }") "is not in the identifier list"
#guard rejects (mainOf "return 0;" "int f(a) { return 0; }") "is not declared (C17 6.9.1p6)"
#guard rejects (mainOf "return 0;" "int f(a) int a = 1; { return a; }") "has an initializer"
#guard rejects (mainOf "return 0;" "int h(char c) { return c; } int (*fp)() = h;") "are not compatible"
#guard rejects (mainOf "return f(1);" "int f(void) { return 0; }") "wrong number of arguments"

-- §6.4.4.4p10: character constants of several characters
#guard val "return ('ab' == 0x6162) + ('\\1\\0' == 256) + sizeof 'ab';" = "exit 6"
#guard run "#if 'ab' == 24930 && '\\377\\377\\377\\377' == -1\nint main(void) { return 7; }\n#endif" = "exit 7"

-- §7.1.3: the names of the functions are reserved
#guard rejects "int __safecc_fp_add64(void) { return 0; } int main(void) { double d = 1; return (int)(d + d); }" "reserved"

/-! ## Compilation (`Front.forTarget`, `Compiler.compile`) -/

/-- Whether a source text compiles to a file that starts as an ELF file
does. -/
def compiles (src : String) (t : Target) : Bool :=
  match core src t >>= forTarget t with
  | .ok prog =>
    match Compiler.compile t prog with
    | .ok o => o.file.take 4 == [0x7f, 0x45, 0x4c, 0x46]
    | .error _ => false
  | .error _ => false

#guard compiles "static int f(int n) { return n <= 1 ? 1 : n * f(n - 1); } int main(void) { return f(5); }" Target.rv64
#guard compiles "static int f(int n) { return n <= 1 ? 1 : n * f(n - 1); } int main(void) { return f(5); }" Target.rv32
#guard compiles "int main(void) { long long x = 1; return (int)(x << 40 >> 40); }" Target.rv64
-- on RV32 the compiler refuses 64-bit integers in registers; it takes the
-- program in which they are pairs of words (`Front.Wide`)
#guard compiles "int main(void) { long long x = 1; return (int)(x << 40 >> 40); }" Target.rv32
#guard (match core "int main(void) { long long x = 1; return (int)(x << 40 >> 40); }" Target.rv32 with
  | .ok prog => (Compiler.compile Target.rv32 prog).toOption.isNone
  | .error _ => false)

/-! ## Devices

A volatile access through a pointer made from an integer (§6.3.2.3p5,
§6.7.3p7) reaches a register of a device of the platform, and is an event
of the trace (§5.1.2.3p6); where the platform has no device, or the device
does not accept the access, it is undefined (§6.5.3.2p4). The compiler
lays the executable out for a platform with devices (`Compiler.Layout`),
which lie outside its memory. -/

def uartSrc : String :=
  "#define THR (*(volatile unsigned char *)0x10000000)\n#define LSR (*(volatile unsigned char *)0x10000005)\nint main(void) { while (!(LSR & 0x20)) { } THR = 72; THR = 105; return 7; }"

/-- The exit status and the device events of a run on the platform `pf`. -/
def trace (src : String) (pf : Platform) (t : Target := Target.rv64) : Option (Int × List Event) :=
  match core src t with
  | .ok p => (runTrace t p pf).toOption.map fun r => (r.1, Interp.deviceEvents pf r.2)
  | .error _ => none

def uartPf : Platform := { devices := [(0x10000000, 8)], input := fun _ _ _ => 0x60 }

#guard trace uartSrc uartPf =
  some (7, [.vread 0x10000005 1 0x60, .vwrite 0x10000000 1 72, .vwrite 0x10000000 1 105])
#guard trace uartSrc uartPf Target.rv32 =
  some (7, [.vread 0x10000005 1 0x60, .vwrite 0x10000000 1 72, .vwrite 0x10000000 1 105])
-- no device, a device that is too short, and one that accepts other accesses
#guard trace uartSrc {} = none
#guard trace uartSrc { uartPf with devices := [(0x10000000, 5)] } = none
#guard trace uartSrc { uartPf with accepts := fun _ s => s == 4 } = none
-- the registers as members of a structure
#guard trace "struct u { unsigned char thr, pad[4], lsr; };\n#define U ((volatile struct u *)0x10000000)\nint main(void) { U->thr = (unsigned char)(U->lsr + 1); return 0; }" uartPf =
  some (0, [.vread 0x10000005 1 0x60, .vwrite 0x10000000 1 0x61])

/-- What the compiler says of a program for the layout `ly`: nothing, or
its error. -/
def compileWith (src : String) (ly : Compiler.Layout) (t : Target := Target.rv64) : String :=
  match core src t >>= forTarget t with
  | .ok p =>
    match Compiler.compile t p ly with
    | .ok _ => ""
    | .error e => e
  | .error e => e

#guard compileWith uartSrc { devices := [(0x10000000, 8)] } = ""
#guard compileWith uartSrc { devices := [(0x10000000, 8)], top := 0x82000000 } Target.rv32 = ""
-- a device above the code
#guard compileWith uartSrc { devices := [(0x10000000, 8), (0xc0000000, 0x1000)] } = ""
-- inside the memory of the executable, in the first page, outside the address space
#guard compileWith uartSrc { devices := [(0x7ff00000, 0x1000000)] } =
  "a device region overlaps the memory of the executable"
#guard compileWith uartSrc { devices := [(0x80000000, 16)] } =
  "a device region overlaps the memory of the executable"
#guard compileWith uartSrc { devices := [(16, 16)] } != ""
#guard compileWith uartSrc { devices := [(0xfffffff0, 0x20)] } Target.rv32 != ""

-- The top of the objects and the room for frames are multiples of 16
-- (RISC-V ELF psABI: the stack pointer is aligned to 128 bits).
def plainSrc : String := "int main(void) { return 0; }"
#guard compileWith plainSrc { top := 0x80000010, frameRoom := 0x100010 } = ""
#guard compileWith plainSrc { top := 0x7ffffffc } =
  "the top of the objects, address 2147483644, is not a multiple of 16"
#guard compileWith plainSrc { top := 0x80000008 } Target.rv32 =
  "the top of the objects, address 2147483656, is not a multiple of 16"
#guard compileWith plainSrc { frameRoom := 0x100004 } =
  "the room for frames, 1048580 bytes, is not a multiple of 16"

/-! ## `__counted_by`

A parameter of pointer type that is declared with `__counted_by(n)` points
to the first of `n` elements, where `n` is a parameter of an integer type.
It is an annotation for the safe profile (`safecc.Safe`): the program
means what it means without it. -/

#guard run "static int f(int *__counted_by(n) p, int n) { return p[n - 1]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }" = "exit 3"
#guard run "#include <safecc.h>\nstatic int f(const int *__counted_by(n) p, unsigned char n) { return p[n - 1]; } int main(void) { int a[3] = {1, 2, 3}; return f(a, 2); }" Target.rv32 = "exit 2"
-- the count may be declared after the pointer, and count two pointers; a
-- declaration without it is compatible with one that has it
#guard run "static int f(int n, int *__counted_by(n) p, int *__counted_by(n) q) { return p[n - 1] + q[0]; } int main(void) { int a[3] = {1, 2, 3}; return f(3, a, a); }" = "exit 4"
#guard run "static int f(int *p, int n); static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }" = "exit 1"
#guard run "static int f(int *__counted_by(n), int n); static int f(int *__counted_by(k) p, int k) { return p[0]; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }" = "exit 1"
-- the plain compiler does not check the count
#guard run "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[2] = {1, 2}; return f(a, 5); }" = "exit 1"
#guard (match core "static int f(int *__counted_by(n) p, int n) { return p[0]; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }" with
  | .ok prog => prog.funs.map (·.counts) == [[("p", "n")], []]
  | .error _ => false)
#guard rejects "static int f(int *__counted_by(m) p, int n) { return p[0]; } int main(void) { return 0; }" "'m' is not a parameter of the function"
#guard rejects "static int f(int *__counted_by(q) p, int *q) { return p[0]; } int main(void) { return 0; }" "'q' has to be a parameter of an integer type"
#guard rejects "static int f(void *__counted_by(n) p, int n) { return 0; } int main(void) { return 0; }" "a pointer that does not point to objects"
#guard rejects "static int f(int (*__counted_by(n) p)(void), int n) { return 0; } int main(void) { return 0; }" "__counted_by"
#guard rejects "static int f(int __counted_by(n) p, int n) { return p; } int main(void) { return 0; }" "syntax error"
#guard rejects "static int f(int *__counted_by(n) *p, int n) { return 0; } int main(void) { return 0; }" "__counted_by is for a parameter of pointer type"
#guard rejects "static int f(int *__counted_by(n) p[2], int n) { return 0; } int main(void) { return 0; }" "__counted_by is for a parameter of pointer type"
#guard rejects "int main(void) { int n = 1; int *__counted_by(n) p = 0; return 0; }" "__counted_by is for a parameter of pointer type"
#guard rejects "int n; int *__counted_by(n) g; int main(void) { return 0; }" "__counted_by is for a parameter of pointer type"
#guard rejects "struct s { int n; int *__counted_by(n) p; }; int main(void) { return 0; }" "__counted_by is for a parameter of pointer type"
#guard rejects "static int *__counted_by(n) f(int n) { return 0; } int main(void) { return 0; }" "__counted_by is for a parameter of pointer type"
#guard rejects "static int f(int *__counted_by(n) p, int n, int m); static int f(int *__counted_by(m) p, int n, int m) { return p[0]; } int main(void) { return 0; }" "declared with __counted_by for other parameters than before"
#guard rejects "static int f(int *__counted_by(n) p, int n, ...) { return p[0]; } int main(void) { return 0; }" "a variable number of them"
#guard rejects "static int f(int *__counted_by(n) p, int n, int a1, int a2, int a3, int a4, int a5, int a6, int a7) { return p[0]; } int main(void) { return 0; }" "more parameters than are passed in registers"

end ElabTests
