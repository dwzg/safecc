-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc_tests.Safe
import safecc_tests.Witness
import safecc.Front.Guard.Checked

/-!
# The program with checks and the program without

`safecc.Front.Guard.relProgram` compares the two programs that the
elaborator gives for a source text, with the checks of the safe profile and
without. `safecc.Safe.driver_compileSafe_src` is the theorem about the
programs it accepts.
-/

namespace GuardTests

open safecc safecc.Front safecc.C

/-- What the comparison says of a source text: `sure` if the checks can only
fire where `main` does not return in the surface semantics, `checked` if the program is
the one without checks, with checks put in, and `no` if it is not. -/
def rel (src : String) (t : Target := Target.rv64) : String :=
  match SafeTests.core src t true, SafeTests.core src t false with
  | .ok g, .ok u =>
    if Guard.relProgram false t.dataModel g u then "sure"
    else if Guard.relProgram true t.dataModel g u then "checked" else "no"
  | .error e, _ | _, .error e => e

/-- Whether the comparison says `r` on both targets. -/
def both (r src : String) : Bool := rel src == r && rel src Target.rv32 == r

-- no checks, or checks of what is then read or written
#guard both "sure" "int main(void) { int x = 1; return x + 1; }"
#guard both "sure" "int main(void) { int a[4]; for (int i = 0; i < 4; i++) a[i] = i; return a[3]; }"
#guard both "sure" "static int a[9]; static int f(unsigned i) { return a[i % 9u]; } int main(void) { a[1]++; a[2] += f(3); return f(4); }"
#guard both "sure" "static int f(const int *p) { return *p; } int main(void) { int x = 1; return f(&x); }"
#guard both "sure" "struct s { int a, b; }; static void f(struct s *p) { p->b = p->a; } int main(void) { struct s x = {1, 2}; f(&x); return x.b; }"
#guard both "sure" "struct s { char c; long v; }; int main(void) { struct s a[3]; for (int i = 0; i < 3; i++) a[i].v = i; return (int)a[2].v; }"
#guard both "sure" "static int f(const int *p) { if (p && !(p == 0)) return *p; return 0; } int main(void) { int x = 1; return f(&x) + f(0); }"
#guard both "sure" "int main(void) { double a[2] = {1, 2}; return a[0] < a[1]; }"

-- a header with a member of type `long double`, which the program does not use
#guard both "sure" "#include <stddef.h>\nint main(void) { int s = 0; for (size_t i = 0; i < 3; i++) s += (int)i; return s; }"

-- checks that can fire in a run with a meaning in the surface semantics: a row
-- of an array (6.5.6p8), an address, a member array, a counted pointer
#guard both "checked" "int main(void) { int m[2][3] = {{1, 2, 3}, {4, 5, 6}}; int i = 3; return m[0][i]; }"
#guard both "checked" "static int f(const int *p) { return *p; } int main(void) { int a[4] = {1}; int i = 0; return f(&a[i]); }"
#guard both "checked" "struct s { int a[2]; int b; }; int main(void) { struct s x = {{1, 2}, 3}; int i = 1; return x.a[i]; }"
#guard both "checked" "static int f(const int *__counted_by(n) p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }"
#guard both "checked" "struct s { int a, b; }; static int g(int *p) { return *p; } static int f(struct s *p) { return g(&p->b); } int main(void) { struct s x = {1, 2}; return f(&x); }"

-- a count that is an object, checked in its own type on RV32
#guard both "checked" "static int f(const int *__counted_by(n) p, int n) { return n ? p[0] : 0; } int main(void) { int a[2] = {1, 2}; int k = 1; return f(a, k + 1); }"

-- floating types: the conversions to integer types are the same calls
#guard rel "static double g; int main(void) { double a[2] = {1.5, 2}; g = a[1] * 2; int k = (int)g; a[k - 4] += k; return (int)a[0]; }" == "sure"
#guard rel "static float f(const float *p) { return *p + 1; } int main(void) { float x = 2.5f; unsigned long u = (unsigned long)f(&x); return (int)u; }" == "sure"

#guard both "sure" "static long double g; int main(void) { long double a[2] = {1.5L, 2}; g = a[1] * 2; int k = (int)g; a[k - 4] += k; a[1]--; return (int)a[0] + (g > 1e10L); }"

-- a member of a structure value: both programs read it from the object that keeps the
-- value of the call, as in `struct_values.c` and `floats_structs.c` of tests/Run/safe
#guard both "sure" "struct s { int a, b; }; static struct s f(void) { struct s x = {1, 2}; return x; } int main(void) { return f().b; }"
#guard both "sure" "struct s { float x; double y; }; static struct s add(struct s a, struct s b) { a.x += b.x; a.y += b.y; return a; } int main(void) { struct s p = {1.5f, 2}; return add(p, p).y != 4 || add(p, add(p, p)).x > 5; }"
#guard both "sure" "struct s { int a; int v[2]; unsigned b : 3; }; static struct s f(void) { struct s x = {1, {2, 3}, 4}; return x; } int main(void) { return f().v[1] + f().a + (int)f().b; }"

-- a bit-field through a pointer or a subscript: both programs keep its address
#guard both "sure" "struct s { unsigned a : 3; int b; }; static void f(struct s *p) { p->a = 1; p->a |= 2; p->a++; } int main(void) { struct s x = {0}; f(&x); return (int)x.a; }"
#guard both "sure" "struct s { unsigned a : 9; int b; }; int main(void) { struct s x[3] = {{0}}; int i = 1; x[i].a = 300; x[x[i].b].a = x[i].a--; return (int)x[0].a; }"
#guard both "sure" "struct s { unsigned a : 9; int n; }; static struct s x[3]; int main(void) { int t[2] = {1, 2}; x[t[0]].n = 2; x[x[1].n].a += 7; x[t[1]].a = x[0].a = 1; return (int)x[2].a; }"
-- the lvalue with a side effect, and a floating operand: the address too
#guard both "sure" "struct s { unsigned a : 9; int b; }; static struct s x[3]; int main(void) { int i = 0; x[i++].a = 3; x[i--].a |= 1; x[i].a *= 1.5; return (int)x[0].a; }"
#guard both "sure" "struct s { unsigned a : 9; int b; }; static void f(struct s *p) { p->a += 1.5; p->a--; } int main(void) { struct s x = {1, 2}; f(&x); return (int)x.a; }"
-- `x++` on a floating object, and one found with a side effect
#guard both "sure" "int main(void) { double x = 1; float y[2] = {1, 2}; int i = 0; x++; y[i]--; y[i++] += x--; y[1] *= y[0]--; return i + (int)y[1]; }"
#guard both "sure" "static void f(double *p) { double a[2] = {1, 2}; int k = 1; a[k--]++; a[k++] -= *p; } int main(void) { double x = 1; f(&x); return (int)x; }"
-- a count that is a constant expression, and elements from one on
#guard both "checked" "static int f(const int *__counted_by(n) p, int n) { return n ? p[0] : 0; } int main(void) { int a[4] = {1, 2}; return f(a, sizeof a / sizeof *a) + f(a, 4 - 1) + f(a + 4, 0) + f(&a[1], 3); }"
#guard both "sure" "static int a[4]; int main(void) { return a[sizeof a / sizeof *a - 1] + a[1 << 1]; }"
-- a count of a character type that is an object, which could carry a byte
#guard both "no" "static int f(const int *__counted_by(n) p, unsigned char n) { return n ? p[0] : 0; } int main(void) { int a[4] = {1, 2}; unsigned char c = 3; return f(a, c); }"
-- a bit-field of a declared object, and one that is read
#guard both "sure" "struct s { unsigned a : 3; int b; }; int main(void) { struct s x = {0}; x.a = 1; x.a++; return (int)x.a; }"
#guard both "sure" "struct s { unsigned a : 3; int b; }; static unsigned f(const struct s *p) { return p->a; } int main(void) { struct s x = {1, 2}; return (int)f(&x); }"

-- a bit-field in an array that a pointer to a structure leads to: the index of a
-- part of an object is not sure
#guard both "checked" "struct s { unsigned a : 9; }; struct t { struct s in[3]; }; static void f(struct t *p, int i) { p->in[i].a = 1; } int main(void) { struct t x = {{{0}}}; f(&x, 1); return 0; }"

-- pointers that move: sure over an array that is a declared object (6.5.6p8), also where
-- one leaves it; not over a member array, or the elements of a counted parameter
#guard both "sure" "static int a[4]; int main(void) { int s = 0; for (int *p = a; p != a + 4; p++) s += *p; return s; }"
#guard both "sure" "int main(void) { int a[4] = {1, 2, 3, 4}; int s = 0; for (const int *p = a + 4; p > a; ) s += *--p; return s; }"
#guard both "sure" "static char b[9]; int main(void) { const char *s = \"abc\"; char *d = b; while ((*d++ = *s++)) ; return (int)(d - b); }"
-- the check says what the condition around it says
#guard both "sure" "int main(void) { int a[4]; int *p = a; int *e = a + 4; while (p < e) *p++ = 2; while (p < e || e > a) { e--; if (*e != 2) return 1; } return 0; }"
#guard both "sure" "int main(void) { int a[4] = {1, 2, 3, 4}; int s = 0; for (const int *p = a; ; p++) if (*p > 9) break; return s; }"
#guard both "sure" "static int a[4]; int main(void) { int *p = a; p--; return *p; }"
#guard both "sure" "static int a[4]; int main(void) { int *p = a; for (int i = 0; i < 2; i++) p += 2; return p == a + 4; }"
#guard both "checked" "struct s { int v[3]; int k; }; int main(void) { struct s x = {{1, 2, 3}, 4}; int s = 0; for (int *p = x.v; p < x.v + 3; p++) s += *p; return s; }"
#guard both "checked" "static int f(const int *__counted_by(n) p, int n) { int s = 0; while (n--) s += *p++; return s; } int main(void) { int a[2] = {1, 2}; return f(a, 2); }"

-- the constant number of elements that every call passes: `static` and constant indices ask
-- for no check of the index, others for one that is not known to be sure
#guard both "checked" "static int f(const int *p, int i) { return p[i]; } int main(void) { int a[4] = {1, 2, 3, 4}; return f(a, 2); }"
#guard both "checked" "static int f(const int p[static 4], int i) { return p[i]; } int main(void) { int a[4] = {1, 2, 3, 4}; return f(a, 2); }"

-- in the profile, all of these
#guard SafeTests.prof "int main(void) { int m[2][3] = {{1, 2, 3}, {4, 5, 6}}; int i = 3; return m[0][i]; }" == "in"

/-! ## A program that is not the other with checks -/

/-- The program of a source text without checks, or an empty one. -/
def plain (src : String) : Program := match SafeTests.core src Target.rv64 false with | .ok p => p | .error _ => {}

-- the comparison is not true of everything
#guard !Guard.relProgram true DataModel.lp64 (plain "int main(void) { return 1; }") (plain "int main(void) { return 2; }")
#guard !Guard.relProgram true DataModel.lp64 (plain "int main(void) { int x = 1; return x / 1; }") (plain "int main(void) { int x = 1; return x; }")
#guard !Guard.relProgram true DataModel.lp64 (plain "int x; int main(void) { return 1; }") (plain "int main(void) { return 1; }")
#guard !Guard.relProgram true DataModel.lp64 (plain "int x = 1; int main(void) { return 1; }") (plain "int x = 2; int main(void) { return 1; }")
#guard !Guard.relProgram true DataModel.lp64 (plain "static int f(void) { return 1; } int main(void) { return f(); }") (plain "static int g(void) { return 1; } int main(void) { return g(); }")
-- and a program without checks is itself
#guard Guard.relProgram false DataModel.lp64 (plain "int x = 1; int main(void) { return x; }") (plain "int x = 1; int main(void) { return x; }")

/-- Whether a check `1 / (c)` before `e` is sure (`Guard.sureOk`), for `int a[4]` and a pointer `p`
to `int`; `use` if `e` is read or written through. -/
def sureCheck (use : Bool) (c e : Expr) : Bool :=
  Guard.sureOk DataModel.lp64 [] [("a", .array (.int .int) 4), ("p", .pointer {} (.int .int))] use c e

def ptr : Expr := .load (.pointer {} (.int .int)) (.var "p")
def plus (e : Expr) (n : Int) : Expr := .ptrAdd (.int .int) e (.intConst .long n)
def step (n : Int) : Expr := .ptrAssignAdd (.int .int) true (.var "p") (.intConst .long n)

-- `p < a + 4` before `*p` and `p++`, but not before `p`, or with another end
#guard sureCheck true (.ptrCmp .lt ptr (plus (.decay (.var "a")) 4)) ptr
#guard sureCheck false (.ptrCmp .lt ptr (plus (.decay (.var "a")) 4)) (step 1)
#guard !sureCheck false (.ptrCmp .lt ptr (plus (.decay (.var "a")) 4)) ptr
#guard !sureCheck false (.ptrCmp .lt ptr (plus (.decay (.var "a")) 3)) (step 1)
#guard !sureCheck false (.ptrCmp .le ptr (plus (.decay (.var "a")) 4)) (step 1)
-- `p + 1 < a + 4` before `p += 2`, but not before `p++`
#guard sureCheck false (.ptrCmp .lt (plus ptr 1) (plus (.decay (.var "a")) 4)) (step 2)
#guard !sureCheck false (.ptrCmp .lt (plus ptr 1) (plus (.decay (.var "a")) 4)) (step 1)
-- `*p++` reads through the pointer before the step
#guard !sureCheck true (.ptrCmp .lt (plus ptr 1) (plus (.decay (.var "a")) 4)) (step 1)
-- `a < p` before `p--`
#guard sureCheck false (.ptrCmp .lt (.decay (.var "a")) ptr) (step (-1))
#guard !sureCheck false (.ptrCmp .lt (.decay (.var "a")) ptr) (step 1)

/-! ## An address that is kept and not used

A check on the pointer in `(.place = &p->a, e)` is sure only if `e` has to read
or write through `.place` first (`usesPl`): otherwise the program without
checks goes on. -/

/-- The modes of `(.place = &p->a, e)` with and without the check of `p`. -/
def kept (e : Expr) (Γ : Guard.Scope := [("__safecc_place", .pointer {} .void), ("p", .pointer {} (.int .int))]) :
    Bool :=
  let pt : CType := .pointer {} (.int .int)
  let set (p : Expr) : Expr := .comma (.assign pt (.var "__safecc_place") (.addrOf (.deref p))) e
  (Guard.relE false DataModel.lp64 [] Γ (set (Guard.checkedPtr pt (.load pt (.var "p")))) (set (.load pt (.var "p")))).rv

def star : Expr := .deref (.load (.pointer {} (.int .int)) (.var "__safecc_place"))
def keepV (e : Expr) : Expr := .assign (.int .ullong) (.var "__safecc_value") (.cast (.int .int) (.int .ullong) e)

#guard kept (.load (.int .int) star)
#guard kept (.comma (.assign (.int .int) star (.intConst .int 1)) (.intConst .int 1))
#guard kept (.comma (keepV (.intConst .int 1)) (.assign (.int .int) star (.intConst .int 1)))
#guard kept (.comma (keepV (.load (.int .int) star)) (.intConst .int 1))
#guard !kept (.intConst .int 1)
-- another object may be the one that keeps the address, for all the rule knows
#guard !kept (.comma (.assign (.int .int) (.var "x") (.intConst .int 1)) (.load (.int .int) star))
#guard !kept (.comma (.assign (.pointer {} (.int .int)) (.var "__safecc_place") (.nullPtr (.int .int))) (.load (.int .int) star))
-- one operand of `&&` is not always evaluated (C17 6.5.13p4)
#guard !kept (.logAnd (.intConst .int 0) (.load (.int .int) star))
-- not without the object, or with one of another type
#guard !kept (.load (.int .int) star) []
#guard !kept (.load (.int .int) star) [("__safecc_place", .int .int)]

/-! ## A stored pointer checked for null

`*(1 / (p != 0), p)` for any pointer `p` whose evaluation changes nothing (`Safe.still`). -/

/-- Whether `*(1 / (p != 0), q)` is `*p` with a check that fires only where `*p` is undefined. -/
def sureDeref (p : Expr) (q : Expr := p) : Bool :=
  let c : Expr := .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne p (.nullPtr (.pointer {} (.int .int))))) q
  (Guard.relE false DataModel.lp64 [] [] (.load (.int .int) (.deref c)) (.load (.int .int) (.deref p))).rv

/-- The pointer in the element `i` of an array of pointers. -/
def slot (i : Expr) : Expr :=
  .load (.pointer {} (.int .int)) (.deref (.ptrAdd (.pointer {} (.int .int)) (.decay (.var "t")) i))

#guard sureDeref (.load (.pointer {} (.int .int)) (.var "p"))
#guard sureDeref (slot (.intConst .int 1))
#guard sureDeref (slot (.load (.int .int) (.var "i")))
#guard sureDeref (.load (.pointer {} (.int .int)) (.deref (slot (.intConst .int 1))))
-- not with another pointer, nor where the second evaluation may give another value
#guard !sureDeref (slot (.intConst .int 1)) (slot (.intConst .int 2))
#guard !sureDeref (slot (.assignOp .int .add .int true (.var "i") (.intConst .int 1)))
#guard !sureDeref (.call (.function (.pointer {} (.int .int)) [] false) (.funcAddr "f") [])

/-! ## In the kernel

The hypothesis on the comparison of `Safe.driver_compileSafe_src` can be
computed in the kernel: here for the program of `WitnessTests.tu1`. -/

theorem rel_tu1 : (match Elab.elabProgram Target.rv64 [("a.c", WitnessTests.tu1)] true,
      Elab.elabProgram Target.rv64 [("a.c", WitnessTests.tu1)] with
    | .ok g, .ok u => Guard.relProgram false Target.rv64.dataModel g u
    | _, _ => false) = true := by decide +kernel

/-! ## Objects that are set to 0 (`Front.Zero`) -/

/-- The objects that the program for the profile sets to 0, and what the comparison says of it; or why the program is not in the profile. -/
def zeros (src : String) (t : Target := Target.rv64) : String :=
  match Id.run (Sizes.elabFiles t (fun _ => (none : Option String)) [("main.c", src ++ "\n")]), SafeTests.core src t false with
  | .ok (g, xs), .ok u =>
    match (forTarget t g true).bind fun _ => Sizes.check t g (fun _ _ => false) with
    | .error e => e
    | .ok () => " ".intercalate (xs.map fun x => s!"{x.1}.{x.2}") ++
      (if Guard.relProgram false t.dataModel g u then " sure" else if Guard.relProgram true t.dataModel g u then " checked" else " no")
  | .error e, _ | _, .error e => e

#guard zeros "int main(void) { int a[4]; a[0] = 1; return a[1]; }" == "main.a sure"
#guard zeros "int main(void) { int a[4]; a[0] = 1; return a[1]; }" Target.rv32 == "main.a sure"
-- only what is needed: the check follows `b`
#guard zeros "int main(void) { int a[4], b[4]; for (int i = 0; i < 4; i++) b[i] = i; a[0] = 1; return a[1] + b[2]; }" == "main.a sure"
#guard zeros "int main(void) { int b[4]; for (int i = 0; i < 4; i++) b[i] = i; return b[2]; }" == " sure"
-- each object by itself, also of the same name (§6.2.1p4), and a structure whose function may not assign it
#guard zeros "static int f(void) { long long a[2]; return a[0] == 0; } int main(void) { { char a[2]; a[0] = 1; if (a[1]) return 1; } { short a[2]; if (a[1]) return 2; } return f(); }" == "f.a main.a main.a__1 sure"
#guard zeros "struct s { _Bool b; union { int i; unsigned u; } v; long long x[2]; }; static int g(struct s *p, int c) { if (!c) return 0; p->b = 1; p->v.u = 2; p->x[0] = p->x[1] = 3; return 1; } int main(void) { struct s s; if (!g(&s, 1)) return 1; return s.v.i; }" == "main.s checked"
-- a scalar whose address is not taken stays rejected (§6.3.2.1p2), and so does what a jump passes
#guard (zeros "int main(void) { int x; return x; }").startsWith "main: x may be read"
#guard (zeros "int main(void) { goto l; { int a[2]; l: return a[1]; } }").startsWith "main: an element or a member of a may be read"
-- the limit on the scalars of one object
#guard zeros "static void f(char *p) { *p = *p; } int main(void) { char a[1024]; f(a); return a[1]; }" == "main.a sure"
#guard (zeros "static void f(char *p) { *p = *p; } int main(void) { char a[1025]; f(a); return a[1]; }").startsWith "main: the address of an object that may be unassigned"

/-- A program as `relProgram` compares it, with objects set to 0. -/
def put (xs : List (String × String)) (p : Program) : Program :=
  Zero.putProg DataModel.lp64 ((Guard.layouts DataModel.lp64 p).getD []) xs p

-- the comparison takes zeros where a declaration without an initializer is reached, and nothing else
#guard Guard.relProgram false DataModel.lp64 (put [("main", "a")] (plain "int main(void) { int a[2]; return a[1]; }")) (plain "int main(void) { int a[2]; return a[1]; }")
#guard !Guard.relProgram true DataModel.lp64 (plain "int main(void) { int a[2]; return a[1]; }") (put [("main", "a")] (plain "int main(void) { int a[2]; return a[1]; }"))
#guard !Guard.relProgram true DataModel.lp64 (plain "int main(void) { int a[2]; a[0] = 0; a[1] = 1; return a[1]; }") (plain "int main(void) { int a[2]; return a[1]; }")
#guard !Guard.relProgram true DataModel.lp64 (plain "int main(void) { int a[2]; a[0] = 0; a[1] = 0; return a[1]; }") (plain "int main(void) { int a[2]; a[1] = 1; return a[1]; }")
#guard !Guard.relProgram true DataModel.lp64 (plain "int main(void) { int a[2]; { a[1] = 0; } return a[1]; }") (plain "int main(void) { int a[2]; { } return a[1]; }")

end GuardTests
