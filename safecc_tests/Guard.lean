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
fire where the surface semantics has no meaning, `checked` if the program is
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

-- other temporaries: a member of a structure value, a bit-field through a pointer
#guard both "no" "struct s { int a, b; }; static struct s f(void) { struct s x = {1, 2}; return x; } int main(void) { return f().b; }"

#guard both "no" "struct s { unsigned a : 3; int b; }; static void f(struct s *p) { p->a = 1; } int main(void) { struct s x = {0}; f(&x); return (int)x.a; }"
-- a bit-field of a declared object, and one that is read
#guard both "sure" "struct s { unsigned a : 3; int b; }; int main(void) { struct s x = {0}; x.a = 1; x.a++; return (int)x.a; }"
#guard both "checked" "struct s { unsigned a : 3; int b; }; static unsigned f(const struct s *p) { return p->a; } int main(void) { struct s x = {1, 2}; return (int)f(&x); }"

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

/-! ## In the kernel

The hypothesis on the comparison of `Safe.driver_compileSafe_src` can be
computed in the kernel: here for the program of `WitnessTests.tu1`. -/

theorem rel_tu1 : (match Elab.elabProgram Target.rv64 [("a.c", WitnessTests.tu1)] true,
      Elab.elabProgram Target.rv64 [("a.c", WitnessTests.tu1)] with
    | .ok g, .ok u => Guard.relProgram false Target.rv64.dataModel g u
    | _, _ => false) = true := by decide +kernel

end GuardTests
