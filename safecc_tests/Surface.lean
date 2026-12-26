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
-- (`Wide.userPlatform`); not a volatile one, for which the lowering is not proved
def square : String := "int main(void) { long long x = 3000000000; return x * x / 1000000000000000000; }\n"
#guard run square == "9"
#guard run square Target.rv32 == "9"
#guard run "volatile long long x = 7; int main(void) { return x; }\n" == "7"
#guard run "volatile long long x = 7; int main(void) { return x; }\n" Target.rv32 == "wide"
-- outside the fragment
#guard run "int main(void) { register int a[2]; return 0; }\n" == "outside"

end SurfaceTests
