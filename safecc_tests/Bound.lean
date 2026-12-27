-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc_tests.Safe
import safecc.Safe.Thm

/-!
# The bound on memory

The bound on the memory a program takes (`safecc.Safe.memBound`,
`docs/planning/07-safe-profile.md`) on small translation units, compiled
with run-time checks for the default layout: the bytes of objects with
automatic storage duration and of frames, or why there is no bound.
`safecc.Safe.compileBounded_correct` is the theorem about the programs
that have one.
-/

namespace BoundTests

open safecc safecc.Front safecc.C SafeTests

/-- The bound on the memory of the program of a source text, elaborated
for the profile, with the frames of its compiled code and the default
layout. -/
def bound (src : String) (t : Target := Target.rv64) : Except String (Nat × Nat) :=
  match core src t true >>= fun p => (forTarget t p true).map fun q => (p, q) with
  | .error e => .error s!"error: {e}"
  | .ok (p, q) =>
    match Compiler.compileChecked t q with
    | .ok o => Safe.memBound t (Wide.withAdded t p true)
        (Wide.userPlatform t p (Compiler.Stk.stackPlatform o.pf o.top) true) o.top
    | .error e => .error e

/-- The bound, if there is one. -/
def need (src : String) (t : Target := Target.rv64) : Option (Nat × Nat) := (bound src t).toOption

/-- The bytes of automatic objects in the bound. -/
def objs (src : String) (t : Target := Target.rv64) : Option Nat := (need src t).map (·.1)

/-- Whether there is no bound, for a reason that contains `frag`. -/
def none (src frag : String) (t : Target := Target.rv64) : Bool :=
  match bound src t with
  | .ok _ => false
  | .error e => (e.splitOn frag).length > 1

/-! ## Objects -/

-- no object with automatic storage duration, and the frame of `main`
#guard need "int main(void) { return 0; }" = some (0, 16)
-- an `int`: its 4 bytes, the byte the oracle leaves free above it, and up
-- to 15 bytes to align its address to 16 (`Placement.stack`)
#guard objs "int main(void) { int x = 1; return x; }" = some 20
-- the objects of a block last as long as the block (C17 6.2.4p6): two
-- blocks one after the other take the more of the two
#guard objs "int main(void) { int x = 1; { int a[10] = {0}; x += a[1]; } { int b[20] = {0}; x += b[2]; } return x; }" = some (20 + (80 + 16))
-- a block inside a block takes both
#guard objs "int main(void) { int x = 1; { int a[10] = {0}; { int b[20] = {0}; x += a[1] + b[2]; } } return x; }" = some (20 + (40 + 16) + (80 + 16))
-- a loop takes what one round takes
#guard objs "int main(void) { int s = 0; for (int i = 0; i < 9; i++) { int a[4] = {i}; s += a[0]; } return s; }" = some (20 + 20 + 32)

/-! ## Calls -/

-- the parameters of a call are objects of the called function (C17
-- 6.9.1p10), and its frame comes on top of the caller's
#guard need "static int f(int a, int b) { int c = a + b; return c; } int main(void) { int x = 1; return f(x, 2); }" = some (20 + 3 * 20, 32)
#guard need "static int f(int a, int b) { int c = a + b; return c; } int main(void) { int x = 1; return f(x, 2); }" Target.rv32 = some (80, 32)
-- calls one after the other take the more of them, calls inside calls
-- take both
#guard objs "static int f(int n) { int a[10] = {n}; return a[0]; } static int g(int n) { int b[20] = {n}; return b[0]; } int main(void) { return f(1) + g(2); }" = some (20 + (80 + 16))
#guard objs "static int f(int n) { int a[10] = {n}; return a[0]; } static int g(int n) { int b[20] = {n}; return b[0] + f(n); } int main(void) { return f(1) + g(2); }" = some (20 + (80 + 16) + 20 + (40 + 16))
-- a function defined after its caller
#guard objs "static int f(int n); int main(void) { return f(1); } static int f(int n) { return n; }" = some 20

/-! ## No bound -/

-- a function that calls itself (C17 6.5.2.2p11), directly or through
-- another
#guard none "static int f(int n) { return n ? f(n - 1) : 0; } int main(void) { return f(3); }" "cycle"
#guard none "static int g(int n); static int f(int n) { return n ? g(n - 1) : 0; } static int g(int n) { return f(n); } int main(void) { return f(3); }" "cycle"
-- a recursive function that is never called has no bound either: the
-- bound is that of `main`
#guard objs "static int f(int n) { return n ? f(n - 1) : 0; } int main(void) { return 0; }" = some 0
-- a call through a pointer to a function
#guard none "static int f(int n) { return n; } int main(void) { int (*p)(int) = f; return p(3); }" "through a pointer"
-- more than the layout has room for: 16 MiB below the stack pointer
#guard none "int main(void) { int a[8000000]; a[0] = 1; return a[0]; }" "takes up to 32000016 bytes of automatic objects"
#guard objs "int main(void) { int a[4000000]; a[0] = 1; return a[0]; }" = some 16000016

-- The theorem is for any accesses `dev` that the platform has registers
-- for: the theorem without devices (`check t prog`) and the one for the
-- platform's devices (`inDevice pf`) are instances of it.
example {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt} {m : Mem} {p : Pointer}
    (ht : t ∈ Target.all) (hc : Safe.check t prog = .ok ())
    (h : startProgram t prog pf = .ok (ctx, m, p)) {n : Nat} {f : Fault}
    (hr : (Compiler.cChecked ctx).run n (.call mainType (.ptr p) [] [], m) = .error f) :
    f = .outOfMemory :=
  Safe.checked_fault ht hc (fun _ _ h => Bool.noConfusion h) h hr

example {t : Target} {prog : Program} {pf : Platform} {ctx : Ctx Stmt} {m : Mem} {p : Pointer}
    (ht : t ∈ Target.all) (hc : Safe.check t prog (Interp.inDevice pf) = .ok ())
    (h : startProgram t prog pf = .ok (ctx, m, p)) {n : Nat} {f : Fault}
    (hr : (Compiler.cChecked ctx).run n (.call mainType (.ptr p) [] [], m) = .error f) :
    f = .outOfMemory :=
  Safe.checked_fault ht hc (fun _ _ h => h) h hr

end BoundTests
