-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Sem.FpRunOk
import safecc.Front.Elab.Link
import safecc.Front.Parse

/-!
# The storage of the operations on floating types, computed

`fpFast` gives nothing where the call of the function leaves the part of the
core language that it knows (`safecc.Front.Sem.FpRun`). That would be right by
its theorems, and the evaluator would find no room. So here it gives a storage
for each operation that has a value, on both targets.
-/

namespace FpStoreTests

open safecc safecc.C safecc.Front safecc.Front.Sem

/-- A program that uses all functions for floating-point arithmetic. -/
def src : String := "int main(void) { float f = 1; double d = 1; long double q = 1; int i = 1; long long l = 2;
  unsigned long long u = 3; f = f + f - f * f / f; d = d + d - d * d / d; q = q + q - q * q / q; f = d; d = f;
  f = q; q = f; d = q; q = d; f = i; d = l; q = u; f = u; d = u; q = l; f = l; u = f; u = d; u = q; l = f; l = d;
  l = q; i = f < f || f > f || f <= f || f >= f || f == f || f != f;
  i = d < d || d > d || d <= d || d >= d || d == d || d != d;
  i = q < q || q > q || q <= q || q >= q || q == q || q != q; i = !f + !d + !q; f = -f; d = -d; q = -q; return 0; }"

def ctxOf (t : Target) : Option (Ctx Stmt × Mem) :=
  match Id.run (safecc.Front.parseFile t (fun _ => (none : Option String)) "main.c" (src ++ "\n")) with
  | .ok tu => match Elab.elabProgram t [("main.c", tu)] with
    | .ok p => match startProgram t p { place := Placement.stack 0x7fffff00 0x10000, frameRoom := 100000 } with
      | .ok (c, m, _) => some (c, m)
      | .error _ => none
    | .error _ => none
  | .error _ => none

/-- 0, 1, a negative number with a fraction, a subnormal, an infinity, a NaN. -/
def vals : FloatKind → List Nat
  | .float => [0, 0x3f800000, 0xc2f73a9f, 0x1, 0x7f800000, 0x7fc00000]
  | .double => [0, 0x3ff0000000000000, 0xc05edd2f1a9fbe77, 0x1, 0x7ff0000000000000, 0x7ff8000000000000]
  | .longDouble => [0, 0x3fff0000000000000000000000000000, 0xc005edd2f1a9fbe76c8b439581062000, 0x1,
      0x7fff0000000000000000000000000000, 0x7fff8000000000000000000000000000]

def ops : List FOp :=
  .ldc 5 :: [FloatKind.float, .double, .longDouble].flatMap fun k =>
    (vals k).flatMap (fun a =>
      [.neg k a, .test k a] ++ [IntKind.int, .uchar, .bool, .long, .ulong, .ullong].map (.toInt k · a) ++
        ([FloatKind.float, .double, .longDouble].filter (· != k)).map (.conv k · a) ++
        ((vals k).take 4).flatMap fun b =>
          [FArith.add, .sub, .mul, .div].map (.arith · k a b) ++ [DataModel.CmpOp.lt, .le, .eq, .ne].map (.cmp · k a b)) ++
    [IntKind.int, .uchar, .long, .ulong, .ullong].flatMap fun i => [(0 : Int), 1, 127].map (.ofInt i k ·)

/-- The operations with a value for which there is no storage. -/
def missing (t : Target) : Option Nat := (ctxOf t).map fun (c, m) =>
  (ops.filter fun o => (o.val c.dm).isSome && (fpFast 100000 c o (FMem.ofMem m 0x7fffff00 0x10000)).isNone).length

#guard ops.length == 802
#guard missing Target.rv64 == some 0
#guard missing Target.rv32 == some 0

end FpStoreTests
