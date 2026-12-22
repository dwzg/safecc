-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Ops
import safecc.Front.Fp.Step
import safecc.Front.Fp.Helpers

/-!
# What each function computes

For each function that takes the format as arguments, the condition of a
call and the value, by the model `safecc.C.Ieee`. That the functions do
this is proved in `safecc.Front.Fp.Code` and `safecc.Front.Fp.Code2`.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-- The format with the fraction and exponent of `mb` and `eb` bits. -/
def fmt (mb eb : Int) : Format := ⟨eb.toNat, mb.toNat⟩

/-- `mb` and `eb` are the parameters of `float` or `double`. -/
def OkF (mb eb : Int) : Prop := ∃ f, IsF f ∧ mb = f.mbits ∧ eb = f.ebits

theorem fmt_eq (f : Format) : fmt f.mbits f.ebits = f := rfl

/-- `__safecc_fp_len`: the number of digits. -/
def lenS : PFn where
  ty := .function (.int .int) [.int .ullong] false
  pre | [.u64 m] => m < 2 ^ 64 | _ => False
  val | [.u64 m] => .i32 (blen m) | _ => .i32 0

/-- `__safecc_fp_unpack`: the class of a datum; its sign, digits and
exponent go to three objects. -/
def unpackS : EFn where
  ty := .function (.int .int) [.int .ullong, .int .int, .int .int, .pointer {} (.int .uint),
    .pointer {} (.int .ullong), .pointer {} (.int .int)] false
  pre
    | [.u64 b, .i32 mb, .i32 eb, .ptr i, .ptr j, .ptr l], O => OkF mb eb ∧ b < 2 ^ (fmt mb eb).width ∧
        (O[i]?).map (·.ty) = some (.int .uint) ∧ (O[j]?).map (·.ty) = some (.int .ullong) ∧
        (O[l]?).map (·.ty) = some (.int .int) ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l
    | _, _ => False
  out
    | [.u64 b, .i32 mb, .i32 eb, .ptr i, .ptr j, .ptr l], O => (.i32 (clsF (fmt mb eb) b),
        ((O.set i ⟨.int .uint, some (.u32 (signF (fmt mb eb) b))⟩).set j
          ⟨.int .ullong, some (.u64 (manF (fmt mb eb) b))⟩).set l
          ⟨.int .int, some (.i32 (exF (fmt mb eb) b))⟩)
    | _, O => (.i32 0, O)

/-- `__safecc_fp_round`. -/
def roundS : PFn where
  ty := .function (.int .ullong) [.int .uint, .int .ullong, .int .int, .int .int, .int .int] false
  pre
    | [.u32 n, .u64 m, .i32 e, .i32 mb, .i32 eb] =>
      OkF mb eb ∧ n < 2 ∧ m < 2 ^ 64 ∧ -100000 ≤ e ∧ e ≤ 100000
    | _ => False
  val
    | [.u32 n, .u64 m, .i32 e, .i32 mb, .i32 eb] => .u64 (round (fmt mb eb) (n == 1) m e)
    | _ => .i32 0

/-- The value of a function of two data in the format `f`. -/
def binS (r : Format → Nat → Nat → V) (t : CType) : PFn where
  ty := .function t [.int .ullong, .int .ullong, .int .int, .int .int] false
  pre
    | [.u64 a, .u64 b, .i32 mb, .i32 eb] =>
      OkF mb eb ∧ a < 2 ^ (fmt mb eb).width ∧ b < 2 ^ (fmt mb eb).width
    | _ => False
  val
    | [.u64 a, .u64 b, .i32 mb, .i32 eb] => r (fmt mb eb) a b
    | _ => .i32 0

/-- `__safecc_fp_add`, `__safecc_fp_mul`, `__safecc_fp_div`. -/
def addS : PFn := binS (fun f a b => .u64 (Ieee.add f a b)) (.int .ullong)
def mulS : PFn := binS (fun f a b => .u64 (Ieee.mul f a b)) (.int .ullong)
def divS : PFn := binS (fun f a b => .u64 (Ieee.div f a b)) (.int .ullong)

/-- `__safecc_fp_cmp`. -/
def cmpS : PFn := binS (fun f a b => .i32 (ordI (Ieee.cmp f a b))) (.int .int)

/-- `__safecc_fp_conv`. -/
def convS : PFn where
  ty := .function (.int .ullong) [.int .ullong, .int .int, .int .int, .int .int, .int .int] false
  pre
    | [.u64 a, .i32 mb, .i32 eb, .i32 mb2, .i32 eb2] =>
      OkF mb eb ∧ OkF mb2 eb2 ∧ a < 2 ^ (fmt mb eb).width
    | _ => False
  val
    | [.u64 a, .i32 mb, .i32 eb, .i32 mb2, .i32 eb2] => .u64 (Ieee.convert (fmt mb eb) (fmt mb2 eb2) a)
    | _ => .i32 0

/-- `__safecc_fp_toint`. -/
def tointS : PFn where
  ty := .function (.int .ullong) [.int .ullong, .int .int, .int .int] false
  pre
    | [.u64 a, .i32 mb, .i32 eb] => OkF mb eb ∧ a < 2 ^ (fmt mb eb).width
    | _ => False
  val
    | [.u64 a, .i32 mb, .i32 eb] => .u64 (tointR (fmt mb eb) a)
    | _ => .i32 0

/-- `__safecc_fp_ofint`. -/
def ofintS : PFn where
  ty := .function (.int .ullong) [.int .llong, .int .int, .int .int] false
  pre
    | [.i64 v, .i32 mb, .i32 eb] => OkF mb eb ∧ inI64 v
    | _ => False
  val
    | [.i64 v, .i32 mb, .i32 eb] => .u64 (Ieee.ofInt (fmt mb eb) v)
    | _ => .i32 0

end safecc.Front.Fp
