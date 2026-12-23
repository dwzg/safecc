-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Sound
import safecc.Front.Wide.Core

/-!
# What each function on 64-bit integers computes

For each function of `safecc.Front.Wide.Core`, the condition of a call and
the value, as a natural number below `2^64` of which the function gives
the two words, or of which its arguments are the two words. That the
functions do this is proved in `safecc.Front.Wide.Code`.
-/

namespace safecc.Front.Wide

open safecc.C

/-- The two words of a number below `2^64`. -/
def pr (x : Nat) : HV := .l (x % 4294967296) (x / 4294967296)

/-- The value of an integer of 64 bits in two's complement (§6.2.6.2p2). -/
def sgn (x : Nat) : Int := if x < 9223372036854775808 then x else (x : Int) - 18446744073709551616

/-- The representation of an integer modulo `2^64`. -/
def rep (z : Int) : Nat := (z % 18446744073709551616).toNat

/-- A function of one wide integer. -/
def unS (t : CType) (f : Nat → HV) : HFn where
  ty := .function t [S] false
  pre | [.l a b] => a < 4294967296 ∧ b < 4294967296 | _ => False
  val | [.l a b] => f (a + 4294967296 * b) | _ => .i 0

/-- A function of two wide integers `x` and `y` for which `P x y` holds. -/
def binS (t : CType) (P : Nat → Nat → Prop) (f : Nat → Nat → HV) : HFn where
  ty := .function t [S, S] false
  pre
    | [.l a b, .l c d] => (a < 4294967296 ∧ b < 4294967296 ∧ c < 4294967296 ∧ d < 4294967296) ∧
        P (a + 4294967296 * b) (c + 4294967296 * d)
    | _ => False
  val | [.l a b, .l c d] => f (a + 4294967296 * b) (c + 4294967296 * d) | _ => .i 0

/-- A shift of a wide integer. -/
def shS (f : Nat → Nat → HV) : HFn where
  ty := .function S [S, U] false
  pre | [.l a b, .u n] => a < 4294967296 ∧ b < 4294967296 ∧ n < 64 | _ => False
  val | [.l a b, .u n] => f (a + 4294967296 * b) n | _ => .i 0

/-- The functions by name. -/
def specs : List (Ident × HFn) := [
  ("__safecc_ll_mk", { ty := .function S [U, U] false
                       pre := fun | [.u a, .u b] => a < 4294967296 ∧ b < 4294967296 | _ => False
                       val := fun | [.u a, .u b] => .l a b | _ => .i 0 }),
  ("__safecc_ll_lo", unS U fun x => .u (x % 4294967296)),
  ("__safecc_ll_nz", unS I fun x => ofProp (x ≠ 0)),
  ("__safecc_ll_sext", { ty := .function S [I] false
                         pre := fun | [.i z] => inI32 z | _ => False
                         val := fun | [.i z] => pr (rep z) | _ => .i 0 }),
  ("__safecc_ll_zext", { ty := .function S [U] false
                         pre := fun | [.u n] => n < 4294967296 | _ => False
                         val := fun | [.u n] => pr n | _ => .i 0 }),
  ("__safecc_ll_add", binS S (fun _ _ => True) fun x y => pr ((x + y) % 18446744073709551616)),
  ("__safecc_ll_sub", binS S (fun _ _ => True) fun x y =>
    pr ((x + 18446744073709551616 - y) % 18446744073709551616)),
  ("__safecc_ll_mul", binS S (fun _ _ => True) fun x y => pr (x * y % 18446744073709551616)),
  ("__safecc_ll_band", binS S (fun _ _ => True) fun x y => pr (x &&& y)),
  ("__safecc_ll_bor", binS S (fun _ _ => True) fun x y => pr (x ||| y)),
  ("__safecc_ll_bxor", binS S (fun _ _ => True) fun x y => pr (x ^^^ y)),
  ("__safecc_ll_neg", unS S fun x => pr ((18446744073709551616 - x) % 18446744073709551616)),
  ("__safecc_ll_bnot", unS S fun x => pr (18446744073709551615 - x)),
  ("__safecc_ll_shl", shS fun x n => pr (x * 2 ^ n % 18446744073709551616)),
  ("__safecc_ll_shr", shS fun x n => pr (x / 2 ^ n)),
  ("__safecc_ll_sar", shS fun x n => pr (rep (sgn x / 2 ^ n))),
  ("__safecc_ll_eq", binS I (fun _ _ => True) fun x y => ofProp (x = y)),
  ("__safecc_ll_ne", binS I (fun _ _ => True) fun x y => ofProp (x ≠ y)),
  ("__safecc_ll_ltu", binS I (fun _ _ => True) fun x y => ofProp (x < y)),
  ("__safecc_ll_leu", binS I (fun _ _ => True) fun x y => ofProp (x ≤ y)),
  ("__safecc_ll_gtu", binS I (fun _ _ => True) fun x y => ofProp (x > y)),
  ("__safecc_ll_geu", binS I (fun _ _ => True) fun x y => ofProp (x ≥ y)),
  ("__safecc_ll_lts", binS I (fun _ _ => True) fun x y => ofProp (sgn x < sgn y)),
  ("__safecc_ll_les", binS I (fun _ _ => True) fun x y => ofProp (sgn x ≤ sgn y)),
  ("__safecc_ll_gts", binS I (fun _ _ => True) fun x y => ofProp (sgn x > sgn y)),
  ("__safecc_ll_ges", binS I (fun _ _ => True) fun x y => ofProp (sgn x ≥ sgn y)),
  ("__safecc_ll_divu", binS S (fun _ y => y ≠ 0) fun x y => pr (x / y)),
  ("__safecc_ll_remu", binS S (fun _ y => y ≠ 0) fun x y => pr (x % y)),
  ("__safecc_ll_divs", binS S (fun _ y => y ≠ 0) fun x y => pr (rep ((sgn x).tdiv (sgn y)))),
  ("__safecc_ll_rems", binS S (fun _ y => y ≠ 0) fun x y => pr (rep ((sgn x).tmod (sgn y))))]

def F : Fns := fun g => specs.lookup g

end safecc.Front.Wide
