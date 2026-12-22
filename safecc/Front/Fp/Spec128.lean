-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Fp.Ops128
import safecc.Front.Fp.Spec
import safecc.Front.Fp.Words

/-!
# What the functions for `long double` compute

As `safecc.Front.Fp.Spec`, for the functions on numbers of two words.
-/

namespace safecc.Front.Fp

open safecc.C safecc.C.Ieee

/-- The value of type `long double` with the encoding `x`. -/
def ldV (x : Nat) : V := .agg (x % 2 ^ 64) (x / 2 ^ 64)

/-- The encoding of the value with the halves `lo` and `hi`. -/
def ldN (lo hi : Nat) : Nat := hi * 2 ^ 64 + lo

/-- An object of type `unsigned long long`. -/
def uCell (n : Nat) : Cell := ⟨.int .ullong, some (.u64 n)⟩

/-- The word that the object with the index `i` holds. -/
def wordAt (O : List Cell) (i : Nat) : Nat :=
  match O[i]? with
  | some ⟨_, some (.u64 n)⟩ => n
  | _ => 0

def isWord (O : List Cell) (i : Nat) : Prop :=
  match O[i]? with
  | some ⟨.int .ullong, some (.u64 n)⟩ => n < 2 ^ 64
  | _ => False

theorem isWord.get {O : List Cell} {i : Nat} (h : isWord O i) :
    ∃ n, n < 2 ^ 64 ∧ O[i]? = some (uCell n) ∧ wordAt O i = n := by
  unfold isWord at h
  split at h
  · rename_i n hn
    exact ⟨n, h, hn, by simp [wordAt, hn]⟩
  · exact h.elim

/-- The objects with the number `W` in the objects `i` and `j`, the high
word first. -/
def setW (O : List Cell) (i j W : Nat) : List Cell :=
  (O.set i (uCell (W / 2 ^ 64))).set j (uCell (W % 2 ^ 64))

/-- The number in the objects `i` and `j`. -/
def numAt (O : List Cell) (i j : Nat) : Nat := wordAt O i * 2 ^ 64 + wordAt O j

/-- `__safecc_fp_shlq`: a shift to the left that loses no digit. -/
def shlqS : EFn where
  ty := .function .void [.pointer {} (.int .ullong), .pointer {} (.int .ullong), .int .int] false
  pre
    | [.ptr i, .ptr j, .i32 n], O => isWord O i ∧ isWord O j ∧ i ≠ j ∧ 0 ≤ n ∧ n < 128 ∧
        numAt O i j * 2 ^ n.toNat < 2 ^ 128
    | _, _ => False
  out
    | [.ptr i, .ptr j, .i32 n], O => (.void, setW O i j (numAt O i j * 2 ^ n.toNat))
    | _, O => (.void, O)

/-- `__safecc_fp_shrq`: a shift to the right, and whether it lost a digit
other than zero. -/
def shrqS : EFn where
  ty := .function (.int .int) [.pointer {} (.int .ullong), .pointer {} (.int .ullong), .int .int] false
  pre
    | [.ptr i, .ptr j, .i32 n], O => isWord O i ∧ isWord O j ∧ i ≠ j ∧ 0 ≤ n ∧ n < 2147483648
    | _, _ => False
  out
    | [.ptr i, .ptr j, .i32 n], O =>
      (.i32 (if numAt O i j % 2 ^ n.toNat = 0 then 0 else 1), setW O i j (numAt O i j / 2 ^ n.toNat))
    | _, O => (.i32 0, O)

/-- `__safecc_fp_lenq`. -/
def lenqS : PFn where
  ty := .function (.int .int) [.int .ullong, .int .ullong] false
  pre | [.u64 h, .u64 l] => h < 2 ^ 64 ∧ l < 2 ^ 64 | _ => False
  val | [.u64 h, .u64 l] => .i32 (blen (h * 2 ^ 64 + l)) | _ => .i32 0

/-- `__safecc_fp_mulw`: the product of two words, the high one through a
pointer. -/
def mulwS : EFn where
  ty := .function (.int .ullong) [.int .ullong, .int .ullong, .pointer {} (.int .ullong)] false
  pre
    | [.u64 a, .u64 b, .ptr i], O => a < 2 ^ 64 ∧ b < 2 ^ 64 ∧ (O[i]?).map (·.ty) = some (.int .ullong)
    | _, _ => False
  out
    | [.u64 a, .u64 b, .ptr i], O => (.u64 (a * b % 2 ^ 64), O.set i (uCell (a * b / 2 ^ 64)))
    | _, O => (.i32 0, O)

/-- `__safecc_fp_unpackq`. -/
def unpackqS : EFn where
  ty := .function (.int .int) [ldTy, .pointer {} (.int .uint), .pointer {} (.int .ullong),
    .pointer {} (.int .ullong), .pointer {} (.int .int)] false
  pre
    | [.agg lo hi, .ptr i, .ptr j, .ptr k, .ptr l], O => lo < 2 ^ 64 ∧ hi < 2 ^ 64 ∧
        (O[i]?).map (·.ty) = some (.int .uint) ∧ (O[j]?).map (·.ty) = some (.int .ullong) ∧
        (O[k]?).map (·.ty) = some (.int .ullong) ∧ (O[l]?).map (·.ty) = some (.int .int) ∧
        i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
    | _, _ => False
  out
    | [.agg lo hi, .ptr i, .ptr j, .ptr k, .ptr l], O => (.i32 (clsF binary128 (ldN lo hi)),
        (((O.set i ⟨.int .uint, some (.u32 (signF binary128 (ldN lo hi)))⟩).set j
          (uCell (manF binary128 (ldN lo hi) / 2 ^ 64))).set k
          (uCell (manF binary128 (ldN lo hi) % 2 ^ 64))).set l
          ⟨.int .int, some (.i32 (exF binary128 (ldN lo hi)))⟩)
    | _, O => (.i32 0, O)

/-- `__safecc_fp_roundq`. -/
def roundqS : PFn where
  ty := .function ldTy [.int .uint, .int .ullong, .int .ullong, .int .int] false
  pre
    | [.u32 n, .u64 h, .u64 l, .i32 e] =>
      n < 2 ∧ h < 2 ^ 64 ∧ l < 2 ^ 64 ∧ -100000 ≤ e ∧ e ≤ 100000
    | _ => False
  val
    | [.u32 n, .u64 h, .u64 l, .i32 e] => ldV (round binary128 (n == 1) (h * 2 ^ 64 + l) e)
    | _ => .i32 0

/-! ## The functions on values of `long double` -/

/-- The value of a function of one `long double`. -/
def unQ (r : Nat → V) (t : CType) : PFn where
  ty := .function t [ldTy] false
  pre | [.agg lo hi] => lo < 2 ^ 64 ∧ hi < 2 ^ 64 | _ => False
  val | [.agg lo hi] => r (ldN lo hi) | _ => .i32 0

/-- The value of a function of two `long double`s. -/
def binQ (r : Nat → Nat → V) (t : CType) : PFn where
  ty := .function t [ldTy, ldTy] false
  pre
    | [.agg lo hi, .agg lo' hi'] => (lo < 2 ^ 64 ∧ hi < 2 ^ 64) ∧ lo' < 2 ^ 64 ∧ hi' < 2 ^ 64
    | _ => False
  val | [.agg lo hi, .agg lo' hi'] => r (ldN lo hi) (ldN lo' hi') | _ => .i32 0

def negqS : PFn := unQ (fun x => ldV (Ieee.neg binary128 x)) ldTy
def q2uS : PFn := unQ (fun x => .u64 (tointQ x)) (.int .ullong)
def addqS : PFn := binQ (fun x y => ldV (Ieee.add binary128 x y)) ldTy
def mulqS : PFn := binQ (fun x y => ldV (Ieee.mul binary128 x y)) ldTy
def divqS : PFn := binQ (fun x y => ldV (Ieee.div binary128 x y)) ldTy
def cmpqS : PFn := binQ (fun x y => .i32 (ordI (Ieee.cmp binary128 x y))) (.int .int)

/-- `__safecc_fp_widen`. -/
def widenS : PFn where
  ty := .function ldTy [.int .ullong, .int .int, .int .int] false
  pre
    | [.u64 a, .i32 mb, .i32 eb] => OkF mb eb ∧ a < 2 ^ (fmt mb eb).width
    | _ => False
  val
    | [.u64 a, .i32 mb, .i32 eb] => ldV (Ieee.convert (fmt mb eb) binary128 a)
    | _ => .i32 0

/-- `__safecc_fp_narrow`. -/
def narrowS : PFn where
  ty := .function (.int .ullong) [ldTy, .int .int, .int .int] false
  pre
    | [.agg lo hi, .i32 mb, .i32 eb] => OkF mb eb ∧ lo < 2 ^ 64 ∧ hi < 2 ^ 64
    | _ => False
  val
    | [.agg lo hi, .i32 mb, .i32 eb] => .u64 (Ieee.convert binary128 (fmt mb eb) (ldN lo hi))
    | _ => .i32 0

end safecc.Front.Fp
