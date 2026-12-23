-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Link

/-!
# 64-bit integers on a target with 32-bit registers

The compiler keeps an integer in one register, so on RV32 it refuses a
program that computes with `long long` (`Select.supported`). `lower`
rewrites a core program into one without such integers, which the
compiler takes:

* **The type.** An integer type wider than a register becomes the
  structure `struct __safecc_ll { unsigned lo, hi; }` with the alignment
  of the integer type. On a little-endian target the structure has the
  representation of the integer (§6.2.6.1), so objects in memory,
  initializers, unions and accesses through pointers to character types
  are unchanged.
* **The operations** become calls of functions on that structure
  (`runtime`), which are written in C and elaborated like any other
  source: arithmetic (§6.5.5, §6.5.6), shifts (§6.5.7), comparisons
  (§6.5.8, §6.5.9), bitwise operators (§6.5.10–§6.5.12), the unary
  operators (§6.5.3.3) and the conversions from and to other scalar types
  (§6.3.1.2, §6.3.1.3, §6.3.2.3). Only the functions a program uses are
  added to it.
* **Compound assignment** to or with such an integer (§6.5.16.2) is
  written out with a temporary for the address of the left operand,
  which is evaluated once, in the order of the core semantics.
* **`switch`** on such an integer (§6.8.4.2) becomes a `switch` on the
  number of the `case` label whose constant the value equals.

The order of evaluation is that of the core program: a call evaluates its
arguments from left to right, as an operator does its operands.

Where the core program has undefined behaviour (signed overflow, division
by zero, a shift by too much), the lowered program has some behaviour,
not necessarily undefined: the interpreter reports such behaviour on the
core program, not on the lowered one.

**With checks** (`lower` with `checked`), the operations whose behaviour
the standard leaves undefined on some operands (§6.5p5, §6.5.5p5,
§6.5.5p6, §6.5.7p3, §6.5.7p4) are calls of functions that first test the
operands (`checks`). Where the test fails they divide by zero, which is
undefined in the lowered program too, and which the checked semantics
(`safecc.Compiler.cChecked`) ends with the trap status. So the compiler
with run-time checks covers arithmetic on wide integers as it does
arithmetic in a register.

This pass is part of the front end: it is tested (the interpreter on the
core program against the executable of the lowered one), not proved. The
theorem of the compiler is about the lowered program.

An access to a volatile object of such a type is two accesses of words,
the low one first (§6.7.3p7, implementation-defined).
-/

namespace safecc.Front.Wide

open safecc.C

/-- The tag of the structure that stands for a wide integer, and the
prefix of the names of the functions on it: identifiers that are reserved
for the implementation (§7.1.3). -/
def tag : String := "__safecc_ll"

/-- The structure type that stands for a wide integer. -/
def S : CType := .composite .struct tag

def U : CType := .int .uint
def I : CType := .int .int

/-- The functions on wide integers, in C: the short name of each, and
its text. A function may call those before it. They use `unsigned`
arithmetic only, which is defined for all values (§6.2.5p9). -/
def helpers : List (String × String) := [
  ("mk", "static L __safecc_ll_mk(unsigned lo, unsigned hi) { L r; r.lo = lo; r.hi = hi; return r; }"),
  ("lo", "static unsigned __safecc_ll_lo(L a) { return a.lo; }"),
  ("nz", "static int __safecc_ll_nz(L a) { return (a.lo | a.hi) != 0; }"),
  ("sext", "static L __safecc_ll_sext(int x) { L r; r.lo = (unsigned)x; r.hi = x < 0 ? ~0u : 0u; return r; }"),
  ("zext", "static L __safecc_ll_zext(unsigned x) { L r; r.lo = x; r.hi = 0; return r; }"),
  ("add", "static L __safecc_ll_add(L a, L b) { L r; r.lo = a.lo + b.lo; r.hi = a.hi + b.hi + (r.lo < a.lo); return r; }"),
  ("sub", "static L __safecc_ll_sub(L a, L b) { L r; r.lo = a.lo - b.lo; r.hi = a.hi - b.hi - (a.lo < b.lo); return r; }"),
  ("mul", "static L __safecc_ll_mul(L a, L b) {\n\
     unsigned a0 = a.lo & 0xffffu, a1 = a.lo >> 16, b0 = b.lo & 0xffffu, b1 = b.lo >> 16;\n\
     unsigned p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;\n\
     unsigned mid = (p00 >> 16) + (p01 & 0xffffu) + (p10 & 0xffffu);\n\
     L r;\n\
     r.lo = (p00 & 0xffffu) | (mid << 16);\n\
     r.hi = p11 + (p01 >> 16) + (p10 >> 16) + (mid >> 16) + a.lo * b.hi + a.hi * b.lo;\n\
     return r; }"),
  ("band", "static L __safecc_ll_band(L a, L b) { L r; r.lo = a.lo & b.lo; r.hi = a.hi & b.hi; return r; }"),
  ("bor", "static L __safecc_ll_bor(L a, L b) { L r; r.lo = a.lo | b.lo; r.hi = a.hi | b.hi; return r; }"),
  ("bxor", "static L __safecc_ll_bxor(L a, L b) { L r; r.lo = a.lo ^ b.lo; r.hi = a.hi ^ b.hi; return r; }"),
  ("neg", "static L __safecc_ll_neg(L a) { L r; r.lo = 0u - a.lo; r.hi = ~a.hi + (a.lo == 0); return r; }"),
  ("bnot", "static L __safecc_ll_bnot(L a) { L r; r.lo = ~a.lo; r.hi = ~a.hi; return r; }"),
  ("shl", "static L __safecc_ll_shl(L a, unsigned n) { L r;\n\
     if (n == 0) return a;\n\
     if (n >= 32) { r.lo = 0; r.hi = a.lo << (n - 32); }\n\
     else { r.lo = a.lo << n; r.hi = (a.hi << n) | (a.lo >> (32 - n)); }\n\
     return r; }"),
  ("shr", "static L __safecc_ll_shr(L a, unsigned n) { L r;\n\
     if (n == 0) return a;\n\
     if (n >= 32) { r.lo = a.hi >> (n - 32); r.hi = 0; }\n\
     else { r.lo = (a.lo >> n) | (a.hi << (32 - n)); r.hi = a.hi >> n; }\n\
     return r; }"),
  ("sar", "static L __safecc_ll_sar(L a, unsigned n) { L r; unsigned s = a.hi >> 31 ? ~0u : 0u;\n\
     if (n == 0) return a;\n\
     if (n == 32) { r.lo = a.hi; r.hi = s; }\n\
     else if (n > 32) { r.lo = (a.hi >> (n - 32)) | (s << (64 - n)); r.hi = s; }\n\
     else { r.lo = (a.lo >> n) | (a.hi << (32 - n)); r.hi = (a.hi >> n) | (s << (32 - n)); }\n\
     return r; }"),
  ("eq", "static int __safecc_ll_eq(L a, L b) { return a.lo == b.lo && a.hi == b.hi; }"),
  ("ne", "static int __safecc_ll_ne(L a, L b) { return a.lo != b.lo || a.hi != b.hi; }"),
  ("ltu", "static int __safecc_ll_ltu(L a, L b) { return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo); }"),
  ("leu", "static int __safecc_ll_leu(L a, L b) { return !__safecc_ll_ltu(b, a); }"),
  ("gtu", "static int __safecc_ll_gtu(L a, L b) { return __safecc_ll_ltu(b, a); }"),
  ("geu", "static int __safecc_ll_geu(L a, L b) { return !__safecc_ll_ltu(a, b); }"),
  ("lts", "static int __safecc_ll_lts(L a, L b) { unsigned x = a.hi ^ 0x80000000u, y = b.hi ^ 0x80000000u;\n\
     return x < y || (x == y && a.lo < b.lo); }"),
  ("les", "static int __safecc_ll_les(L a, L b) { return !__safecc_ll_lts(b, a); }"),
  ("gts", "static int __safecc_ll_gts(L a, L b) { return __safecc_ll_lts(b, a); }"),
  ("ges", "static int __safecc_ll_ges(L a, L b) { return !__safecc_ll_lts(a, b); }"),
  -- quotient and remainder, one bit of the quotient at a time; one
  -- division of the machine when both operands fit a word. The callers
  -- assign the object the remainder goes to before the call, so that the
  -- functions are in the safe profile (`safecc.Safe.Check`), which passes
  -- the addresses of assigned objects only
  ("udm", "static L __safecc_ll_udm(L n, L d, L *rem) { L q, r; int i;\n\
     q.lo = 0; q.hi = 0; r.lo = 0; r.hi = 0;\n\
     if (n.hi == 0 && d.hi == 0 && d.lo != 0) { q.lo = n.lo / d.lo; r.lo = n.lo % d.lo; *rem = r; return q; }\n\
     for (i = n.hi ? 63 : 31; i >= 0; i--) {\n\
       unsigned bit = i >= 32 ? (n.hi >> (i - 32)) & 1u : (n.lo >> i) & 1u;\n\
       unsigned carry = r.hi >> 31;\n\
       r.hi = (r.hi << 1) | (r.lo >> 31);\n\
       r.lo = (r.lo << 1) | bit;\n\
       if (carry || !__safecc_ll_ltu(r, d)) {\n\
         r = __safecc_ll_sub(r, d);\n\
         if (i >= 32) q.hi |= 1u << (i - 32); else q.lo |= 1u << i;\n\
       }\n\
     }\n\
     *rem = r; return q; }"),
  ("divu", "static L __safecc_ll_divu(L a, L b) { L r; r.lo = 0; r.hi = 0;\n\
     return __safecc_ll_udm(a, b, &r); }"),
  ("remu", "static L __safecc_ll_remu(L a, L b) { L r; r.lo = 0; r.hi = 0;\n\
     __safecc_ll_udm(a, b, &r); return r; }"),
  ("divs", "static L __safecc_ll_divs(L a, L b) { L r; unsigned na = a.hi >> 31, nb = b.hi >> 31;\n\
     r.lo = 0; r.hi = 0;\n\
     if (na) a = __safecc_ll_neg(a);\n\
     if (nb) b = __safecc_ll_neg(b);\n\
     a = __safecc_ll_udm(a, b, &r);\n\
     return na != nb ? __safecc_ll_neg(a) : a; }"),
  ("rems", "static L __safecc_ll_rems(L a, L b) { L r; unsigned na = a.hi >> 31;\n\
     r.lo = 0; r.hi = 0;\n\
     if (na) a = __safecc_ll_neg(a);\n\
     if (b.hi >> 31) b = __safecc_ll_neg(b);\n\
     __safecc_ll_udm(a, b, &r);\n\
     return na ? __safecc_ll_neg(r) : r; }")]

/-- The functions with checks, in C, after `helpers`: `chk` has undefined
behaviour when its argument is zero (§6.5.5p5), and every other function
calls it with the condition under which the operation of the core
language is defined, then computes as the function without the check
does. `cnt` is the count of a shift given as a wide integer: 64, which
no shift allows, when it is not below `2^32`.

* `adds`, `subs` (§6.5p5): the result has the sign of the mathematical
  one, which is the case unless the operands of the sum have the same
  sign and the result the other, or those of the difference different
  signs and the result not that of the first.
* `muls` (§6.5p5): the product of the magnitudes, of which `mulw` gives
  the two words of a product of words, is at most `2^63 - 1`, or `2^63`
  when the signs differ.
* `negs` (§6.5p5): the operand is not `-2^63`.
* `divuc`, `remuc`, `divsc`, `remsc` (§6.5.5p5, §6.5.5p6): the divisor is
  not zero, and the operands are not `-2^63` and `-1`.
* `shlc`, `shrc`, `sarc` (§6.5.7p3): the count is below 64.
* `shls` (§6.5.7p4): also, the operand is not negative and has no bit
  that the shift would move into or past the sign bit. -/
def checks : List (String × String) := [
  ("chk", "static int __safecc_ll_chk(int ok) { return 1 / ok; }"),
  ("cnt", "static unsigned __safecc_ll_cnt(L n) { return n.hi ? 64u : n.lo; }"),
  ("mulw", "static L __safecc_ll_mulw(unsigned a, unsigned b) {\n\
     unsigned a0 = a & 0xffffu, a1 = a >> 16, b0 = b & 0xffffu, b1 = b >> 16;\n\
     unsigned p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;\n\
     unsigned mid = (p00 >> 16) + (p01 & 0xffffu) + (p10 & 0xffffu);\n\
     L r;\n\
     r.lo = (p00 & 0xffffu) | (mid << 16);\n\
     r.hi = p11 + (p01 >> 16) + (p10 >> 16) + (mid >> 16);\n\
     return r; }"),
  ("adds", "static L __safecc_ll_adds(L a, L b) { L r; r = __safecc_ll_add(a, b);\n\
     __safecc_ll_chk(!((~(a.hi ^ b.hi) & (a.hi ^ r.hi)) >> 31));\n\
     return r; }"),
  ("subs", "static L __safecc_ll_subs(L a, L b) { L r; r = __safecc_ll_sub(a, b);\n\
     __safecc_ll_chk(!(((a.hi ^ b.hi) & (a.hi ^ r.hi)) >> 31));\n\
     return r; }"),
  ("muls", "static L __safecc_ll_muls(L a, L b) {\n\
     unsigned na = a.hi >> 31, nb = b.hi >> 31; int ok; L x, y, c, p;\n\
     x = a; y = b;\n\
     if (na) x = __safecc_ll_neg(a);\n\
     if (nb) y = __safecc_ll_neg(b);\n\
     if (x.hi && y.hi) ok = 0;\n\
     else {\n\
       c = __safecc_ll_mulw(x.hi ? x.hi : y.hi, x.hi ? y.lo : x.lo);\n\
       p = __safecc_ll_mulw(x.lo, y.lo);\n\
       ok = c.hi == 0 && p.hi + c.lo >= p.hi;\n\
       p.hi = p.hi + c.lo;\n\
       if (na != nb) ok = ok && (p.hi < 0x80000000u || (p.hi == 0x80000000u && p.lo == 0));\n\
       else ok = ok && p.hi < 0x80000000u;\n\
     }\n\
     __safecc_ll_chk(ok);\n\
     return __safecc_ll_mul(a, b); }"),
  ("negs", "static L __safecc_ll_negs(L a) {\n\
     __safecc_ll_chk(!(a.hi == 0x80000000u && a.lo == 0));\n\
     return __safecc_ll_neg(a); }"),
  ("divuc", "static L __safecc_ll_divuc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     return __safecc_ll_divu(a, b); }"),
  ("remuc", "static L __safecc_ll_remuc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     return __safecc_ll_remu(a, b); }"),
  ("divsc", "static L __safecc_ll_divsc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     __safecc_ll_chk(!(a.hi == 0x80000000u && a.lo == 0 && (b.lo & b.hi) == ~0u));\n\
     return __safecc_ll_divs(a, b); }"),
  ("remsc", "static L __safecc_ll_remsc(L a, L b) {\n\
     __safecc_ll_chk((b.lo | b.hi) != 0);\n\
     __safecc_ll_chk(!(a.hi == 0x80000000u && a.lo == 0 && (b.lo & b.hi) == ~0u));\n\
     return __safecc_ll_rems(a, b); }"),
  ("shlc", "static L __safecc_ll_shlc(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     return __safecc_ll_shl(a, n); }"),
  ("shrc", "static L __safecc_ll_shrc(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     return __safecc_ll_shr(a, n); }"),
  ("sarc", "static L __safecc_ll_sarc(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     return __safecc_ll_sar(a, n); }"),
  ("shls", "static L __safecc_ll_shls(L a, unsigned n) {\n\
     __safecc_ll_chk(n < 64);\n\
     __safecc_ll_chk(!(a.hi >> 31));\n\
     if (n) __safecc_ll_chk(!__safecc_ll_nz(__safecc_ll_shr(a, 63 - n)));\n\
     return __safecc_ll_shl(a, n); }")]

/-- All the functions: one only calls those before it. -/
def allHelpers : List (String × String) := helpers ++ checks

/-- Whether the text `s` contains `sub`. -/
def mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The helpers a set of helpers needs: those named, and those their
texts call, in the order of `allHelpers`. -/
def closure (used : List String) : List (String × String) :=
  -- a function only calls earlier ones: one pass from the last to the first
  (allHelpers.foldr (fun (h : String × String) (acc : List String × List (String × String)) =>
    if acc.1.contains h.1 then
      (acc.1 ++ (allHelpers.filter fun g => mentions h.2 (tag ++ "_" ++ g.1 ++ "(") && g.1 != h.1).map
        (·.1), h :: acc.2)
    else acc) (used, [])).2

/-- The program of the functions `used` and the structure they work on,
for the target `t`; with `guard`, elaborated as the safe profile takes it
(`Elab.nullGuard`). -/
def runtime (t : Target) (used : List String) (guard : Bool := false) : Except String Program := do
  let src := "#define L struct __safecc_ll\nL { unsigned lo, hi; };\n" ++
    "\n".intercalate ((closure used).map (·.2)) ++ "\nint main(void) { return 0; }\n"
  let p ← (Id.run (elabFile t (fun _ => (none : Option String)) "<64-bit integers>" src guard)).mapError
    fun e => s!"the functions for 64-bit integers: {e}"
  -- the structure is aligned as the integer type is (`_Alignas` is not in
  -- the source language yet)
  return { p with
    composites := p.composites.map fun d =>
      if d.tag == tag then { d with align := t.dataModel.sizeOf .llong } else d,
    funs := p.funs.filter (·.name != "main") }

/-! ## The translation -/

/-- What the translation of a function collects: the helpers it calls and
the temporary objects it needs. -/
structure St where
  used : List String := []
  temps : List (Ident × CType) := []
  /-- Whether the operations are those with checks (`checks`). -/
  checked : Bool := false
  deriving Inhabited

abbrev M := StateT St (Except String)

section
variable (dm : DataModel)

/-- Whether integers of kind `k` do not fit a register of 32 bits. -/
def wide (k : IntKind) : Bool := dm.width k > 32

mutual
/-- A type, with the structure for every wide integer type in it. -/
def ty : CType → CType
  | .int k => if wide dm k then S else .int k
  | .pointer q t => .pointer q (ty t)
  | .array t n => .array (ty t) n
  | .function r ps v => .function (ty r) (tys ps) v
  | t => t
def tys : List CType → List CType
  | [] => []
  | t :: ts => ty t :: tys ts
end

/-- The integer kind of the value of an expression of integer type. -/
def kindOf : Expr → Option IntKind
  | .intConst k _ => some k
  | .load (.int k) _ => some k
  | .unop _ k _ | .binop _ k _ _ => some k
  | .lnot _ | .cmp .. | .ptrCmp .. | .logAnd .. | .logOr .. => some .int
  | .cast _ (.int k) _ => some k
  | .cond _ e1 _ => kindOf e1
  | .assign (.int k) _ _ => some k
  | .assignOp lk .. => some lk
  | .vload k _ | .vstore k _ _ => some k
  | .comma _ e2 => kindOf e2
  | .call (.function (.int k) _ _) _ _ => some k
  | _ => none

/-- Whether the value of an expression is a wide integer. -/
def wideE (e : Expr) : Bool :=
  match kindOf e with
  | some k => wide dm k
  | none => false

/-- A call of the helper `name`. -/
def callH (name : String) (ret : CType) (ps : List CType) (args : List Expr) : M Expr := do
  modify fun s => if s.used.contains name then s else { s with used := name :: s.used }
  return .call (.function ret ps false) (.funcAddr (tag ++ "_" ++ name)) args

/-- A temporary object of the function. -/
def temp (t : CType) : M Ident := do
  let s ← get
  let x := s!".wide.{s.temps.length}"
  set { s with temps := s.temps ++ [(x, t)] }
  return x

/-- Whether evaluating an expression changes nothing and gives the same
result, or fails the same way, whenever nothing has changed in between:
it is made of names, members (§6.5.2.3p3), elements (§6.5.2.1p2), objects
pointers point to, values of objects that are not volatile, constants and
integer arithmetic. Such an lvalue may be evaluated where its object is
read and again where it is assigned. -/
def simpleLv : Expr → Bool
  | .var _ => true
  | .intConst _ _ => true
  | .member e _ _ _ => simpleLv e
  | .deref e => simpleLv e
  | .load _ e => simpleLv e
  | .decay e => simpleLv e
  | .ptrAdd _ e g => simpleLv e && simpleLv g
  | .unop _ _ e => simpleLv e
  | .binop _ _ a b => simpleLv a && simpleLv b
  | .cast (.int _) (.int _) e => simpleLv e
  | _ => false

/-- An lvalue for `l`, for which `simpleLv` holds, that designates the
object that `l` designates now, also after something is stored: the values
that `l` loads are kept in temporaries, by the assignments that are
returned to be evaluated first. `none` if `l` loads a pointer. -/
def holdLv : Expr → Option (M (List Expr × Expr))
  | .member e k t f => (holdLv e).map fun a => do let (as, e) ← a; return (as, .member e k t f)
  | .deref e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .deref e)
  | .decay e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .decay e)
  | .unop op k e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .unop op k e)
  | .cast s t e => (holdLv e).map fun a => do let (as, e) ← a; return (as, .cast s t e)
  | .ptrAdd t e g => (holdLv e).bind fun a => (holdLv g).map fun b => do
    let (as, e) ← a
    let (bs, g) ← b
    return (as ++ bs, .ptrAdd t e g)
  | .binop op k e g => (holdLv e).bind fun a => (holdLv g).map fun b => do
    let (as, e) ← a
    let (bs, g) ← b
    return (as ++ bs, .binop op k e g)
  | .load (.int k) e => some do
    let t ← temp (.int k)
    return ([.assign (.int k) (.var t) (.load (.int k) e)], .load (.int k) (.var t))
  | .load .. => none
  | e => some (pure ([], e))

/-- The low word of a translated wide integer. -/
def lo (e : Expr) : M Expr := callH "lo" U [S] [e]

/-- A wide constant (§6.4.4.1). -/
def const (v : Int) : M Expr :=
  let n := (v % 2 ^ 64).toNat
  callH "mk" S [U, U] [.intConst .uint (n % 2 ^ 32 : Nat), .intConst .uint (n / 2 ^ 32 : Nat)]

/-- The translation `e'` of the scalar `e`, where a scalar is tested
against zero (§6.5.3.3p5, §6.5.13–§6.5.15, §6.8.4.1, §6.8.5). -/
def scalar (e e' : Expr) : M Expr :=
  if wideE dm e then callH "nz" I [S] [e'] else pure e'

/-- The translation `e'` of the integer `e`, as an integer that fits a
register: the count of a shift (§6.5.7) or the integer added to a pointer
(§6.5.6p8). For the values for which the operation is defined, this is
the same value. -/
def narrow (e e' : Expr) : M Expr := do
  if wideE dm e then return .cast U I (← lo e') else return e'

/-- The conversion from `src` to `dst` of the translated value `e'`
(§6.3.1.2, §6.3.1.3, §6.3.2.3p5–p6). -/
def cast (src dst : CType) (e' : Expr) : M Expr := do
  match src, dst with
  | _, .void => return .cast (ty dm src) .void e'
  | .int ks, .int kd =>
    if wide dm ks then
      if wide dm kd then return e'
      else if kd == .bool then return .cast I (.int .bool) (← callH "nz" I [S] [e'])
      else if kd == .uint then lo e'
      else return .cast U (.int kd) (← lo e')
    else if wide dm kd then
      if dm.isSigned ks then
        callH "sext" S [I] [if ks == .int then e' else .cast (.int ks) I e']
      else callH "zext" S [U] [if ks == .uint then e' else .cast (.int ks) U e']
    else return .cast src dst e'
  | .int ks, .pointer .. =>
    if wide dm ks then return .cast U (ty dm dst) (← lo e')
    else return .cast src (ty dm dst) e'
  | .pointer .., .int kd =>
    if wide dm kd then callH "zext" S [U] [.cast (ty dm src) U e']
    else return .cast (ty dm src) dst e'
  | _, _ => return .cast (ty dm src) (ty dm dst) e'

/-- The translation `e'` of the count `e` of a shift whose left operand
fits a register (§6.5.7p3): as `narrow`; with checks, a wide count that
is negative or not below the width stays one for which the shift is
undefined (`cnt`, and the conversion of a value from `2^31` on to `int`,
which is negative, §6.3.1.3p3). -/
def narrowCount (e e' : Expr) : M Expr := do
  if wideE dm e && (← get).checked then return .cast U I (← callH "cnt" U [S] [e'])
  else narrow dm e e'

/-- The count of a shift whose left operand is wide: an `unsigned`. With
checks, a count that is negative or not below 64 stays one (`cnt`; the
conversion of a negative value to `unsigned`, §6.3.1.3p2). -/
def count (e e' : Expr) : M Expr := do
  if wideE dm e then
    if (← get).checked then callH "cnt" U [S] [e'] else lo e'
  else match kindOf e with
    | some .uint => return e'
    | some k => return .cast (.int k) U e'
    | none => return e'

/-- A binary operator at the wide kind `k`, on translated operands; `e2`
is the right operand before translation. With checks, the operators that
are undefined on some operands are the functions of `checks`. -/
def binop (op : DataModel.ArithOp) (k : IntKind) (a b : Expr) (e2 : Expr) : M Expr := do
  let sg := dm.isSigned k
  let c := (← get).checked
  match op with
  | .shl => callH (if c then (if sg then "shls" else "shlc") else "shl") S [S, U] [a, ← count dm e2 b]
  | .shr =>
    callH (if sg then (if c then "sarc" else "sar") else (if c then "shrc" else "shr")) S [S, U]
      [a, ← count dm e2 b]
  | .add => callH (if c && sg then "adds" else "add") S [S, S] [a, b]
  | .sub => callH (if c && sg then "subs" else "sub") S [S, S] [a, b]
  | .mul => callH (if c && sg then "muls" else "mul") S [S, S] [a, b]
  | .div =>
    callH (if sg then (if c then "divsc" else "divs") else (if c then "divuc" else "divu")) S [S, S]
      [a, b]
  | .rem =>
    callH (if sg then (if c then "remsc" else "rems") else (if c then "remuc" else "remu")) S [S, S]
      [a, b]
  | .band => callH "band" S [S, S] [a, b]
  | .bor => callH "bor" S [S, S] [a, b]
  | .bxor => callH "bxor" S [S, S] [a, b]

/-- A binary operator at any kind, on translated operands. -/
def arith (op : DataModel.ArithOp) (k : IntKind) (a b : Expr) (e2 : Expr) : M Expr := do
  if wide dm k then binop dm op k a b e2
  else if op.isShift then return .binop op k a (← narrowCount dm e2 b)
  else return .binop op k a b

/-- A comparison at the wide kind `k`, on translated operands. -/
def cmp (op : DataModel.CmpOp) (k : IntKind) (a b : Expr) : M Expr :=
  let sg := dm.isSigned k
  let name := match op with
    | .eq => "eq"
    | .ne => "ne"
    | .lt => if sg then "lts" else "ltu"
    | .le => if sg then "les" else "leu"
    | .gt => if sg then "gts" else "gtu"
    | .ge => if sg then "ges" else "geu"
  callH name I [S, S] [a, b]

mutual
/-- The translation of an expression. -/
def expr : Expr → M Expr
  | .intConst k v => if wide dm k then const v else pure (.intConst k v)
  | .nullPtr t => pure (.nullPtr (ty dm t))
  | .var x => pure (.var x)
  | .deref e => do return .deref (← expr e)
  | .member e k t f => do return .member (← expr e) k t f
  | .load t e => do return .load (ty dm t) (← expr e)
  | .addrOf e => do return .addrOf (← expr e)
  | .decay e => do return .decay (← expr e)
  | .funcAddr f => pure (.funcAddr f)
  | .unop op k e => do
    let e' ← expr e
    if wide dm k then
      let neg := if (← get).checked && dm.isSigned k then "negs" else "neg"
      callH (match op with | .neg => neg | .bnot => "bnot") S [S] [e']
    else return .unop op k e'
  | .lnot e => do return .lnot (← scalar dm e (← expr e))
  | .binop op k e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    arith dm op k a b e2
  | .cmp op k e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    if wide dm k then cmp dm op k a b else return .cmp op k a b
  | .ptrCmp op e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    return .ptrCmp op a b
  | .ptrAdd elem p n => do
    let p' ← expr p
    let n' ← expr n
    return .ptrAdd (ty dm elem) p' (← narrow dm n n')
  | .ptrDiff elem p q => do
    let p' ← expr p
    let q' ← expr q
    return .ptrDiff (ty dm elem) p' q'
  | .cast src dst e => do cast dm src dst (← expr e)
  | .logAnd e1 e2 => do
    let a ← scalar dm e1 (← expr e1)
    let b ← scalar dm e2 (← expr e2)
    return .logAnd a b
  | .logOr e1 e2 => do
    let a ← scalar dm e1 (← expr e1)
    let b ← scalar dm e2 (← expr e2)
    return .logOr a b
  | .cond c e1 e2 => do
    let c' ← scalar dm c (← expr c)
    let a ← expr e1
    let b ← expr e2
    return .cond c' a b
  | .assign t l r => do
    let l' ← expr l
    let r' ← expr r
    return .assign (ty dm t) l' r'
  | .assignOp lk op ck post l r => do
    let l' ← expr l
    let r' ← expr r
    if !wide dm lk && !wide dm ck then
      return .assignOp lk op ck post l' (← if op.isShift then narrowCount dm r r' else pure r')
    -- §6.5.16.2p3: the address once, then the right operand, the old
    -- value, the operation at `ck` and the store, as the core semantics
    -- orders them. A right operand that may change something is kept in a
    -- temporary, so that the object is read after it
    let T := ty dm (.int lk)
    let quiet := simpleLv r
    let (keep, rv) ← (if quiet then pure ([], r') else do
      let Tr := ty dm (.int ((kindOf r).getD ck))
      let t ← temp Tr
      pure ([.assign Tr (.var t) r'], .load Tr (.var t)) : M (List Expr × Expr))
    -- an lvalue whose evaluation changes nothing needs no pointer to its
    -- object: it is evaluated twice, with the values it loads kept if the
    -- right operand may change them
    let held : Option (M (List Expr × Expr)) :=
      if !simpleLv l' then none else if quiet then some (pure ([], l')) else holdLv l'
    let (addr, obj) ← held.getD do
      let pt : CType := .pointer {} T
      let p ← temp pt
      return ([.assign pt (.var p) (.addrOf l')], .deref (.load pt (.var p)))
    let new (old : Expr) : M Expr := do
      let a ← cast dm (.int lk) (.int ck) old
      cast dm (.int ck) (.int lk) (← arith dm op ck a rv r)
    let body ← (if post then do
      let o ← temp T
      let n ← new (.load T (.var o))
      pure (.comma (.assign T (.var o) (.load T obj)) (.comma (.assign T obj n) (.load T (.var o))))
    else do pure (.assign T obj (← new (.load T obj))) : M Expr)
    return (addr ++ keep).foldr .comma body
  | .ptrAssignAdd elem post l n => do
    let l' ← expr l
    let n' ← expr n
    return .ptrAssignAdd (ty dm elem) post l' (← narrow dm n n')
  | .vload k e => do
    let e' ← expr e
    if !wide dm k then return .vload k e'
    -- §6.7.3p7, implementation-defined: an access to a volatile object of
    -- 64 bits is an access to each of its words, the low one first
    let pt : CType := .pointer {} S
    let p ← temp pt
    let word (m : String) : Expr := .vload .uint (.member (.deref (.load pt (.var p))) .struct tag m)
    return .comma (.assign pt (.var p) (.addrOf e')) (← callH "mk" S [U, U] [word "lo", word "hi"])
  | .vstore k l r => do
    let l' ← expr l
    let r' ← expr r
    if !wide dm k then return .vstore k l' r'
    let pt : CType := .pointer {} S
    let p ← temp pt
    let v ← temp S
    let word (m : String) : Expr :=
      .vstore .uint (.member (.deref (.load pt (.var p))) .struct tag m)
        (.load U (.member (.var v) .struct tag m))
    return .comma (.assign pt (.var p) (.addrOf l')) (.comma (.assign S (.var v) r')
      (.comma (word "lo") (.comma (word "hi") (.load S (.var v)))))
  | .comma e1 e2 => do
    let a ← expr e1
    let b ← expr e2
    return .comma a b
  | .call fty f args => do
    let f' ← expr f
    let as ← exprs args
    return .call (ty dm fty) f' as
/-- The translations of the arguments of a call. -/
def exprs : List Expr → M (List Expr)
  | [] => pure []
  | e :: es => do
    let e' ← expr e
    return e' :: (← exprs es)
end

/-- The body of a `switch` on a wide integer, with the number of each
`case` label in place of its constant. The `case` labels of a `switch`
inside belong to that one (§6.8.4.2p3). -/
def relabel (cs : List Int) : Stmt → Stmt
  | .labeled (.caseOf c) s => .labeled (.caseOf (cs.idxOf c + 1 : Nat)) (relabel cs s)
  | .labeled l s => .labeled l (relabel cs s)
  | .seq a b => .seq (relabel cs a) (relabel cs b)
  | .ite c a b => .ite c (relabel cs a) (relabel cs b)
  | .while c b => .while c (relabel cs b)
  | .doWhile b c => .doWhile (relabel cs b) c
  | .for c s b => .for c s (relabel cs b)
  | .block ds b => .block ds (relabel cs b)
  | s => s

/-- The translation of a controlling expression. -/
def test (c : Expr) : M Expr := do scalar dm c (← expr dm c)

/-- The translation of a statement. -/
def stmt : Stmt → M Stmt
  | .skip => pure .skip
  | .expr e => do return .expr (← expr dm e)
  | .seq a b => do
    let a' ← stmt a
    let b' ← stmt b
    return .seq a' b'
  | .ite c a b => do
    let c' ← test dm c
    let a' ← stmt a
    let b' ← stmt b
    return .ite c' a' b'
  | .while c b => do
    let c' ← test dm c
    return .while c' (← stmt b)
  | .doWhile b c => do
    let b' ← stmt b
    return .doWhile b' (← test dm c)
  | .for c s b => do
    let c' ← match c with
      | some c => some <$> test dm c
      | none => pure none
    let s' ← match s with
      | some s => some <$> expr dm s
      | none => pure none
    return .for c' s' (← stmt b)
  | .break => pure .break
  | .continue => pure .continue
  | .return e => do
    match e with
    | some e => return .return (some (← expr dm e))
    | none => return .return none
  | .block ds b => do return .block (ds.map fun d => (d.1, ty dm d.2)) (← stmt b)
  | .labeled l s => do return .labeled l (← stmt s)
  | .switch k e b => do
    let e' ← expr dm e
    let b' ← stmt b
    if !wide dm k then return .switch k e' b'
    -- §6.8.4.2: the value once, then the number of the label whose
    -- constant it equals, or 0, which is no label
    let cs := b.caseLabels
    let t ← temp S
    let mut sel : Expr := .intConst .int 0
    for (c, i) in (cs.zip (List.range cs.length)).reverse do
      let eq ← callH "eq" I [S, S] [.load S (.var t), ← const c]
      sel := .cond eq (.intConst .int (i + 1 : Nat)) sel
    return .switch .int (.comma (.assign S (.var t) e') sel) (relabel cs b')
  | .goto l => pure (.goto l)
  | .uninit x t => pure (.uninit x (ty dm t))

/-- The translation of a function definition: its temporaries are objects
of its outermost block. -/
def fn (f : FunDef) : M FunDef := do
  modify fun s => { s with temps := [] }
  let body ← stmt dm f.body
  let temps := (← get).temps
  let body := match body with
    | .block ds b => .block (ds ++ temps) b
    | b => if temps.isEmpty then b else .block temps b
  return { f with ret := ty dm f.ret, params := f.params.map fun p => (p.1, ty dm p.2), body }

/-- An item of an initializer: a wide integer is its two words, the low
one first. -/
def item : InitItem → List InitItem
  | .int off k v =>
    if wide dm k then
      let n := (v % 2 ^ 64).toNat
      [.int off .uint (n % 2 ^ 32 : Nat), .int (off + 4) .uint (n / 2 ^ 32 : Nat)]
    else [.int off k v]
  | i => [i]

end

/-- Whether a name is one of those this pass adds. -/
def reserved (x : String) : Bool := x.startsWith tag

mutual
/-- Whether an integer type wider than 32 bits does not occur in a type. -/
def narrowTy (dm : DataModel) : CType → Bool
  | .int k => !wide dm k
  | .pointer _ t | .array t _ => narrowTy dm t
  | .function r ps _ => narrowTy dm r && narrowTys dm ps
  | _ => true
def narrowTys (dm : DataModel) : List CType → Bool
  | [] => true
  | t :: ts => narrowTy dm t && narrowTys dm ts
end

mutual
/-- Whether an expression has no integer wider than 32 bits: no such type
and no operator on one. -/
def narrowExpr (dm : DataModel) : Expr → Bool
  | .intConst k _ => !wide dm k
  | .nullPtr t => narrowTy dm t
  | .var _ | .funcAddr _ => true
  | .deref e | .member e _ _ _ | .addrOf e | .decay e | .lnot e => narrowExpr dm e
  | .load t e => narrowTy dm t && narrowExpr dm e
  | .unop _ k e | .vload k e => !wide dm k && narrowExpr dm e
  | .binop _ k a b | .cmp _ k a b | .vstore k a b => !wide dm k && narrowExpr dm a && narrowExpr dm b
  | .ptrCmp _ a b | .logAnd a b | .logOr a b | .comma a b => narrowExpr dm a && narrowExpr dm b
  | .ptrAdd t a b | .ptrDiff t a b | .assign t a b | .ptrAssignAdd t _ a b =>
    narrowTy dm t && narrowExpr dm a && narrowExpr dm b
  | .cast s d e => narrowTy dm s && narrowTy dm d && narrowExpr dm e
  | .cond c a b => narrowExpr dm c && narrowExpr dm a && narrowExpr dm b
  | .assignOp lk _ ck _ a b => !wide dm lk && !wide dm ck && narrowExpr dm a && narrowExpr dm b
  | .call t f args => narrowTy dm t && narrowExpr dm f && narrowExprs dm args
def narrowExprs (dm : DataModel) : List Expr → Bool
  | [] => true
  | e :: es => narrowExpr dm e && narrowExprs dm es
end

/-- Whether a statement has no integer wider than 32 bits. -/
def narrowStmt (dm : DataModel) : Stmt → Bool
  | .skip | .break | .continue | .goto _ => true
  | .expr e => narrowExpr dm e
  | .return e => e.all (narrowExpr dm)
  | .seq a b => narrowStmt dm a && narrowStmt dm b
  | .ite c a b => narrowExpr dm c && narrowStmt dm a && narrowStmt dm b
  | .while c b | .doWhile b c => narrowExpr dm c && narrowStmt dm b
  | .for c s b => c.all (narrowExpr dm) && s.all (narrowExpr dm) && narrowStmt dm b
  | .block ds b => ds.all (fun d => narrowTy dm d.2) && narrowStmt dm b
  | .labeled _ s => narrowStmt dm s
  | .switch k e b => !wide dm k && narrowExpr dm e && narrowStmt dm b
  | .uninit _ t => narrowTy dm t

/-- Whether the functions of a program have no integer wider than 32 bits,
and no initializer has one: `lower` leaves such a program as it is. An
object with static storage duration, or a member, may have such a type:
no function reads or writes it as an integer (the elaborator's own
object, `Elab.scratchName`, is one in every program), and the compiler
needs only its size. -/
def narrowProg (dm : DataModel) (p : Program) : Bool :=
  p.globals.all (fun g => g.init.all fun
    | .int _ k _ => !wide dm k
    | .addr .. => true) &&
  p.funs.all fun f => narrowTy dm f.ret && f.params.all (fun d => narrowTy dm d.2) && narrowStmt dm f.body

/-- The program without integers wider than a register, for the target
`t` with registers of 32 bits. With `checked`, an arithmetic operator on
wide integers that the standard leaves undefined on its operands has
undefined behaviour of a kind the checked semantics ends the program for
(`checks`). -/
def lower (t : Target) (prog : Program) (checked : Bool := false) : Except String Program := do
  let dm := t.dataModel
  if prog.funs.any (reserved ·.name) || prog.globals.any (reserved ·.name) ||
      prog.composites.any (reserved ·.tag) then
    throw s!"an identifier that starts with {tag} is reserved for 64-bit integers on this target"
  if narrowProg dm prog then return prog
  let (funs, st) ← (prog.funs.mapM (fn dm)).run { checked }
  let rt ← runtime t st.used checked
  return { prog with
    composites := rt.composites ++ prog.composites.map fun d =>
      { d with members := d.members.map fun m => { m with ty := ty dm m.ty } },
    globals := prog.globals.map fun g =>
      { g with ty := ty dm g.ty, init := g.init.flatMap (item dm) },
    funs := rt.funs ++ funs }

end safecc.Front.Wide

namespace safecc.Front

/-- The core program as the compiler takes it for the target `t`: on a
target with registers of 32 bits, without wider integers (`Wide.lower`).
`checked` is for the compiler with run-time checks
(`safecc.Compiler.compileChecked`). -/
def forTarget (t : Target) (prog : safecc.C.Program) (checked : Bool := false) :
    Except String safecc.C.Program :=
  if t.xlen < 64 then Wide.lower t prog checked else .ok prog

/-- **What the compiler takes is the core program** on a target with
registers of 64 bits, and on one with registers of 32 bits for a program
without wider integers (`Wide.narrowProg`). -/
theorem forTarget_eq {t : Target} {p p' : safecc.C.Program} {checked : Bool}
    (hw : t.xlen < 64 → Wide.narrowProg t.dataModel p = true) (h : forTarget t p checked = .ok p') :
    p' = p := by
  unfold forTarget at h
  split at h
  · rename_i hx
    unfold Wide.lower at h
    simp only [hw hx, ite_true, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

end safecc.Front
