-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Ieee
import safecc.C.Syntax

/-!
# Floating-point arithmetic in the front end

The core language has no floating values. The elaborator keeps a value of
type `float` or `double` as the integer of its IEC 60559 encoding
(§F.2), in an `unsigned int` or an `unsigned long long`, and a value of
type `long double` as the two halves of its encoding, in a structure of
two `unsigned long long` (`ldDef`). It elaborates every floating
operation into a call of a function on such values:

* the arithmetic operators `+ - * /` (§6.5.5, §6.5.6) and the comparisons
  (§6.5.8, §6.5.9);
* the conversions between the floating types (§6.3.1.5) and from and to
  the integer types (§6.3.1.4), and the test against zero (§6.3.1.2).

The functions are written in C on integers (`helpers`). What is added to
the program that uses them is their elaboration, which is kept as terms of
the core language (`safecc.Front.Fp.Helpers`, written by
`scripts/fp-helpers.lean`; `safecc_tests/FpHelpers.lean` checks that the
terms are those of this text), so that the proofs about them
(`safecc.Front.Fp.Correct`) are about what a program contains. Their
definition is `safecc.C.Ieee`: `eval` gives
the value of a call on constant arguments by that model, for constant
expressions (§6.6) and so that constant operands cost nothing at run
time. The model and the functions were each compared with the
arithmetic of a machine on the same test vectors
(`docs/planning/05-frontend.md`, stage 8).

Every operation is evaluated in the format of its type
(`FLT_EVAL_METHOD` is 0, §5.2.4.2.2p9), to the nearest value, ties to
even.
-/

namespace safecc.Front.Elab.Fp

open safecc.C

/-- The prefix of the names of the functions: identifiers that are
reserved for the implementation (§7.1.3). -/
def pre : String := "__safecc_fp_"

/-- The format of a floating type (§F.2; `long double` as the RISC-V ELF
psABI has it). -/
def format : FloatKind → Ieee.Format
  | .float => Ieee.binary32
  | .double => Ieee.binary64
  | .longDouble => Ieee.binary128

/-- The integer kind that holds the encoding of a value of the type, if
one does. -/
def repr : FloatKind → Option IntKind
  | .float => some .uint
  | .double => some .ullong
  | .longDouble => none

/-- The tag of the structure that holds a `long double` in the core
program. No program can write it. -/
def ldTag : String := ".ld"

/-- The structure that holds a `long double`: the low and the high half
of its encoding, aligned as the type is (16 bytes, RISC-V ELF psABI). -/
def ldDef : CompositeDef :=
  { kind := .struct, tag := ldTag,
    members := [{ name := "lo", ty := .int .ullong }, { name := "hi", ty := .int .ullong }],
    align := 16 }

/-- The type with every floating type replaced by the type that holds
its encoding: what the core program has. -/
def coreTy : CType → CType
  | .float .float => .int .uint
  | .float .double => .int .ullong
  | .float .longDouble => .composite .struct ldTag
  | .pointer q t => .pointer q (coreTy t)
  | .array t n => .array (coreTy t) n
  | .function r ps v => .function (coreTy r) (coreTys ps) v
  | t => t
where
  coreTys : List CType → List CType
    | [] => []
    | t :: ts => coreTy t :: coreTys ts

/-- A type with `tag` of every tag in it. -/
def tagTy (tag : String → String) : CType → CType
  | .pointer q t => .pointer q (tagTy tag t)
  | .array t n => .array (tagTy tag t) n
  | .function r ps v => .function (tagTy tag r) (tagTys ps) v
  | .composite k t => .composite k (tag t)
  | t => t
where
  tagTys : List CType → List CType
    | [] => []
    | t :: ts => tagTy tag t :: tagTys ts

mutual
/-- An expression with `ty` of every type in it and `tag` of the tag of
every member access. -/
def mapExpr (ty : CType → CType) (tag : String → String) : Expr → Expr
  | .nullPtr t => .nullPtr (ty t)
  | .deref e => .deref (mapExpr ty tag e)
  | .member e k t f => .member (mapExpr ty tag e) k (tag t) f
  | .load t e => .load (ty t) (mapExpr ty tag e)
  | .addrOf e => .addrOf (mapExpr ty tag e)
  | .decay e => .decay (mapExpr ty tag e)
  | .unop op k e => .unop op k (mapExpr ty tag e)
  | .lnot e => .lnot (mapExpr ty tag e)
  | .binop op k a b => .binop op k (mapExpr ty tag a) (mapExpr ty tag b)
  | .cmp op k a b => .cmp op k (mapExpr ty tag a) (mapExpr ty tag b)
  | .ptrCmp op a b => .ptrCmp op (mapExpr ty tag a) (mapExpr ty tag b)
  | .ptrAdd elem p n => .ptrAdd (ty elem) (mapExpr ty tag p) (mapExpr ty tag n)
  | .ptrDiff elem p q => .ptrDiff (ty elem) (mapExpr ty tag p) (mapExpr ty tag q)
  | .cast src dst e => .cast (ty src) (ty dst) (mapExpr ty tag e)
  | .logAnd a b => .logAnd (mapExpr ty tag a) (mapExpr ty tag b)
  | .logOr a b => .logOr (mapExpr ty tag a) (mapExpr ty tag b)
  | .cond c a b => .cond (mapExpr ty tag c) (mapExpr ty tag a) (mapExpr ty tag b)
  | .assign t l r => .assign (ty t) (mapExpr ty tag l) (mapExpr ty tag r)
  | .assignOp lk op ck post l r => .assignOp lk op ck post (mapExpr ty tag l) (mapExpr ty tag r)
  | .ptrAssignAdd elem post l n => .ptrAssignAdd (ty elem) post (mapExpr ty tag l) (mapExpr ty tag n)
  | .vload t e => .vload (ty t) (mapExpr ty tag e)
  | .vstore t l r => .vstore (ty t) (mapExpr ty tag l) (mapExpr ty tag r)
  | .comma a b => .comma (mapExpr ty tag a) (mapExpr ty tag b)
  | .call fty f args => .call (ty fty) (mapExpr ty tag f) (mapExprs ty tag args)
  | e => e
def mapExprs (ty : CType → CType) (tag : String → String) : List Expr → List Expr
  | [] => []
  | e :: es => mapExpr ty tag e :: mapExprs ty tag es
end

/-- A statement with `ty` of every type in it and `tag` of the tag of
every member access. -/
def mapStmt (ty : CType → CType) (tag : String → String) : Stmt → Stmt
  | .expr e => .expr (mapExpr ty tag e)
  | .seq a b => .seq (mapStmt ty tag a) (mapStmt ty tag b)
  | .ite c a b => .ite (mapExpr ty tag c) (mapStmt ty tag a) (mapStmt ty tag b)
  | .while c b => .while (mapExpr ty tag c) (mapStmt ty tag b)
  | .doWhile b c => .doWhile (mapStmt ty tag b) (mapExpr ty tag c)
  | .for c s b => .for (c.map (mapExpr ty tag)) (s.map (mapExpr ty tag)) (mapStmt ty tag b)
  | .return e => .return (e.map (mapExpr ty tag))
  | .block ds b => .block (ds.map fun d => (d.1, ty d.2)) (mapStmt ty tag b)
  | .labeled l s => .labeled l (mapStmt ty tag s)
  | .switch k e b => .switch k (mapExpr ty tag e) (mapStmt ty tag b)
  | .uninit x t => .uninit x (ty t)
  | s => s

/-- A program with `ty` of every type in it and `tag` of every tag of a
definition and of a member access. -/
def mapProgram (ty : CType → CType) (tag : String → String) (p : Program) : Program :=
  { p with
    composites := p.composites.map fun d =>
      { d with tag := tag d.tag, members := d.members.map fun m => { m with ty := ty m.ty } },
    globals := p.globals.map fun g => { g with ty := ty g.ty },
    funs := p.funs.map fun f =>
      { f with ret := ty f.ret, params := f.params.map fun q => (q.1, ty q.2),
               body := mapStmt ty tag f.body } }

/-- A program with `coreTy` of every type in it: no floating type is
left. -/
def coreProgram (p : Program) : Program := mapProgram coreTy id p

/-- The tag that the text of the functions has for the structure that holds a `long
double` (`ldTag`). -/
def qTag : String := "__safecc_ld"

/-- The core program of the text of the functions: with `ldTag` for `qTag`. -/
def helperProgram (p : Program) : Program :=
  let tag (s : String) : String := if s = qTag then ldTag else s
  mapProgram (tagTy tag) tag (coreProgram p)

/-- The functions, in C, on the encodings as integers: the short name of
each and its text. A function may call those before it. `U` is
`unsigned long long` and `Q` is the structure that holds a `long double` in the
core program (`ldDef`), whose tag C cannot write (`helperProgram`). The first ones work for
any format of at most 64 bits, given the bits of its fraction and of its
exponent. Those for `long double` keep a significand in two words, the
high one first.

They are in the safe profile (`safecc.Safe.check`), so a pointer is checked
not to be null, as `Elab.nullGuard` does. `f2ic`, `f2uc`, `d2ic`, `d2uc`, `q2ic` and `q2uc`
convert to an integer type as `f2i`, `f2u`, `d2i`, `d2u`, `q2i` and `q2u` do, but apply an operator
where it is undefined, a division by zero (§6.5.5p5), if the type does not
have the value, where the conversion is undefined (§6.3.1.4p1): `pos` and
`neg` are the limits of the type (`limPos`, `limNeg`); for `long double` `ph` is the high
half of the first, whose low half is zero, and `nh` and `nl` are the halves of the second. -/
def helpers : List (String × String) := [
  ("unpack", "static int __safecc_fp_unpack(U b, int mb, int eb, unsigned *neg, U *m, int *e) {\n\
       int emask = (1 << eb) - 1, bias = emask >> 1;\n\
       int ex = (int)(b >> mb) & emask;\n\
       U fr = b & ((1ULL << mb) - 1);\n\
       *(1 / (neg != 0), neg) = (unsigned)(b >> (mb + eb)) & 1u;\n\
       if (ex == 0 || ex == emask) { *(1 / (m != 0), m) = fr; *(1 / (e != 0), e) = 1 - bias - mb; }\n\
       else { *(1 / (m != 0), m) = fr | (1ULL << mb); *(1 / (e != 0), e) = ex - bias - mb; }\n\
       if (ex == emask) return fr ? 2 : 1;\n\
       return 0;\n\
     }"),
  ("len", "static int __safecc_fp_len(U m) {\n\
       int n = 0;\n\
       if (m >> 32) { n += 32; m >>= 32; }\n\
       if (m >> 16) { n += 16; m >>= 16; }\n\
       if (m >> 8) { n += 8; m >>= 8; }\n\
       if (m >> 4) { n += 4; m >>= 4; }\n\
       if (m >> 2) { n += 2; m >>= 2; }\n\
       if (m >> 1) { n += 1; m >>= 1; }\n\
       return n + (int)m;\n\
     }"),
  ("round", "static U __safecc_fp_round(unsigned neg, U m, int e, int mb, int eb) {\n\
       int emask = (1 << eb) - 1, bias = emask >> 1, emin = 1 - bias;\n\
       int lead, top, q, d;\n\
       U mant, r, h, sign = (U)neg << (mb + eb), inf = (U)emask << mb;\n\
       if (m == 0) return sign;\n\
       lead = e + __safecc_fp_len(m) - 1;\n\
       top = lead > emin ? lead : emin;\n\
       q = top - mb;\n\
       if (e >= q) mant = m << (e - q);\n\
       else {\n\
         d = q - e;\n\
         if (d > 64) mant = 0;\n\
         else if (d == 64) mant = m > (1ULL << 63);\n\
         else {\n\
           mant = m >> d; r = m & ((1ULL << d) - 1); h = 1ULL << (d - 1);\n\
           if (r > h || (r == h && (mant & 1))) mant++;\n\
         }\n\
       }\n\
       if (top + bias - 1 >= emask) return sign | inf;\n\
       mant += (U)(top + bias - 1) << mb;\n\
       return mant >= inf ? sign | inf : sign | mant;\n\
     }"),
  ("add", "static U __safecc_fp_add(U a, U b, int mb, int eb) {\n\
       unsigned s, t, w; U m, n, x; int e, k, d;\n\
       U inf = (U)((1 << eb) - 1) << mb, nan = inf | (1ULL << (mb - 1));\n\
       int ca = __safecc_fp_unpack(a, mb, eb, &s, &m, &e), cb = __safecc_fp_unpack(b, mb, eb, &t, &n, &k);\n\
       if (ca == 2 || cb == 2) return nan;\n\
       if (ca == 1) return cb == 1 && s != t ? nan : a;\n\
       if (cb == 1) return b;\n\
       if (e < k) { x = m; m = n; n = x; d = e; e = k; k = d; w = s; s = t; t = w; }\n\
       m <<= 3; n <<= 3; e -= 3;\n\
       d = e + 3 - k;\n\
       if (d >= 64) n = n != 0;\n\
       else if (d > 0) n = (n >> d) | ((n & ((1ULL << d) - 1)) != 0);\n\
       if (s == t) return __safecc_fp_round(s, m + n, e, mb, eb);\n\
       if (m > n) return __safecc_fp_round(s, m - n, e, mb, eb);\n\
       if (m < n) return __safecc_fp_round(t, n - m, e, mb, eb);\n\
       return 0;\n\
     }"),
  ("mul", "static U __safecc_fp_mul(U a, U b, int mb, int eb) {\n\
       unsigned s, t; U m, n, hi, lo, p0, p1, p2, p3, mid; int e, k, l;\n\
       U inf = (U)((1 << eb) - 1) << mb, nan = inf | (1ULL << (mb - 1)), sign;\n\
       int ca = __safecc_fp_unpack(a, mb, eb, &s, &m, &e), cb = __safecc_fp_unpack(b, mb, eb, &t, &n, &k);\n\
       sign = (U)(s ^ t) << (mb + eb);\n\
       if (ca == 2 || cb == 2) return nan;\n\
       if (ca == 1 || cb == 1) return (ca == 0 && m == 0) || (cb == 0 && n == 0) ? nan : sign | inf;\n\
       p0 = (m & 0xffffffffULL) * (n & 0xffffffffULL);\n\
       p1 = (m & 0xffffffffULL) * (n >> 32);\n\
       p2 = (m >> 32) * (n & 0xffffffffULL);\n\
       p3 = (m >> 32) * (n >> 32);\n\
       mid = (p0 >> 32) + (p1 & 0xffffffffULL) + (p2 & 0xffffffffULL);\n\
       lo = (p0 & 0xffffffffULL) | (mid << 32);\n\
       hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);\n\
       e += k;\n\
       if (hi) {\n\
         l = __safecc_fp_len(hi);\n\
         lo = l == 64 ? hi | (lo != 0) : (hi << (64 - l)) | (lo >> l) | ((lo & ((1ULL << l) - 1)) != 0);\n\
         e += l;\n\
       }\n\
       return __safecc_fp_round(s ^ t, lo, e, mb, eb);\n\
     }"),
  ("div", "static U __safecc_fp_div(U a, U b, int mb, int eb) {\n\
       unsigned s, t; U m, n, q; int e, k, i, l;\n\
       U inf = (U)((1 << eb) - 1) << mb, nan = inf | (1ULL << (mb - 1)), sign;\n\
       int ca = __safecc_fp_unpack(a, mb, eb, &s, &m, &e), cb = __safecc_fp_unpack(b, mb, eb, &t, &n, &k);\n\
       U d;\n\
       sign = (U)(s ^ t) << (mb + eb);\n\
       if (ca == 2 || cb == 2 || (ca == 1 && cb == 1)) return nan;\n\
       if (ca == 1) return sign | inf;\n\
       if (cb == 1) return sign;\n\
       if (n == 0) return m == 0 ? nan : sign | inf;\n\
       if (m == 0) return sign;\n\
       l = 53 - __safecc_fp_len(m); m <<= l; e -= l;\n\
       l = 53 - __safecc_fp_len(n); n <<= l; k -= l;\n\
       q = 0;\n\
       if (m >= n) { m -= n; q = 1; }\n\
       for (i = 0; i < 5; i++) {\n\
         m <<= 11;\n\
         d = m / n;\n\
         m -= d * n;\n\
         q = (q << 11) + d;\n\
       }\n\
       q = (q << 1) | (m != 0);\n\
       return __safecc_fp_round(s ^ t, q, e - k - 56, mb, eb);\n\
     }"),
  ("cmp", "static int __safecc_fp_cmp(U a, U b, int mb, int eb) {\n\
       U inf = (U)((1 << eb) - 1) << mb, mag = (1ULL << (mb + eb)) - 1;\n\
       unsigned s = (unsigned)(a >> (mb + eb)) & 1u, t = (unsigned)(b >> (mb + eb)) & 1u;\n\
       a &= mag; b &= mag;\n\
       if (a > inf || b > inf) return 2;\n\
       if (a == 0 && b == 0) return 0;\n\
       if (s != t) return s ? -1 : 1;\n\
       if (a == b) return 0;\n\
       return (a < b) != s ? -1 : 1;\n\
     }"),
  ("conv", "static U __safecc_fp_conv(U a, int mb, int eb, int mb2, int eb2) {\n\
       unsigned s; U m; int e;\n\
       U inf = (U)((1 << eb2) - 1) << mb2;\n\
       int c = __safecc_fp_unpack(a, mb, eb, &s, &m, &e);\n\
       if (c == 2) return inf | (1ULL << (mb2 - 1));\n\
       if (c == 1) return ((U)s << (mb2 + eb2)) | inf;\n\
       return __safecc_fp_round(s, m, e, mb2, eb2);\n\
     }"),
  ("toint", "static U __safecc_fp_toint(U a, int mb, int eb) {\n\
       unsigned s; U m; int e;\n\
       if (__safecc_fp_unpack(a, mb, eb, &s, &m, &e)) return 0;\n\
       if (e >= 64 || e <= -64) m = 0;\n\
       else if (e >= 0) m <<= e;\n\
       else m >>= -e;\n\
       return s ? 0 - m : m;\n\
     }"),
  ("ofint", "static U __safecc_fp_ofint(long long v, int mb, int eb) {\n\
       return v < 0 ? __safecc_fp_round(1, 0 - (U)v, 0, mb, eb) : __safecc_fp_round(0, (U)v, 0, mb, eb);\n\
     }"),
  ("add32", "static unsigned __safecc_fp_add32(unsigned a, unsigned b) { return (unsigned)__safecc_fp_add(a, b, 23, 8); }"),
  ("sub32", "static unsigned __safecc_fp_sub32(unsigned a, unsigned b) { return (unsigned)__safecc_fp_add(a, b ^ 0x80000000u, 23, 8); }"),
  ("mul32", "static unsigned __safecc_fp_mul32(unsigned a, unsigned b) { return (unsigned)__safecc_fp_mul(a, b, 23, 8); }"),
  ("div32", "static unsigned __safecc_fp_div32(unsigned a, unsigned b) { return (unsigned)__safecc_fp_div(a, b, 23, 8); }"),
  -- most operands are normal numbers, whose sum or product needs no class, no search for the leading digit but
  -- by one or two places, and no subnormal result; `add` and `mul` do the others
  ("add64", "static U __safecc_fp_add64(U a, U b) {\n\
       unsigned s, t, e, k; U m, n; int d;\n\
       if ((a & 0x7fffffffffffffffULL) < (b & 0x7fffffffffffffffULL)) { m = a; a = b; b = m; }\n\
       s = (unsigned)(a >> 63); t = (unsigned)(b >> 63);\n\
       e = (unsigned)(a >> 52) & 0x7ffu; k = (unsigned)(b >> 52) & 0x7ffu;\n\
       if (k == 0 || e > 2045u) return __safecc_fp_add(a, b, 52, 11);\n\
       m = ((a & 0xfffffffffffffULL) | 0x10000000000000ULL) << 3;\n\
       n = ((b & 0xfffffffffffffULL) | 0x10000000000000ULL) << 3;\n\
       d = (int)(e - k);\n\
       if (d > 56) n = 1;\n\
       else if (d != 0) n = (n >> d) | ((n & ((1ULL << d) - 1)) != 0);\n\
       if (s == t) {\n\
         m += n;\n\
         if (m >> 56) { m = (m >> 1) | (m & 1); e++; }\n\
       }\n\
       else {\n\
         m -= n;\n\
         if ((m >> 55) == 0) {\n\
           if ((m >> 54) == 0 || e == 1) return __safecc_fp_add(a, b, 52, 11);\n\
           m <<= 1; e--;\n\
         }\n\
       }\n\
       k = (unsigned)m & 15u;\n\
       m >>= 3;\n\
       if (k > 11u || (k & 7u) > 4u) m++;\n\
       m += (U)(s * 2048u + (e - 1u)) << 52;\n\
       return m;\n\
     }"),
  ("sub64", "static U __safecc_fp_sub64(U a, U b) { return __safecc_fp_add64(a, b ^ (1ULL << 63)); }"),
  ("mul64", "static U __safecc_fp_mul64(U a, U b) {\n\
       unsigned s, e, k, x, y, v, w; U m, p, q, r;\n\
       e = (unsigned)(a >> 52) & 0x7ffu; k = (unsigned)(b >> 52) & 0x7ffu;\n\
       if (e == 0 || k == 0 || e == 2047u || k == 2047u || e + k < 1024u || e + k > 3068u) return __safecc_fp_mul(a, b, 52, 11);\n\
       s = (unsigned)(a >> 63) ^ (unsigned)(b >> 63);\n\
       e = e + k - 1023u;\n\
       x = (unsigned)a; y = ((unsigned)(a >> 32) & 0xfffffu) | 0x100000u;\n\
       v = (unsigned)b; w = ((unsigned)(b >> 32) & 0xfffffu) | 0x100000u;\n\
       p = (U)x * v;\n\
       q = (U)x * w + (p >> 32);\n\
       r = (U)y * v + (unsigned)q;\n\
       m = (U)y * w + (q >> 32) + (r >> 32);\n\
       m = (m << 15) | ((r >> 17) & 0x7fffULL);\n\
       if (((unsigned)r & 0x1ffffu) != 0 || (unsigned)p != 0) m |= 1;\n\
       if (m >> 56) { m = (m >> 1) | (m & 1); e++; }\n\
       k = (unsigned)m & 15u;\n\
       m >>= 3;\n\
       if (k > 11u || (k & 7u) > 4u) m++;\n\
       m += (U)(s * 2048u + (e - 1u)) << 52;\n\
       return m;\n\
     }"),
  ("div64", "static U __safecc_fp_div64(U a, U b) { return __safecc_fp_div(a, b, 52, 11); }"),
  ("eq32", "static int __safecc_fp_eq32(unsigned a, unsigned b) { return __safecc_fp_cmp(a, b, 23, 8) == 0; }"),
  ("ne32", "static int __safecc_fp_ne32(unsigned a, unsigned b) { return __safecc_fp_cmp(a, b, 23, 8) != 0; }"),
  ("lt32", "static int __safecc_fp_lt32(unsigned a, unsigned b) { return __safecc_fp_cmp(a, b, 23, 8) == -1; }"),
  ("le32", "static int __safecc_fp_le32(unsigned a, unsigned b) { return __safecc_fp_cmp(a, b, 23, 8) <= 0; }"),
  ("gt32", "static int __safecc_fp_gt32(unsigned a, unsigned b) { return __safecc_fp_cmp(a, b, 23, 8) == 1; }"),
  ("ge32", "static int __safecc_fp_ge32(unsigned a, unsigned b) { int c = __safecc_fp_cmp(a, b, 23, 8); return c == 0 || c == 1; }"),
  ("eq64", "static int __safecc_fp_eq64(U a, U b) { return __safecc_fp_cmp(a, b, 52, 11) == 0; }"),
  ("ne64", "static int __safecc_fp_ne64(U a, U b) { return __safecc_fp_cmp(a, b, 52, 11) != 0; }"),
  ("lt64", "static int __safecc_fp_lt64(U a, U b) { return __safecc_fp_cmp(a, b, 52, 11) == -1; }"),
  ("le64", "static int __safecc_fp_le64(U a, U b) { return __safecc_fp_cmp(a, b, 52, 11) <= 0; }"),
  ("gt64", "static int __safecc_fp_gt64(U a, U b) { return __safecc_fp_cmp(a, b, 52, 11) == 1; }"),
  ("ge64", "static int __safecc_fp_ge64(U a, U b) { int c = __safecc_fp_cmp(a, b, 52, 11); return c == 0 || c == 1; }"),
  ("nz32", "static int __safecc_fp_nz32(unsigned a) { return (a & 0x7fffffffu) != 0; }"),
  ("nz64", "static int __safecc_fp_nz64(U a) { return (a & 0x7fffffffffffffffULL) != 0; }"),
  ("f2d", "static U __safecc_fp_f2d(unsigned a) { return __safecc_fp_conv(a, 23, 8, 52, 11); }"),
  ("d2f", "static unsigned __safecc_fp_d2f(U a) { return (unsigned)__safecc_fp_conv(a, 52, 11, 23, 8); }"),
  ("f2i", "static long long __safecc_fp_f2i(unsigned a) { return (long long)__safecc_fp_toint(a, 23, 8); }"),
  ("f2u", "static U __safecc_fp_f2u(unsigned a) { return __safecc_fp_toint(a, 23, 8); }"),
  ("d2i", "static long long __safecc_fp_d2i(U a) { return (long long)__safecc_fp_toint(a, 52, 11); }"),
  ("d2u", "static U __safecc_fp_d2u(U a) { return __safecc_fp_toint(a, 52, 11); }"),
  ("i2f", "static unsigned __safecc_fp_i2f(long long v) { return (unsigned)__safecc_fp_ofint(v, 23, 8); }"),
  ("u2f", "static unsigned __safecc_fp_u2f(U v) { return (unsigned)__safecc_fp_round(0, v, 0, 23, 8); }"),
  ("i2d", "static U __safecc_fp_i2d(long long v) { return __safecc_fp_ofint(v, 52, 11); }"),
  ("u2d", "static U __safecc_fp_u2d(U v) { return __safecc_fp_round(0, v, 0, 52, 11); }"),
  ("chk", "static int __safecc_fp_chk(int ok) { return 1 / ok; }"),
  ("in32", "static int __safecc_fp_in32(unsigned a, unsigned pos, unsigned neg) { return (a & 0x7fffffffu) < (a > 0x7fffffffu ? neg : pos); }"),
  ("in64", "static int __safecc_fp_in64(U a, U pos, U neg) { return (a & 0x7fffffffffffffffULL) < (a > 0x7fffffffffffffffULL ? neg : pos); }"),
  ("f2ic", "static long long __safecc_fp_f2ic(unsigned a, unsigned pos, unsigned neg) { __safecc_fp_chk(__safecc_fp_in32(a, pos, neg)); return __safecc_fp_f2i(a); }"),
  ("f2uc", "static U __safecc_fp_f2uc(unsigned a, unsigned pos, unsigned neg) { __safecc_fp_chk(__safecc_fp_in32(a, pos, neg)); return __safecc_fp_f2u(a); }"),
  ("d2ic", "static long long __safecc_fp_d2ic(U a, U pos, U neg) { __safecc_fp_chk(__safecc_fp_in64(a, pos, neg)); return __safecc_fp_d2i(a); }"),
  ("d2uc", "static U __safecc_fp_d2uc(U a, U pos, U neg) { __safecc_fp_chk(__safecc_fp_in64(a, pos, neg)); return __safecc_fp_d2u(a); }"),
  ("mk128", "static Q __safecc_fp_mk128(U lo, U hi) { Q r; r.lo = lo; r.hi = hi; return r; }"),
  ("lo128", "static U __safecc_fp_lo128(Q a) { return a.lo; }"),
  ("hi128", "static U __safecc_fp_hi128(Q a) { return a.hi; }"),
  ("unpackq", "static int __safecc_fp_unpackq(Q a, unsigned *neg, U *mh, U *ml, int *e) {\n\
       U lo = __safecc_fp_lo128(a), hi = __safecc_fp_hi128(a), fr = hi & 0xffffffffffffULL;\n\
       int ex = (int)(hi >> 48) & 0x7fff;\n\
       *(1 / (neg != 0), neg) = (unsigned)(hi >> 63);\n\
       *(1 / (mh != 0), mh) = fr; *(1 / (ml != 0), ml) = lo; *(1 / (e != 0), e) = -16494;\n\
       if (ex == 0x7fff) return (fr | lo) ? 2 : 1;\n\
       if (ex != 0) { *(1 / (mh != 0), mh) = fr | (1ULL << 48); *(1 / (e != 0), e) = ex - 16495; }\n\
       return 0;\n\
     }"),
  ("shlq", "static void __safecc_fp_shlq(U *h, U *l, int n) {\n\
       if (n >= 64) { *(1 / (h != 0), h) = *(1 / (l != 0), l) << (n - 64); *(1 / (l != 0), l) = 0; }\n\
       else if (n > 0) { *(1 / (h != 0), h) = (*(1 / (h != 0), h) << n) | (*(1 / (l != 0), l) >> (64 - n)); *(1 / (l != 0), l) = *(1 / (l != 0), l) << n; }\n\
     }"),
  ("shrq", "static int __safecc_fp_shrq(U *h, U *l, int n) {\n\
       int st = 0;\n\
       if (n >= 128) { st = (*(1 / (h != 0), h) | *(1 / (l != 0), l)) != 0; *(1 / (h != 0), h) = 0; *(1 / (l != 0), l) = 0; return st; }\n\
       if (n >= 64) { st = *(1 / (l != 0), l) != 0; *(1 / (l != 0), l) = *(1 / (h != 0), h); *(1 / (h != 0), h) = 0; n -= 64; }\n\
       if (n > 0) {\n\
         st |= (*(1 / (l != 0), l) & ((1ULL << n) - 1)) != 0;\n\
         *(1 / (l != 0), l) = (*(1 / (l != 0), l) >> n) | (*(1 / (h != 0), h) << (64 - n)); *(1 / (h != 0), h) = *(1 / (h != 0), h) >> n;\n\
       }\n\
       return st;\n\
     }"),
  ("lenq", "static int __safecc_fp_lenq(U h, U l) { return h ? 64 + __safecc_fp_len(h) : __safecc_fp_len(l); }"),
  ("roundq", "static Q __safecc_fp_roundq(unsigned neg, U mh, U ml, int e) {\n\
       int lead, top, q, st, g;\n\
       U sign = (U)neg << 63, inf = 0x7fffULL << 48;\n\
       if ((mh | ml) == 0) return __safecc_fp_mk128(0, sign);\n\
       lead = e + __safecc_fp_lenq(mh, ml) - 1;\n\
       top = lead > -16382 ? lead : -16382;\n\
       q = top - 112;\n\
       if (e >= q) __safecc_fp_shlq(&mh, &ml, e - q);\n\
       else {\n\
         st = __safecc_fp_shrq(&mh, &ml, q - e - 1);\n\
         g = (int)(ml & 1);\n\
         __safecc_fp_shrq(&mh, &ml, 1);\n\
         if (g && (st || (ml & 1))) { ml++; if (ml == 0) mh++; }\n\
       }\n\
       if (top + 16382 >= 0x7fff) return __safecc_fp_mk128(0, sign | inf);\n\
       mh += (U)(top + 16382) << 48;\n\
       return mh >= inf ? __safecc_fp_mk128(0, sign | inf) : __safecc_fp_mk128(ml, sign | mh);\n\
     }"),
  ("neg128", "static Q __safecc_fp_neg128(Q a) { return __safecc_fp_mk128(__safecc_fp_lo128(a), __safecc_fp_hi128(a) ^ (1ULL << 63)); }"),
  ("add128", "static Q __safecc_fp_add128(Q a, Q b) {\n\
       unsigned s, t, w; U mh, ml, nh, nl, x; int e, k, d;\n\
       int ca = __safecc_fp_unpackq(a, &s, &mh, &ml, &e), cb = __safecc_fp_unpackq(b, &t, &nh, &nl, &k);\n\
       if (ca == 2 || cb == 2) return __safecc_fp_mk128(0, 0x7fff8ULL << 44);\n\
       if (ca == 1) return cb == 1 && s != t ? __safecc_fp_mk128(0, 0x7fff8ULL << 44) : a;\n\
       if (cb == 1) return b;\n\
       if (e < k) {\n\
         x = mh; mh = nh; nh = x; x = ml; ml = nl; nl = x;\n\
         d = e; e = k; k = d; w = s; s = t; t = w;\n\
       }\n\
       __safecc_fp_shlq(&mh, &ml, 3); __safecc_fp_shlq(&nh, &nl, 3);\n\
       if (e > k && __safecc_fp_shrq(&nh, &nl, e - k)) nl |= 1;\n\
       e -= 3;\n\
       if (s == t) { ml += nl; mh += nh + (ml < nl); return __safecc_fp_roundq(s, mh, ml, e); }\n\
       if (mh > nh || (mh == nh && ml > nl)) { mh -= nh + (ml < nl); ml -= nl; return __safecc_fp_roundq(s, mh, ml, e); }\n\
       if (mh < nh || ml < nl) { nh -= mh + (nl < ml); nl -= ml; return __safecc_fp_roundq(t, nh, nl, e); }\n\
       return __safecc_fp_mk128(0, 0);\n\
     }"),
  ("sub128", "static Q __safecc_fp_sub128(Q a, Q b) { return __safecc_fp_add128(a, __safecc_fp_neg128(b)); }"),
  ("mulw", "static U __safecc_fp_mulw(U a, U b, U *hi) {\n\
       U p0 = (a & 0xffffffffULL) * (b & 0xffffffffULL), p1 = (a & 0xffffffffULL) * (b >> 32);\n\
       U p2 = (a >> 32) * (b & 0xffffffffULL), p3 = (a >> 32) * (b >> 32);\n\
       U mid = (p0 >> 32) + (p1 & 0xffffffffULL) + (p2 & 0xffffffffULL);\n\
       *(1 / (hi != 0), hi) = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);\n\
       return (p0 & 0xffffffffULL) | (mid << 32);\n\
     }"),
  ("mul128", "static Q __safecc_fp_mul128(Q a, Q b) {\n\
       unsigned s, t; U mh, ml, nh, nl, w0, w1, w2, w3, x, y, sign; int e, k, l, st = 0;\n\
       int ca = __safecc_fp_unpackq(a, &s, &mh, &ml, &e), cb = __safecc_fp_unpackq(b, &t, &nh, &nl, &k);\n\
       sign = (U)(s ^ t) << 63;\n\
       if (ca == 2 || cb == 2) return __safecc_fp_mk128(0, 0x7fff8ULL << 44);\n\
       if (ca == 1 || cb == 1)\n\
         return (ca == 0 && (mh | ml) == 0) || (cb == 0 && (nh | nl) == 0)\n\
           ? __safecc_fp_mk128(0, 0x7fff8ULL << 44) : __safecc_fp_mk128(0, sign | (0x7fffULL << 48));\n\
       w0 = __safecc_fp_mulw(ml, nl, &w1);\n\
       x = __safecc_fp_mulw(ml, nh, &y); w1 += x; w2 = y + (w1 < x);\n\
       x = __safecc_fp_mulw(mh, nl, &y); w1 += x; w2 += y + (w1 < x);\n\
       x = __safecc_fp_mulw(mh, nh, &y); w2 += x; w3 = y + (w2 < x);\n\
       e += k;\n\
       if (w2 | w3) {\n\
         l = __safecc_fp_lenq(w3, w2);\n\
         if (l >= 64) { st = w0 != 0; w0 = w1; w1 = w2; w2 = w3; l -= 64; e += 64; }\n\
         if (l > 0) {\n\
           st |= (w0 & ((1ULL << l) - 1)) != 0;\n\
           w0 = (w0 >> l) | (w1 << (64 - l)); w1 = (w1 >> l) | (w2 << (64 - l)); e += l;\n\
         }\n\
         w0 |= (U)st;\n\
       }\n\
       return __safecc_fp_roundq(s ^ t, w1, w0, e);\n\
     }"),
  ("div128", "static Q __safecc_fp_div128(Q a, Q b) {\n\
       unsigned s, t; U mh, ml, nh, nl, qh = 0, ql = 0, sign; int e, k, i, l;\n\
       int ca = __safecc_fp_unpackq(a, &s, &mh, &ml, &e), cb = __safecc_fp_unpackq(b, &t, &nh, &nl, &k);\n\
       sign = (U)(s ^ t) << 63;\n\
       if (ca == 2 || cb == 2 || (ca == 1 && cb == 1)) return __safecc_fp_mk128(0, 0x7fff8ULL << 44);\n\
       if (ca == 1) return __safecc_fp_mk128(0, sign | (0x7fffULL << 48));\n\
       if (cb == 1) return __safecc_fp_mk128(0, sign);\n\
       if ((nh | nl) == 0)\n\
         return (mh | ml) == 0 ? __safecc_fp_mk128(0, 0x7fff8ULL << 44) : __safecc_fp_mk128(0, sign | (0x7fffULL << 48));\n\
       if ((mh | ml) == 0) return __safecc_fp_mk128(0, sign);\n\
       l = 127 - __safecc_fp_lenq(mh, ml); __safecc_fp_shlq(&mh, &ml, l); e -= l;\n\
       l = 127 - __safecc_fp_lenq(nh, nl); __safecc_fp_shlq(&nh, &nl, l); k -= l;\n\
       for (i = 0; i < 116; i++) {\n\
         qh = (qh << 1) | (ql >> 63); ql <<= 1;\n\
         if (mh > nh || (mh == nh && ml >= nl)) { mh -= nh + (ml < nl); ml -= nl; ql |= 1; }\n\
         mh = (mh << 1) | (ml >> 63); ml <<= 1;\n\
       }\n\
       qh = (qh << 1) | (ql >> 63); ql = (ql << 1) | ((mh | ml) != 0);\n\
       return __safecc_fp_roundq(s ^ t, qh, ql, e - k - 116);\n\
     }"),
  ("cmp128", "static int __safecc_fp_cmp128(Q a, Q b) {\n\
       U al = __safecc_fp_lo128(a), ah = __safecc_fp_hi128(a), bl = __safecc_fp_lo128(b), bh = __safecc_fp_hi128(b);\n\
       U inf = 0x7fffULL << 48;\n\
       unsigned s = (unsigned)(ah >> 63), t = (unsigned)(bh >> 63);\n\
       ah &= 0x7fffffffffffffffULL; bh &= 0x7fffffffffffffffULL;\n\
       if (ah > inf || (ah == inf && al != 0) || bh > inf || (bh == inf && bl != 0)) return 2;\n\
       if ((ah | al | bh | bl) == 0) return 0;\n\
       if (s != t) return s ? -1 : 1;\n\
       if (ah == bh && al == bl) return 0;\n\
       return (ah < bh || (ah == bh && al < bl)) != s ? -1 : 1;\n\
     }"),
  ("eq128", "static int __safecc_fp_eq128(Q a, Q b) { return __safecc_fp_cmp128(a, b) == 0; }"),
  ("ne128", "static int __safecc_fp_ne128(Q a, Q b) { return __safecc_fp_cmp128(a, b) != 0; }"),
  ("lt128", "static int __safecc_fp_lt128(Q a, Q b) { return __safecc_fp_cmp128(a, b) == -1; }"),
  ("le128", "static int __safecc_fp_le128(Q a, Q b) { return __safecc_fp_cmp128(a, b) <= 0; }"),
  ("gt128", "static int __safecc_fp_gt128(Q a, Q b) { return __safecc_fp_cmp128(a, b) == 1; }"),
  ("ge128", "static int __safecc_fp_ge128(Q a, Q b) { int c = __safecc_fp_cmp128(a, b); return c == 0 || c == 1; }"),
  ("nz128", "static int __safecc_fp_nz128(Q a) { return ((__safecc_fp_hi128(a) & 0x7fffffffffffffffULL) | __safecc_fp_lo128(a)) != 0; }"),
  ("widen", "static Q __safecc_fp_widen(U a, int mb, int eb) {\n\
       unsigned s; U m; int e;\n\
       int c = __safecc_fp_unpack(a, mb, eb, &s, &m, &e);\n\
       if (c == 2) return __safecc_fp_mk128(0, 0x7fff8ULL << 44);\n\
       if (c == 1) return __safecc_fp_mk128(0, ((U)s << 63) | (0x7fffULL << 48));\n\
       return __safecc_fp_roundq(s, 0, m, e);\n\
     }"),
  ("narrow", "static U __safecc_fp_narrow(Q a, int mb, int eb) {\n\
       unsigned s; U mh, ml; int e, l;\n\
       U inf = (U)((1 << eb) - 1) << mb;\n\
       int c = __safecc_fp_unpackq(a, &s, &mh, &ml, &e);\n\
       if (c == 2) return inf | (1ULL << (mb - 1));\n\
       if (c == 1) return ((U)s << (mb + eb)) | inf;\n\
       if (mh) { l = __safecc_fp_len(mh); if (__safecc_fp_shrq(&mh, &ml, l)) ml |= 1; e += l; }\n\
       return __safecc_fp_round(s, ml, e, mb, eb);\n\
     }"),
  ("f2q", "static Q __safecc_fp_f2q(unsigned a) { return __safecc_fp_widen(a, 23, 8); }"),
  ("d2q", "static Q __safecc_fp_d2q(U a) { return __safecc_fp_widen(a, 52, 11); }"),
  ("q2f", "static unsigned __safecc_fp_q2f(Q a) { return (unsigned)__safecc_fp_narrow(a, 23, 8); }"),
  ("q2d", "static U __safecc_fp_q2d(Q a) { return __safecc_fp_narrow(a, 52, 11); }"),
  ("q2u", "static U __safecc_fp_q2u(Q a) {\n\
       unsigned s; U mh, ml; int e;\n\
       if (__safecc_fp_unpackq(a, &s, &mh, &ml, &e)) return 0;\n\
       if (e >= 0) ml = e < 64 ? ml << e : 0;\n\
       else __safecc_fp_shrq(&mh, &ml, -e);\n\
       return s ? 0 - ml : ml;\n\
     }"),
  ("q2i", "static long long __safecc_fp_q2i(Q a) { return (long long)__safecc_fp_q2u(a); }"),
  ("in128", "static int __safecc_fp_in128(Q a, U ph, U nh, U nl) {\n\
       U l = __safecc_fp_lo128(a), h = __safecc_fp_hi128(a), m = h & 0x7fffffffffffffffULL;\n\
       if (h >> 63) return m < nh || (m == nh && l < nl);\n\
       return m < ph;\n\
     }"),
  ("q2ic", "static long long __safecc_fp_q2ic(Q a, U ph, U nh, U nl) { __safecc_fp_chk(__safecc_fp_in128(a, ph, nh, nl)); return __safecc_fp_q2i(a); }"),
  ("q2uc", "static U __safecc_fp_q2uc(Q a, U ph, U nh, U nl) { __safecc_fp_chk(__safecc_fp_in128(a, ph, nh, nl)); return __safecc_fp_q2u(a); }"),
  ("u2q", "static Q __safecc_fp_u2q(U v) { return __safecc_fp_roundq(0, 0, v, 0); }"),
  ("i2q", "static Q __safecc_fp_i2q(long long v) { return v < 0 ? __safecc_fp_roundq(1, 0, 0 - (U)v, 0) : __safecc_fp_roundq(0, 0, (U)v, 0); }")]

/-! ## The limits of a conversion to an integer type (§6.3.1.4p1)

The encodings without the sign bit are in the order of the magnitudes, an
infinity and the NaNs after all numbers. So the integral part of a number
has a value in an integer type exactly where its encoding, without the sign,
is below a limit for its sign (`safecc.Front.Fp.lim_iff`). -/

/-- The least encoding of a positive number whose integral part an integer
type of `w` bits, signed or not, does not have: that of `2 ^ (w - 1)` or
`2 ^ w` (§6.2.6.2p2). -/
def limPos (f : Ieee.Format) (signed : Bool) (w : Nat) : Nat :=
  (f.bias + (if signed then w - 1 else w)) * 2 ^ f.mbits

/-- The same for the magnitude of a negative number: the encoding after those
of the numbers whose integral part is `2 ^ (w - 1)`; for an unsigned type
that of 1. -/
def limNeg (f : Ieee.Format) (signed : Bool) (w : Nat) : Nat :=
  if signed then (f.bias + (w - 1)) * 2 ^ f.mbits + 2 ^ (f.mbits - (w - 1)) else f.bias * 2 ^ f.mbits

/-- Whether an integer type of `w` bits, signed or not, has the integral part
of the number with the encoding `a`. -/
def inLim (f : Ieee.Format) (signed : Bool) (w a : Nat) : Bool :=
  a % 2 ^ (f.width - 1) < if a / 2 ^ (f.width - 1) == 0 then limPos f signed w else limNeg f signed w

/-- Whether the text `s` contains `sub`. -/
def mentions (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Of the functions `all` with the name prefix `pre`, those named in
`used` and those their texts call, in the order of `all`. A function only
calls earlier ones, so one pass from the last to the first finds them. -/
def closure (pre : String) (all : List (String × String)) (used : List String) :
    List (String × String) :=
  (all.foldr (fun (h : String × String) (acc : List String × List (String × String)) =>
    if acc.1.contains h.1 then
      (acc.1 ++ (all.filter fun g => mentions h.2 (pre ++ g.1 ++ "(") && g.1 != h.1).map (·.1),
        h :: acc.2)
    else acc) (used, [])).2

/-- The source text of the functions `used`. -/
def source (used : List String) : String :=
  "#define U unsigned long long\n#define Q struct " ++ qTag ++ "\nQ { _Alignas(16) U lo; U hi; };\n" ++
    "\n".intercalate ((closure pre helpers used).map (·.2)) ++ "\nint main(void) { return 0; }\n"

/-! ## The values of the functions on constants -/

/-- The result of a comparison: 1 or 0, of type `int` (§6.5.8p6). -/
def ofBool (b : Bool) : Option (IntKind × Int) := some (.int, if b then 1 else 0)

/-- The value of a call of the function `name` for `float` or `double`
on constant arguments, by the model: an integer of a kind. `none` if the
name is not one of the functions that are called from elaborated code, or
the conversion to an integer has no value in `long long` or
`unsigned long long` (§6.3.1.4p1: the behaviour is undefined). -/
def evalInt (name : String) (args : List Int) : Option (IntKind × Int) :=
  let f32 := Ieee.binary32
  let f64 := Ieee.binary64
  let r32 (v : Nat) : Option (IntKind × Int) := some (.uint, v)
  let r64 (v : Nat) : Option (IntKind × Int) := some (.ullong, v)
  match name, args with
  | "add32", [a, b] => r32 (Ieee.add f32 a.toNat b.toNat)
  | "sub32", [a, b] => r32 (Ieee.sub f32 a.toNat b.toNat)
  | "mul32", [a, b] => r32 (Ieee.mul f32 a.toNat b.toNat)
  | "div32", [a, b] => r32 (Ieee.div f32 a.toNat b.toNat)
  | "add64", [a, b] => r64 (Ieee.add f64 a.toNat b.toNat)
  | "sub64", [a, b] => r64 (Ieee.sub f64 a.toNat b.toNat)
  | "mul64", [a, b] => r64 (Ieee.mul f64 a.toNat b.toNat)
  | "div64", [a, b] => r64 (Ieee.div f64 a.toNat b.toNat)
  | "eq32", [a, b] => ofBool (Ieee.eq f32 a.toNat b.toNat)
  | "ne32", [a, b] => ofBool (!Ieee.eq f32 a.toNat b.toNat)
  | "lt32", [a, b] => ofBool (Ieee.lt f32 a.toNat b.toNat)
  | "le32", [a, b] => ofBool (Ieee.le f32 a.toNat b.toNat)
  | "gt32", [a, b] => ofBool (Ieee.lt f32 b.toNat a.toNat)
  | "ge32", [a, b] => ofBool (Ieee.le f32 b.toNat a.toNat)
  | "eq64", [a, b] => ofBool (Ieee.eq f64 a.toNat b.toNat)
  | "ne64", [a, b] => ofBool (!Ieee.eq f64 a.toNat b.toNat)
  | "lt64", [a, b] => ofBool (Ieee.lt f64 a.toNat b.toNat)
  | "le64", [a, b] => ofBool (Ieee.le f64 a.toNat b.toNat)
  | "gt64", [a, b] => ofBool (Ieee.lt f64 b.toNat a.toNat)
  | "ge64", [a, b] => ofBool (Ieee.le f64 b.toNat a.toNat)
  | "nz32", [a] => ofBool (Ieee.nonzero f32 a.toNat)
  | "nz64", [a] => ofBool (Ieee.nonzero f64 a.toNat)
  | "f2d", [a] => r64 (Ieee.convert f32 f64 a.toNat)
  | "d2f", [a] => r32 (Ieee.convert f64 f32 a.toNat)
  | "f2i", [a] => (Ieee.toInt f32 a.toNat).bind fun v =>
      if -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63 then some (.llong, v) else none
  | "d2i", [a] => (Ieee.toInt f64 a.toNat).bind fun v =>
      if -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63 then some (.llong, v) else none
  | "f2u", [a] => (Ieee.toInt f32 a.toNat).bind fun v =>
      if 0 ≤ v ∧ v < 2 ^ 64 then some (.ullong, v) else none
  | "d2u", [a] => (Ieee.toInt f64 a.toNat).bind fun v =>
      if 0 ≤ v ∧ v < 2 ^ 64 then some (.ullong, v) else none
  | "i2f", [a] => r32 (Ieee.ofInt f32 a)
  | "u2f", [a] => r32 (Ieee.ofInt f32 a)
  | "i2d", [a] => r64 (Ieee.ofInt f64 a)
  | "u2d", [a] => r64 (Ieee.ofInt f64 a)
  | _, _ => none

/-- The value of a floating operation on constants: an integer of a
kind, which for `float` and `double` is the encoding, or the encoding of
a `long double`. -/
inductive Val where
  | int (k : IntKind) (v : Int)
  | quad (bits : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- The value of a call of the function `name` on constant arguments, by
the model. An argument of type `long double` is its encoding. `none` as
for `evalInt`. -/
def eval (name : String) (args : List Int) : Option Val :=
  let f32 := Ieee.binary32
  let f64 := Ieee.binary64
  let q := Ieee.binary128
  let bool (b : Bool) : Option Val := some (.int .int (if b then 1 else 0))
  let quad (v : Nat) : Option Val := some (.quad v)
  match name, args with
  | "mk128", [lo, hi] => quad (lo.toNat % 2 ^ 64 + 2 ^ 64 * (hi.toNat % 2 ^ 64))
  | "lo128", [a] => some (.int .ullong (a.toNat % 2 ^ 64))
  | "hi128", [a] => some (.int .ullong (a.toNat / 2 ^ 64))
  | "neg128", [a] => quad (Ieee.neg q a.toNat)
  | "add128", [a, b] => quad (Ieee.add q a.toNat b.toNat)
  | "sub128", [a, b] => quad (Ieee.sub q a.toNat b.toNat)
  | "mul128", [a, b] => quad (Ieee.mul q a.toNat b.toNat)
  | "div128", [a, b] => quad (Ieee.div q a.toNat b.toNat)
  | "eq128", [a, b] => bool (Ieee.eq q a.toNat b.toNat)
  | "ne128", [a, b] => bool (!Ieee.eq q a.toNat b.toNat)
  | "lt128", [a, b] => bool (Ieee.lt q a.toNat b.toNat)
  | "le128", [a, b] => bool (Ieee.le q a.toNat b.toNat)
  | "gt128", [a, b] => bool (Ieee.lt q b.toNat a.toNat)
  | "ge128", [a, b] => bool (Ieee.le q b.toNat a.toNat)
  | "nz128", [a] => bool (Ieee.nonzero q a.toNat)
  | "f2q", [a] => quad (Ieee.convert f32 q a.toNat)
  | "d2q", [a] => quad (Ieee.convert f64 q a.toNat)
  | "q2f", [a] => some (.int .uint (Ieee.convert q f32 a.toNat))
  | "q2d", [a] => some (.int .ullong (Ieee.convert q f64 a.toNat))
  | "q2i", [a] => (Ieee.toInt q a.toNat).bind fun v =>
      if -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63 then some (.int .llong v) else none
  | "q2u", [a] => (Ieee.toInt q a.toNat).bind fun v =>
      if 0 ≤ v ∧ v < 2 ^ 64 then some (.int .ullong v) else none
  | "i2q", [a] => quad (Ieee.ofInt q a)
  | "u2q", [a] => quad (Ieee.ofInt q a)
  | _, _ => (evalInt name args).map fun (k, v) => .int k v

/-! ## Floating constants (§6.4.4.2) -/

/-- The value of the digits `ds` in base `b`, a point among them ignored,
and the number of digits after the point. `none` if there is no digit or
a character is no digit. -/
def digits (b : Nat) (ds : List Char) : Option (Nat × Nat) :=
  let rec go : List Char → Nat → Option Nat → Nat → Option (Nat × Nat)
    | [], v, frac, n => if n == 0 then none else some (v, frac.getD 0)
    | '.' :: cs, v, none, n => go cs v (some 0) n
    | c :: cs, v, frac, n =>
      let d := if c.isDigit then c.toNat - 48
        else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87 else 99
      if d < b then go cs (b * v + d) (frac.map (· + 1)) (n + 1) else none
  go ds 0 none 0

/-- A decimal integer with an optional sign. -/
def exponent (cs : List Char) : Option Int :=
  let (neg, ds) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  if ds.isEmpty || !ds.all Char.isDigit then none
  else
    let v : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
    some (if neg then -(v : Int) else v)

/-- The type of a floating constant, by its suffix (§6.4.4.2p4), and its
value in the format of that type (§6.4.4.2p3, `Ieee.ofDecimal`,
`Ieee.ofBinary`): the encoding. -/
def literal (spelling : String) : Except String (FloatKind × Nat) := do
  let cs := spelling.toList.map Char.toLower
  let (kind, cs) := match cs.getLast? with
    | some 'l' => (FloatKind.longDouble, cs.dropLast)
    | some 'f' => if cs.take 2 == ['0', 'x'] && !cs.contains 'p' then (FloatKind.double, cs)
                  else (FloatKind.float, cs.dropLast)
    | _ => (FloatKind.double, cs)
  let f := format kind
  let bad : Except String (FloatKind × Nat) := throw s!"the floating constant {spelling}"
  if cs.take 2 == ['0', 'x'] then
    let body := cs.drop 2
    let mant := body.takeWhile (· != 'p')
    match digits 16 mant, exponent ((body.dropWhile (· != 'p')).drop 1) with
    | some (m, frac), some e => return (kind, Ieee.ofBinary f m (e - 4 * frac))
    | _, _ => bad
  else
    let mant := cs.takeWhile (· != 'e')
    let rest := cs.dropWhile (· != 'e')
    match digits 10 mant, (if rest.isEmpty then some 0 else exponent (rest.drop 1)) with
    | some (m, frac), some e => return (kind, Ieee.ofDecimal f m (e - frac))
    | _, _ => bad

end safecc.Front.Elab.Fp
