-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
# The functions on 64-bit integers for RV32, in C

A 64-bit integer is the structure `L` of its two words there
(`safecc.Front.Wide`). `safecc/Front/Wide/Core.lean` has these functions as
terms of the core language, which is what a program gets. After a change
of the text run `scripts/fp-helpers.lean` with the argument `wide`
(`safecc_tests/WideHelpers.lean` checks that the two agree).
-/

namespace safecc.Front.Wide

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
  -- the quotient, one bit at a time, or one division of the machine when
  -- both operands fit a word
  ("divu", "static L __safecc_ll_divu(L n, L d) { L q, r; int i;\n\
     q.lo = 0; q.hi = 0; r.lo = 0; r.hi = 0;\n\
     if (n.hi == 0 && d.hi == 0 && d.lo != 0) { q.lo = n.lo / d.lo; return q; }\n\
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
     return q; }"),
  -- the remainder (§6.5.5p6)
  ("remu", "static L __safecc_ll_remu(L a, L b) { L r;\n\
     if (a.hi == 0 && b.hi == 0 && b.lo != 0) { r.lo = a.lo % b.lo; r.hi = 0; return r; }\n\
     return __safecc_ll_sub(a, __safecc_ll_mul(__safecc_ll_divu(a, b), b)); }"),
  ("divs", "static L __safecc_ll_divs(L a, L b) { unsigned na = a.hi >> 31, nb = b.hi >> 31;\n\
     if (na) a = __safecc_ll_neg(a);\n\
     if (nb) b = __safecc_ll_neg(b);\n\
     a = __safecc_ll_divu(a, b);\n\
     return na != nb ? __safecc_ll_neg(a) : a; }"),
  ("rems", "static L __safecc_ll_rems(L a, L b) { unsigned na = a.hi >> 31;\n\
     if (na) a = __safecc_ll_neg(a);\n\
     if (b.hi >> 31) b = __safecc_ll_neg(b);\n\
     a = __safecc_ll_remu(a, b);\n\
     return na ? __safecc_ll_neg(a) : a; }")]

/-- The C text of functions on wide integers, with the type they work on. -/
def source (fs : List (String × String)) : String :=
  "#define L struct __safecc_ll\nL { unsigned lo, hi; };\n" ++
    "\n".intercalate (fs.map (·.2)) ++ "\nint main(void) { return 0; }\n"

end safecc.Front.Wide
