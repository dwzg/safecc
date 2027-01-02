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
  -- the quotient `b:a`. While the remainder `r1:r0` is not below the divisor `y:x`, `e` times the divisor is taken
  -- off it, where `e` is a quotient of the machine from the high words that is never too large: the divisor is below
  -- `(y + 1) * 2^32`, and below `(x1 + 1) * 2^16` if `y` is 0. Then the high word of the quotient is a division of
  -- words before the loop, and with a divisor below `2^16` the low one is two of them
  ("divu", "static L __safecc_ll_divu(L n, L d) {\n\
     unsigned r0 = n.lo, r1 = n.hi, x = d.lo, y = d.hi, x0 = x & 0xffffu, x1 = x >> 16;\n\
     unsigned a = 0u, b = 0u, e, e0, e1, s, t, u;\n\
     L q;\n\
     if (y == 0) {\n\
       if (r1 == 0) { q.lo = r0 / x; q.hi = 0u; return q; }\n\
       b = r1 / x;\n\
       r1 = r1 % x;\n\
       if (x1 == 0) {\n\
         t = (r1 << 16) | (r0 >> 16);\n\
         u = ((t % x) << 16) | (r0 & 0xffffu);\n\
         q.lo = ((t / x) << 16) | (u / x); q.hi = b; return q;\n\
       }\n\
     }\n\
     for (; r1 > y || (r1 == y && r0 >= x); a += e) {\n\
       if (y != 0) e = r1 > y ? r1 / (y + 1u) : 1u;\n\
       else e = r1 == 0 ? r0 / x : r1 > x1 ? (r1 / (x1 + 1u)) << 16 : ((r1 << 16) | (r0 >> 16)) / (x1 + 1u);\n\
       e0 = e & 0xffffu; e1 = e >> 16;\n\
       s = e0 * x1; t = e1 * x0; u = (e0 * x0 >> 16) + (s & 0xffffu) + (t & 0xffffu);\n\
       s = e1 * x1 + (s >> 16) + (t >> 16) + (u >> 16);\n\
       t = e * x;\n\
       r1 = r1 - s - e * y - (r0 < t);\n\
       r0 = r0 - t;\n\
     }\n\
     q.lo = a; q.hi = b;\n\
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
     return na ? __safecc_ll_neg(a) : a; }"),
  -- for the compiler with run-time checks: whether an operation is defined
  -- on its operands (§6.5p5, §6.5.5p5, §6.5.5p6, §6.5.7p3, §6.5.7p4), and the
  -- operations that divide by zero where it is not. The count of a shift
  -- given as a wide integer is 64, which no shift allows, when it is not
  -- below `2^32`
  ("count", "static unsigned __safecc_ll_count(L a) { return a.hi ? 64u : a.lo; }"),
  ("okadd", "static int __safecc_ll_okadd(L a, L b) { L r; r = __safecc_ll_add(a, b);\n\
     return !((~(a.hi ^ b.hi) & (a.hi ^ r.hi)) >> 31); }"),
  ("oksub", "static int __safecc_ll_oksub(L a, L b) { L r; r = __safecc_ll_sub(a, b);\n\
     return !((~(b.hi ^ r.hi) & (a.hi ^ b.hi)) >> 31); }"),
  ("okneg", "static int __safecc_ll_okneg(L a) { return a.hi != 0x80000000u || a.lo != 0; }"),
  ("okdivu", "static int __safecc_ll_okdivu(L a, L b) { return (b.lo | b.hi) != 0; }"),
  ("okdivs", "static int __safecc_ll_okdivs(L a, L b) {\n\
     return (b.lo | b.hi) != 0 && !(a.hi == 0x80000000u && a.lo == 0 && b.lo == ~0u && b.hi == ~0u); }"),
  -- the product of the magnitudes, of which `wmul` gives the words of a
  -- product of words, is at most `2^63 - 1`, or `2^63` when the signs differ
  ("wmul", "static L __safecc_ll_wmul(unsigned a, unsigned b) {\n\
     unsigned a0 = a & 0xffffu, a1 = a >> 16, b0 = b & 0xffffu, b1 = b >> 16;\n\
     unsigned p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;\n\
     unsigned mid = (p00 >> 16) + (p01 & 0xffffu) + (p10 & 0xffffu);\n\
     L r;\n\
     r.lo = (p00 & 0xffffu) | (mid << 16);\n\
     r.hi = p11 + (p01 >> 16) + (p10 >> 16) + (mid >> 16);\n\
     return r; }"),
  ("okmag", "static int __safecc_ll_okmag(L x, L y, unsigned d) { L c, p; unsigned h;\n\
     if (x.hi != 0 && y.hi != 0) return 0;\n\
     c = __safecc_ll_wmul(x.hi ? x.hi : y.hi, x.hi ? y.lo : x.lo);\n\
     p = __safecc_ll_wmul(x.lo, y.lo);\n\
     h = p.hi + c.lo;\n\
     return c.hi == 0 && h >= p.hi && (h < 0x80000000u || (d != 0 && h == 0x80000000u && p.lo == 0)); }"),
  ("okmul", "static int __safecc_ll_okmul(L a, L b) { unsigned na = a.hi >> 31, nb = b.hi >> 31;\n\
     if (na) a = __safecc_ll_neg(a);\n\
     if (nb) b = __safecc_ll_neg(b);\n\
     return __safecc_ll_okmag(a, b, na ^ nb); }"),
  ("okshift", "static int __safecc_ll_okshift(L a, unsigned b) { return b < 64; }"),
  -- also, the operand is not negative, and has no bit that the shift would
  -- move into the sign bit or past it (§6.5.7p4)
  ("okshl", "static int __safecc_ll_okshl(L a, unsigned b) {\n\
     if (b >= 64 || a.hi >> 31) return 0;\n\
     if (b == 0) return 1;\n\
     return !__safecc_ll_nz(__safecc_ll_shr(a, 63 - b)); }"),
  ("cnegs", "static L __safecc_ll_cnegs(L a) { return 1 / __safecc_ll_okneg(a) ? __safecc_ll_neg(a) : a; }"),
  ("cadds", "static L __safecc_ll_cadds(L a, L b) { return 1 / __safecc_ll_okadd(a, b) ? __safecc_ll_add(a, b) : a; }"),
  ("csubs", "static L __safecc_ll_csubs(L a, L b) { return 1 / __safecc_ll_oksub(a, b) ? __safecc_ll_sub(a, b) : a; }"),
  ("cmuls", "static L __safecc_ll_cmuls(L a, L b) { return 1 / __safecc_ll_okmul(a, b) ? __safecc_ll_mul(a, b) : a; }"),
  ("cdivu", "static L __safecc_ll_cdivu(L a, L b) { return 1 / __safecc_ll_okdivu(a, b) ? __safecc_ll_divu(a, b) : a; }"),
  ("cremu", "static L __safecc_ll_cremu(L a, L b) { return 1 / __safecc_ll_okdivu(a, b) ? __safecc_ll_remu(a, b) : a; }"),
  ("cdivs", "static L __safecc_ll_cdivs(L a, L b) { return 1 / __safecc_ll_okdivs(a, b) ? __safecc_ll_divs(a, b) : a; }"),
  ("crems", "static L __safecc_ll_crems(L a, L b) { return 1 / __safecc_ll_okdivs(a, b) ? __safecc_ll_rems(a, b) : a; }"),
  ("cshlu", "static L __safecc_ll_cshlu(L a, unsigned b) { return 1 / __safecc_ll_okshift(a, b) ? __safecc_ll_shl(a, b) : a; }"),
  ("cshru", "static L __safecc_ll_cshru(L a, unsigned b) { return 1 / __safecc_ll_okshift(a, b) ? __safecc_ll_shr(a, b) : a; }"),
  ("csars", "static L __safecc_ll_csars(L a, unsigned b) { return 1 / __safecc_ll_okshift(a, b) ? __safecc_ll_sar(a, b) : a; }"),
  ("cshls", "static L __safecc_ll_cshls(L a, unsigned b) { return 1 / __safecc_ll_okshl(a, b) ? __safecc_ll_shl(a, b) : a; }"),
  -- the difference and the shifts with the operands the other way round, for
  -- a compound assignment, whose right operand is evaluated first
  -- (§6.5.16.2p3)
  ("rsub", "static L __safecc_ll_rsub(L b, L a) { L r; r.lo = a.lo - b.lo; r.hi = a.hi - b.hi - (a.lo < b.lo); return r; }"),
  ("crsubs", "static L __safecc_ll_crsubs(L b, L a) { return 1 / __safecc_ll_oksub(a, b) ? __safecc_ll_sub(a, b) : a; }"),
  ("rshl", "static L __safecc_ll_rshl(unsigned n, L a) { L r;\n\
     if (n == 0) return a;\n\
     if (n >= 32) { r.lo = 0; r.hi = a.lo << (n - 32); }\n\
     else { r.lo = a.lo << n; r.hi = (a.hi << n) | (a.lo >> (32 - n)); }\n\
     return r; }"),
  ("rshr", "static L __safecc_ll_rshr(unsigned n, L a) { L r;\n\
     if (n == 0) return a;\n\
     if (n >= 32) { r.lo = a.hi >> (n - 32); r.hi = 0; }\n\
     else { r.lo = (a.lo >> n) | (a.hi << (32 - n)); r.hi = a.hi >> n; }\n\
     return r; }"),
  ("rsar", "static L __safecc_ll_rsar(unsigned n, L a) { L r; unsigned s = a.hi >> 31 ? ~0u : 0u;\n\
     if (n == 0) return a;\n\
     if (n == 32) { r.lo = a.hi; r.hi = s; }\n\
     else if (n > 32) { r.lo = (a.hi >> (n - 32)) | (s << (64 - n)); r.hi = s; }\n\
     else { r.lo = (a.lo >> n) | (a.hi << (32 - n)); r.hi = (a.hi >> n) | (s << (32 - n)); }\n\
     return r; }"),
  ("crshlu", "static L __safecc_ll_crshlu(unsigned b, L a) { return 1 / __safecc_ll_okshift(a, b) ? __safecc_ll_shl(a, b) : a; }"),
  ("crshru", "static L __safecc_ll_crshru(unsigned b, L a) { return 1 / __safecc_ll_okshift(a, b) ? __safecc_ll_shr(a, b) : a; }"),
  ("crsars", "static L __safecc_ll_crsars(unsigned b, L a) { return 1 / __safecc_ll_okshift(a, b) ? __safecc_ll_sar(a, b) : a; }"),
  ("crshls", "static L __safecc_ll_crshls(unsigned b, L a) { return 1 / __safecc_ll_okshl(a, b) ? __safecc_ll_shl(a, b) : a; }")]

/-- The C text of functions on wide integers, with the type they work on. -/
def source (fs : List (String × String)) : String :=
  "#define L struct __safecc_ll\nL { unsigned lo, hi; };\n" ++
    "\n".intercalate (fs.map (·.2)) ++ "\nint main(void) { return 0; }\n"

end safecc.Front.Wide
