/* Sums, differences and products of doubles (C17 6.5.5, 6.5.6, Annex F.3), by their encodings: for
   normal numbers each way through `add64` and `mul64` (safecc/Front/Elab/Fp.lean), and the operands
   next to them that go the general way. */
typedef unsigned long long U;
union bits { U u; double d; };
static const U sums[][3] = {
  /* the same exponent, with a carry */
  { 0x3ff8000000000000, 0x3ff8000000000001, 0x4008000000000000 },
  /* ties to even, down and up */
  { 0x4340000000000000, 0x3ff0000000000000, 0x4340000000000000 },
  { 0x4340000000000001, 0x3ff0000000000000, 0x4340000000000002 },
  /* just above and below a tie */
  { 0x4340000000000000, 0x3ff0000000000001, 0x4340000000000001 },
  { 0x4340000000000001, 0x3fefffffffffffff, 0x4340000000000001 },
  /* the sticky digit alone, 54 to 60 places away */
  { 0x4350000000000000, 0x3ff0000000000000, 0x4350000000000000 },
  { 0x4360000000000001, 0x3ff8000000000000, 0x4360000000000001 },
  { 0x43a0000000000001, 0x3ff8000000000000, 0x43a0000000000001 },
  { 0x7fe0000000000000, 0x0010000000000000, 0x7fe0000000000000 },
  /* a carry of the rounding into the exponent */
  { 0x3fffffffffffffff, 0x3ca0000000000000, 0x4000000000000000 },
  /* the greatest numbers, and infinity */
  { 0x7fdfffffffffffff, 0x7fdfffffffffffff, 0x7fefffffffffffff },
  { 0x7fefffffffffffff, 0x7c90000000000000, 0x7ff0000000000000 },
  { 0x7fefffffffffffff, 0x7c8fffffffffffff, 0x7fefffffffffffff },
  { 0x7fefffffffffffff, 0x7fefffffffffffff, 0x7ff0000000000000 },
  /* a difference that keeps its leading digit, and one that loses one place */
  { 0x3ff8000000000000, 0xbfd0000000000001, 0x3ff4000000000000 },
  { 0x3ff0000000000000, 0xbfd0000000000001, 0x3fe8000000000000 },
  { 0x3ff0000000000000, 0xbc90000000000001, 0x3fefffffffffffff },
  { 0x3ff0000000000000, 0xbca0000000000000, 0x3fefffffffffffff },
  /* more places lost: the general way */
  { 0x3ff0000000000001, 0xbff0000000000000, 0x3cb0000000000000 },
  { 0x3ff0000000000000, 0xbff0000000000000, 0x0000000000000000 },
  { 0xbff8000000000000, 0x3ff7ffffffffffff, 0xbcb0000000000000 },
  /* the least normal numbers, and subnormal ones */
  { 0x0010000000000000, 0x8010000000000000, 0x0000000000000000 },
  { 0x0010000000000001, 0x8010000000000000, 0x0000000000000001 },
  { 0x0018000000000000, 0x8010000000000000, 0x0008000000000000 },
  { 0x0020000000000000, 0x8010000000000001, 0x000fffffffffffff },
  { 0x0010000000000000, 0x000fffffffffffff, 0x001fffffffffffff },
  { 0x0000000000000003, 0x8000000000000001, 0x0000000000000002 },
  /* the first operand is the smaller one */
  { 0x3ca0000000000001, 0xc000000000000000, 0xbfffffffffffffff },
  /* zeros and infinities */
  { 0x8000000000000000, 0x8000000000000000, 0x8000000000000000 },
  { 0x0000000000000000, 0x8000000000000000, 0x0000000000000000 },
  { 0x7ff0000000000000, 0xffefffffffffffff, 0x7ff0000000000000 },
};
static const U products[][3] = {
  /* no carry, and one */
  { 0x3ff0000000000001, 0x3ff0000000000001, 0x3ff0000000000002 },
  { 0x3fffffffffffffff, 0x3fffffffffffffff, 0x400ffffffffffffe },
  /* ties to even */
  { 0x3ff0000000000001, 0x3ff8000000000000, 0x3ff8000000000002 },
  { 0x3ff0000000000003, 0x3ff8000000000000, 0x3ff8000000000004 },
  { 0x3ff0000000000002, 0x3ff4000000000000, 0x3ff4000000000002 },
  /* the sticky digit in the lowest word */
  { 0x3ff0000020000001, 0x3ff0000000000001, 0x3ff0000020000002 },
  { 0x3ff0000000080000, 0x3ff0000000080001, 0x3ff0000000100001 },
  /* a carry of the rounding into the exponent */
  { 0x3fffffffffffffff, 0x3ff0000000000001, 0x4000000000000000 },
  /* the greatest numbers, and infinity */
  { 0x5fefffffffffffff, 0x5fefffffffffffff, 0x7feffffffffffffe },
  { 0x5ff0000000000000, 0x5fefffffffffffff, 0x7fefffffffffffff },
  { 0x5ff0000000000000, 0x5ff0000000000000, 0x7ff0000000000000 },
  { 0xdff8000000000000, 0x5ff8000000000000, 0xfff0000000000000 },
  /* the least normal numbers, and subnormal ones */
  { 0x2000000000000000, 0x2000000000000000, 0x0010000000000000 },
  { 0x2008000000000000, 0xa008000000000000, 0x8022000000000000 },
  { 0x1ff8000000000001, 0x2000000000000001, 0x000c000000000001 },
  { 0x1ff0000000000000, 0x2000000000000000, 0x0008000000000000 },
  { 0x0000000000000001, 0x4330000000000000, 0x0010000000000000 },
  { 0x0000000000000001, 0x3fe0000000000000, 0x0000000000000000 },
  /* zeros and infinities */
  { 0x8000000000000000, 0x4000000000000000, 0x8000000000000000 },
  { 0x7ff0000000000000, 0xc000000000000000, 0xfff0000000000000 },
};
static U add(U a, U b) { union bits x, y; x.u = a; y.u = b; x.d = x.d + y.d; return x.u; }
static U sub(U a, U b) { union bits x, y; x.u = a; y.u = b; x.d = x.d - y.d; return x.u; }
static U mul(U a, U b) { union bits x, y; x.u = a; y.u = b; x.d = x.d * y.d; return x.u; }
int main(void) {
  const U s = 1ULL << 63;
  unsigned i;
  for (i = 0; i < sizeof sums / sizeof sums[0]; i++) {
    U a = sums[i][0], b = sums[i][1], r = sums[i][2], zero = (r & ~s) == 0;
    if (add(a, b) != r || add(b, a) != r || sub(a, b ^ s) != r) return 1 + i;
    if (!zero && add(a ^ s, b ^ s) != (r ^ s)) return 51 + i;
  }
  for (i = 0; i < sizeof products / sizeof products[0]; i++) {
    U a = products[i][0], b = products[i][1], r = products[i][2];
    if (mul(a, b) != r || mul(b, a) != r) return 101 + i;
    if (mul(a ^ s, b) != (r ^ s) || mul(a ^ s, b ^ s) != r) return 151 + i;
  }
  return 42;
}
