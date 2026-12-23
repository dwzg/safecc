// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// 64-bit integers: how often and in which order operands are evaluated,
// and the values at the ends of the ranges. On RV32 they are pairs of words
// (safecc.Front.Wide).
#include <limits.h>
#include <stdint.h>

int fails;
#define CHECK(c) do { fails = fails * 1; if (!(c)) { if (!fails) fails = __LINE__; } } while (0)

int calls;
long long g;
long long set_g(long long v) { calls++; g = v; return 5; }
long long f(void) { calls++; return 3; }
long long *at(long long *p) { calls++; return p; }
unsigned char *cat(unsigned char *p) { calls++; return p; }

struct s { char c; long long v; int k; unsigned long long u[3]; };
union u { long long l; unsigned w[2]; unsigned char b[8]; struct { short h[2]; int i; } s; };

long long neg(long long x) { return -x; }
unsigned long long pass(char c, unsigned long long a, int i, long long b, struct s v) {
  return a + (unsigned long long)b + (unsigned)c + (unsigned)i + v.u[1] + (unsigned long long)v.v;
}

int sw(long long x) {
  int r = 0;
  switch (x) {
  case LLONG_MIN: r = 1; break;
  case -1: r = 2; /* falls through */
  case 0x100000000LL: r += 10; break;
  case 0: r = 3; break;
  default: r = 4; break;
  case LLONG_MAX: switch ((int)x) { case -1: r = 5; break; case 7: r = 6; }
  }
  return r;
}

int duff(unsigned long long n) {
  int r = 0;
  switch (n & 3) {
    do {
  case 0: r++;
  case 3: r++;
  case 2: r++;
  case 1: r++;
    } while (n > 4 && (n -= 4));
  }
  return r;
}

int main(void) {
  // the left operand is evaluated once, the object is read after the right
  long long a[4] = {10, 20, 30, 40};
  int i = 0;
  a[i++] += f();
  CHECK(i == 1 && a[0] == 13 && a[1] == 20 && calls == 1);
  a[i++] <<= 33; CHECK(i == 2 && a[1] == 20LL << 33);
  a[1] = 20;
  *at(a + i++) -= f(); CHECK(i == 3 && a[2] == 27 && calls == 3);
  long long old = (*at(&a[3]))++; CHECK(old == 40 && a[3] == 41 && calls == 4);
  old = --*at(&a[3]); CHECK(old == 40 && a[3] == 40 && calls == 5);
  g = 100; g += set_g(7); CHECK(g == 105 || g == 12);
  g = 100; g = g + set_g(7); CHECK(g == 105 || g == 12);
  g = 1; g *= f() * 2; CHECK(g == 6);
  g -= f(); CHECK(g == 3);
  g /= f(); CHECK(g == 1);
  g <<= f(); CHECK(g == 8);

  // an object of a narrower type, with the operation at 64 bits
  unsigned char c = 250, cs[2] = {1, 200}; i = 0;
  c += 0x100000007ULL; CHECK(c == 1);
  *cat(&cs[1]) += 0x1ffLL; CHECK(cs[1] == 199);
  cs[i++] -= 2LL; CHECK(cs[0] == 255 && i == 1);
  cs[0] /= 5LL; CHECK(cs[0] == 51);
  _Bool b = 0; b += 0x100000000LL; CHECK(b == 1);
  b -= 1LL; CHECK(b == 0);
  b--; CHECK(b == 1);
  int n = -7; n /= 2LL; CHECK(n == -3); n %= 2LL; CHECK(n == -1);
  n *= 0x100000003LL; CHECK(n == -3);
  short h = -5; h += 1ULL; CHECK(h == -4); h /= 3LL; CHECK(h == -1);
  int m = (n = 8, n += 5LL); CHECK(m == 13);
  int k = n++ + 0; n -= 1LL; CHECK(k == 13 && n == 13);

  // shift counts: 0, 1, 31, 32, 33, 63, of any type
  unsigned long long u = 0x8123456789abcdefULL; long long s = (long long)u;
  unsigned long long left = 0, right = 0; long long ar = 0;
  int counts[] = {0, 1, 31, 32, 33, 63};
  for (unsigned j = 0; j < 6; j++) {
    left = left * 31 + (u << counts[j]);
    right = right * 31 + (u >> (long long)counts[j]);
    ar ^= s >> (signed char)counts[j];
  }
  CHECK(left == (((((u * 31 + (u << 1)) * 31 + (u << 31)) * 31 + (u << 32)) * 31 + (u << 33)) * 31 + (u << 63)));
  CHECK(right % 1000003 == (((((u * 31 + (u >> 1)) * 31 + (u >> 31)) * 31 + (u >> 32)) * 31 + (u >> 33)) * 31 + (u >> 63)) % 1000003);
  CHECK((s >> 63) == -1 && (s >> 32) == (int)0x81234567 && (s >> 33) == ((int)0x81234567 >> 1));
  CHECK((u >> 32) == 0x81234567u && (u << 32) == 0x89abcdef00000000ULL && ar != 0);
  CHECK(1 << 3LL == 8 && (-16 >> 2ULL) == -4);

  // the ends of the ranges
  long long lo = LLONG_MIN, hi = LLONG_MAX;
  CHECK(lo / 1 == lo && lo % 2 == 0 && lo / 2 == -4611686018427387904LL);
  CHECK(hi / -1 == -hi && hi % -1 == 0 && lo / lo == 1 && lo % hi == -1 && hi / lo == 0 && hi % lo == hi);
  CHECK((lo + 1) / -1 == hi && neg(hi) == lo + 1);
  CHECK(-7LL / 2 == -3 && -7LL % 2 == -1 && 7LL / -2 == -3 && 7LL % -2 == 1);
  CHECK(ULLONG_MAX / 0x100000001ULL == 0xffffffffULL && ULLONG_MAX % 0x100000002ULL == 3);
  CHECK(ULLONG_MAX / ULLONG_MAX == 1 && 5ULL % ULLONG_MAX == 5 && 0x8000000000000000ULL / 3 == 3074457345618258602ULL);
  CHECK(lo < hi && !(hi < lo) && lo <= lo && (unsigned long long)lo > (unsigned long long)hi && -1LL < 0 && -1LL > lo);
  CHECK(0xffffffffLL > 0 && 0xffffffffLL < 0x100000000LL && 0x1ffffffffLL > 0x100000000LL);
  CHECK((unsigned long long)hi * 2 == ULLONG_MAX - 1 && -1LL * hi == -hi && 0x7fffffffLL * 0x7fffffffLL == 0x3fffffff00000001LL);

  // conversions
  signed char sc = -128; unsigned char uc = 255; short sh = -32768; unsigned short us = 65535;
  int in = INT_MIN; unsigned un = UINT_MAX; char ch = 200;
  long long x[] = {sc, uc, sh, us, in, un, ch, b};
  CHECK(x[0] == -128 && x[1] == 255 && x[2] == -32768 && x[3] == 65535 && x[4] == -2147483648LL && x[5] == 4294967295LL);
  CHECK(x[6] == (char)200 && x[7] == 1);
  unsigned long long y = (unsigned long long)in + (unsigned long long)sc; CHECK(y == 0xffffffff7fffff80ULL);
  CHECK((signed char)0x1ffLL == -1 && (short)0x18000LL == -32768 && (_Bool)0x8000000000000000ULL && (int)0xffffffffffffffffULL == -1);
  CHECK(!(_Bool)0ULL && !!0x100000000LL && (0x100000000LL ? 1 : 0) && (0x100000000LL && 1) && !(0LL || 0));

  // `?:`, the comma operator, mixed types
  long long t = n ? sc : hi; CHECK(t == -128);
  t = (calls++, n > 100 ? lo : 1u); CHECK(t == 1);
  CHECK((n ? -1 : 0ULL) == ULLONG_MAX);

  // switch
  CHECK(sw(LLONG_MIN) == 1 && sw(-1) == 12 && sw(0x100000000LL) == 10 && sw(0) == 3 && sw(1) == 4);
  CHECK(sw(LLONG_MAX) == 5 && sw(0xffffffffLL) == 4 && sw(LLONG_MIN + 1) == 4);
  CHECK(duff(5) == 5 && duff(8) == 8 && duff(3) == 3);

  // members, elements, unions, alignment, calls
  struct s v = {1, -2, 3, {4, 5, 6}}, w = v;
  w.u[2] *= v.u[1]; w.v -= 0x100000000LL; w.u[w.k - 2]--;
  CHECK(w.u[2] == 30 && w.v == -4294967298LL && w.u[1] == 4 && w.u[0] == 4 && w.k == 3 && w.c == 1);
  CHECK(_Alignof(struct s) == _Alignof(long long) && sizeof(struct s) == 48);
  CHECK((char *)&w.v - (char *)&w == 8 && ((uintptr_t)&w.v & 7) == 0);
  CHECK(pass(1, 0xffffffffULL, 2, -1, v) == 0xffffffffULL + 1 + 2 - 1 + 5 - 2);
  union u q; q.l = 0x1122334455667788LL;
  CHECK(q.w[0] == 0x55667788u && q.w[1] == 0x11223344u && q.b[7] == 0x11 && q.s.h[1] == 0x5566 && q.s.i == 0x11223344);
  q.w[1]++; CHECK(q.l == 0x1122334555667788LL); q.b[0] = 0; q.l += q.w[0]; CHECK(q.l == 0x11223345aaccee00LL);
  long long *p = &w.v, **pp = &p; **pp += 1; (*p)--; ++**pp; CHECK(w.v == -4294967297LL);
  long long grid[2][3] = {{1, 2, 3}, {4, 5, 6}}; long long j = 1;
  grid[j][j + 1] += grid[0][j]; j--; CHECK(grid[1][2] == 8 && j == 0);
  p = grid[0]; p += 4LL; CHECK(*p == 5 && p[-1LL] == 4 && *(p - 2ULL) == 3 && p - grid[0] == 4);
  for (unsigned long long z = 3; z--;) i += (int)z;
  CHECK(i == 4);
  return fails & 255;
}
