/* Division of 64-bit integers (C17 6.5.5p5, p6): quotients for which the division on
   RV32 takes each of its ways (`divu` in safecc/Front/Wide/Text.lean). The expected
   values are written out, and each quotient is checked with its remainder as well. */
typedef unsigned long long u64;
static const struct { u64 n, d, q; } t[] = {
  { 4000000007u, 9u, 444444445u },                                     /* one word each */
  { 0xffffffffffffffffu, 1u, 0xffffffffffffffffu },                    /* two digits of 16 bits */
  { 0xffffffffffffffffu, 0xffffu, 0x0001000100010001u },
  { 0x123456789abcdef0u, 10u, 131176846746379032u },
  { 0xffffffffffffffffu, 0x10000u, 0xffffffffffffu },                  /* a divisor of one word, by estimates */
  { 0x7fffffffffffffu, 0x15951u, 407560966719u },
  { 0xffffffffffffffffu, 0xffffffffu, 0x100000001u },
  { 0xfffffffe00000000u, 0xffffffffu, 0xfffffffeu },
  { 18446744073709551557u, 1000000007u, 18446743944u },
  { 0xffffffffffffffffu, 0x100000000u, 0xffffffffu },                  /* a divisor of two words */
  { 0xda54a41b1f76a11du, 0x100000001u, 0xda54a41au },                  /* 33 estimates, the most known */
  { 0x8000000000000000u, 0x100000001u, 0x7fffffffu },
  { 0x5052886f7169c8c5u, 0x1f1af2c205u, 43323407u },
  { 0xffffffffffffffffu, 0xffffffff00000000u, 1u },                    /* the same high words */
  { 0xffffffffffffffffu, 0xffffffffffffffffu, 1u },
  { 0xfffffffffffffffeu, 0xffffffffffffffffu, 0u },
  { 0x00000005ffffffffu, 0x0000000600000000u, 0u },
};
static long long s(long long a, long long b) { return a / b * 1000 + a % b; }
int main(void) {
  unsigned i;
  u64 x = 88172645463325252u;
  for (i = 0; i < sizeof t / sizeof t[0]; i++) {
    u64 q = t[i].n / t[i].d, r = t[i].n % t[i].d;
    if (q != t[i].q) return 1 + (int)i;
    if (r >= t[i].d || q * t[i].d + r != t[i].n) return 101 + (int)i;
  }
  /* numbers of all lengths: the quotient is right if n = q * d + r, r < d and q * d does not wrap */
  for (i = 0; i < 300; i++) {
    u64 n, d, q, r;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17; n = x >> (i % 7 * 5);
    x ^= x << 13; x ^= x >> 7; x ^= x << 17; d = (x >> (i % 64)) | 1u;
    q = n / d; r = n % d;
    if (r >= d || q > n || q * d + r != n || n - r < q) return 201;
    if (q != 0 && (n - r) / q != d) return 202;
  }
  if (s(-7000000000, 3000000000) != -1000002000)   /* -2 and -1000000000 */ return 203;
  return 42;
}
