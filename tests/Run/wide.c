// rv32: no executable (64-bit integers in registers are not supported there)
/* 64-bit integers: long long on both targets (C17 5.2.4.2.1), the types of
   integer constants (6.4.4.1p5), and conversions between widths. */
#include <limits.h>
#include <stdint.h>

static unsigned long long h = 14695981039346656037ull;
static void mix(unsigned long long v) { h = (h ^ v) * 1099511628211ull; }

static uint64_t mulhi(uint64_t a, uint64_t b) {
  uint64_t al = a & 0xffffffffu, ah = a >> 32, bl = b & 0xffffffffu, bh = b >> 32;
  uint64_t mid = ah * bl + ((al * bl) >> 32);
  uint64_t mid2 = al * bh + (mid & 0xffffffffu);
  return ah * bh + (mid >> 32) + (mid2 >> 32);
}

static long long gcd(long long a, long long b) { while (b) { long long t = a % b; a = b; b = t; } return a; }

int main(void) {
  long long x = INT_MAX; x = x + 1; mix(x); mix(x > INT_MAX);
  mix(2147483648 > 0);              /* the constant does not fit an int */
  mix(sizeof 2147483648 == 8); mix(sizeof 0xffffffff == 4); mix(sizeof 0x100000000 == 8);
  mix(sizeof 1ll == 8); mix(sizeof 1ull == 8);
  mix(LLONG_MAX); mix(LLONG_MIN); mix(ULLONG_MAX); mix(INT64_MAX == LLONG_MAX);
  int i = -1; unsigned u = 4000000000u;
  long long sx = i; unsigned long long zx = u; mix(sx); mix(zx); mix(sx + u); mix((unsigned long long)u * u);
  mix((int)0x123456789abcdefll == (int)0x89abcdef);
  mix((unsigned char)0x1234567890ll);
  mix(1ull << 63); mix(-1ll >> 1 == -1 || -1ll >> 1 > 0); mix(0x8000000000000000ull >> 63);
  mix(mulhi(0xfedcba9876543210ull, 0x0123456789abcdefull)); mix(mulhi(UINT64_MAX, UINT64_MAX));
  mix(gcd(1071ll * 1000003, 462ll * 1000003)); mix(-7ll / 2); mix(-7ll % 2);
  int64_t acc = 0; for (int k = 1; k <= 20; k++) acc = acc * 7 + k; mix(acc);
  uint32_t w = 0xffffffffu; uint64_t ww = w; ww++; mix(ww); w++; mix(w);
  x--; mix(x - 1);
  return h % 251;
}
