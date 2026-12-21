/* Euclid's algorithm, the extended algorithm, modular inverse and fast
   modular exponentiation. */
#include <stdint.h>

static uint64_t gcd(uint64_t a, uint64_t b) {
  while (b != 0) {
    uint64_t t = a % b;
    a = b;
    b = t;
  }
  return a;
}

static int64_t ext_gcd(int64_t a, int64_t b, int64_t *x, int64_t *y) {
  if (b == 0) { *x = 1; *y = 0; return a; }
  int64_t x1, y1;
  int64_t g = ext_gcd(b, a % b, &x1, &y1);
  *x = y1;
  *y = x1 - (a / b) * y1;
  return g;
}

static uint64_t mod_pow(uint64_t base, uint64_t exp, uint64_t mod) {
  uint64_t r = 1;
  base %= mod;
  while (exp > 0) {
    if (exp & 1) r = r * base % mod;
    base = base * base % mod;
    exp >>= 1;
  }
  return r;
}

int main(void) {
  if (gcd(1071, 462) != 21) return 1;
  int64_t x, y;
  int64_t g = ext_gcd(240, 46, &x, &y);
  if (g != 2 || 240 * x + 46 * y != g) return 2;
  int64_t inv, dummy;
  ext_gcd(17, 3120, &inv, &dummy);
  inv = (inv % 3120 + 3120) % 3120;
  if (inv * 17 % 3120 != 1) return 3;
  uint64_t c = mod_pow(65, 17, 3233);     /* RSA example: 2790 */
  uint64_t m = mod_pow(c, 2753, 3233);    /* back to 65 */
  return (int)(m + c % 100);
}
