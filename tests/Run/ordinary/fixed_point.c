/* Fixed-point arithmetic in Q16.16: multiplication, division, a square
   root by Newton's method and a polynomial evaluated by Horner's rule. */
#include <stdint.h>

typedef int32_t fix;
#define ONE (1 << 16)

static fix fix_from_int(int x) { return (fix)(x * ONE); }
static int fix_to_int(fix x) { return x / ONE; }
static fix fix_mul(fix a, fix b) { return (fix)(((int64_t)a * b) >> 16); }
static fix fix_div(fix a, fix b) { return (fix)(((int64_t)a << 16) / b); }

static fix fix_sqrt(fix x) {
  if (x <= 0) return 0;
  fix r = x > ONE ? x / 2 : ONE;
  for (int i = 0; i < 20; i++) r = (r + fix_div(x, r)) / 2;
  return r;
}

static fix horner(const fix *coef, int n, fix x) {
  fix acc = 0;
  for (int i = 0; i < n; i++) acc = fix_mul(acc, x) + coef[i];
  return acc;
}

int main(void) {
  fix two = fix_from_int(2);
  fix s = fix_sqrt(two);              /* 1.41421 */
  if (s < 92680 || s > 92684) return 1;
  fix c[3] = {ONE / 2, -fix_from_int(3), fix_from_int(5)};  /* 0.5 x^2 - 3x + 5 */
  fix y = horner(c, 3, fix_from_int(4));                    /* 8 - 12 + 5 = 1 */
  if (y != ONE) return 2;
  fix q = fix_div(fix_from_int(22), fix_from_int(7));      /* 3.142857 */
  return fix_to_int(fix_mul(q, fix_from_int(100)));        /* 314 */
}
