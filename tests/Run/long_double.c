/* long double (C17 6.2.5p10): constants with the suffix l or L
   (6.4.4.2p4), the usual arithmetic conversions (6.3.1.8), conversions
   (6.3.1.4, 6.3.1.5), the operators, compound assignment, calls with
   more than eight arguments and with a variable number of them,
   structures, static initializers, volatile objects. The format is
   implementation-defined (binary128 on RISC-V, another on the machines
   the test is compared on), so every value here is exact in each
   format with at least 64 bits of precision. */
#include <float.h>
#include <stdarg.h>
#include <stddef.h>

struct s { char c; long double v; int i; };

static long double g = 1.5L;
static long double zero;
static const long double tab[3] = { 1.0L, 0x1.8p1L, 3 };
static long double folded = 2.5L * 4 - 0.25L;          /* 9.75 */
static int gi = (int)(2.75L * 4);                      /* 11 */
static volatile long double vol = 4.0L;

static long double add(long double a, long double b) { return a + b; }
static long double sum(int n, ...) {
  va_list ap; long double s = 0; int i;
  va_start(ap, n);
  for (i = 0; i < n; i++) {
    if (i % 3 == 0) s += va_arg(ap, int);
    else if (i % 3 == 1) s += va_arg(ap, long double);
    else s += va_arg(ap, double);
  }
  va_end(ap);
  return s;
}
static long double many(int a, long double b, int c, long double d, int e, long double f,
                        int g2, int h, char i, long double j, short k, long double l) {
  return a + b + c + d + e + f + g2 + h + i + j + k + l;
}
static long double with_struct(int n, ...) {
  va_list ap; struct s v; long double r;
  va_start(ap, n);
  r = va_arg(ap, int);
  v = va_arg(ap, struct s);
  r += v.v + v.i + v.c;
  r += va_arg(ap, int);
  va_end(ap);
  return r;
}
static struct s scale(struct s v, long double k) { v.v *= k; return v; }

int main(void) {
  int r = 0;
  struct s v = { 1, 2.5L, 3 };
  long double a[2] = { 0.5L }, *p = a, x = 2.25L, y = x * 4 - g;   /* 7.5 */
  if (y == 7.5L && add(x, g) == 3.75L && zero == 0 && a[1] == 0) r |= 1;
  if ((int)(y * 2) == 15 && gi == 11 && folded == 9.75L) r |= 2;
  if (sizeof(long double) >= sizeof(double) && sizeof x == sizeof(long double)
      && offsetof(struct s, v) % _Alignof(long double) == 0) r |= 4;
  x /= 2;
  if (x == 1.125L && -x < 0 && !(x < 0) && -x == -1.125L) r |= 8;
  if (sum(6, 1, 2.0L, 3.0, 4, 5.5L, 6.5) == 22.0L) r |= 16;
  if (many(1, 2.0L, 3, 4.0L, 5, 6.0L, 7, 8, 9, 10.0L, 11, 12.5L) == 78.5L) r |= 32;
  if (with_struct(3, 7, v, 100) == 113.5L && scale(v, 4).v == 10 && v.v == 2.5L) r |= 64;
  if (tab[0] + tab[1] + tab[2] == 7) r |= 128;
  vol += 1; vol *= 2;
  if (vol == 10.0L) r |= 256;
  x = *p++ + 0.25f;
  if (x == 0.75 && p == a + 1) r |= 512;
  x = 3; x++; ++x; x--;
  if (x == 4 && x-- == 4 && x == 3 && --x == 2) r |= 1024;
  if (LDBL_MANT_DIG >= 64 && LDBL_EPSILON > 0 && 1 + LDBL_EPSILON != 1 && LDBL_MIN > 0
      && LDBL_MAX > 1e300 && LDBL_MAX_EXP >= DBL_MAX_EXP) r |= 2048;
  if ((double)(long double)0.1 == 0.1 && (float)2.5L == 2.5f
      && (unsigned long long)1e19L == 10000000000000000000ULL
      && (long double)-7 == -7.0L && (long long)-2.75L == -2 && (_Bool)0.25L == 1) r |= 4096;
  if (_Generic(x, long double: 1, default: 0) && _Generic(x + 1.0, long double: 1, default: 0)
      && _Generic(1.0L, long double: 1, default: 0) && _Generic(1.0l + 1, long double: 1, default: 0))
    r |= 8192;
  x = r ? 2.0L : 3;
  if (x == 2 && x > 1 && x >= 2 && x <= 2 && !(x < 2) && x != 3) r |= 16384;
  if (!zero && x && (zero || x) && !(zero && x)) r |= 32768;
  return r == 65535 ? 77 : (r & 63) + 1;
}
