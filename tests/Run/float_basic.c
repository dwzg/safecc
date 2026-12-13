/* Floating types (C17 6.2.5p10, Annex F): constants (6.4.4.2), the
   usual arithmetic conversions (6.3.1.8), conversions from and to
   integers (6.3.1.4) and between float and double (6.3.1.5), the
   operators, compound assignment, calls, initializers. Constant
   expressions are evaluated by the compiler (6.6) and must agree with
   the same operations at run time. */
#include <float.h>
#include <stdarg.h>

struct pt { float x; double y; char c; };
union bits { double d; unsigned long long u; };

static double gd = 1.0 / 3.0;                 /* folded */
static float gf = (float)(0.1 + 0.2);
static const double tab[3] = { 1.5, -2.25, 1e10 };
static struct pt gp = { 0.5f, -0.125, 'x' };
static int gi = (int)(2.75 * 4);              /* 11 */

static double sq(double x) { return x * x; }
static float halve(float x) { return x / 2; }
static double sum(int n, ...) {
  va_list ap; double s = 0;
  va_start(ap, n);
  while (n--) s += va_arg(ap, double);
  va_end(ap);
  return s;
}
static struct pt scale(struct pt p, double k) { p.x *= (float)k; p.y *= k; return p; }

int main(void) {
  int r = 0, i = 7;
  double a = 1.5, b = 0.25, third = 1.0, three = 3.0;
  float f = 3.0f;
  union bits u, v;
  struct pt p;
  unsigned char ch = 200;
  long long big = 9007199254740993LL;          /* 2^53 + 1 */

  /* arithmetic and comparison */
  double c = a * b + i;                         /* 7.375 */
  f = halve(f) + 1;                             /* 2.5f */
  c += f; c -= 0.875;                           /* 9.0 */
  if (c == 9.0 && sq(c) > 80.5 && !(c < 0) && c != 9.5 && c <= 9 && c >= 9) r += 1;
  r += (int)(c * 2.5) + (int)f;                 /* 22 + 2 */

  /* the same value at run time and from the compiler */
  u.d = third / three; v.d = gd;
  r += (u.u == v.u) + (u.u == 0x3fd5555555555555ULL);
  r += (gf == 0.3f) + (gi == 11);
  u.d = 0.1; r += (u.u == 0x3fb999999999999aULL);
  u.d = 0x1.8p1; r += (u.d == 3.0);

  /* conversions */
  r += (int)-2.9 + (int)2.9;                    /* -2 + 2 */
  r += (unsigned)3.99 + (long long)-1e3 / 500;  /* 3 - 2 */
  r += (double)big == 9007199254740992.0;       /* rounds to even */
  r += (float)16777217 == 16777216.0f;
  r += (_Bool)0.5 + (_Bool)0.0 + !0.0 + !1e-300;
  ch += 50.7;                                   /* 250.7 -> 250 */
  r += ch - 240;
  i = 7; i *= 1.5;                              /* 10 */
  r += i;
  f = 1e10; r += (double)f == 1e10f;
  r += (float)1e-50 == 0;

  /* special values */
  a = 0.0;
  b = 1.0 / a;                                  /* infinity */
  c = a / a;                                    /* NaN */
  r += (b > DBL_MAX) + (c != c) + !(c == c) + !(c < 1) + !(c >= 1) + (-b < -DBL_MAX);
  r += (1 / -a < 0) + (-a == a);
  r += (DBL_MIN / 2 > 0) + (DBL_TRUE_MIN / 2 == 0) + (DBL_MAX * 2 == b);
  r += (1.0 + DBL_EPSILON != 1.0) + (1.0 + DBL_EPSILON / 2 == 1.0);
  r += (1.0f + FLT_EPSILON != 1.0f) + (FLT_EVAL_METHOD == 0);

  /* increment, conditional, logical operators */
  a = 0.5; a++; ++a; b = a--; r += (int)(a * 2 + b);   /* 3 + 2.5 */
  r += (a ? 1 : 2) + (0.0 ? 4 : 8) + (a && 0.0) + (a || 0.0);
  c = i > 3 ? 1 : 2.5;                          /* int and double: double */
  r += (int)(c * 4);
  for (f = 0; f < 1; f += 0.25f) r++;           /* 4 */

  /* structures, arrays, calls */
  p = scale(gp, 4);
  r += (int)p.x + (int)p.y + (p.c == 'x');      /* 2 + 0 + 1 */
  r += (int)(tab[0] + tab[1] * 2) + (tab[2] == 10000000000.0);   /* -3 + 1 */
  r += (int)sum(3, 1.5, f, 2.5f);               /* float is passed as double: 5 */
  r += (int)sum(0);
  r += sizeof(float) + sizeof(double) + _Alignof(double) + sizeof(struct pt);
  return r;
}
