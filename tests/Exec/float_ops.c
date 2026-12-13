/* Floating point (C17 6.3.1.4, 6.3.1.5, 6.4.4.2, 6.5.5, 6.5.6, 6.5.8,
   6.5.9; IEC 60559 as in Annex F): special values of both formats in
   pairs, all operators, conversions and constants. The exit status is a
   hash of the results. */
#include <float.h>
typedef unsigned long long ull;
union d { double d; ull u; };
union f { float f; unsigned u; };

static const ull dv[] = {
  0, 0x8000000000000000ULL, 0x7ff0000000000000ULL, 0xfff0000000000000ULL, 0x7ff8000000000000ULL,
  1, 0x000fffffffffffffULL, 0x0010000000000000ULL, 0x7fefffffffffffffULL, 0x3ff0000000000000ULL,
  0x3ff0000000000001ULL, 0xbff0000000000000ULL, 0x4000000000000000ULL, 0x3fe0000000000000ULL,
  0x4340000000000000ULL, 0x43e0000000000000ULL, 0x3fd5555555555555ULL, 0x400921fb54442d18ULL,
  0xc05ec00000000000ULL, 0x3cb0000000000000ULL, 0x47efffffe0000000ULL, 0x36a0000000000000ULL
};
static const unsigned fv[] = {
  0, 0x80000000u, 0x7f800000u, 0xff800000u, 0x7fc00000u, 1, 0x007fffffu, 0x00800000u,
  0x7f7fffffu, 0x3f800000u, 0x3f800001u, 0xbf800000u, 0x40000000u, 0x3f000000u, 0x4b800000u,
  0x5f000000u, 0x3eaaaaabu, 0x40490fdbu, 0xc2f60000u, 0x33800000u
};
enum { ND = sizeof dv / sizeof dv[0], NF = sizeof fv / sizeof fv[0] };

static unsigned h = 2166136261u;
#define MIX(v) (t = (ull)(v), h = (h ^ (unsigned)(t >> 32)) * 16777619u, h = (h ^ (unsigned)t) * 16777619u)
/* the bits of a result; every NaN counts as one */
#define DB(x) (r.d = (x), r.d != r.d ? 0x7ff8000000000000ULL : r.u)
#define FB(x) (q.f = (x), q.f != q.f ? 0x7fc00000u : q.u)

int main(void) {
  ull t; union d a, b, r; union f x, y, q; int i, j;
  for (i = 0; i < ND; i++) {
    a.u = dv[i];
    MIX(DB(-a.d)); MIX(DB(+a.d)); MIX(!a.d); MIX(FB((float)a.d)); MIX(a.d ? 3 : 4);
    if (a.d > -9e18 && a.d < 9e18) { MIX((long long)a.d); MIX((int)(a.d > -2e9 && a.d < 2e9 ? a.d : 0)); }
    if (a.d > -1 && a.d < 1.8e19) MIX((ull)a.d);
    if (a.d > -1 && a.d < 4e9) MIX((unsigned)a.d);
    if (a.d > -1 && a.d < 250) MIX((unsigned char)a.d);
    MIX((_Bool)a.d);
    MIX(DB((double)(long long)dv[i])); MIX(DB((double)dv[i])); MIX(FB((float)(long long)dv[i])); MIX(FB((float)dv[i]));
    MIX(DB((double)(int)dv[i])); MIX(FB((float)(unsigned)dv[i])); MIX(DB((double)(short)dv[i]));
    for (j = 0; j < ND; j++) {
      b.u = dv[j];
      MIX(DB(a.d + b.d)); MIX(DB(a.d - b.d)); MIX(DB(a.d * b.d)); MIX(DB(a.d / b.d));
      MIX((a.d < b.d) + 2 * (a.d <= b.d) + 4 * (a.d > b.d) + 8 * (a.d >= b.d) + 16 * (a.d == b.d) + 32 * (a.d != b.d));
      MIX((a.d && b.d) + 2 * (a.d || b.d));
    }
  }
  for (i = 0; i < NF; i++) {
    x.u = fv[i];
    MIX(FB(-x.f)); MIX(!x.f); MIX(DB((double)x.f)); MIX(DB(x.f));
    if (x.f > -9e18f && x.f < 9e18f) MIX((long long)x.f);
    if (x.f > -1 && x.f < 1.8e19f) MIX((ull)x.f);
    for (j = 0; j < NF; j++) {
      y.u = fv[j];
      MIX(FB(x.f + y.f)); MIX(FB(x.f - y.f)); MIX(FB(x.f * y.f)); MIX(FB(x.f / y.f));
      MIX((x.f < y.f) + 2 * (x.f <= y.f) + 4 * (x.f > y.f) + 8 * (x.f >= y.f) + 16 * (x.f == y.f) + 32 * (x.f != y.f));
      a.u = dv[j % ND];
      MIX(DB(x.f + a.d)); MIX(DB(a.d * x.f)); MIX(x.f < a.d);
    }
  }
  /* constants */
  MIX(DB(0.1)); MIX(DB(1e308)); MIX(DB(1e-320)); MIX(DB(.5e1)); MIX(DB(5.)); MIX(DB(0x1.8p3)); MIX(DB(0x.1p-1070));
  MIX(FB(0.1f)); MIX(FB(1e38f)); MIX(FB(1e-44f)); MIX(FB(0x1.fffffep127f)); MIX(DB(123456789012345678901234567890.0));
  MIX(DB(DBL_MAX)); MIX(DB(DBL_MIN)); MIX(DB(DBL_EPSILON)); MIX(FB(FLT_MAX)); MIX(FB(FLT_MIN)); MIX(FB(FLT_EPSILON));
  MIX(DB(DBL_TRUE_MIN)); MIX(FB(FLT_TRUE_MIN));
  MIX(DBL_MANT_DIG + FLT_MANT_DIG + DBL_MAX_EXP + FLT_MIN_EXP + DBL_DIG + FLT_DIG + FLT_RADIX);
  return (int)(h % 251);
}
