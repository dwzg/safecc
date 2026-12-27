/* long double as IEC 60559 binary128 (RISC-V ELF psABI): series, Newton steps, a linear system, decimal digits of e and pi,
   conversions to and from 64 bits. The checksum is that of gcc 14 for RV32 and RV64. The exit status is 0 if it is the same,
   and where long double has another format. */
#include <float.h>
#if LDBL_MANT_DIG != 113
int main(void) { return 0; }
#else
typedef long double ld; typedef unsigned long long u64; typedef long long i64;
static unsigned h = 17; static void mix(u64 v) { h = (h ^ (unsigned)v) * 16777619u; h = (h ^ (unsigned)(v >> 32)) * 16777619u; }
static ld fabs_(ld x) { return x < 0 ? -x : x; }
static ld sqrt_(ld x) { ld r = x > 1 ? x : 1; int i; for (i = 0; i < 200; i++) { ld n = (r + x / r) / 2; if (n == r) break; r = n; } return r; }
static ld atan_inv(int n) { ld s = 0, p = 1.0L / n; int k; for (k = 0; fabs_(p) > 1e-40L; k++) { s += (k & 1 ? -p : p) / (2 * k + 1); p /= (ld)n * n; } return s; }
static ld exp_(ld x) { ld s = 1, t = 1; int i; for (i = 1; i < 60; i++) { t *= x / i; s += t; } return s; }
static void digits(ld x, int n) { int i; mix((u64)x); x -= (ld)(u64)x; for (i = 0; i < n; i++) { x *= 10; mix((unsigned)(int)x); x -= (int)x; } }
static float ff(float a, ld b, double c, int d, i64 e) { return (float)(a * b - c / d + e); }
struct p { float f; ld l; double d; i64 i; }; static struct p mk(int i) { struct p r; r.f = (float)i / 3; r.l = r.f * (ld)i; r.d = (double)(r.l - i); r.i = (i64)(r.l * 1e6L); return r; }
int main(void) { ld pi = 16 * atan_inv(5) - 4 * atan_inv(239), e = exp_(1); ld a[4][5]; int i, j, k; u64 u; i64 s; struct p q[5];
  digits(pi, 30); digits(e, 30); digits(sqrt_(2), 30); digits(sqrt_(1e30L + 1), 8); if ((int)(pi * 1000) != 3141 || (int)(e * 1000) != 2718) return 1;
  for (i = 0; i < 4; i++) for (j = 0; j < 5; j++) a[i][j] = 1.0L / (i + j + 1) + (i == j);
  for (k = 0; k < 4; k++) { for (i = 0; i < 4; i++) if (i != k) { ld f = a[i][k] / a[k][k]; for (j = k; j < 5; j++) a[i][j] -= f * a[k][j]; } }
  for (i = 0; i < 4; i++) digits(fabs_(a[i][4] / a[i][i]), 25);
  for (u = 1; u; u = u * 3 + (u >> 60 ? 0 : 1)) { ld x = u; double d = (double)u; float f = (float)u; mix((u64)x); if ((u64)x != u) return 2; mix((u64)(d / 2)); mix((u64)(f / 4)); s = (i64)u; x = s; if ((i64)x != s) return 3; d = (double)s; mix((u64)(i64)(d / 2)); f = (float)s; mix((u64)(i64)(f / 2)); if (u >> 62) break; }
  for (i = 0; i < 5; i++) q[i] = mk(i * 7 - 9); for (i = 0; i < 5; i++) { q[i].l += q[(i + 1) % 5].d; q[i].d *= q[i].f; mix((u64)q[i].i); mix((u64)(i64)(q[i].l * 1000)); mix((u64)(i64)(q[i].d * 1000)); }
  mix((u64)(i64)ff(1.5f, 2.25L, 1e3, -7, 123456789012LL)); { ld z = 0; ld inf = 1 / z, nan = inf - inf; mix((nan != nan) + 2 * (inf > 1e4000L) + 4 * (-inf < 0) + 8 * !(nan < 1)); }
  { ld x = 1e-4940L; int n = 0; while (x > 0) { x /= 2; n++; } mix((unsigned)n); x = 1; for (n = 0; x < 1e4000L; n++) x *= 1e10L; mix((unsigned)n); }
  return h == 0xd5c4a7bau ? 0 : 3; }
#endif
