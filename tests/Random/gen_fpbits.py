# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""C programs that put bit patterns through the operations on floating types, for
scripts/difftest-gcc-riscv.sh.

Usage: gen_fpbits.py FROM TO DIR [ROUNDS]   (one program per seed, DIR/fNNNNN.c)

Patterns with an exponent where something changes (zeros, subnormal numbers, infinities, NaNs, the
limits of the integer types, one half of the last place) and random ones, for float, double and
long double (IEC 60559 binary32, 64, 128): each arithmetic and comparison operator, ++, -- and
compound assignments, the conversions between the types and from and to integers where the
type has the value (C17 6.3.1.4, 6.3.1.5, Annex F). main returns a checksum of the encodings, in
which all NaNs are one.
"""
import sys,os
T='''typedef unsigned u32; typedef unsigned long long u64; typedef long long i64;
union F { float f; u32 w; }; union D { double d; u32 w[2]; }; union Q { long double q; u32 w[4]; };
static u32 h = 2166136261u, s = %du;
static void mix(u32 v) { h = (h ^ v) * 16777619u; h ^= h >> 13; }
static u32 rnd(void) { s ^= s << 13; s ^= s >> 17; s ^= s << 5; return s; }
/* an exponent field near one of the places where something changes */
static u32 pick(u32 bias, u32 max) { u32 r = rnd(), k = r >> 8 & 7, d = r >> 16 & 3;
  switch (r & 15) { case 0: return 0; case 1: return max; case 2: return 1 + d; case 3: return max - 1 - d; case 4: return bias + 31 + d; case 5: return bias + 62 + d; case 6: return bias - 1 + d;
    case 7: return bias + 23 + d; case 8: return bias + 51 + d; case 9: return bias + 111 + d; case 10: return bias - 24 - d; default: return bias + (k * 5 + d) - 16; } }
static u32 frac(void) { u32 r = rnd(); switch (r & 7) { case 0: return 0; case 1: return 0xffffffffu; case 2: return 1; case 3: return 0x80000000u; case 4: return 1u << (r >> 8 & 31); case 5: return 0xffffffffu << (r >> 8 & 31); default: return rnd(); } }
static float rf(void) { union F x; x.w = (rnd() & 1) << 31 | (pick(127, 255) & 255) << 23 | frac() >> 9; return x.f; }
static double rd(void) { union D x; x.w[1] = (rnd() & 1) << 31 | (pick(1023, 2047) & 2047) << 20 | frac() >> 12; x.w[0] = frac(); return x.d; }
static long double rq(void) { union Q x; x.w[3] = (rnd() & 1) << 31 | (pick(16383, 32767) & 32767) << 16 | frac() >> 16; x.w[2] = frac(); x.w[1] = frac(); x.w[0] = frac(); return x.q; }
static void mf(float f) { union F x; if (f != f) { mix(7); return; } x.f = f; mix(x.w); }
static void md(double f) { union D x; if (f != f) { mix(8); return; } x.d = f; mix(x.w[0]); mix(x.w[1]); }
static void mq(long double f) { union Q x; if (f != f) { mix(9); return; } x.q = f; mix(x.w[0]); mix(x.w[1]); mix(x.w[2]); mix(x.w[3]); }
static void ml(u64 v) { mix((u32)v); mix((u32)(v >> 32)); }
static u64 ru(void) { u32 r = rnd(); u64 v = (u64)frac() << 32 | frac(); return v >> (r & 63); }
#define OPS(T, r, m) { T a = r(), b = r(), c = a; m(a + b); m(a - b); m(a * b); m(a / b); m(-a); mix((a < b) | (a <= b) << 1 | (a > b) << 2 | (a >= b) << 3 | (a == b) << 4 | (a != b) << 5 | (!a) << 6 | (a && b) << 7); \\
  c += b; m(c); c *= a; m(c); c -= 1; m(c); m(c++); m(--c); m((T)(i64)ru()); m((T)ru()); m((T)(int)rnd()); m((T)rnd()); m((T)(short)rnd()); m((T)(_Bool)a); \\
  if (a > -9.2e18L && a < 9.2e18L) ml((u64)(i64)a); if (a > -1 && a < 1.84e19L) ml((u64)a); if (a > -2147483648.0L && a < 2147483647.0L) mix((u32)(int)a); if (a > -1 && a < 4294967295.0L) { mix((u32)a); mix((u32)(unsigned long)a); } if (a > -1 && a < 255) mix((unsigned char)a); if (a > -128 && a < 127) mix((u32)(signed char)a); }
int main(void) {
  int i;
  for (i = 0; i < %d; i++) {
    OPS(float, rf, mf) OPS(double, rd, md) OPS(long double, rq, mq)
    { float f = rf(); double d = rd(); long double q = rq(); mf((float)d); mf((float)q); md(f); md((double)q); mq(f); mq(d); mq(f + q); md(f * d); mq(d - q); mix((f < d) | (d < q) << 1 | (q == f) << 2);
      f += d; mf(f); d -= q; md(d); f *= q; mf(f); }
    { u64 u = ru(); i64 l = (i64)ru(); double d = rd(); d += u; md(d); d -= l; md(d); if (d > -9e18 && d < 9e18) { l = d; ml((u64)l); } mq(u * 1.0L); mf(u * 1.0f); mf(l + 0.5f); }
  }
  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255);
}
'''
a,b,d=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; n=int(sys.argv[4]) if len(sys.argv)>4 else 40; os.makedirs(d,exist_ok=True)
for i in range(a,b): open('%s/f%05d.c'%(d,i),'w').write(T%(i*2654435761%4294967296|1,n))
