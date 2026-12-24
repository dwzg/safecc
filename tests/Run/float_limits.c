/* The least and the largest values of floating types whose integral part an
   integer type has (C17 6.3.1.4p1): the conversions are defined, and pass the
   run-time checks (--checked). The numbers are exact in every format of
   long double. */
static int same(long long x, long long y) { return x == y; }
int main(void) {
  volatile int one = 1;
  long double q[] = {2147483647.5L, -2147483648.5L, 4294967295.5L, -0.875L, 127.75L, -128.75L, 255.5L, 65535.25L,
                     9223372036854774784.0L, -9223372036854775808.0L, 18446744073709549568.0L};
  double d[11]; float f[] = {2147483520.0f, -2147483648.0f, 4294967040.0f, -0.875f, 127.75f, -128.75f, 255.5f};
  for (int i = 0; i < 11; i++) { q[i] *= one; d[i] = q[i]; }
  if ((int)q[0] != 2147483647 || (int)q[1] != -2147483647 - 1 || (unsigned)q[2] != 4294967295u || (unsigned)q[3]) return 1;
  if ((signed char)q[4] != 127 || (signed char)q[5] != -128 || (unsigned char)q[6] != 255 || (unsigned short)q[7] != 65535) return 2;
  if (!same((long long)q[8], 9223372036854774784LL) || !same((long long)q[9], -9223372036854775807LL - 1)) return 3;
  if ((unsigned long long)q[10] != 18446744073709549568ULL || (unsigned long long)q[3] || !(_Bool)q[3]) return 4;
  if ((int)d[0] != 2147483647 || (int)d[1] != -2147483647 - 1 || (unsigned)d[2] != 4294967295u || (unsigned)d[3]) return 5;
  if ((signed char)d[4] != 127 || (signed char)d[5] != -128 || (unsigned char)d[6] != 255 || (unsigned short)d[7] != 65535) return 6;
  if (!same((long long)d[8], 9223372036854774784LL) || !same((long long)d[9], -9223372036854775807LL - 1)) return 7;
  if ((unsigned long long)d[10] != 18446744073709549568ULL) return 8;
  if ((int)f[0] != 2147483520 || (int)f[1] != -2147483647 - 1 || (unsigned)f[2] != 4294967040u || (unsigned)f[3]) return 9;
  if ((signed char)f[4] != 127 || (signed char)f[5] != -128 || (unsigned char)f[6] != 255) return 10;
  int n = 7; n *= q[4]; n -= 0.5L; enum { E = (int)2.9 }; static int s = (int)-7.75L;
  return n + E + s - 888;
}
