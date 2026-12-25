/* Conversions of a long double at the ends of the integer types, whose integral part the
   types have (C17 6.3.1.4p1). */
static int count;
static void is(int ok) { count += ok; }

int main(void) {
  long double a = 2147483647.0L, b = -2147483648.0L, c = 4294967295.0L, z = -0.5L;
  is((int)a == 2147483647);
  is((int)b == -2147483647 - 1);
  is((unsigned)c == 4294967295u);
  is((unsigned)z == 0);
  is((int)z == 0);
  is((unsigned char)(z + 255) == 254);
  is((signed char)(z - 127) == -127);
  long double p = 4611686018427387904.0L; /* 2 to the 62 */
  is((long long)(p + (p - 1024)) == 9223372036854774784ll);
  is((long long)(-p - p) == -9223372036854775807ll - 1);
  is((unsigned long long)(p + p) == 9223372036854775808ull);
  is((unsigned long long)(p + p + p + (p - 2048)) == 18446744073709549568ull);
  is((_Bool)z && !(_Bool)(z - z));
  return count;
}
