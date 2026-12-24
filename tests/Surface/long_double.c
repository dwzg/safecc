/* `long double` (binary128, 6.2.5p10, F.2) in the proved fragment: objects,
   members of structures and unions, elements of arrays, parameters, results,
   constants, initializers, automatic and static, conversions, operators and
   conditions. gcc for aarch64, whose `long double` has the same format,
   returns 0 too. */
typedef long double Q;
struct s { char c; Q x; int n; };
union u { Q q; unsigned long long w[2]; unsigned char b[16]; };
static Q g = 1.5L, h[3] = {1, 2.5}, z;
static struct s gs = {1, 2.0L / 3, 3};
static Q third = 1.0L / 3 + (long double)2;
static double dd = 1.0L / 4;
static int ii = (int)(2.9L);
static Q add(Q a, Q b) { return a + b; }
static Q pick(int c, Q a, int b) { return c ? a : b; }
static struct s mk(Q x) { struct s r = {.x = x}; return r; }
int main(void) {
  Q a = 1.0L, b = 3, c = a / b;
  if (c * 3 != 1.0L && c * 3 == 1) return 1;
  if (g != 1.5 || h[0] != 1 || h[1] != 2.5f || h[2] || z) return 2;
  if (gs.c != 1 || gs.x != 2.0L / 3 || gs.n != 3) return 3;
  if (third != 1.0L / 3 + 2 || dd != 0.25 || ii != 2) return 4;
  if (add(a, 2) != 3 || add(1.5f, 2u) != 3.5L) return 5;
  if (pick(1, 2.5, 7) != 2.5L || pick(0, 2.5, 7) != 7) return 6;
  struct s t = mk(-c), t2 = t;
  if (t2.x != -c || t.c || t.n || !(t2.x < 0) || t2.x >= 0) return 7;
  union u v; v.q = 1; 
  if (v.w[0] != 0 || v.w[1] != 0x3fff000000000000ULL || v.b[15] != 0x3f) return 8;
  Q *p = &h[1]; *p = *p + 1; p++; *p = -*p - 4;
  if (h[1] != 3.5 || h[2] != -4) return 9;
  if ((int)h[2] != -4 || (unsigned)h[1] != 3 || (_Bool)h[2] != 1 || (float)c != (float)(1.0 / 3)) return 10;
  if (!(a && !z) || (z || a) != 1 || (a ? 1 : 2) != 1 || !!z) return 11;
  while (a < 10) a = a * 2;
  if (a != 16) return 12;
  Q nan = z / z, inf = 1 / z;
  if (nan == nan || !(nan != nan) || inf != inf || inf < 1e4000L || -inf > 0) return 13;
  Q arr[2][2] = {{1}, {2, 3.5L}};
  if (arr[0][1] != 0 || arr[1][1] != 3.5 || mk(2).x != 2) return 14;
  static Q cnt = 2; cnt = cnt + 1;
  if (cnt != 3 || (1, c) != c || (a = b, a) != 3 || (long long)9007199254740993.0L != 9007199254740993LL) return 15;
  return (int)(c * 6 + (Q){1.5L} * 2 - 4) - 1;
}
