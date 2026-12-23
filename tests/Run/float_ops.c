/* Operations on float and double (C17 6.3.1.2-6.3.1.5, 6.5): compound
   assignment with a floating operand on every side, ++ and --, NaN, signed
   zeros, subnormal numbers, conditions, arguments and results, members.
   The program returns the number of checks that hold. */
static float  f[3] = {1.5f, -2.25f, 3};
struct s { char c; double d; float g; };
static double sq(double v){ return v*v; }
static float narrow(double v){ return v; }
static int toi(double v){ return v; }
static double nan_(void){ double z = 0; return z/z; }
int main(void){
  int r = 0; struct s s = {1, 2, 3}, t = s; double *p = &t.d; int i = 7; unsigned u = 5; signed char c = 100;
  long long big = 9007199254740993LL; unsigned long long ub = 18446744073709551615ULL;
  *p *= 2.5; r += t.d == 5.0; r += s.d == 2.0;
  i += 1.9; r += i == 8; i -= 0.5; r += i == 7; i *= -1.5; r += i == -10; i /= 4.0f; r += i == -2;
  u *= 1.5; r += u == 7; c += 20.7; r += c == 120;
  ++f[1]; r += f[1] == -1.25f; --*(f+1); r += f[1] == -2.25f;
  r += (double)big == 9007199254740992.0; r += (float)ub == 18446744073709551616.0f;
  r += sq(narrow(0.1)) != sq(0.1); r += toi(-3.99) == -3;
  double n = nan_(); r += n != n; r += !(n == n); r += !(n < 1) && !(n >= 1); r += n ? 1 : 0; r += !!n; r += (_Bool)n;
  double nz = -0.0; r += !nz; r += nz == 0; r += 1/nz < 0; r += 1/(0-0.0) > 0; r += 1/(-nz) > 0;
  r += (1 ? 1 : 2.0)/2 == 0.5; r += (i < 0 ? 1.0f : 3)/2 == 0.5f; r += (i, 1.5) == 1.5;
  float d = 1e-45f; r += d > 0; r += d/2 == 0; r += 0.1f + 0.2f != 0.3; r += 3/2 + 0.5 == 1.5;
  for (double q = 0; q < 1; q += 0.25) r++;
  int cnt = 0; double w = 3; while (w) { cnt++; w -= 1; } r += cnt == 3; do w += 0.5; while (w != 2.0); r += w == 2;
  unsigned long long uu = 1.5e19; r += uu == 15000000000000000000ULL; r += (char)65.9 == 'A';
  return r;
}
