/* Objects, members, elements, parameters and results of the type long double in
   the safe profile, and pointers to them; the values are exact in every format of the
   type (C17 6.2.5p10). */
struct s { long double v; int k; double d; };
static long double g[3] = {1.5L, 2.5L, 1e30L};
static struct s t[2];

static long double next(const long double *p) { return *p + 1; }
static long double half(long double x) { return x / 2; }
static void split(long double x, long double *whole, long double *rest) {
  *whole = (long double)(long)x;
  *rest = x - (long double)(long)x;
}
static struct s make(long double v) { struct s x = {v, 1, 0.25}; return x; }

int main(void) {
  struct s x = {2.0L, 3, 0.5};
  long double sum = 0, a[2] = {1, 2}, w, r;
  for (int i = 0; i < 3; i++) sum += i < 2 ? g[i] : 0;
  x.v *= x.d; x.v++; sum -= x.v; --sum;
  a[1] = half(sum); a[0] = next(&a[1]) - x.k;
  split(-5.75L, &w, &r);
  t[1] = make(a[1]); t[x.k - 2].v += 0.5f; t[1].v--;
  float f = (float)a[0]; double d = (double)sum;
  long l = (long)sum; unsigned u = (unsigned)d; _Bool b = sum;
  if (sum > a[0] && a[1] <= sum && !(sum != sum)) f += 1;
  long double c = -sum; c = c < 0 ? -c : c;
  const long double *best = &g[0];
  for (const long double *p = g; p != g + 3; p++) if (*p > 1e20L) c += 1;
  int n = (int)(f + d) + (int)l + (int)u + b + (int)(c == sum + 1) + (int)*best;
  return n + (w == -5) * 10 + (r == -0.75L) * 20 + (int)(t[1].v * 8);
}
