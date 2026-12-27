/* __counted_by with a count of 64 bits, and indices of 64 bits (C17 6.5.2.1p2),
   also where ptrdiff_t has 32 bits. */
#include <safecc.h>
static long long sum(const int *__counted_by(n) p, long long n) {
  long long s = 0;
  for (long long i = 0; i < n; i++) s += p[i];
  return s;
}

static int at(const int *__counted_by(n) p, unsigned long long n, long long i) { return p[i] + p[n - 1]; }

static int both(const int *__counted_by(n) p, int n, long long i) { return at(p, n, i) + (int)sum(p, n); }

static int walk(const int *__counted_by(n) p, long long n) {
  int s = 0;
  while (n > 0) { s = s * 3 + *p++; n--; }
  return s;
}

int main(void) {
  int a[4] = {1, 2, 3, 4};
  return (int)sum(a, 4) + at(a, 4, 2) + both(a, 3, 1) + walk(a, 4);
}
