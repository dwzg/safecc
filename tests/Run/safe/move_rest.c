/* The rest of a counted array as an argument: `f(p, n)` once p and n have moved,
   and `f(p + i, n - i)` for a count that is not constant (C17 6.5.6p8). */
#include <safecc.h>

static int sum(const int *__counted_by(n) p, unsigned n) {
  int s = 0;
  while (n) { s += *p; p++; n--; }
  return s;
}
static int chunks(const int *__counted_by(n) p, unsigned n) {
  int s = 0;
  while (n >= 2) { s += sum(p, 2) * 2; p += 2; n -= 2; }
  return s + sum(p, n);
}
static int hash(const unsigned char *__counted_by(n) p, int n) {
  int s = 0;
  while (n-- > 0) s = (s * 31 + *p++) % 1009;
  return s;
}
static int skip(const unsigned char *__counted_by(n) p, int n, int k) {
  return 0 <= k && k <= n ? hash(p + k, n - k) : 0;
}

int main(void) {
  int a[5] = {1, 2, 3, 4, 5};
  static unsigned char b[10];
  unsigned char *w = b;
  for (int i = 0; i < 25; i++) {
    *w++ = (unsigned char)i;
    if (w == b + 10) w = b;
  }
  return (chunks(a, 5) + skip(b, 10, 3) + skip(b, 10, 10) + skip(b, 10, 11)) % 251;
}
