/* The rest of an array from an element that it does not have (C17 6.5.6p8). */
#include <safecc.h>
static int sum(const int *__counted_by(n) p, int n) {
  int s = 0;
  while (n-- > 0) s += *p++;
  return s;
}
static int tail(const int *__counted_by(n) p, int n, int i) { return sum(p + i, n - i); }
int main(void) { int a[4] = {1, 2, 3, 4}; return tail(a, 4, 2) + tail(a, 4, 5); }
