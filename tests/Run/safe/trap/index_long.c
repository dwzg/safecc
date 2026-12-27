/* An index of 64 bits is checked before it is converted to ptrdiff_t: 2^32 + 1
   is no index of p, also where ptrdiff_t has 32 bits (C17 6.5.6p8, 6.3.1.3p3). */
#include <safecc.h>
static int get(const int *__counted_by(n) p, int n, long long i) { return p[i]; }

int main(void) {
  int a[2] = {1, 2};
  if (get(a, 2, 1) != 2) return 1;
  return get(a, 2, 4294967297);
}
