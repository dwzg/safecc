/* A count of 64 bits is checked as it is: 2^32 + 2 is more than the two
   elements of a, also where size_t has 32 bits (C17 6.5.6p8, 6.3.1.3p3). */
#include <safecc.h>
static int last(const int *__counted_by(n) p, unsigned long long n) { return p[1]; }

int main(void) {
  int a[2] = {1, 2};
  if (last(a, 2) != 2) return 1;
  unsigned long long m = 4294967298;
  return last(a, m);
}
