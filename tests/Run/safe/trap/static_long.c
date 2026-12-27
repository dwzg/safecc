/* An index of 64 bits for a parameter with a constant number of elements
   (C17 6.7.6.3p7, 6.5.6p8): 2^32 + 1 is checked before any conversion. */
#include <safecc.h>
static int get(const int p[static 2], long long i) { return p[i]; }
int main(void) {
  int a[2] = {1, 2};
  if (get(a, 1) != 2) return 1;
  return get(a, 4294967297);
}
