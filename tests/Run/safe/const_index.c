/* Indices that are integer constant expressions with each operator (C17 6.6p6),
   and some that are not and have a value the compiler knows. */
#include <safecc.h>
enum { N = 4 };
static int a[N] = {1, 2, 3, 4};
static int z;

static int at(const int *__counted_by(n) p, int n) { return p[n - 1]; }

int main(void) {
  int r = 0;
  r = r * 3 + a[N > 2] + a[N > 2 ? 3 : 0] + a[!0] + a[~0 & 2];
  r = r * 3 + a[sizeof(int) == 4 ? 1 : 2] + a[(1 && N) + (0 || 1)];
  r = r * 3 + a[1 || z] + a[0 && z] + a[N > 2 ? 2 : z];
  r = r * 3 + a[2.5 || z] + a[(0.5 && 2) + 1] + a[(int)2.5];
  r = r * 3 + at(a, N > 2 ? 3 : 1) + at(a, 2.5 || z);
  return r % 251;
}
