/* A pointer declared with __counted_by assigned (C17 6.5.16.1): it would
   no longer point to the elements its count says; not in the profile. */
#include <safecc.h>
static int f(int *__counted_by(n) p, int n, int *q) {
  p = q;
  return n > 0 ? p[0] : 0;
}
int main(void) { int a[2] = {1, 2}; int x = 3; return f(a, 2, &x); }
