/* A counted pointer moved on by one element and passed with its whole
   count: the callee could reach one past the array (C17 6.5.6p8), so the
   program is not in the profile. */
#include <safecc.h>
static int g(const int *__counted_by(n) q, int n) { return q[n - 1]; }
static int f(int *__counted_by(n) p, int n) { return g(p + 1, n); }
int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }
