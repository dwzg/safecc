/* A counted pointer moved on by one element when its count is 0: the move
   would leave the array (C17 6.5.6p8), and is checked against the count. */
#include <safecc.h>
static int g(const int *__counted_by(n) q, int n) { return n > 0 ? q[0] : 0; }
static int f(int *__counted_by(n) p, int n) { return g(p + 1, n - 1); }
int main(void) { int a[3] = {1, 2, 3}; return f(a, 0); }
