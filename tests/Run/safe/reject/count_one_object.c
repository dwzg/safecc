/* The address of one object passed for two elements. */
#include <safecc.h>
static int f(const int *__counted_by(n) p, int n) { return p[n - 1]; }
int main(void) { int x = 1; return f(&x, 2); }
