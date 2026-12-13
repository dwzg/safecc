/* A pointer to one object passed for two elements. */
#include <safecc.h>
static int f(const int *__counted_by(n) p, int n) { return p[n - 1]; }
static int g(const int *p) { return f(p, 2); }
int main(void) { int a[2] = {1, 2}; return g(a); }
