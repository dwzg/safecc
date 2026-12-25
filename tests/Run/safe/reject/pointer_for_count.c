/* A pointer parameter, which is null in one call, passed for a pointer that
   points to one element at least (C17 6.3.2.3p3, 6.5.6p8). */
#include <safecc.h>
static int first(const int *__counted_by(n) p, int n) { return p[0]; }
static int g(const int *p) { return first(p, 1); }
int main(void) { int x = 1; return g(&x) + g(0); }
