/* A negative subscript of a counted pointer (C17 6.5.6p8). */
#include <safecc.h>
static int at(const int *__counted_by(n) p, int n, int i) { return p[i]; }
int main(void) { int a[3] = {1, 2, 3}; return at(a, 3, -1); }
