/* An element of a counted pointer reached by pointer arithmetic with an
   index that is not checked (C17 6.5.6p8). */
#include <safecc.h>
static int f(const int *__counted_by(n) p, int n) { const int *q = p + 1; return *q; }
int main(void) { int a[2] = {1, 2}; return f(a, 2); }
