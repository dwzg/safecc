/* An array passed for more elements than it has: the function would be
   free to read them (C17 6.5.6p8). */
#include <safecc.h>
static int first(const int *__counted_by(n) p, int n) { return p[0]; }
int main(void) { int a[3] = {1, 2, 3}; return first(a, 4); }
