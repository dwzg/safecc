/* A subscript of a counted pointer with the count as the index
   (C17 6.5.2.1p2, 6.5.6p8). */
#include <safecc.h>
static int last(const int *__counted_by(n) p, int n) { return p[n]; }
int main(void) { int a[3] = {1, 2, 3}; return last(a, 3); }
