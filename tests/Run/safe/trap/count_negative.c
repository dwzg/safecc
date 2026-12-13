/* A count that is negative. */
#include <safecc.h>
static int first(const int *__counted_by(n) p, int n) { return n > 0 ? p[0] : 0; }
int main(void) { int a[3] = {1, 2, 3}; int k = -1; return first(a, k); }
