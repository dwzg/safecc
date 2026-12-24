/* One past the end, with a count that is not 0. */
#include <safecc.h>
static int f(const int *__counted_by(n) p, int n) { return n ? p[0] : 0; }
int main(void) { int a[4] = {0}; return f(a + 4, 1); }
