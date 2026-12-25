/* More elements than the array has from that one on (C17 6.5.6p8). */
#include <safecc.h>
static int f(const int *__counted_by(n) p, int n) { return p[n - 1]; }
int main(void) { int a[4] = {0}; return f(&a[2], 3); }
