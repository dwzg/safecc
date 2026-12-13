/* The parameter that counts the elements of another is assigned. */
#include <safecc.h>
static int f(const int *__counted_by(n) p, int n) { n = 5; return p[4]; }
int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }
