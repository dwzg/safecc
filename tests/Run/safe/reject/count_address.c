/* The address of the parameter that counts the elements of another is
   passed on. */
#include <safecc.h>
static void set(int *q) { *q = 5; }
static int f(const int *__counted_by(n) p, int n) { set(&n); return p[4]; }
int main(void) { int a[3] = {1, 2, 3}; return f(a, 3); }
