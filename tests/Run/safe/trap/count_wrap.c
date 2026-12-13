/* A count that does not fit the parameter's type: 259 is 3 as an unsigned
   char (C17 6.3.1.3p2), and the array has two elements. */
#include <safecc.h>
static int first(const int *__counted_by(n) p, unsigned char n) { return p[0]; }
int main(void) { int a[2] = {1, 2}; int k = 259; return first(a, k); }
