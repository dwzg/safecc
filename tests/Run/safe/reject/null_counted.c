/* A null pointer passed for a pointer that points to one element at
   least (C17 6.3.2.3p3, 6.5.6p8). */
#include <stddef.h>
#include <safecc.h>
static int first(const int *__counted_by(n) p, int n) { return p[0]; }
int main(void) { return first(NULL, 1); }
