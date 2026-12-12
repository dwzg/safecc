/* C17 7.16.1.1p2: va_arg when no argument follows the named ones */
#include <stdarg.h>
static int f(int n, ...) { va_list ap; va_start(ap, n); int a = va_arg(ap, int); va_end(ap); return a; }
int main(void) { return f(0); }
