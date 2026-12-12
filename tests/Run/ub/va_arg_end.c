/* C17 7.16.1.1p2: va_arg when there is no next argument */
#include <stdarg.h>
static int f(int n, ...) { va_list ap; va_start(ap, n); int a = va_arg(ap, int); int b = va_arg(ap, int); va_end(ap); return a + b; }
int main(void) { return f(1, 5); }
