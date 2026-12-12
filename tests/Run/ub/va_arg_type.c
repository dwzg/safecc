/* C17 7.16.1.1p2: va_arg with a type that is not that of the argument */
#include <stdarg.h>
static int f(int n, ...) { va_list ap; va_start(ap, n); long a = va_arg(ap, long); va_end(ap); return (int)a; }
int main(void) { return f(1, 5); }
