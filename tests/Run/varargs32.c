/* Functions with a variable number of arguments (C17 7.16) without
   64-bit integers, so that the RV32 executable is checked as well. */
#include <stdarg.h>
struct pt { int x; short y; char c; };
static int sum(int n, ...) {
  va_list ap; int s = 0;
  va_start(ap, n);
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap);
  return s;
}
static int mixed(const char *fmt, ...) {
  va_list ap; int s = 0;
  va_start(ap, fmt);
  for (; *fmt; fmt++) {
    switch (*fmt) {
    case 'i': s += va_arg(ap, int); break;
    case 'p': s += *va_arg(ap, int *); break;
    case 's': { struct pt p = va_arg(ap, struct pt); s += p.x + p.y + p.c; break; }
    }
  }
  va_end(ap);
  return s;
}
int main(void) {
  int r = 0, v = 5;
  struct pt p = { 3, 4, 5 };
  r += sum(3, 1, 2, 3);
  r += mixed("ipsi", 1, &v, p, 7);
  r += sum(9, 1, 2, 3, 4, 5, 6, 7, 8, 9) + sum(0);
  return r;
}
