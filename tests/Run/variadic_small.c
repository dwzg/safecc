/* Arguments of floating types and small structures after the named ones
   (C17 6.5.2.2p6, 7.16.1.1): a float is passed as a double. */
#include <stdarg.h>
struct pair { short a; signed char b; };
union word { int i; unsigned u; };
static double sum(const char *f, ...) {
  va_list ap;
  double s = 0;
  va_start(ap, f);
  for (; *f; f++)
    if (*f == 'd') s += va_arg(ap, double);
    else if (*f == 'i') s -= va_arg(ap, int);
    else if (*f == 'w') { union word w = va_arg(ap, union word); s += w.i; }
    else { struct pair p = va_arg(ap, struct pair); s += p.a * 2 + p.b; }
  va_end(ap);
  return s;
}
static struct pair mk(int n, ...) {
  va_list ap;
  struct pair p = { 0, 0 };
  va_start(ap, n);
  while (n-- > 0) { struct pair q = va_arg(ap, struct pair); p.a = (short)(p.a + q.a); p.b = q.b; }
  va_end(ap);
  return p;
}
int main(void) {
  float f = 1.5f;
  struct pair p = { 10, -4 };
  union word w = { 9 };
  double r = sum("dididpw", 0.25, 3, f, 4, 100.0, p, w);
  r += sum("ppd", mk(2, p, p), mk(0), 1.0 / 4);
  return (int)(r * 2);
}
