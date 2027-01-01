/* Pointers to functions that take a variable number of arguments (C17 6.7.6.3p9, 6.5.2.2p7). */
#include <stdarg.h>

typedef int (*log_fn)(const char *fmt, ...);

static int last;
static int sum(const char *fmt, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, fmt);
  for (; *fmt; fmt++) {
    if (*fmt == 'd') s += va_arg(ap, int);
    else if (*fmt == 'l') s += (int)va_arg(ap, long long);
    else if (*fmt == 'f') s += (int)va_arg(ap, double);
    else s += *va_arg(ap, int *);
  }
  va_end(ap);
  last = s;
  return s;
}
static int none(const char *fmt, ...) { (void)fmt; return 1; }

struct logger { int level; log_fn write; int (*raw)(const char *, ...); };
static struct logger logger = { 1, sum, none };
static log_fn const table[2] = { none, sum };

static double twice(double (*f)(int n, ...), int v) { return f(v) + f(v, 1, 2.0); }
static double half(int n, ...) { return n / 2.0; }

static int through(const struct logger *l, int k) {
  return l->write("dd", k, 1) + l->raw("x") + (*l->write)("");
}

int main(void) {
  int (*f)(const char *, ...) = sum;
  int seven = 7, r = 0;
  char c = 2;
  float h = 3.5f;
  r += f("dlfp", c, 4LL, h, &seven);       /* 16 */
  r += through(&logger, 5);                /* 7 */
  r += table[1]("d", 3) + table[0]("d");   /* 4 */
  r += (int)twice(half, 7);                /* 7 */
  r += ((log_fn)f)("dd", 3, 4);            /* 7 */
  r += last == 7 && f == table[1];         /* 1 */
  return r;
}
