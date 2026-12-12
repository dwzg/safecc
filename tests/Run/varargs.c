// rv32: no executable (64-bit integers in registers are not supported there)
/* Functions with a variable number of arguments (C17 6.7.6.3p9, 6.5.2.2p7,
   7.16): the default argument promotions, arguments of integer, pointer
   and structure type, va_copy, a va_list passed on by value and by
   address, a second va_start, recursion, calls through pointers. */
#include <stdarg.h>
struct big { int a[10]; long long l; };
struct big mk(int n, ...) {
  struct big b = { {0}, 0 };
  va_list ap; va_start(ap, n);
  for (int i = 0; i < n; i++) { struct big x = va_arg(ap, struct big); for (int j = 0; j < 10; j++) b.a[j] += x.a[j]; b.l += x.l; }
  va_end(ap);
  return b;
}
static int step(va_list *ap) { return va_arg(*ap, int); }
static int two(int n, ...) { va_list ap; int r; va_start(ap, n); r = step(&ap); r = r * 10 + step(&ap); va_end(ap); return r; }
static int rec(int n, ...) { va_list ap; int r; va_start(ap, n); r = va_arg(ap, int); va_end(ap); return n == 0 ? r : rec(n - 1, r + n); }
static unsigned us(int n, ...) { va_list ap; va_start(ap, n); unsigned r = va_arg(ap, unsigned); char *s = va_arg(ap, char *); va_end(ap); return r + s[0]; }
static int twice(int n, ...) { va_list ap; int r = 0; va_start(ap, n); r += va_arg(ap, int); va_end(ap); va_start(ap, n); r += va_arg(ap, int); va_end(ap); return r; }
int ext(int, ...);
int ext(int n, ...) { return n; }
static int first(void) {
  struct big x = { {1,2,3,4,5,6,7,8,9,10}, 7 };
  struct big y = mk(3, x, x, x);
  unsigned char uc = 200; signed char sc = -1; short sh = -2; _Bool bo = 1;
  int r = y.a[9] + (int)y.l;
  r += two(0, 4, 2);
  r += rec(3, 1);
  r += us(0, -1 + 2, (void *)"A") ;
  r += rec(0, uc) + rec(0, sc) + rec(0, sh) + rec(0, bo);
  r += twice(0, 9);
  r += ext(2);
  return r % 256;
}

struct pt { int x; long long y; char c; };

static int sum(int n, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, n);
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  va_end(ap);
  return s;
}

static long vsum(int n, va_list ap) {
  long s = 0;
  while (n--) s += va_arg(ap, long);
  return s;
}

static long lsum(int n, ...) {
  va_list ap, aq;
  long a, b;
  va_start(ap, n);
  va_copy(aq, ap);
  a = vsum(n, ap);
  b = vsum(n, aq);
  va_end(ap);
  va_end(aq);
  return a == b ? a : -1;
}

static int mixed(const char *fmt, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, fmt);
  for (; *fmt; fmt++) {
    switch (*fmt) {
    case 'i': s += va_arg(ap, int); break;
    case 'u': s += (int)(va_arg(ap, unsigned) % 7); break;
    case 'p': s += *va_arg(ap, int *); break;
    case 's': { struct pt p = va_arg(ap, struct pt); s += p.x + (int)p.y + p.c; break; }
    case 'c': s += va_arg(ap, int); break;
    }
  }
  va_end(ap);
  return s;
}

int main(void) {
  int r = 0, v = 5;
  struct pt p = { 3, 4, 5 };
  char ch = 2;
  short sh = -3;
  int (*fp)(int, ...) = sum;
  r += sum(0);
  r += sum(3, 1, 2, 3);
  r += fp(10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10) % 50;
  r += (int)lsum(2, 10L, 20L);
  r += mixed("ipsuc", 1, &v, p, 10u, ch);
  r += mixed("");
  r += sh;
  r += sum(2, sum(2, 1, 2), sum(1, 4));
  r += first();
  return r % 256;
}
