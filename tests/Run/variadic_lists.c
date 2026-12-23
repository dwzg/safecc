/* Functions with a variable number of arguments (C17 6.5.2.2p6, p7, 7.16):
   more than eight arguments, 64-bit integers between narrower ones, the
   default argument promotions, the exceptions of 7.16.1.1p2, two lists at
   once, a list as a parameter, as a member and through a pointer, and calls
   in the arguments of calls. */
#include <limits.h>
#include <stdarg.h>
#include <stddef.h>

static unsigned h = 17;
static void mix(unsigned long long x) { h = h * 31u + (unsigned)(x ^ (x >> 32)); }

/* one letter for each argument */
static void vtake(const char *f, va_list ap) {
  for (; *f; f++)
    switch (*f) {
    case 'i': mix((unsigned)va_arg(ap, int)); break;
    case 'u': mix(va_arg(ap, unsigned)); break;
    case 'l': mix((unsigned long long)(long long)va_arg(ap, long)); break;
    case 'q': mix((unsigned long long)va_arg(ap, long long)); break;
    case 'Q': mix(va_arg(ap, unsigned long long)); break;
    case 'z': mix(va_arg(ap, size_t)); break;
    case 's': for (char *s = va_arg(ap, char *); s && *s; s++) mix((unsigned char)*s); break;
    case 'p': mix(*(int *)va_arg(ap, void *)); break;
    }
}
static void take(const char *f, ...) {
  va_list ap;
  va_start(ap, f);
  vtake(f, ap);
  va_end(ap);
}

/* the second list runs behind the first */
static long long lag(int n, ...) {
  va_list a, b;
  long long s = 0;
  va_start(a, n);
  va_copy(b, a);
  for (int i = 0; i < n; i++) {
    int x = va_arg(a, int);
    if (i % 2) s = s * 3 + x - va_arg(b, int);
  }
  va_end(b);
  va_end(a);
  return s;
}

/* a list started twice */
static int again(int n, ...) {
  va_list ap;
  int s = 0;
  for (int pass = 0; pass < 2; pass++) {
    va_start(ap, n);
    for (int i = 0; i < n; i++) s = s * 2 + va_arg(ap, int);
    va_end(ap);
  }
  return s;
}

/* recursion, with the list of each call its own */
static int nest(int d, ...) {
  va_list ap;
  va_start(ap, d);
  int x = va_arg(ap, int);
  int y = d ? nest(d - 1, x + 1, x * 2) : 0;
  int z = va_arg(ap, int);
  va_end(ap);
  return x + 3 * y - z;
}

struct cursor { int left; va_list ap; };
static int step(struct cursor *c) { return c->left-- > 0 ? va_arg(c->ap, int) : -1; }
static int cursors(int n, ...) {
  struct cursor c = { .left = n };
  int s = 0;
  va_start(c.ap, n);
  for (int x; (x = step(&c)) != -1; ) s = s * 5 + x;
  va_end(c.ap);
  return s;
}
static int second(va_list *ap) { (void)va_arg(*ap, int); return va_arg(*ap, int); }
static int byptr(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int r = second(&ap) * 100 + va_arg(ap, int);
  va_end(ap);
  return r;
}

/* seven named parameters, declared before it is defined */
int seven(int a, char b, short c, long long d, const char *e, unsigned f, int g, ...);

static void nothing(int *n, ...) { ++*n; }

static int pick(int c, ...) {
  va_list ap;
  va_start(ap, c);
  int r = va_arg(ap, int);
  if (c) r = va_arg(ap, int);
  va_end(ap);
  return r;
}

int main(void) {
  int v = 77, n = 0;
  signed char sc = -3; unsigned char uc = 250; short sh = -30000; unsigned short us = 65000; _Bool b = 1;
  char ch = 'x';
  struct { unsigned f : 5; int g : 7; } bits = { 21, -40 };

  take("");
  take("iiiiiiiiiiii", 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12);
  take("iqiQilqi", -1, LLONG_MIN, 2, ULLONG_MAX, 3, -4L, 1LL << 40, INT_MIN);
  take("qiqiq", 1LL, 2, 0x123456789abLL, 4, -5LL);
  take("iiiiii", sc, uc, sh, us, b, ch);
  take("ii", bits.f, bits.g);
  take("spsz", "abc", &v, (char *)0, sizeof v);
  take("ui", 5, 6u);                            /* 7.16.1.1p2: the values are in both types */
  take("sp", (void *)"yz", (void *)&v);
  mix((unsigned long long)lag(6, 10, 9, 8, 7, 6, 5));
  mix(again(3, 4, 5, 6));
  mix((unsigned)nest(3, 7, 11));
  mix(cursors(4, 1, 2, 3, 4));
  mix(cursors(0));
  mix(byptr(3, 5, 6, 7));
  mix(seven(1, 'b', -3, 1LL << 33, "e", 6u, 7, 8, "nine", 10LL));
  mix(pick(1, pick(0, 3), pick(1, 4, pick(0, 5))));
  for (int i = 0; i < 3; i++)
    mix(pick(i & 1, i, i ? 10 * i : 20));
  nothing(&n);
  nothing(&n, n, 2.0, &n);
  mix(n);
  int w = pick(1, 0, 40) + 2, x = n > 5 ? pick(0, 1) : pick(0, 2);
  mix(w * x);
  return (int)(h % 251);
}

int seven(int a, char b, short c, long long d, const char *e, unsigned f, int g, ...) {
  va_list ap;
  va_start(ap, g);
  int r = va_arg(ap, int);
  char *s = va_arg(ap, char *);
  r += s[1] + (int)va_arg(ap, long long);
  va_end(ap);
  return r + a + b + c + (int)(d >> 30) + e[0] + (int)f + g;
}
