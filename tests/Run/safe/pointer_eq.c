/* Pointers compared with each other in the safe profile (C17 6.5.9p6):
   equal where they point to the same object, or are both null. */
#include <stddef.h>

struct pair { int a; int b; };

static int same(const int *p, const int *q) { return p == q; }

static void swap(int *p, int *q) {
  if (p != q) {
    int t = *p;
    *p = *q;
    *q = t;
  }
}

static int count(const int *p, const int *q, const int *r) {
  return (p == q) + (q == r) + (p == r);
}

/* *dst += *src, also where both name one object */
static void add(int *dst, const int *src) {
  if (dst == src)
    *dst = *dst * 2;
  else
    *dst = *dst + *src;
}

int main(void) {
  int x = 3, y = 5;
  struct pair s = {1, 2};
  int a[2] = {7, 8};
  int r = same(&x, &x) + same(&x, &y) * 2 + same(&s.a, &s.b) * 4 + same(&a[0], a) * 8; /* 9 */
  swap(&x, &y);
  r += x * 10;                                             /* 59 */
  swap(&x, &x);
  r += x;                                                  /* 64 */
  r += count(&y, &y, NULL) + count(NULL, NULL, NULL) * 10; /* 95 */
  add(&x, &x);                                             /* x = 10 */
  add(&y, &x);                                             /* y = 13 */
  return r + x + y;                                        /* 118 */
}
