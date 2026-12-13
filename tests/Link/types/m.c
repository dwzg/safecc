/* Compatible types in two translation units (C17 6.2.7p1): structures that
refer to each other, a union, bit-fields, a flexible array member, a type
that only n.c completes, a function without a prototype, and functions with
a block of arguments. */
#include "h.h"
#include <stdarg.h>
struct opaque;
struct opaque *get(void);
int peek(struct opaque *o);
static int add(int a, int b) { return a + b; }
int arr[] = { 1, 2, 3 };
int main(void) {
  struct a x = { 0, 10 }; struct b y = { &x, 20 }; x.pb = &y;
  int r = many(&x, 2, 3, 4, 5, 6, 7, 8, &y, &pk);
  r += var(&x, 1, 2L, (struct b *)&y, 0);
  r += cube(2);
  r += ((unsigned long)buf % 16 == 0);
  r += apply(add, 3, 4);
  r += uu.c[0] + old(1, 2);
  r += peek(get());
  r += fl->data[1] + (int)BLUE;
  return r;
}
