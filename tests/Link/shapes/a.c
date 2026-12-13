/* Two translation units (C17 5.1.1.1): this one has `main`; b.c defines
what shape.h declares. `helper` and `state` have internal linkage and are
others than b.c's (C17 6.2.2p2). */
#include "shape.h"
static int helper(int v) { return v + 1; }
static int state = 5;
int counter = 3;
int tentative;
int bump(void) { static int n; return ++n + state; }
int main(void) {
  rect r = { {1, 2}, {4, 6} };
  struct list l = { 0, 0 };
  push(&l, 3); push(&l, 4); push(&l, 5);
  int s = sum(&l);                 /* 12 */
  int a = area(&r);                /* 12 */
  bump();
  /* 12 + 12 + 6 + 2 + 2 * 7 + 7 + 1 */
  return s + a + counter + helper(1) + twice(tentative) + bump() + (names[1][0] == 't');
}
