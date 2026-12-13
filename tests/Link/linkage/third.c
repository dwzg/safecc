/* Linkage (C17 6.2.2), third unit. */
#include "common.h"

static int value = 33;
static int get(void) { return value; }
static char name[] = "third";           /* another type than in the other units */

int distant = 7;

int next(void) { static int n; return ++n; }
fn address_of_next(void) { return next; }

/* a function of this name with internal linkage is in second.c */
int twice(int x) { return x + x + 1; }

int third_value(void) {
  return get() + (sizeof name == 6) + (twice(1) == 3 ? 0 : 50) + (calls == 0 ? 0 : 50);  /* 34 */
}
