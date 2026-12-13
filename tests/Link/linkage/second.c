/* Linkage (C17 6.2.2), second unit. */
#include "common.h"

static int value = 22;                  /* another object than first.c's */
static int get(void) { return value; }
static const char *const name = "second";

/* declared with internal linkage, then without a storage-class specifier:
the function keeps internal linkage (6.2.2p5) */
static int twice(int);
int twice(int x) { return 2 * x; }

int second_value(void) {
  shared += count() + count();          /* this unit's count: 1 + 2 */
  return get() + (name[0] == 's') + (twice(calls) == 4 ? 0 : 50);  /* 23 */
}

const char *const word = "three";
