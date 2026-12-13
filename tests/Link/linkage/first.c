/* Linkage (C17 6.2.2), first unit: `main`, and identifiers with internal
linkage that the other units have too. */
#include "common.h"

static int value = 11;                  /* internal: 6.2.2p3 */
static int get(void) { return value; }
static const char *const name = "first";

int shared;                             /* tentative definition, 6.9.2p2 */
int first_value(void) { return get() + (name[0] == 'f'); }      /* 12 */

/* a declaration with internal linkage is visible: `extern` keeps it (6.2.2p4) */
static int hidden = 5;
static int see(void) { extern int hidden; return hidden; }

/* no declaration is visible: external linkage, the object of third.c */
static int far(void) { extern int distant; return distant; }

int main(void) {
  int r = 0;
  if (first_value() != 12) r |= 1;
  if (second_value() != 23) r |= 2;
  if (third_value() != 34) r |= 4;
  /* one function `next`, with one object behind it */
  if (next() != 1 || next() != 2) r |= 8;
  if (address_of_next() != next) r |= 16;
  /* `count` and `calls` are of this unit: the others have called theirs */
  if (count() != 1 || count() != 2 || calls != 2) r |= 32;
  if (see() != 5 || far() != 7) r |= 64;
  if (shared != 3 || word[1] != 'h') r |= 128;
  return r == 0 ? 42 : r;
}
