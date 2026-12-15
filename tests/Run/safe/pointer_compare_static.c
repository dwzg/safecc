/* Pointers compared with the address of an object of static storage
   duration, of a part of one, or of a part of what a pointer points to
   (C17 6.5.9p6). Such an object is live while the function runs
   (6.2.4p2, p3), so neither pointer is indeterminate. */
#include <stddef.h>

struct pair { int lo; int hi; };

static int counters[4];
static const int table[3] = {10, 20, 30};
static struct pair range = {1, 9};
static int other;

/* which counter p points to, or -1 */
static int which(const int *p) {
  for (int i = 0; i < 4; i++)
    if (p == &counters[i]) return i;
  return -1;
}

static int in_table(const int *p) {
  return p == table || p == &table[1] || &table[2] == p;
}

/* whether p is the lower bound of r */
static int is_lo(const struct pair *r, const int *p) {
  return p == &r->lo;
}

static void bump(int *p) {
  if (p != &other)
    *p = *p + 1;
}

int main(void) {
  int r = 0;
  r += which(&counters[2]);           /* 2 */
  r += which(&other) + 1;             /* 0 */
  r += in_table(&table[1]) * 4;       /* 4 */
  r += in_table(NULL) * 8;            /* 0 */
  r += is_lo(&range, &range.lo) * 16; /* 16 */
  r += is_lo(&range, &range.hi) * 32; /* 0 */
  bump(&counters[1]);
  bump(&other);
  r += counters[1] * 64 + other;      /* 64 */
  return r;                           /* 86 */
}
