/* Integer constant expressions with `sizeof` of the objects and the types
   in scope (6.6p6, 6.5.3.4p2), and typedef names in the member lists of
   structures defined in blocks (6.7.8p3). */
#include <stddef.h>

typedef struct block { struct block *next; unsigned size; char tag[6]; } block_t;
typedef unsigned char u8;
typedef enum { IDLE, BUSY = 5, DONE } state_t;
typedef int (*act)(int);
typedef struct { short x, y; } pt;

enum { HEAP = 256, CAP = 4 };
static block_t heap[HEAP / sizeof(block_t)];
static short tab[] = { 3, 1, 4, 1, 5 };
enum { NTAB = sizeof tab / sizeof tab[0] };
static int copy[NTAB + sizeof heap[0].tag];
_Static_assert(sizeof copy / sizeof copy[0] == 11, "copy");

static int twice(int v) { return 2 * v; }
static int neg(int v) { return -v; }

static int fill(int n, const pt *from) {
  struct { pt p; int d; } stack[CAP * 2];
  int top = 0, r = 0;
  stack[top].p = *from;
  stack[top++].d = n;
  while (top) {
    pt q = stack[--top].p;
    int d = stack[top].d;
    r += q.x + q.y;
    if (d) {
      stack[top].p = q;
      stack[top].p.x++;
      stack[top++].d = d - 1;
    }
  }
  return r;
}

static int pick(int x) {
  struct p { char c; int v[3]; } s, *q = &s;
  enum { A = sizeof s, B = sizeof q->v / sizeof q->v[0], C = sizeof(struct p) + 1 };
  switch (x) {
  case A: return 1;
  case B: return 2;
  case C: return 3;
  case NTAB: return 5;
  default: return 6;
  }
}

int main(void) {
  static const struct { state_t from, to; act f; u8 bytes[CAP]; } script[] = {
    { IDLE, BUSY, twice, { 1, 2 } },
    { BUSY, DONE, neg, { 3, [3] = 4 } },
    { DONE, IDLE, NULL, { 5 } },
  };
  enum { STEPS = sizeof script / sizeof script[0] };
  int seen[STEPS], r = 0;
  for (unsigned i = 0; i < STEPS; i++) {
    seen[i] = script[i].from;
    r += script[i].to;
    if (script[i].f != NULL)
      r += script[i].f(10);
    for (int j = 0; j < CAP; j++)
      r += script[i].bytes[j];
  }
  for (unsigned i = 0; i < sizeof seen / sizeof seen[0]; i++)
    r += seen[i] * 3;
  pt o = { 1, 2 };
  r += fill(3, &o) + pick(16) + 2 * pick(3) + pick(17) + pick(5) + pick(99);
  for (unsigned i = 0; i < NTAB; i++)
    copy[i] = tab[i];
  return r + copy[2] + (sizeof heap / sizeof heap[0] == HEAP / sizeof(block_t) ? 10 : 0);
}
