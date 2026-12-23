/* offsetof of <stddef.h> where C17 asks for an integer constant expression
   (7.19p3, 6.6p6): static assertions (6.7.10), sizes of arrays (6.7.6.2p1),
   enumerators (6.7.2.2p2), sizes in initializers; of nested members, of
   elements of member arrays, of members of anonymous structures and of
   unions (6.7.2.1p13, p15, p16). */
#include <stddef.h>

struct pair { char tag; short val[3]; };
typedef struct {
  unsigned char kind;
  struct pair in[2];
  union { long long wide; unsigned char bytes[8]; } u;
  struct { short a; struct { char b, c; }; };
  volatile unsigned reg;
  double d;
} rec;

_Static_assert(offsetof(rec, kind) == 0, "first member");
_Static_assert(offsetof(struct pair, val) == 2, "after padding");
_Static_assert(offsetof(struct pair, val[2]) == 6, "an element");
_Static_assert(offsetof(rec, in[1].val[1]) == offsetof(rec, in) + sizeof(struct pair) + 4, "nested");
_Static_assert(offsetof(rec, u.bytes[3]) == offsetof(rec, u) + 3, "member of a union");
_Static_assert(offsetof(rec, c) == offsetof(rec, a) + 3, "anonymous members");
_Static_assert(offsetof(rec, reg) % _Alignof(unsigned) == 0 && offsetof(rec, d) > offsetof(rec, reg), "order");

enum { HEAD = offsetof(rec, u), LAST = offsetof(struct pair, val[sizeof(char) + 1]) };
static unsigned char header[offsetof(rec, u)];
static const unsigned char offsets[] = { offsetof(rec, in), offsetof(rec, in[1]), HEAD, LAST };

static size_t distance(const rec *r) {
  return (size_t)((const char *)&r->in[1].val[1] - (const char *)r);
}

int main(void) {
  rec r = { .kind = 1 };
  char pad[offsetof(struct pair, val) + 1];
  int sum = 0;
  for (size_t i = 0; i < sizeof offsets; i++) sum += offsets[i];
  r.reg = 5;
  if (*(unsigned *)((char *)&r + offsetof(rec, reg)) != 5) return 1;
  if (distance(&r) != offsetof(rec, in[1].val[1])) return 2;
  if (sizeof header != HEAD || (char *)&r.u - (char *)&r != HEAD) return 3;
  return sum + (int)sizeof pad;       /* 2 + 10 + 24 + 6 + 3 */
}
