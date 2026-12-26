// Generic selections in integer constant expressions (C17 6.5.1.1, 6.6p6): in
// static assertions, enumerators and the sizes of arrays, as macros use them to
// check the types of their arguments.
#include <stddef.h>
#include <stdint.h>

#define IS(e, T) _Generic((e), T: 1, default: 0)
#define KIND(e) _Generic((e), char: 1, signed char: 2, unsigned char: 3, short: 4, \
  unsigned short: 5, int: 6, unsigned: 7, long: 8, unsigned long: 9, float: 10, double: 11, \
  char *: 12, const char *: 13, void *: 14, default: 0)
#define CHECK(e, T) _Static_assert(IS(e, T), "type")

struct reg { uint8_t id; uint32_t len; uint16_t data[3]; float gain; const char *name; };
static struct reg r;
extern double scale;
double scale = 1.5;

CHECK(r.id, uint8_t);
CHECK(r.len, uint32_t);
CHECK(r.data[1], uint16_t);
CHECK(r.data, uint16_t *);
CHECK(scale, double);
CHECK(sizeof r, size_t);
CHECK('a', int);
CHECK(1 ? 1u : 0, unsigned);
_Static_assert(KIND(r.name) == 13 && KIND(1L << 2) == 8, "kinds");

enum { REG_KIND = KIND(r.gain), NESTED = _Generic(scale, float: 0, default: _Generic(1, int: 20, default: 30)) };
static int table[KIND(scale) + 1];

static int width(struct reg *p)
{
  _Static_assert(IS(p->data[0], uint16_t) && IS(*p, struct reg) && IS(p, struct reg *), "parameter");
  // the controlling expression is not evaluated (6.5.1.1p3)
  char n[_Generic(p->id, unsigned char: sizeof(uint32_t), default: 1)];
  return (int)sizeof n;
}

int main(void)
{
  short s = 1;
  enum { S = KIND(s), P = KIND(1 + 'a') };
  if (REG_KIND != 10 || NESTED != 20 || S != 4 || P != 6) return 1;
  if (sizeof table / sizeof *table != 12 || width(&r) != 4) return 2;
  switch (KIND(s)) { case 4: break; default: return 3; }
  return 0;
}
