/* The same tags as in one.c, for other types. */
struct cfg { char name[5]; unsigned char level; };
union box { double d; long l; };
typedef struct { long s[2]; } small;
enum mode { OFF = 2, ON };

static int own(struct cfg *c) { return c->name[0] + c->level; }
_Alignas(16) int lined;

int other(void) {
  struct cfg c = { "a", 1 };
  union box b = { 0 };
  small s = { { 1, 2 } };
  b.l = 4;
  /* 97 + 1 - 97 + 4 + 2 + 3 + 6 */
  return own(&c) - 'a' + (int)b.l + (int)s.s[1] + ON + (int)sizeof(struct cfg);
}
