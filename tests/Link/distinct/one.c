/* Types of two translation units that are not compatible (C17 6.2.7p1):
`struct cfg`, `union box`, the structure without a tag and `enum mode`
are other types in two.c. Nothing that both units declare has one of
them in its type, so the program is defined. */
struct cfg { int a, b; };
union box { int i; char c[4]; };
typedef struct { short s; } small;
enum mode { OFF, ON = 4 };

static int own(struct cfg *c) { return c->a + c->b; }
int other(void);
extern int lined;

int main(void) {
  struct cfg c = { 1, 2 };
  union box b = { 7 };
  small s = { 3 };
  int r = own(&c) + b.i + s.s + ON + (int)sizeof(struct cfg);     /* 3 + 7 + 3 + 4 + 8 */
  return r + other() + ((unsigned long)&lined % 16 == 0);         /* 25 + 16 + 1 */
}
