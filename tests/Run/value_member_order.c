/* Members of structure values that are no lvalues (C17 6.5.2.3p3): of the
   result of an assignment, ?:, a comma and a call; sizeof and offsetof in
   constants, pointers to arrays, pointers to functions compared with NULL. */
#include <stddef.h>
struct in { int a; short b; }; struct s { char c; struct in i; int *p; long l; union { int u; unsigned char k[4]; } v; };
static int n; static struct s mk(int k) { struct s r = { (char)k, { k, (short)(k + 1) }, &n, k * 3L, { k } }; return r; }
static struct s *pick(struct s *a) { n++; return a; }
int main(void) {
  struct s a = mk(1), b = mk(2), c = mk(3); int r = 0, i = 1;
  r = r * 3 + (a = b).i.b; r = r * 3 + (i ? a : c).i.a; r = r * 3 + (i--, c).c; r = r * 3 + (i ? a : c).i.a;
  r = r * 3 + (int)(a = b = c).l; r = r * 3 + *(a = c).p; *(b = c).p = 5; r = r * 3 + n;
  r = r * 3 + (*pick(&a) = mk(9)).i.a; r += n; r = r * 3 + (i ? b : (a = mk(4))).i.b; r = r * 3 + a.i.a;
  r = r * 3 + mk(6).i.b + mk(7).v.k[0]; r = r * 3 + (a = b, a.i.a = 8, a).i.a + b.i.a;
  struct s t[2] = { a, b }; i = 0; r = r * 3 + (t[i++] = t[1]).i.b; r += i; r = r * 3 + (i, t[i]).v.u;
  enum { N = sizeof t / sizeof t[0], M = sizeof(struct in), O = sizeof a.i.b, Q = sizeof(t[0].v.k) }; int z[N + M + O + Q];
  static const size_t off[] = { offsetof(struct s, i), offsetof(struct s, i.b) }; r = r * 3 + (int)(sizeof z / sizeof *z) + (int)(off[1] - off[0]);
  int (*row)[3], g[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } }; row = g + 1; r = r * 3 + (*row)[2] + row[-1][1] + (int)(row - g);
  struct s (*f)(int) = i ? mk : NULL; r = r * 3 + (f != NULL && f == mk) + (f == 0) * 2 + !f * 4;
  unsigned h = (unsigned)r; return (int)(h >> 8 & 255);
}
