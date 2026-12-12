/* A mixture: pointer arithmetic in both orders, null pointer constants,
   conversions between pointers and integers (C17 6.3.2.3p5-p6), structure
   values as arguments, results and operands of ?: and the comma operator,
   members of structure values that are not lvalues (6.5.2.3p3), recursion
   over a tree, nested switch statements, and declarations in blocks. */
#include <stddef.h>
#include <stdint.h>
static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }
struct vec { int x, y; };
struct tree { int v; struct tree *l, *r; };
static struct vec add(struct vec a, struct vec b) { struct vec r = {a.x + b.x, a.y + b.y}; return r; }
static struct vec scale(struct vec a, int k) { a.x *= k; a.y *= k; return a; }
static int dot(struct vec a, struct vec b) { return a.x * b.x + a.y * b.y; }
static int depth(const struct tree *t) { if (!t) return 0; int a = depth(t->l), b = depth(t->r); return 1 + (a > b ? a : b); }
static int total(struct tree t) { return t.v + (t.l ? total(*t.l) : 0) + (t.r ? total(*t.r) : 0); }
static void nothing(void) {}
static void bump(int *p) { ++*p; }
static int id(int x) { return x; }
typedef struct { const char *name; int (*fn)(int); int args[3]; } entry;
static const entry entries[] = { {"id", id, {1, 2, 3}}, {.fn = id, .args = {[2] = 9}, .name = "last"} };
int main(void) {
  int a[5] = {5, 4, 3, 2, 1}, *p = a + 2, n = 2;
  mix(*(1 + p)); mix(*(n + a)); mix(*(p - n)); p -= 2; mix(*p); p += n; mix(*p); mix(p - a);
  mix(0 == (void *)0); mix(p != 0); mix(0 != p); mix(!p); mix(p && n); mix(p || 0); mix(!!p + !n);
  intptr_t ip = (intptr_t)p; int *back = (int *)ip; mix(back == p); mix(*back);
  uintptr_t up = (uintptr_t)(void *)a; mix((int *)up == a);
  (void)n; (void)a; (void)nothing(); (void)*p;
  unsigned short us = 0x00ff; mix(~us); mix((unsigned short)~us); mix(+us); mix(-us);
  char c = 'A'; mix(+c); mix(c + 1); mix(sizeof +c); mix(sizeof c);
  struct vec v = {1, 2}, w = {3, 4}, z;
  z = n ? v : w; mix(z.x); z = add(scale(v, 3), w); mix(z.x * 10 + z.y); mix(dot(add(v, w), scale(w, 2)));
  z = (bump(&n), w); mix(z.y + n);
  struct vec *pv = n > 2 ? &v : &w; mix(pv->y); mix((n ? pv : 0)->x); (n ? v : w).x == 1 ? nothing() : nothing();
  struct tree t4 = {4, 0, 0}, t3 = {3, 0, 0}, t2 = {2, &t3, &t4}, t5 = {5, 0, 0}, t1 = {1, &t2, &t5};
  mix(add(v, w).y); mix(scale(add(v, w), 2).x); mix((z = v).y); mix((bump(&n), w).x + n);
  mix(depth(&t1)); mix(total(t1)); mix(total(*t1.l));
  mix(entries[0].fn(entries[0].args[2])); mix(entries[1].name[3]); mix(entries[1].args[2] + entries[1].args[0]);
  mix(sizeof entries / sizeof *entries); mix(sizeof(entry) % sizeof(void *));
  int i = 0, k = 0;
  do { if (++i % 2) continue; k += i; } while (i < 9);
  mix(k);
  for (i = 0; i < 4; i++) switch (i) { case 1: switch (k & 1) { case 0: k++; break; default: k += 2; } break; case 2: continue; default: k *= 2; }
  mix(k);
  { typedef unsigned char byte; enum { N = 3 }; struct local { byte b[N]; } loc = {{1, 2, 3}}; mix(loc.b[N - 1] + sizeof(struct local)); }
  mix(-7 % 3); mix(7 % -3); mix(-7 / 3); mix((-7) >> 0);
  mix(&v.y > &v.x); mix((char *)&v.y - (char *)&v == offsetof(struct vec, y)); mix(&a[4] >= &a[4]); mix(a + 5 > a + 4);
  return h % 251;
}
