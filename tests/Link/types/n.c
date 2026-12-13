/* The second translation unit: the definitions. */
#include "h.h"
#include <stdarg.h>
extern inline int cube(int x);
struct opaque { int secret; };
static struct opaque the = { 42 };
struct opaque *get(void) { return &the; }
int peek(struct opaque *o) { return o->secret; }
_Alignas(16) char buf[32];
union u uu = { 7 };
packed pk = { 7, { 3, 17 } };
static struct { int n; int d[3]; } store = { 3, { 8, 9, 10 } };
struct flex *fl = (struct flex *)&store;
extern int arr[3];
int many(struct a *p1, int p2, int p3, int p4, int p5, int p6, int p7, int p8, struct b *p9, packed *p10) {
  return p1->va + p1->pb->vb + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9->vb + p9->pa->va + p10->k + p10->bits.lo + p10->bits.hi;
}
int var(struct a *p, ...) {
  va_list ap; va_start(ap, p);
  int r = p->va + va_arg(ap, int);
  r += (int)va_arg(ap, long);
  struct b *q = va_arg(ap, struct b *);
  va_end(ap);
  return r + q->vb + (sizeof arr == 3 * sizeof(int) ? 0 : 100);
}
int apply(binop f, int x, int y) { return f(x, y); }
int old(a, b) int a, b; { return a + b; }
