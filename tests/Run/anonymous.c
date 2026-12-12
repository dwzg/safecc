/* Anonymous structures and unions (C17 6.7.2.1p13) and declarations in a
   block with extern (C17 6.2.2p4). */
#include <stddef.h>
struct v {
  int tag;
  union {
    struct { int x, y; };
    int a[2];
    struct { unsigned char lo, hi; } b;
  };
  const struct { int k; };
  int last;
};
union w { struct { int p; int q; }; long long whole; };
struct v g = { 1, { { 2, 3 } }, { 4 }, 5 };
struct v h = { .y = 7, .k = 8, .tag = 9 };
struct v e = { 1, 2, 3, 4, 5 };            /* brace elision through the anonymous members */
static int f(struct v v) { return v.x + v.y * 2 + v.k * 3 + v.last * 4 + v.tag * 5; }
int count(void);
int main(void) {
  extern int counter;
  int r = 0;
  r += f(g);                                /* 2 + 6 + 12 + 20 + 5 = 45 */
  r += h.x + h.a[1] + h.k + h.tag + h.last; /* 0 + 7 + 8 + 9 + 0 = 24 */
  r += e.tag + e.x + e.y + e.k + e.last;    /* 15 */
  struct v l = { .a = { 5, 6 }, .last = 2 };
  l.y += 1;
  struct v *p = &l;
  p->x = p->a[1] + 1;                       /* 8 */
  r += l.a[0] + l.y + l.last + l.k;         /* 8 + 7 + 2 + 0 = 17 */
  r += offsetof(struct v, y) == 2 * sizeof(int);
  r += offsetof(struct v, k) == 3 * sizeof(int);
  r += sizeof(struct v) == 5 * sizeof(int);
  r += (char *)&l.x == (char *)&l.a[0];
  union w w = { .q = 3 };
  w.p = 1;
  r += w.p + w.q;                           /* 4 */
  l.b.hi = 0; l.b.lo = 9;
  r += l.b.lo;                              /* 9 */
  counter += 2;
  r += count();                             /* 3 */
  {
    int counter = 100;                      /* hides the object of the program */
    {
      extern int counter;
      extern int count(void);
      int c = count();
      r += counter + c - 3;                 /* 5 + 4 - 3 = 6 */
    }
    r += counter == 100;
  }
  return r;                                 /* 45+24+15+17+4+4+9+3+6+1 = 128 */
}
int counter = 1;
int count(void) { return counter++; }
