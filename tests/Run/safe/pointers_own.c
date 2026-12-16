/* Pointers to objects of the function itself (C17 6.5.3.2p3): an object
   declared before the pointer, in its block or one around it, lives as
   long as the pointer (6.2.4p2, p6). `*p` is that object (6.5.3.2p4): it
   is read, assigned and compound-assigned, and its address is passed. */
#include <safecc.h>

struct pair { int a; int b[2]; };

static void set(int *p, int v) { *p = v; }

static int count(int *__counted_by(n) p, int n) { return n + p[0]; }

static int twice(int x) {
  int *p = &x;
  *p = *p * 2;
  return x;
}

int main(void) {
  int x = 1, y = 2, s = 0;
  int *p = &x;
  *p = 3;                         /* x == 3 */
  *p += 4;                        /* x == 7 */
  int *r;
  r = p;
  *r = *r + 1;                    /* x == 8 */
  p = &y;
  *p = 5;                         /* y == 5 */
  int *t = &s;
  for (int i = 0; i < 4; i++)
    *t += i;                      /* s == 6 */
  struct pair v = {1, {2, 3}};
  struct pair *q = &v;
  q->b[1] = 9;                    /* v.b[1] == 9 */
  const int *c = &x;
  set(p, 6);                      /* y == 6 */
  int k = count(r, 1);            /* 1 + 8 */
  return x + y + s + v.b[1] + q->a + *c + k + twice(5);
  /* 8 + 6 + 6 + 9 + 1 + 8 + 9 + 10 = 57 */
}
