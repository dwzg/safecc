/* A counted pointer to structures: `p[i].m` names an integer object of
   the element (C17 6.5.2.1p2, 6.5.2.3p3), and `&p[i].m` and `&p[i]` are
   pointers to one object (6.5.3.2p3). */
#include <safecc.h>
struct r { int x; int y; };
static void set(int *q) { *q += 9; }
static int g(const int *__counted_by(n) q, int n) { return q[0]; }
static int f(struct r *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    p[i].x += 1;
    set(&p[i].y);
    s += p[i].x + p[i].y;
  }
  return s;
}
static int h(int *__counted_by(n) p, int n) {
  p[0]++;
  p[1] += 2;
  set(&p[1]);
  return --p[0] + g(&p[1], 1);
}
int main(void) {
  struct r a[2] = {{1, 2}, {3, 4}};
  int b[2] = {1, 2};
  return f(a, 2) + h(b, 2);
}
