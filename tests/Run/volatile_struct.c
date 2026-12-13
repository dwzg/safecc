/* Structures with volatile members and volatile structures as a whole
   (C17 6.7.3p7, implementation-defined): initialized, assigned, passed
   and returned by their bytes. */
struct r { volatile int a; int b; volatile unsigned char c[2]; };
struct r g = { 1, 2, { 3, 4 } };
volatile struct r vg;
static struct r mk(int a) { struct r x = { a, a + 1, { 1, 2 } }; return x; }
int main(void) {
  struct r l = g, m;
  m = l; m.a += 5;
  vg = m;
  struct r n = vg;
  volatile struct r *p = &vg;
  p->b = 9; n = *p;
  l = mk(10);
  return n.a + n.b + n.c[1] + vg.a + l.b + mk(3).a;    /* 6 + 9 + 4 + 6 + 11 + 3 */
}
