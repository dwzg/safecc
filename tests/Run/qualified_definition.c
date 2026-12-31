/* The qualifiers `const` and `volatile` before the definition of a structure or union type
   (C17 6.7.3p5): they are of the type of what is declared, and not of the type that the tag
   names. Its members are then qualified too (6.5.2.3p3). */
typedef volatile struct { unsigned cr; unsigned short sr; unsigned lo : 4, hi : 4; } port;
typedef const volatile struct tim { int now; } timer;
static volatile struct { unsigned b : 6; int z; } vb;
volatile const struct cfg { int a, b; } limits = { 3, 4 };
volatile union { unsigned u; unsigned char b[4]; } word;
struct dev { volatile struct { int in, out; } fifo[2]; const volatile struct lim { int top; } lim; int plain; };
static struct dev dev = { .lim = { 9 } };

static void put(port *p, unsigned v) { p->cr |= v; p->sr = v; p->hi = v; }

int main(void) {
  static port ports[2];
  static volatile struct { int n; } calls;
  static timer t = { 6 };
  struct tim own = { 1 };                    /* the tag names the type without the qualifiers */
  struct cfg copy = limits;
  put(&ports[1], 5); calls.n++;
  put(&ports[1], 2); calls.n++;
  vb.b = 65; vb.z = -1;                      /* 1 */
  word.u = 0x02020202u;
  dev.fifo[1].in = 4; dev.fifo[0].out = dev.fifo[1].in++;
  own.now += t.now;                          /* 7 */
  copy.a = 5;
  /* 7 + 2 + 2 + 2 + 1 - 1 + 2 + 5 + 4 + 9 + 7 + 5 + 4 = 49 */
  return (int)(ports[1].cr + ports[1].sr + ports[1].hi) + calls.n + (int)vb.b + vb.z + word.b[2]
         + dev.fifo[1].in + dev.fifo[0].out + dev.lim.top + own.now + copy.a + limits.b - 7;   /* 42 */
}
