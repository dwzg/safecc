/* Bit-fields whose neighbours in the same byte change while the right operand or
   the lvalue is evaluated (C17 6.5.16p3, 6.5.16.2p3): compound assignment, ++ and
   simple assignment, with and without volatile. The status is the number of the
   first form that is wrong, or 71. */
struct r { volatile unsigned v : 12; unsigned w : 9; volatile int s : 7; };
struct p { unsigned a : 3, b : 7, c : 6; };
static struct r o; static volatile struct p q; static struct p n; static int k;
static int f(int x) { o.w = 0x155; o.s = -5; return x; }
static int g(int x) { q.a = 5; q.c = 33; k++; return x; }
static int h(int x) { n.a = 5; n.c = 33; return x; }
static struct r *pr(void) { o.w = 0x0aa; return &o; }
int main(void) {
  o.v = 1; o.w = 0; o.s = 0; o.v += f(6); if (o.v != 7 || o.w != 0x155 || o.s != -5) return 1;
  o.v = 1; o.w = 0; o.s = 0; o.v |= f(6); if (o.v != 7 || o.w != 0x155 || o.s != -5) return 2;
  q.a = 0; q.b = 1; q.c = 0; q.b += g(6); if (q.b != 7 || q.a != 5 || q.c != 33) return 3;
  n.a = 0; n.b = 1; n.c = 0; n.b = h(6); if (n.b != 6 || n.a != 5 || n.c != 33) return 4;
  n.a = 0; n.b = 1; n.c = 0; n.b += h(6); if (n.b != 7 || n.a != 5 || n.c != 33) return 5;
  o.w = 0; pr()->v = 9; if (o.v != 9 || o.w != 0xaa) return 6;
  o.w = 0; pr()->v++; if (o.v != 10 || o.w != 0xaa) return 7;
  o.w = 0; ++pr()->v; if (o.v != 11 || o.w != 0xaa) return 8;
  o.w = 0; pr()->v += 2.5; if (o.v != 13 || o.w != 0xaa) return 9;
  o.v = 1; o.w = 0; o.s = 0; o.v += f(6) + 0.5; if (o.v != 7 || o.w != 0x155 || o.s != -5) return 10;
  o.v = 1; o.w = 0; o.s = 0; o.v = (f(1), 3); if (o.v != 3 || o.w != 0x155 || o.s != -5) return 11;
  q.a = 0; q.b = 1; q.c = 0; q.b = g(6); if (q.b != 6 || q.a != 5 || q.c != 33) return 12;
  return 71; }
