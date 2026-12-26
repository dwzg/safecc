/* A volatile bit-field that shares a byte with its neighbours, and a right
   operand that stores to them: the store of the assignment comes after the
   value computations of its operands (C17 6.5.16p3), so what the right operand
   stored in the shared byte stays (6.7.2.1p11, 3.14p3). */
struct r { volatile unsigned v : 12; unsigned w : 9; };
struct q { unsigned v : 12; unsigned w : 9; };
static struct r o, *p = &o;
static volatile struct q a;
static struct q n;
static int f(void) { o.w = 0x155; return 7; }
static int g(void) { a.w = 0x155; return 7; }
static int h(void) { n.w = 0x155; return 7; }
int main(void) {
  int r = 0, i = 0;
  o.v = f();                               /* a volatile member */
  if (o.v == 7 && o.w == 0x155) r |= 1;
  a.v = g();                               /* a volatile structure */
  if (a.v == 7 && a.w == 0x155) r |= 2;
  n.v = h();                               /* no volatile object */
  if (n.v == 7 && n.w == 0x155) r |= 4;
  o.w = 0; p->v += f();
  if (o.v == 14 && o.w == 0x155) r |= 8;
  o.w = 0; p[i++].v = f();                 /* a side effect in the lvalue */
  if (o.v == 7 && o.w == 0x155 && i == 1) r |= 16;
  o.v = (o.w = 9, 5);                      /* an assignment in the right operand */
  if (o.v == 5 && o.w == 9) r |= 32;
  o.v = o.w = 0x1ff;
  if (o.v == 0x1ff && o.w == 0x1ff) r |= 64;
  o.v = o.w++;                             /* the old value; o.w is 0 again */
  if (o.v == 0x1ff && o.w == 0) r |= 128;
  return r == 255 ? 91 : r & 63;
}
