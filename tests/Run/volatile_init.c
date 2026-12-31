/* Volatile arrays, structures and unions with an initializer in a block (C17 6.7.9, 6.7.3p7):
   each scalar that the initializer sets, or that is zero as it is left out (6.7.9p21), is
   stored once. The elements of a volatile array are volatile (6.7.3p9), and so are the
   members of a volatile structure (6.5.2.3p3). */
typedef struct { unsigned char tag; short len; int *at; } frame;
struct nest { int a[2]; frame f; double d; };
union word { unsigned u; unsigned char b[4]; };
struct bits { int x; unsigned lo : 3, hi : 5; };

static int next(int *n) { return ++*n; }

static int sum(int k) {
  volatile int a[4] = { k, [2] = k + 1 };                   /* k, 0, k + 1, 0 */
  int s = 0;
  for (volatile int i = 0; i < 4; i++) s += a[i];
  return s;
}
static int text(void) {
  volatile char s[] = "abc", t[5] = { 'x', 'y' };
  return s[1] - 'a' + (int)sizeof s + t[1] - 'w' + t[4] + s[3];   /* 1 + 4 + 2 = 7 */
}
static int nested(int *p) {
  int n = 0;
  volatile struct nest v = { { next(&n), next(&n) }, { 7, -3, p }, 1.5 };
  return v.a[0] + v.a[1] * 2 + v.f.tag + v.f.len + *v.f.at + (int)(v.d * 2);   /* 1 + 4 + 7 - 3 + 5 + 3 = 17 */
}
static int whole(void) {
  frame f = { 2, 3, 0 };
  volatile frame g = f, h[2] = { f, { 1 } };               /* structures as wholes (6.7.9p13) */
  f.len = 100;
  return g.tag + g.len + h[0].len + h[1].tag + h[1].len + (h[1].at == 0);   /* 2 + 3 + 3 + 1 + 0 + 1 = 10 */
}
static int others(void) {
  volatile union word w = { 0x01010101u };
  volatile struct bits b = { .x = 4 };                      /* the bit-fields are zero */
  const volatile long long q[2] = { -1, 1LL << 40 };
  return w.b[3] + b.x + b.lo + (int)(q[0] + (q[1] >> 40)) - 1;   /* 1 + 4 + 0 + 0 - 1 = 4 */
}
int main(void) {
  int x = 5;
  return sum(1) + text() + nested(&x) + whole() + others() + 1;   /* 3 + 7 + 17 + 10 + 4 + 1 = 42 */
}
