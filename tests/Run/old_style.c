/* Functions without a prototype (C17 6.7.6.3p14, 6.5.2.2p6) and definitions
   with an identifier list (6.9.1p6): default argument promotions,
   parameters narrower than their promotions, more than eight parameters,
   pointers to such functions, a prototype for an old-style definition. */
int add();
double half();
static int twice();
int (*fp)();
int old(a, b, c, d) char a; short b; float c; long d; { return a + b + (int)(c * 2) + (int)d; }
int add(a, b) int a; int b; { return a + b; }
double half(x) double x; { return x / 2; }
static int twice(int v) { return 2 * v; }
int none() { return 7; }
int ptrs(p, n, f) int p[]; register int n; int f(); { int s = 0; while (n-- > 0) s += f(p[n], 1); return s; }
int many(a, b, c, d, e, f, g, h, i, j) int a, b, c, d, e; char f; long long g; float h; int i, j;
{ return a + b + c + d + e + f + (int)g + (int)h + i + j; }
struct s { int x, y; };
int st(v, k) struct s v; unsigned char k; { return v.x * v.y + k; }
int proto(int a, double b);
int proto(a, b) int a; double b; { return a + (int)b; }
int main() {
  int r = 0;
  char c = 3; short s = 4; float f = 1.5f;
  int a[3] = { 1, 2, 3 };
  struct s v = { 3, 4 };
  r += old(c, s, f, 5L);            /* 3 + 4 + 3 + 5 = 15 */
  r += add(2, 3);                   /* 5 */
  r += (int)half(9.0);              /* 4 */
  r += twice(3);                    /* 6 */
  r += none();                      /* 7 */
  fp = add; r += fp(1, 1);          /* 2 */
  fp = none; r += (*fp)();          /* 7 */
  r += ptrs(a, 3, add);             /* 2 + 3 + 4 = 9 */
  r += many(1, 2, 3, 4, 5, (char)6, 7LL, 8.0f, 9, 10);   /* 55 */
  r += st(v, (unsigned char)300);   /* 12 + 44 = 56 */
  r += proto(1, 2);                 /* 3: converted by the prototype */
  return r;                         /* 169 */
}
