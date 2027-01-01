/* Calls with arguments through a pointer to a function without a prototype: the
   arguments are promoted, and their types have to be those of the parameters
   (C17 6.5.2.2p6) */
struct pair { int a, b; };
static int add(int a, int b) { return a + b; }
static long wide(long a, unsigned b, unsigned long long c) { return a + b + (long)c; }
static double half(double x) { return x / 2; }
static int sum(struct pair p, const int *q) { return p.a * 10 + p.b + *q; }
static struct pair swap(struct pair p) { struct pair r = { p.b, p.a }; return r; }
static int at(char *s, int i) { return s[i]; }
static int seen;
static void note(int x) { seen += x; }
static int eight(int a, int b, int c, int d, int e, int f, int g, long h) { return a + b + c + d + e + f + g + (int)h; }
static int apply(int (*f)(), int x, int y) { return f(x, y); }
static int (*choose(int c))() { if (c) return add; return at; }
struct ops { int (*op)(); void (*act)(); };
int main(void) {
  int (*f)() = add;
  if (f(40, 2) != 42 || (*f)(1, 2) != 3) return 1;
  char c = 3; short s = -4; _Bool b = 1; unsigned char u = 200;
  if (f(c, s) != -1 || f(b, u) != 201 || f('a', 0) != 'a') return 2;
  long (*w)() = wide;
  if (w(5L, 6u, 7ull) != 18) return 3;
  double (*h)() = half;
  float q = 5.0f;
  if (h(q) != 2.5 || h(3.0) != 1.5) return 4;
  struct pair p = { 1, 2 };
  int (*t)() = sum;
  const int k = 7;
  if (t(p, &k) != 19) return 5;
  struct pair (*sw)() = swap;
  if (sw(p).a != 2 || sw(sw(p)).a != 1) return 6;
  char text[] = "abc";
  if (choose(0)(text, 1) != 'b' || choose(1)(2, 3) != 5) return 7;
  struct ops o = { add, note };
  o.act(4);
  (void)o.op(seen++, 1);
  o.act(s), o.act(f(1, 1));
  if (seen != 3) return 8;
  int (*e)() = eight;
  if (e(1, 2, 3, 4, 5, 6, 7, 8L) != 36) return 9;
  if (apply(add, 3, 4) != 7 || f(f(1, 2), f(f(3, 4), 5)) != 15) return 10;
  return 42;
}
