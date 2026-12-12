/* Functions with more than eight parameters (C17 6.5.2.2, 6.9.1p9): the
   parameters are objects of the function, which it can change and whose
   addresses it can take. */

struct pt { int x; short y; char c; };

static int many(int a, int b, int c, int d, int e, int f, int g, int h, int i, int j,
                struct pt p, char k, short l) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j
       + p.x + p.y + p.c + k + l;
}

static int nine(int a, int b, int c, int d, int e, int f, int g, int h, int *i) {
  *i = a + b + c + d + e + f + g + h;
  i = &a;
  return *i;
}

static int addr(int a, int b, int c, int d, int e, int f, int g, int h, int i, int j) {
  int *p = &j;
  *p += i;
  i = 3;
  return j + i + *(&h) + a + b + c + d + e + f + g;
}

static int down(int n, int a, int b, int c, int d, int e, int f, int g, int h, int i) {
  if (n == 0) return a + b + c + d + e + f + g + h + i;
  return down(n - 1, i, a, b, c, d, e, f, g, h + n);
}

static struct pt ret(int a, int b, int c, int d, int e, int f, int g, int h, struct pt p,
                     struct pt q) {
  struct pt r = { p.x + q.x + a, (short)(p.y + q.y + h), (char)(p.c + q.c) };
  (void)b; (void)c; (void)d; (void)e; (void)f; (void)g;
  return r;
}

int main(void) {
  int r = 0, v = 5;
  struct pt p = { 3, 4, 5 };
  char ch = 2;
  short sh = -3;
  int (*mp)(int, int, int, int, int, int, int, int, int, int, struct pt, char, short) = many;
  r += many(1, 1, 1, 1, 1, 1, 1, 1, 1, 1, p, ch, sh) % 40;
  r += mp(1, 0, 0, 0, 0, 0, 0, 0, 0, 1, p, 1, sh);
  r += nine(1, 2, 3, 4, 5, 6, 7, 8, &v) + v;
  r += addr(1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
  r += down(5, 1, 2, 3, 4, 5, 6, 7, 8, 9);
  r += ret(1, 2, 3, 4, 5, 6, 7, 8, p, ret(1, 0, 0, 0, 0, 0, 0, 1, p, p)).y;
  r += many(1, 2, 3, 4, 5, 6, 7, 8, many(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, p, 0, 0), 1, p, 1, 1) % 7;
  return r % 256;
}
