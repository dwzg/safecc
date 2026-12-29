/* Shapes that the simplification of pass 4b looks at: copies whose source
   changes, constants, multiplications by powers of two, conversions one
   after the other, offsets, and results that are not used. */
struct s { int a; signed char b; unsigned char c; short d; int e[3]; struct s *next; };

static int calls;
static int f(int x) { calls++; return x; }

/* the copy outlives its source */
static int copies(int x, int y) {
  int a = x, b, c;
  x = x + 1; b = a; a = y; y = x; c = b;
  x = c; c = y; y = a;
  return x * 1000 + c * 100 + y * 10 + b;
}
static int swap(int n) {
  int a = 1, b = 2;
  while (n--) { int t = a; a = b; b = t; }
  return a * 10 + b;
}

static int powers(int x, unsigned u, unsigned long long w) {
  int r = 0;
  r += (x < 0 || x * 8 == x << 3);
  r += (x * -8 == -(x * 8)) * 2;
  r += (u * 2147483648u == (u & 1u) << 31) * 4;
  r += (w * 9223372036854775808ull == (w & 1ull) << 63) * 8;
  r += (4 * u == u + u + u + u) * 16;
  r += (u * 1u == u) * 32;
  r += (u * 0u == 0u) * 64;
  return r;
}

/* conversions one after the other, of equal width and not */
static int conv(int x) {
  int r = 0;
  r += ((unsigned)(int)(unsigned)x == (unsigned)x);
  r += ((long long)(unsigned)x == (long long)x) ? 0 : 2;
  r += ((unsigned char)(signed char)x == (x & 255)) * 4;
  r += ((int)(signed char)(unsigned char)x < 0) * 8;
  r += ((unsigned short)(short)x > 32767) * 16;
  r += ((_Bool)(unsigned char)(x & 256) == 0) * 32;
  return r;
}
static int fields(struct s *p) {
  p->b = -1; p->c = (unsigned char)p->b; p->d = (short)p->c; p->a = p->b;
  return (p->a == -1) + (p->c == 255) * 2 + (p->d == 255) * 4 + ((unsigned)p->b == ~0u) * 8;
}

static int offsets(struct s *p, int *e) {
  struct s *q = p + 1;
  e[-1] = 7; q->e[2] = 5; q[-1].e[0] = 3; (&q->e[1])[-1] = 9;
  return p[0].e[0] * 1000 + p[0].e[1] * 100 + p[1].e[0] * 10 + (&p[0])[1].e[2];
}

/* results that are not used, with effects that are */
static int unused(struct s *p, volatile int *v) {
  int x = 5, y;
  f(1); f(x) + f(2); (void)p->a; *v; x * 3; y = x; y = 7;
  x = f(x) * 0;
  if (0 * f(3)) return -1;
  return calls * 10 + x + y;
}

/* constants, also in code that is not reached */
static int consts(int z) {
  int a = 6, b = 7, c = a * b, zero = 0;
  if (z) c = c / zero;
  unsigned m = 1u - 2u;
  long long l = -1; unsigned long long k = (unsigned long long)l >> 60;
  return c + (int)(m >> 28) + (int)k + (a - b < 0) + (-7 / 2 == -3) + (-7 % 2 == -1);
}
static int joins(int n) {
  int k, t = 0;
  for (int i = 0; i < n; i++) {
    if (i % 3 == 0) k = 1; else if (i % 3 == 1) k = 2; else k = i;
    t += k * 4;
  }
  return t;
}

/* the bytes of a pointer, copied one by one */
static int bytes(struct s *p) {
  struct s *q;
  unsigned char *a = (unsigned char *)&p, *b = (unsigned char *)&q;
  for (unsigned i = 0; i < sizeof q; i++) { unsigned char t = a[i]; b[i] = t; }
  q->a = 77;
  return p->a;
}

int main(void) {
  struct s t[2] = {0};
  volatile int v = 4;
  if (copies(3, 5) != 3453) return 1;
  if (swap(3) != 21 || swap(4) != 12) return 2;
  { int x = 4, y; y = x++; y += x--; if (y * 10 + x != 94) return 3; }
  if (powers(5, 3u, 3ull) != 127 || powers(-5, 4000000001u, 2ull) != 127) return 4;
  if (conv(-2) != 1 + 2 + 4 + 8 + 16 + 32) return 5;
  if (conv(5) != 1 + 4 + 32) return 6;
  if (fields(t) != 15) return 7;
  if (offsets(t, &t[0].e[2]) != 3795) return 8;
  if (unused(t, &v) != 57) return 9;
  if (consts(0) != 42 + 15 + 15 + 3) return 10;
  if (joins(9) != 4 * (3 + 6 + 2 + 5 + 8)) return 11;
  if (bytes(t) != 77) return 12;
  return calls;
}
