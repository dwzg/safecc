/* Pointers to compatible types that are not the same type may be compared by == and != (C17 6.5.9p2): functions of
   which one has no prototype (6.7.6.3p15), and arrays of which one has no known size (6.7.6.2p6). */
static int inc(int x) { return x + 1; }
static int dec(int x) { return x - 1; }
static int a[3], b[3];

typedef int (*op)(int);
typedef int (*any)();

static int find(any f, const op *t, int n) {
  for (int i = 0; i < n; i++)
    if (t[i] == f) return i;
  return n;
}

static int same(int f(), int g(int)) { return !(f != g); }

int main(void) {
  static const op table[] = { inc, dec };
  int (*p)[3] = &a, (*q)[] = &b;
  int r = find(dec, table, 2) + find(inc, table, 2);   /* 1 */
  r += find((any)main, table, 2);                      /* 3 */
  r += same(inc, inc) * 4 + same(inc, dec) * 50;       /* 7 */
  r += (p != q) * 5;                                   /* 12 */
  q = p;
  r += (q == p) * 10;                                  /* 22 */
  return r + (table[0] == (any)0 ? 100 : 20);          /* 42 */
}
