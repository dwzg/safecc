/* Pointers to functions compared by == and != with a null pointer
   constant, 0 or (void *)0, and with each other (6.5.9p2, p5, p6), and as
   operands of !, &&, || and ?: (6.5.15p3, p6). */
typedef int (*op)(int);
struct act { op f; int n; };

static int inc(int x) { return x + 1; }
static int dbl(int x) { return 2 * x; }
static void nop(void) { }
static struct act tab[3] = { { inc, 1 }, { 0, 2 }, { dbl, 3 } };

static op pick(int c) { return c ? (c > 1 ? inc : dbl) : (void *)0; }

static int run(const struct act *a, int x) {
  if (a->f == (void *)0 || !a->f(x))
    return 100;
  return a->f(x);
}

int main(void) {
  op g = inc;
  void (*n)(void) = 0;
  int r = 0;
  for (int i = 0; i < 3; i++)
    r += run(&tab[i], 4);
  r += (g == inc) + 2 * (g != dbl) + 4 * ((void *)0 != g) + 8 * (0 == n) + 16 * !n;
  r += 32 * (g && !n) + (pick(0) == 0);
  g = r > 0 ? (void *)0 : g;
  r += (g == 0) + (pick(1) == tab[2].f) + (pick(2) == &inc) + (*pick(2) == inc);
  n = nop;
  return r - (n == nop ? 100 : 0);
}
