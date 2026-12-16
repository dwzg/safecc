/* Parameters that are pointers to functions (C17 6.7.6.3p8): the function
   calls them (6.5.2.2p1) or passes them on, and never assigns them. A
   function designator passed for one converts to a pointer to the function
   (6.3.2.1p4). */
static int twice(int x) { return 2 * x; }
static int inc(int x) { return x + 1; }
static int square(int x) { return x * x; }

static int apply(int (*f)(int), int x) { return f(x); }
static int compose(int (*f)(int), int (*g)(int), int x) { return f((*g)(x)); }
static int fold(int (*f)(int), int n, int acc) {
  return n > 0 ? fold(f, n - 1, apply(f, acc)) : acc;
}

static void set(int *p, int v) { *p = v; }
static int store(void (*put)(int *, int), int v) {
  int x = 0;
  put(&x, v);
  return x;
}

int main(void) {
  int r = apply(twice, 5) + apply(&inc, 1);   /* 10 + 2 */
  r += compose(square, inc, 2);               /* 9 */
  r += fold(twice, 4, 1);                      /* 16 */
  r += store(set, 7);                          /* 7 */
  return r;                                    /* 44 */
}
