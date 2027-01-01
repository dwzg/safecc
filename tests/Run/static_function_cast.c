/* The address of a function converted to a pointer to another function type in
   a constant initializer (C17 6.6p9, 6.3.2.3p8), as in a table of interrupt
   vectors; converted back, it designates the function. */
typedef void (*vector)(void);

static int ticks;
static void tick(void) { ticks++; }
static int add(int a, int b) { return a + b; }
static int neg(int a) { return -a; }

static const vector vectors[] = { tick, (vector)add, (void (*)(void))neg, 0 };
static const struct { int kind; vector f; } jobs[] = { { 1, (vector)&neg }, { .f = (vector)add, .kind = 2 } };

static int run(int kind, vector f, int a, int b) {
  switch (kind) {
  case 1: return ((int (*)(int))f)(a);
  case 2: return ((int (*)(int, int))f)(a, b);
  default: f(); return 0;
  }
}

int main(void) {
  int r = 0, n = 0;
  while (vectors[n]) n++;
  r += n;                                             /* 3 */
  run(0, vectors[0], 0, 0);
  vectors[0]();
  r += ticks;                                         /* 2 */
  r += run(2, vectors[1], 20, 22);                    /* 42 */
  r += run(1, vectors[2], 5, 0);                      /* -5 */
  for (int i = 0; i < 2; i++) r += run(jobs[i].kind, jobs[i].f, 1, 0);   /* -1 + 1 */
  return r;                                           /* 42 */
}
