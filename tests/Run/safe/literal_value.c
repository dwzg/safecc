/* The value of a compound literal with several members (C17 6.5.2.5p4, p5): returned,
   assigned through a pointer, passed, and one of its members read. */
struct c { int re, im; };
struct m { struct c v[2]; short k; };

static struct c add(struct c a, struct c b) { return (struct c){a.re + b.re, a.im + b.im}; }
static void set(struct m *p, int i) {
  *p = (struct m){{{i, i + 1}, {i * 2}}, (short)(i + 3)};
}
static int sum(struct c a) { return a.re * 3 + a.im; }

int main(void) {
  struct m x;
  set(&x, 4);
  struct c y = add(x.v[0], x.v[1]);
  for (int i = 0; i < 3; i++) y = add(y, (struct c){i, -i});
  int last = ((struct c){y.re, y.im + 1}).im;
  return sum(y) + sum((struct c){1, x.k}) + last + (struct m){{{1, 2}, {3, 4}}, 5}.v[1].im;
}
