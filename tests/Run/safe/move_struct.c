/* Pointers that move over structures, over the array of a member, and over a
   row of a matrix, two of them at once, and that are passed on. */
struct v { double x, y; };
static struct v t[3] = {{1, 2}, {3, 4}, {5, 6}};
struct s { int n; int v[4]; };
static int g[3][4] = {{1, 2, 3, 4}, {5, 6, 7, 8}, {9, 10, 11, 12}};

static double dot(const struct v *a, const struct v *b) { return a->x * b->x + a->y * b->y; }
static int get(const int *p) { return *p; }

int main(void) {
  double d = 0;
  for (const struct v *p = t; p != t + 3; p++) d += dot(p, t);
  for (const struct v *p = t, *q = t + 1; q < t + 3; p++, q++) d += dot(p, q);
  struct s x = {4, {1, 2, 3, 4}};
  int r = 0;
  for (const int *p = x.v; p != x.v + 4; ++p) r += *p;
  for (int *p = x.v + 4; p > x.v; ) { p--; *p += 1; r += get(p); }
  for (const int *p = g[1], *e = g[1] + 4; p < e; p++) r += *p;
  return r + (int)d;
}
