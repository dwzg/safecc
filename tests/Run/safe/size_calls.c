/* Arrays passed without a count (C17 6.5.6p8): every call of a function passes the same
   number of elements, or, for constant indices, at least the greatest index and one. */
enum { N = 6 };
struct pt { int x, y; };
struct box { short v[N]; int k; };

static int sum(const int *p) {
  int s = 0;
  for (int i = 0; i < N; i++) s = s * 3 % 1000 + p[i];
  return s;
}
static void fill(int *p, int v) { for (int i = 0; i < N; i++) p[i] = v + i; }
/* passed on */
static int both(const int *p) { return sum(p) + p[N - 1]; }
/* the index has side effects */
static void sort(int *p) {
  for (int i = 1; i < N; i++) {
    int k = i, t = p[i];
    while (k > 0 && p[k - 1] > t) { p[k] = p[k - 1]; k--; }
    p[k] = t;
  }
  int j = 0;
  while (j < N) p[j++] += 1;
}
/* arrays of different sizes: constant indices up to the smallest */
static int ends(const short *p) { return p[0] * 2 + p[1]; }
static int norm(const struct pt *p, int i) { return p[i].x * p[i].x + p[i].y; }

int main(void) {
  static int g[N];
  int a[N] = {5, 3, 9, 1, 7, 2};
  struct box b = {{1, 2, 3, 4, 5, 6}, 7};
  short two[2] = {8, 9};
  struct pt t[2] = {{1, 2}, {3, 4}};
  fill(g, 4);
  sort(a);
  return (both(a) + both(g) + ends(b.v) + ends(two) + ends(b.v + 2) + norm(t, 1)) % 251;
}
