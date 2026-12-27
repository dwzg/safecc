/* Counted pointers: a parameter declared with `__counted_by(n)` points to
   the first of n elements (C17 6.5.6p8), and a subscript of it is checked
   against n (6.5.2.1p2). */
#include <safecc.h>
#include <stddef.h>

struct buf { unsigned char len; long v[5]; };

static int sum(const int *__counted_by(n) a, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}

static void fill(int *__counted_by(n) a, size_t n, int v) {
  for (size_t i = 0; i < n; i++) a[i] = v + (int)i;
}

/* A counted pointer is passed on, with its count or a smaller one. */
static int both(int *__counted_by(n) a, size_t n) {
  fill(a, n, 3);
  fill(a, n / 2, 7);
  return sum(a, (int)n);
}

/* The count is declared after the pointer, and has a narrow type. */
static long total(const long *__counted_by(n) p, unsigned char n) {
  long s = 0;
  for (unsigned char i = 0; i < n; i++) s += p[i];
  return s;
}

/* The sum is an int (6.3.1.1p2): a character object itself as the count is in
   safe/unrelated/count_char.c. */
static long of(const struct buf *b) { return total(b->v, b->len + 0); }

static void swap(int *__counted_by(n) p, int n, int i, int j) {
  if (i < 0 || j < 0 || i >= n || j >= n) return;
  int t = p[i];
  p[i] = p[j];
  p[j] = t;
}

/* One object is one element. */
static int one(int *__counted_by(n) p, int n) { p[n - 1] += 1; return p[0]; }

int main(void) {
  int t[6] = {0};
  int k = 4;
  struct buf b = {5, {1, 2, 3, 4, 5}};
  int x = 1;
  fill(t, 6, 1);
  int r = sum(t, 6) + sum(t, k);
  r += both(t, 6);
  swap(t, 6, 0, 5);
  swap(t, 6, 0, 6);
  r += t[0] - t[5];
  r += (int)of(&b);
  r += one(&x, 1) + sum(t, 0);
  return r;
}
