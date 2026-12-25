/* A function that calls itself for the rest of an array (C17 6.5.6p8). */
#include <safecc.h>

static int sum(const int *__counted_by(n) p, int n) {
  if (n == 0) return 0;
  return p[0] + sum(p + 1, n - 1);
}
static int from(const int *__counted_by(n) p, int n, int i) {
  return i < 0 || i > n ? 0 : sum(p + i, n - i);
}
static void swap(int *a, int *b) { int t = *a; *a = *b; *b = t; }
static void sort(int *__counted_by(n) a, int n) {
  if (n < 2) return;
  int m = 0;
  for (int i = 1; i < n; i++) if (a[i] < a[0]) { m++; swap(&a[m], &a[i]); }
  swap(&a[0], &a[m]);
  sort(a, m);
  m++;
  sort(a + m, n - m);
}

int main(void) {
  int a[7] = {5, 2, 9, 1, 7, 3, 8};
  int s = 0;
  for (int i = 0; i < 4; i++) s += from(a, 7, i);
  sort(a, 7);
  for (const int *p = a; p < a + 7; p++) s = (s * 3 + *p) % 1000;
  return s % 251;
}
