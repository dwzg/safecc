/* A counted pointer moved on by a constant (C17 6.5.6p8) is passed for the
   elements that are left: the move is checked against the count, and the
   count passed with it is the count less at least the constant. */
#include <safecc.h>

static int sum(const int *__counted_by(n) p, int n) {
  if (n == 0) return 0;
  return p[0] + sum(p + 1, n - 1);
}

/* Every second element, from the first. */
static int evens(const int *__counted_by(n) p, int n) {
  if (n < 2) return n == 1 ? p[0] : 0;
  return p[0] + evens(p + 2, n - 2);
}

static void bump(int *__counted_by(n) p, int n) {
  for (int i = 0; i < n; i++) p[i] += 1;
}

/* Fewer elements than are left. */
static int tail(int *__counted_by(n) p, int n) {
  if (n < 3) return 0;
  bump(p + 1, n - 3);
  return sum(p, n - 1);
}

int main(void) {
  int a[6] = {1, 2, 3, 4, 5, 6};
  int r = sum(a, 6) + evens(a, 6) + evens(a, 5);
  r += tail(a, 6);
  return r;
}
