/* A counted pointer passed on for more elements than its count. */
#include <safecc.h>
static int sum(const int *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += p[i];
  return s;
}
static int more(const int *__counted_by(m) p, int m) { return sum(p, m + 1); }
int main(void) { int a[3] = {1, 2, 3}; int b = 4; return more(a, 3) + b; }
