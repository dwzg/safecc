/* A pointer that moves over a counted parameter for one element too many. */
#include <safecc.h>
static int sum(const int *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i <= n; i++) s += *p++;
  return s;
}
int main(void) { int a[4] = {1, 2, 3, 4}; return sum(a, 4); }
