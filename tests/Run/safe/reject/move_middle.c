/* A pointer moved on by a number that is not constant (binary search). */
#include <safecc.h>
static int find(const int *__counted_by(n) a, int n, int x) {
  const int *lo = a, *hi = a + n;
  while (lo < hi) {
    const int *mid = lo + (hi - lo) / 2;
    if (*mid < x) lo = mid + 1; else hi = mid;
  }
  return (int)(lo - a);
}
int main(void) { static const int a[6] = {1, 3, 5, 7, 9, 11}; return find(a, 6, 7); }
