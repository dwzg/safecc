/* A store through a counted pointer one element past the count
   (C17 6.5.2.1p2, 6.5.6p8). */
#include <safecc.h>
static void fill(int *__counted_by(n) p, int n) {
  for (int i = 0; i <= n; i++) p[i] = i;
}
int main(void) { int a[4] = {0}; int after = 7; fill(a, 4); return after; }
