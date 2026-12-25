/* A counted array turned round by two pointers that pass each other: the check does not
   know that there is an element before the second one (C17 6.5.6p8). */
#include <safecc.h>
static void turn(int *__counted_by(n) p, int n) {
  if (n <= 0) return;
  int *q = p + (n - 1);
  while (p < q) {
    int t = *p;
    *p++ = *q;
    *q-- = t;
  }
}
int main(void) { int a[4] = {1, 2, 3, 4}; turn(a, 4); return a[0]; }
