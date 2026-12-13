/* The array of a member passed for more elements than it has: the next
   member is not an element of it (C17 6.5.6p8). */
#include <safecc.h>
struct s { int v[2]; int k; };
static int sum(const int *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += p[i];
  return s;
}
int main(void) { struct s x = {{1, 2}, 3}; return sum(x.v, 3); }
