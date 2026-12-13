/* A row of an array of arrays converted to a pointer (C17 6.3.2.1p3) that
   is passed on, for one object and for the elements of the row. */
#include <safecc.h>
static int m[2][3] = {{1, 2, 3}, {4, 5, 6}};
static int first(int *p) { return *p; }
static int sum(const int *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += p[i];
  return s;
}
int main(void) {
  int r = first(m[1]);
  for (int i = 0; i < 2; i++) r += sum(m[i], 3);
  return r;
}
