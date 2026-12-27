/* The value of an object of character type passed for a count of character
   type (C17 6.5.2.2p7). Such an object may hold a byte of a pointer (6.2.6.1p4),
   which the check of the count would turn into a number, so the program with
   checks is not shown to be this one, and --safe rejects it. */
#include <safecc.h>
static int last(const int *__counted_by(n) p, unsigned char n) { return p[n - 1]; }
int main(void) {
  int a[3] = {1, 2, 3};
  unsigned char k = 3;
  return last(a, k);
}
