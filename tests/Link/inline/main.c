/* Inline functions (C17 6.7.4p7): this unit has an inline definition of
`square` only; the external definition is in square.c. */
#include "sq.h"

/* declared inline in this unit and defined in it, with `extern` on the
definition: an external definition */
inline int cube(int x);
extern inline int cube(int x) { return x * square(x); }

int main(void) {
  int r = square(5) + use_square(3) + cube(2) + inc(0);   /* 25 + 9 + 8 + 1 */
  if (square_address() != square) r += 100;
  return r;                                                /* 43 */
}
