/* Inline functions (C17 6.7.4p7): a declaration with `extern` makes the
definition of this unit the external definition. */
#include "sq.h"

extern inline int square(int x);

int use_square(int x) { return square(x) + inc(-1); }
int (*square_address(void))(int) { return square; }
