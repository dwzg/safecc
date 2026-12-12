/* C17 6.5.5p6: INT_MIN % -1, whose quotient is not representable */
#include <limits.h>
static int rem(int a, int b) { return a % b; }
int main(void) { return rem(INT_MIN, -1); }
