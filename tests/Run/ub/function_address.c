/* A call through an integer that is the address of no function (C17 6.3.2.3p5,
   6.5.2.2p9): next to one. */
#include <stdint.h>
static int f(void) { return 3; }
int main(void) { uintptr_t a = (uintptr_t)f; return ((int (*)(void))(a + 1))(); }
