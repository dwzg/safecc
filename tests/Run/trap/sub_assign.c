/* Signed overflow of -= (C17 6.5.16.2p3, 6.5p5): the operator is applied in int. */
int main(void) { int x = -2147483647; x -= 2; return x & 1; }
