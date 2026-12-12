/* C17 6.5.7p3: a shift by the width of the promoted left operand */
static unsigned shl(unsigned a, int n) { return a << n; }
int main(void) { return shl(1, 32) != 0; }
