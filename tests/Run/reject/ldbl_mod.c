/* C17 6.5.5p2: the operands of % have integer type. */
int main(void) { long double x = 5; return (int)(x % 2); }
