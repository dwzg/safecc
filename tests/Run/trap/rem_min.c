/* The remainder of the least int and -1: the quotient is not representable (C17 6.5.5p6). */
int m1 = -1;
int main(void) { int x = -2147483647 - 1; return (x % m1) & 1; }
