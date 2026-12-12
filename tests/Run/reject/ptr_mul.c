/* C17 6.5.5p2: the operands of * have arithmetic type */
int main(void) { int a[2] = {1, 2}; int *p = a; return p * 2 != 0; }
