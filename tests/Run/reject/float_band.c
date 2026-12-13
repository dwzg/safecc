/* C17 6.5.10p2: the operands of & have integer type */
int main(void) { double a = 1; return (int)(a & 1); }
