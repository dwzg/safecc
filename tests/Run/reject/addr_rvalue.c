/* C17 6.5.3.2p1: the operand of & is not an lvalue */
int main(void) { int x = 1; int *p = &(x + 1); return *p; }
