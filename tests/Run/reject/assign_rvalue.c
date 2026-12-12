/* C17 6.5.16p2: assignment to something that is not an lvalue */
int main(void) { int a = 1; a + 1 = 2; return a; }
