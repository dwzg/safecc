/* C17 6.5.16.1p1: a floating value is not assigned to a pointer */
int main(void) { int x = 0; double d = 1; int *p = &x; p = d; return 0; }
