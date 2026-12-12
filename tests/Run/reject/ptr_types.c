/* C17 6.5.16.1p1: pointers to types that are not compatible */
int main(void) { int i = 0; long *p = &i; return *p != 0; }
