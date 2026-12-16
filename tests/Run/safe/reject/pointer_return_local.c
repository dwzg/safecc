/* A function that returns the address of one of its own objects, whose
   lifetime ends at the return (C17 6.2.4p2): the pointer would be
   indeterminate in the caller. */
static int *f(void) { int x = 1; return &x; }
int main(void) { int *p = f(); return p == 0; }
