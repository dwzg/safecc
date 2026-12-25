/* A subscript of a pointer parameter (C17 6.5.2.1p2) that points to one object in one of
   the calls. */
static int f(int *p) { return p[1]; }
int main(void) { int a[2] = {1, 2}, x = 3; return f(&a[0]) + f(&x); }
