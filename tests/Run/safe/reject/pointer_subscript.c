/* A subscript of a pointer parameter (C17 6.5.2.1p2). */
static int f(int *p) { return p[1]; }
int main(void) { int a[2] = {1, 2}; return f(&a[0]); }
