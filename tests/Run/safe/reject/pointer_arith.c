/* Arithmetic on a pointer parameter (C17 6.5.6p8): a pointer of the
   profile points to one object. */
static int f(int *p) { return *(p + 1); }
int main(void) { int a[2] = {1, 2}; return f(&a[0]); }
