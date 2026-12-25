/* Arithmetic on a pointer parameter (C17 6.5.6p8) that points to one object in one of the
   calls. */
static int f(int *p) { return *(p + 1); }
int main(void) { int a[2] = {1, 2}; return f(&a[0]) + f(&a[1]); }
