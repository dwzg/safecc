/* A pointer parameter is assigned (C17 6.5.16.1). */
static int f(int *p, int *q) { p = q; return *p; }
int main(void) { int x = 1; return f(&x, &x); }
