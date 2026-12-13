/* A pointer to a volatile type (C17 6.7.3p7). */
static int f(volatile int *p) { return *p; }
int main(void) { int x = 1; return f(&x); }
