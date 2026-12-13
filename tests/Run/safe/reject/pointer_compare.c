/* A comparison of a pointer (C17 6.5.9). */
static int f(int *p) { return p == 0; }
int main(void) { int x = 1; return f(&x); }
