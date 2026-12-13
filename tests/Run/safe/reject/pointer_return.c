/* A function that returns a pointer. */
static int *f(int *p) { return p; }
int main(void) { int x = 1; return *f(&x); }
