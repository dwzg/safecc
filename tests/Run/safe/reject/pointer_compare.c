/* Two pointers compared (C17 6.5.9): only a comparison with a null
   pointer is in the profile. */
static int f(int *p, int *q) { return p == q; }
int main(void) { int x = 1; return f(&x, &x); }
