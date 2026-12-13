/* Two pointers compared by < (C17 6.5.8p5): defined only for pointers
   into one object, which the check does not know; not in the profile. */
static int f(int *p, int *q) { return p < q; }
int main(void) { int x = 1; return f(&x, &x); }
