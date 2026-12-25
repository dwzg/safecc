/* A function that is called through a pointer: the call passes no number of elements
   (C17 6.5.2.2p9). */
static int third(const int *p) { return p[2]; }
static int twice(int (*f)(const int *), const int *p) { return 2 * f(p); }
int main(void) { static const int a[3] = {1, 2, 3}; return twice(third, a) + third(a); }
