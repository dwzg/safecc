/* A pointer to a const type passed on as a pointer to a type that is
   not (C17 6.7.3p6). */
static int set(int *p) { *p = 1; return 0; }
static int f(const int *p) { return set((int *)p); }
int main(void) { int x = 1; return f(&x); }
