/* The address of an object that is not assigned is passed: the function
   would read an indeterminate value through it (C17 6.3.2.1p2). */
static int get(const int *p) { return *p; }
int main(void) { int x; return get(&x); }
