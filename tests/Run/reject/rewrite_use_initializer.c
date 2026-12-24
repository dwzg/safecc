/* G is declared in the block of f and after the initializer (C17 6.2.1p4, 6.5.1p2). */
int f(void) { extern int g; return g; } int *p = &g; int g; int main(void) { return f() + *p; }
