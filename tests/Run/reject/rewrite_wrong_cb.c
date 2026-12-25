/* A pointer to a function of another type (C17 6.5.2.2p2, 6.5.16.1p1). */
int f(int (*p)(int)); int g(long x) { return x; } int main(void) { return f(g); } int f(int (*p)(int)) { return p(1); }
