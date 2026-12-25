/* restrict on a pointer to a function (C17 6.7.3p2): that a pointer points to */
static int g(int x) { return x; }
int main(void){ int (*q)(int) = g; int (*restrict *p)(int) = &q; return (*p)(0); }
