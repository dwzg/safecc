/* restrict on a pointer to a function (C17 6.7.3p2): of an object */
static int g(int x) { return x; }
int main(void){ int (*restrict p)(int) = g; return p(0); }
