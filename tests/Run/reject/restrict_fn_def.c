/* restrict on a pointer to a function (C17 6.7.3p2): in a definition */
static int f(int (*restrict p)(int)) { return p(0); } static int g(int x) { return x; }
int main(void){ return f(g); }
