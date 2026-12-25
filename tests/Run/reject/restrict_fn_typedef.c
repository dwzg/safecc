/* restrict on a pointer to a function type that has a name (C17 6.7.3p2) */
typedef int F(int); static int g(int x) { return x; }
int main(void){ F *restrict p = g; return p(0); }
