/* restrict on a typedef name for a pointer to a function (C17 6.7.3p2) */
typedef int (*P)(int); static int g(int x) { return x; }
int main(void){ P restrict p = g; return p(0); }
