/* C17 6.7.2.1p3: a member of function type, here in the size of an array. The parameters of g are not those of f. */
typedef int T;
int (*f(int a))[sizeof(struct { int g(int T); })] { T b = a; return 0; }
int main(void) { return 0; }
