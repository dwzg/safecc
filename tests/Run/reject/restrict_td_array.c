/* restrict on a typedef name for an array of pointers to functions (C17 6.7.3p2, p9) */
typedef int (*A[2])(int); static int g(int x) { return x; }
int main(void){ restrict A a = { g, g }; return a[0](0); }
