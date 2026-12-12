/* C17 6.5.2.2p9: a call through a pointer to a function whose ninth
   parameter has another type */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j) { return a; }
int main(void) { int (*p)(int, int, int, int, int, int, int, int, long) = (int (*)(int, int, int, int, int, int, int, int, long))f; return p(1,2,3,4,5,6,7,8,9); }
