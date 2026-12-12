/* C17 6.5.2.2p9: a function with a variable number of arguments, called
   through a pointer to a function with a fixed number */
static int f(int a, int b, int c, int d, int e, int g, int h, ...) { return a; }
int main(void) { int (*p)(int, int, int, int, int, int, int, int, int) = (int (*)(int, int, int, int, int, int, int, int, int))f; return p(1,2,3,4,5,6,7,8,9); }
