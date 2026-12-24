/* C17 6.2.4p2, 6.9.1p9: the ninth parameter is an object of the call, whose
   lifetime has ended. */
static int *f(int a, int b, int c, int d, int e, int g, int h, int i, int j) { j += a + b + c + d + e + g + h + i; return &j; }
int main(void) { return *f(1, 2, 3, 4, 5, 6, 7, 8, 9); }
