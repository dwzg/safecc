/* A pointer for the ninth parameter, an int (C17 6.5.2.2p2, 6.5.16.1p1). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j) { return j; }
int main(void) { int x = 1; return f(1, 2, 3, 4, 5, 6, 7, 8, &x); }
