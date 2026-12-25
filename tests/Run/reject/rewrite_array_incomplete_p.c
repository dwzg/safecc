/* The ninth parameter is an array of arrays of unknown size (C17 6.7.6.2p1). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int p[][]) { return i; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 0); }
