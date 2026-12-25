/* The ninth parameter has the identifier of the first (C17 6.7p3). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int a) { return a + i; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
