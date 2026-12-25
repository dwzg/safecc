/* The ninth parameter is declared again in the outermost block (C17 6.2.1p4, 6.7p3). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int p) { int p = 1; return i + p; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
