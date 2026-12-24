/* The first declaration has an array of an incomplete structure type for the ninth parameter (C17 6.7.6.2p1). */
struct inc; static int f(int a, int b, int c, int d, int e, int g, int h, int i, struct inc p[2]); static int f(int a, int b, int c, int d, int e, int g, int h, int i, struct inc *p) { return i; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 0); }
