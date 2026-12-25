/* An int for the ninth parameter, a union (C17 6.5.2.2p2). */
union u { int x; char c; }; static int f(int a, int b, int c, int d, int e, int g, int h, int q, union u p) { return p.x + q; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
