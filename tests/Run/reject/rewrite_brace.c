/* An int for the eighth parameter, a structure (C17 6.5.2.2p2), and too many arguments but for that. */
struct pt { int x, y; }; static int f(int a, int b, int c, int d, int e, int g, int h, struct pt p, int q) { return p.x + q; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
