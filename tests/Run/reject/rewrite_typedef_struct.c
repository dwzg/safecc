/* An int for the ninth parameter, a structure by a typedef name (C17 6.5.2.2p2). */
typedef struct { int x; } S; static int f(int a, int b, int c, int d, int e, int g, int h, int q, S p) { return p.x + q; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
