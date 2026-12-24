/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, int m[][2]); enum { N = 2 }; static int f(int a, int b, int c, int d, int e, int g, int h, int i, int m[][N]) { return m[1][1] + i; } int main(void) { int m[2][2] = { { 1, 2 }, { 3, 4 } }; return f(1, 2, 3, 4, 5, 6, 7, 5, m); }
