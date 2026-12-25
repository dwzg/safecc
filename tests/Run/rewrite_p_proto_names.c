/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
static int f(int, int, int, int, int, int, int, int *, unsigned char); static int f(int a, int b, int c, int d, int e, int g, int h, int *i, unsigned char j) { return *i + j; } int main(void) { int v = 4; return f(1, 2, 3, 4, 5, 6, 7, &v, 257); }
