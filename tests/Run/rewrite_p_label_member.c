/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct m { int j; }; static int f(int a, int b, int c, int d, int e, int g, int h, int i, int j) { struct m v = { .j = j }; if (i) goto j; return 0; j: return v.j + i; } int main(void) { return f(1, 2, 3, 4, 5, 6, 7, 5, 6); }
