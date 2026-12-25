/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct pt { int x, y; }; static int f(int a, int b, int c, int d, int e, int g, int h, int i, struct pt p, long j, struct pt q) { return a + h + i + p.x + (int)j + q.y; } int main(void) { struct pt v = { 10, 20 }; return f(1, 2, 3, 4, 5, 6, 7, 8, v, 9, v); }
