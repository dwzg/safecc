/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
typedef int T; T v = 5; int f(void) { typedef long T; T w = 1; { extern int v; w += v; } return (int)w; } int main(void) { return f(); }
