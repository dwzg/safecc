/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct s { int *p; int n; }; static const struct s t[] = { { (int[]){ 1, 2, 3 }, 3 }, { (int[]){ 4 }, 1 } }; int n = sizeof (char[]){ "abcd" }; int main(void) { return t[0].p[2] + t[1].p[0] + t[0].n + n; }
