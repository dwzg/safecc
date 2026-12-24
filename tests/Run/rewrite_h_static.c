/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
static int x = 3; int f(void) { extern int x; return ++x; } int main(void) { return f() + x; }
