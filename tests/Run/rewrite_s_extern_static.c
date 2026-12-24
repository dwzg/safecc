/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
static int f(int); extern int f(int); static int f(int x) { return x; } int main(void) { return f(6); }
