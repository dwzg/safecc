/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
extern int a[]; static int f(void) { extern int a[]; return a[0]; } int a[3] = { 7 }; int main(void) { return f() + (int)(sizeof a / sizeof a[0]); }
