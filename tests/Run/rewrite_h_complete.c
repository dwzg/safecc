/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
extern int a[3]; static int f(void) { extern int a[]; return sizeof a / sizeof a[0]; } int a[3]; int main(void) { return f(); }
