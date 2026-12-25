/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct s { int a; }; int main(void) { auto struct s v = { 3 }; auto int a[2] = { 1, 2 }; auto int *p = a; for (auto int i = 0; i < 2; i++) v.a += p[i]; return v.a; }
