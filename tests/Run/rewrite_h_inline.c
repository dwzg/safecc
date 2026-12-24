/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
int f(void) { int k(void); return k(); } static inline int j(void) { return 2; } int k(void) { return 3; } int main(void) { return f() + j(); }
