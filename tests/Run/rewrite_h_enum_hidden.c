/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
enum { A = 3 }; int f(void) { int g(void); return g() + A; } int g(void) { return A; } int main(void) { return f(); }
