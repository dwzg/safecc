/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
int f(int (*p)[3]); int f(int (*p)[3]); int f(int (*p)[3]) { return (*p)[1]; } int main(void) { int b[3] = { 1, 2, 3 }; return f(&b); }
