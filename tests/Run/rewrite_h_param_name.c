/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct n { int a; }; int main(void) { int f(struct n *n, int k); struct n v = { 4 }; int k = 5; return f(&v, k); } int f(struct n *n, int k) { return n->a + k; }
