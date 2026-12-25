/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
int main(void) { typedef struct T { int a; struct T *n; } T; T x = { 3, 0 }, y = { 4, &x }; typedef union { int i; char c; } U; U u = { .i = 5 }; return y.n->a + y.a + u.i; }
