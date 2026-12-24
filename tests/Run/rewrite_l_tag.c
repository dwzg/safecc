/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct s { int a; } *p = &(struct s){ 9 }; int main(void) { return p->a; }
