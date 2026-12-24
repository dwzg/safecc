/* A declaration that is written in another way (safecc.Front.Rewrite), or one
   for which that would not be right. */
struct n { int a; }; int f(int (*cb)(struct n *), struct n v[static 1]); int g(struct n *p) { return p->a; } int f(int (*cb)(struct n *), struct n *v) { return cb(v); } int main(void) { struct n v = { 8 }; return f(g, &v); }
