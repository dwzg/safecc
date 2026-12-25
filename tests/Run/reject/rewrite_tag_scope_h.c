/* The tag that g declares has the scope of its block, so that p is declared with two types (C17 6.2.1p4, 6.7.2.3p8, 6.7p4). */
void g(void) { extern struct n *p; p = 0; } struct n { int a; }; struct n v = { 4 }; struct n *p = &v; int main(void) { return p->a; }
