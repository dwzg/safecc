/* The tag that the parameter in g declares has the scope of the prototype (C17 6.2.1p4, 6.7.2.3p8, 6.7p4). */
int g(void) { int f(struct n *p); return f(0); } struct n { int a; }; int f(struct n *p) { return p != 0; } int main(void) { return g(); }
