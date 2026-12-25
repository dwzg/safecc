/* The tag that the first declaration of f declares has the scope of the prototype (C17 6.2.1p4, 6.7p4). */
static int f(int a, int b, int c, int d, int e, int g, int h, int i, struct n *p); struct n { int x; }; static int f(int a, int b, int c, int d, int e, int g, int h, int i, struct n *p) { return p->x + i; } int main(void) { struct n v = { 1 }; return f(1, 2, 3, 4, 5, 6, 7, 5, &v); }
