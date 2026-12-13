struct t { int v; };
extern struct t o;
int g(void) { return o.v; }
