struct p { long x, y; };
extern struct p v;
long g(void) { return v.x; }
