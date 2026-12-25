/* The same tag in the pointer that the parameter's function returns (C17 6.2.1p4, 6.7.2.3p8, 6.5.2.2p2). */
int f(struct late *(*cb)(int), int x);
struct late { int x; };
static struct late l;
static struct late *g(int x) { l.x = x; return &l; }
int main(void) { return f(g, 0); }
int f(struct late *(*cb)(int), int x) { return cb(x)->x; }
