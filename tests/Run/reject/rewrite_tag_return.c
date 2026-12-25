/* The tag in the type that the parameter's function returns has the scope of the prototype, so that the argument has another type (C17 6.2.1p4, 6.7.2.3p8, 6.5.2.2p2). */
int f(struct late (*cb)(int), int x);
struct late { int x; };
static struct late g(int x) { struct late l = { x }; return l; }
int main(void) { return f(g, 0); }
int f(struct late (*cb)(int), int x) { return cb(x).x; }
