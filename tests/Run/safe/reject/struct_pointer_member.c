/* A structure with a member that is a pointer (C17 6.7.2.1), as a
   value. */
struct p { int x; int *q; };
static struct p f(struct p a) { return a; }
int main(void) { struct p a; a.x = 1; a.q = &a.x; return f(a).x; }
