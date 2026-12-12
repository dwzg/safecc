/* C17 6.5.3.2p1: the address of a member of a structure value that is not an lvalue */
struct p { int x, y; };
static struct p g(void) { struct p r = {1, 2}; return r; }
int main(void) { int *q = &g().x; return q != 0; }
