/* C17 6.5.16p2: a member of a structure value that is not an lvalue is assigned to */
struct p { int x, y; };
static struct p g(void) { struct p r = {1, 2}; return r; }
int main(void) { g().x = 1; return 0; }
