/* C17 6.2.7p1, p2: `struct p` has other members in b.c, so the types of v
are not compatible. */
struct p { int x, y; };
struct p v = { 1, 2 };
int main(void) { return v.x; }
