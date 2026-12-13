/* C17 6.2.7p1: one type has a tag, the other has another. */
struct s { int v; };
struct s o = { 1 };
int main(void) { return o.v; }
