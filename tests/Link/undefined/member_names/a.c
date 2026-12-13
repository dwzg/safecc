/* C17 6.2.7p1: corresponding members have the same name. */
struct p { int x, y; };
int get(struct p *q);
int main(void) { struct p v = { 1, 2 }; return get(&v); }
