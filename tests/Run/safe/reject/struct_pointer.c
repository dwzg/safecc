/* A member named through a pointer to its structure (C17 6.5.2.3p4). */
struct p { int x; int y; };
static struct p g = {1, 2};
int main(void) { struct p *q = &g; return q->x + q->y; }
