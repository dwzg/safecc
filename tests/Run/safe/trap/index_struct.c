/* An index outside an array of structures (C17 6.5.2.1p2, 6.5.6p8). */
struct p { int x; int y; };
static struct p ps[2] = {{1, 2}, {3, 4}};
static int get(int i) { return ps[i].y; }
int main(void) { return get(0) + get(1) + get(-1); }
