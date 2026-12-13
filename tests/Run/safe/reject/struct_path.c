/* A structure that is assigned on one path only and returned
   (C17 6.3.2.1p2). */
struct p { int x; int y; };
static struct p f(int k) { struct p r; if (k) { r.x = 1; r.y = 2; } return r; }
int main(void) { return f(1).x; }
