/* An index outside an array that a stored pointer leads to (C17
   6.5.2.1p2, 6.5.6p8). */
struct box { int v[3]; };
static struct box b, *p = &b;
static int three = 3;
int main(void) { p->v[three] = 1; return 0; }
