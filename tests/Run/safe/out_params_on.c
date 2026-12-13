/* Out-parameters passed on: a function may hand its own out-parameter,
   or the address of a part of what it points to, to another function
   that fills it; what the call fills is assigned after it
   (C17 6.3.2.1p2, 6.5.2.2p4, 6.5.3.2p3). */
struct point { int x; int y; };
struct box { struct point lo; struct point hi; };

static void get(int *p, int v) { *p = v; }

static void origin(struct point *p) {
  get(&p->x, 1);
  get(&p->y, 2);
}

static void corners(struct box *b) {
  origin(&b->lo);
  b->hi.x = 3;
  b->hi.y = 4;
}

static void twice(int *p) {
  get(p, 5);
  *p += *p;
}

/* a pointer that is not an out-parameter: what it points to is assigned */
static int keep(struct point *p) {
  get(&p->x, 7);
  return p->x + p->y;
}

int main(void) {
  struct box b;
  int t;
  struct point q = {1, 1};
  corners(&b);
  twice(&t);
  int k = keep(&q);
  return b.lo.x + b.lo.y + b.hi.x + b.hi.y + t + k;
}
