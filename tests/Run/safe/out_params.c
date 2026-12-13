/* Out-parameters: a function that assigns the whole object a parameter
   points to on every path before it reads it, and before it returns, may
   be passed the address of an object that is not assigned yet; the caller
   reads the object after the call (C17 6.3.2.1p2, 6.5.2.2p4). */
struct point { int x; int y; };
struct box { struct point lo; struct point hi; int tag; };

static void get(int *p, int v) { *p = v; }

static void origin(struct point *p) {
  p->x = 0;
  p->y = 0;
}

/* assigned on every path, then read */
static int pick(int *p, int c) {
  if (c) {
    *p = 7;
    return *p + 1;
  }
  *p = 3;
  return *p;
}

static void both(long *a, long *b) {
  *a = 40;
  *b = *a + 2;
}

int main(void) {
  int x;
  int y;
  int a[3];
  struct point o;
  struct box b;
  long l1;
  long l2;
  get(&x, 5);
  int r = pick(&y, x > 2);
  get(&a[0], 1);
  get(&a[1], 2);
  get(&a[2], 3);
  origin(&o);
  origin(&b.lo);
  b.hi.x = 4;
  b.hi.y = 6;
  b.tag = 1;
  both(&l1, &l2);
  return x + y + r + a[0] + a[1] + a[2] + o.x + o.y + b.lo.x + b.hi.y + b.tag
      + (int)(l2 - l1);
}
