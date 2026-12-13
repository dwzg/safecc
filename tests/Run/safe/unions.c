/* Unions of the safe profile (C17 6.7.2.1p16): the members lie at the
   start of the union, and a member that overlaps another has an integer
   object at the same offset and of the same size, of a type other than
   _Bool. What is stored as one member is read as the other (6.5.2.3p3,
   footnote 95). */
union word { int i; unsigned u; };

union pair { unsigned w[2]; int s[2]; };

struct point { int x; int y; };
union shape { struct point p; int r; };

/* A tagged union. */
struct value { int tag; union word v; };

static union word counter;          /* zero, as its first member (6.7.9p10) */
static union word seven = { 7 };    /* initialises the first member */

static int get(union word *w) { return w->i; }

static void put(union word *w, unsigned x) { w->u = x; }

static int value_of(struct value *v) {
  if (v->tag == 0)
    return v->v.i;
  return (int)(v->v.u % 100u);
}

int main(void) {
  union word a;
  a.i = -1;
  int r = a.u == 4294967295u;          /* 1 */

  union pair p;
  p.s[0] = -2;
  p.w[1] = 5;
  r += (int)(p.w[0] - 4294967290u);    /* 4 */
  r += p.s[1];                         /* 5 */

  union shape sh;
  sh.r = 3;
  sh.p.y = 4;
  r += sh.p.x + sh.p.y;                /* 7 */

  struct value v;
  v.tag = 1;
  v.v.u = 4294967295u;
  struct value w;
  w = v;                               /* a structure with a union in it */
  r += value_of(&w);                   /* 95 */
  w.tag = 0;
  w.v.i = 6;
  r += value_of(&w);                   /* 6 */

  r += counter.i;                      /* 0 */
  put(&counter, 3);
  r += get(&counter);                  /* 3 */
  r += (int)seven.u;                   /* 7 */
  return r;                            /* 128 */
}
