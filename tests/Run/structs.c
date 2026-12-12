/* Structures and unions (C17 6.7.2.1), their members (6.5.2.3), assignment
   (6.5.16.1), and their use as arguments and results (6.5.2.2, 6.8.6.4). */
#include <stddef.h>

static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

struct point { int x; int y; };
struct rect { struct point min, max; };
struct mixed { char c; int i; char d; short s; long l; };
union word { unsigned u; unsigned char bytes[4]; };
struct node { int value; struct node *next; };
typedef struct { char name[8]; int id; } record;

static struct point make(int x, int y) { struct point p; p.x = x; p.y = y; return p; }
static struct point plus(struct point a, struct point b) { return make(a.x + b.x, a.y + b.y); }
static int area(struct rect r) { return (r.max.x - r.min.x) * (r.max.y - r.min.y); }
static void move(struct point *p, int dx, int dy) { p->x += dx; p->y += dy; }
static struct rect bound(struct rect r, struct point p) {
  if (p.x < r.min.x) r.min.x = p.x;
  if (p.y < r.min.y) r.min.y = p.y;
  if (p.x > r.max.x) r.max.x = p.x;
  if (p.y > r.max.y) r.max.y = p.y;
  return r;
}
static int sum(const struct node *n) { int s = 0; for (; n; n = n->next) s += n->value; return s; }

static struct node pool[4];
static record recs[3];

int main(void) {
  struct point p = make(3, 4), q;
  q = p; q.x++; mix(p.x); mix(q.x); mix(q.y);
  struct point r = plus(p, q); mix(r.x * 10 + r.y);
  move(&r, -1, 5); mix(r.x); mix(r.y);
  struct point *pp = &r; mix(pp->x + (*pp).y); pp->y = 2; mix(r.y);
  struct rect box = {{0, 0}, {5, 6}};
  mix(area(box));
  box = bound(box, make(-2, 9)); mix(area(box)); mix(box.min.x); mix(box.max.y);
  struct rect copy = box; copy.min = copy.max; mix(area(copy)); mix(area(box));
  mix(sizeof(struct point) == 2 * sizeof(int));
  mix(offsetof(struct mixed, i) == _Alignof(int));
  mix(offsetof(struct mixed, s) % _Alignof(short) == 0);
  mix(sizeof(struct mixed) % _Alignof(long) == 0);
  mix(offsetof(struct rect, max) == sizeof(struct point));
  /* unions: the bytes of an unsigned (RISC-V and x86 are little-endian) */
  union word w; w.u = 0x04030201u;
  mix(w.bytes[0] + 10 * w.bytes[1] + 100 * w.bytes[2] + 1000 * w.bytes[3]);
  w.bytes[3] = 0; mix(w.u);
  mix(sizeof(union word) == 4);
  /* a linked list */
  for (int i = 0; i < 4; i++) { pool[i].value = (i + 1) * (i + 1); pool[i].next = i < 3 ? &pool[i + 1] : NULL; }
  mix(sum(pool)); mix(sum(&pool[2])); mix(pool[1].next->next->value);
  /* arrays in structures, structures in arrays */
  for (int i = 0; i < 3; i++) {
    recs[i].id = 100 + i;
    for (int j = 0; j < 7; j++) recs[i].name[j] = 'a' + i + j;
    recs[i].name[7] = 0;
  }
  record tmp = recs[0]; recs[0] = recs[2]; recs[2] = tmp;
  mix(recs[0].id); mix(recs[2].name[3]); mix(recs[0].name[0]); mix(sizeof recs / sizeof recs[0]);
  record *rp = &recs[1]; mix(rp->name[6]); mix((rp + 1)->id); mix(rp[-1].id);
  char *np = rp->name; mix(np[2]);
  mix(sizeof(record) == 12);
  return h % 251;
}
