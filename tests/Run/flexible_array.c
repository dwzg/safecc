/* Flexible array members (C17 6.7.2.1p18): size and offset, access through
   a union with room for the elements, assignment of the structure, which
   leaves the member out. */
#include <stddef.h>
struct msg { int n; char tag; short data[]; };
struct d { char c; double v[]; };
struct q { unsigned f : 3; unsigned g : 7; const unsigned char bytes[]; };
union box { struct msg m; unsigned char raw[64]; };
_Static_assert(sizeof(struct msg) == 8, "size");
_Static_assert(offsetof(struct msg, data) == 6, "off");
_Static_assert(sizeof(struct d) == 8 && offsetof(struct d, v) == 8, "d");
_Static_assert(sizeof(struct q) == 4 && offsetof(struct q, bytes) == 2 && _Alignof(struct q) == 4, "q");
static int sum(const struct msg *m) { int s = 0; for (int i = 0; i < m->n; i++) s += m->data[i]; return s; }
static union box b;
static union { struct d d; double space[8]; } dbuf;
int main(void) {
  struct msg *m = &b.m;
  m->n = 5; m->tag = 'x';
  for (int i = 0; i < m->n; i++) m->data[i] = (short)(i * 3 + 1);
  int r = sum(m);                                  /* 1+4+7+10+13 = 35 */
  r += b.raw[6] + b.raw[8];                        /* 1 + 4 */
  short *p = b.m.data + 2; r += *p;                /* 7 */
  r += (int)((unsigned char *)m->data - b.raw);    /* 6 */
  struct d *d = &dbuf.d;
  d->c = 1; d->v[0] = 1.5; d->v[2] = 2.5;
  r += (int)(d->v[0] + d->v[2]) + (dbuf.space[1] != 0);   /* 4 + 1 */
  struct msg copy = *m;                            /* the member is not copied */
  r += copy.n + (copy.tag == 'x');                 /* 6 */
  struct q *q = (struct q *)b.raw; r += (int)sizeof(q->bytes[0]) + q->bytes[4];  /* 1 + raw[6] = 1 */
  struct msg init = { 2, 'y' }; r += init.n;       /* 2 */
  r += _Generic(m->data, short *: 1, default: 0) + _Generic(q->bytes, const unsigned char *: 1, default: 0);
  return r;                                        /* 35+5+7+6+5+6+2+2+2 = 70 */
}
