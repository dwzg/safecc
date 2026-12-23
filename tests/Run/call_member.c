/* Members of the value of a call (C17 6.5.2.3p3, 6.2.4p8): the call is
   evaluated once, where it stands; scalar, nested, floating, pointer, union
   and array members; in initializers, conditions, loops, arguments and
   operands that are not evaluated. */
struct in { short h; unsigned char k; };
struct date { int year, month, day; };
typedef struct { double d; float f; struct in i; const char *s; } rec;
union num { unsigned u; unsigned char b[4]; };
struct bits { unsigned lo : 3, hi : 5; int rest; };
struct fixed { const int id; int v; };
typedef const struct date cdate;     /* the value of a call is not const (6.7.6.3p5) */

static int calls, trace;
static struct date mk(int y, int m) { struct date d = { y, m, ++calls }; trace = (trace * 3 + calls % 3) % 10000; return d; }
static struct date next(struct date d) { calls++; d.day++; return d; }
static rec mkrec(int n) { rec r = { n + 0.5, n * 2.0f, { (short)-n, 200 }, "abc" }; r.s += n % 3; calls++; return r; }
static union num mknum(unsigned x) { union num n; n.u = x; return n; }
static struct bits mkbits(unsigned x) { struct bits b = { x & 7, x >> 3, 9 }; return b; }
static struct fixed mkfixed(int x) { struct fixed f = { x, x + 1 }; return f; }
cdate mkc(int y) { cdate d = { y, 1, 2 }; return d; }
struct date later(int);
static int count(int n) { return n == 0 ? 0 : mk(n, n).month + count(n - 1) - mk(n, 1).year + 1; }

/* The names of the function or of its type mean something else in a block. */
static int shadow(void) {
  int r = 0;
  { struct date { char c; } x = { 1 }; r += mk(1, 1).year + x.c; }   /* another type of the tag */
  { typedef int rec; rec x = 2; r += mkrec(1).i.k - 200 + x; }
  { struct date (*f)(int, int) = mk; r += f(4, 1).year; }
  { struct date (*mk)(struct date) = next; r += mk((struct date){ 1, 2, 3 }).day; }
  return r;                                                          /* 2 + 2 + 4 + 4 */
}

/* Members that the elaborator reads from an object of its own. */
static int others(void) {
  int r = mknum(6).b[0] + mknum(6).b[3];                             /* arrays */
  r += mkbits(0x55).lo + mkbits(0x55).hi + mkbits(1).rest;           /* 5 + 10 + 9 */
  r += mkfixed(4).id + mkfixed(4).v;                                 /* 4 + 5 */
  return r;
}

int main(void) {
  int r = 0, i = 5;
  if (mk(7, 8).month != 8 || calls != 1) return 1;
  if (mk(2, 3).year * 10 + mk(4, 5).month != 25 || calls != 3) return 2;    /* two objects */
  r += next(next(mk(1, 2))).day;                                   /* 4 + 2 */
  if (r != 6 || calls != 6) return 3;
  int day = mk(1, 1).day, k = mkrec(3).i.k;                        /* 7, 200 */
  if (day != 7 || k != 200) return 4;
  if (mkrec(3).i.h != -3 || mkrec(1).d != 1.5 || mkrec(2).f != 4.0f || *mkrec(1).s != 'b') return 5;
  if (mknum(0x01020304u).u != 0x01020304u) return 6;
  if (others() != 39) return 7;
  if (mkc(3).year != 3) return 8;
  calls = 0;
  while (mk(0, i).month > 0) i--;                                  /* 6 calls */
  for (int j = mk(3, 0).year; mk(j, 0).year < 6; j = mk(j, 0).year + 1) r++;  /* 1 + 4 + 3 calls */
  do r++; while (mk(1, 0).month);
  if (calls != 15 || r != 10) return 9;
  switch (mk(1, 2).month) { case 2: r += 5; break; default: return 10; }
  r += (i ? mk(1, 1) : mk(20, 1)).year;                            /* one of them */
  r += (calls = 0, mk(2, 1)).day;
  if (calls != 1 || r != 36) return 11;
  r += (int)sizeof(mk(1, 1).day) - 4;                                /* not evaluated */
  if (calls != 1) return 12;
  r += shadow();
  r += later(3).year + (later)(3).month;                               /* 3 + 4 */
  trace = 0; calls = 0;
  r += count(3);
  if (calls != 6 || trace != ((((1 * 3 + 2) * 3 + 0) * 3 + 1) * 3 + 2) * 3) return 13;
  struct date *p = &(struct date){ 1, 2, 3 };
  p->year = next(*p).day + (p->month + mk(9, 9).month);              /* 4 + 2 + 9 */
  return r + p->year;                /* 36 + 12 + 7 + 3 + 15 */
}
struct date later(int y) { struct date d = { y, y + 1, 0 }; return d; }
