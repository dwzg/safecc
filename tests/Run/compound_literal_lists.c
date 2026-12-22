/* Compound literals (C17 6.5.2.5) of structure, union and array type, with
   designators, omitted members and string literals; several in one
   statement; in controlling expressions, loops and substatements; and the
   object each designates: one for each literal of the block it is in, for
   as long as the block runs. main returns 0 if every check holds, or else
   the number of the first that does not. */
typedef unsigned char byte;
enum { ADD = 1, SUB, MUL };
typedef struct { int op; char sign; long arg; } insn;
struct point { int x, y; };
struct line { struct point from, to; int w; };
union num { int i; unsigned char b[4]; long long l; };
struct flags { unsigned a : 3, b : 5; int rest; };
struct node { int v; struct node *next; };

static int failed;
static void check(int n, int ok) { if (!ok && !failed) failed = n; }

static insn code[8];
static int emit(int n, int op, char sign) {
  code[n++] = (insn){op, sign};
  code[n++] = (insn){.arg = op * 10, .op = op + 1};
  return n;
}

static int sum(const int *a, int n) { int s = 0; while (n--) s += *a++; return s; }
static int dist(const struct point *p, const struct point *q) {
  int dx = p->x - q->x, dy = p->y - q->y;
  return dx * dx + dy * dy;
}
static int area(struct point p) { return p.x * p.y; }
static struct point swap(struct point p) { return (struct point){p.y, p.x}; }
static int length(const char *s) { int n = 0; while (s[n]) n++; return n; }

/* C17 6.5.2.5p16, example 8 */
static int again(void) {
  struct point *p = 0, *q;
  int j = 0;
again:
  q = p, p = &((struct point){j++, 7});
  if (j < 2) goto again;
  return p == q && q->x == 1;
}

/* the object keeps its value until its literal is evaluated again */
static int keeps(void) {
  struct point *p = 0;
  int n = 0, s = 0;
again:
  n++;
  p = &(struct point){n, p ? p->y + 10 : 0};
  s = s * 100 + p->y;
  p->y += 5;
  if (n < 3) goto again;
  return s;
}

/* each call has its own objects */
static int depth(int n, const int *up) {
  const int *mine = (int[]){n, n * n};
  int below = n ? depth(n - 1, mine) : 0;
  return below + mine[1] + (up ? up[0] : 0);
}

static int loops(void) {
  int s = 0;
  for (struct node *p = &(struct node){1, &(struct node){2, &(struct node){3, 0}}}; p; p = p->next)
    s = s * 10 + p->v;
  int i = 0;
  while (sum((int[]){i, 1, i}, 3) < 7) i++;
  s = s * 10 + i;
  do i--; while (dist(&(struct point){i, 0}, &(struct point){.y = 0}) > 1);
  s = s * 10 + i;
  for (int k = 0; k < (int[3]){[2] = 4}[2]; k += (struct point){.y = 2}.y)
    if (area((struct point){k, k})) s += area((struct point){.x = k, .y = 5});
    else s += (byte){300 + k};
  switch ((int[]){5, 6, 7}[i]) {
  case 6: s += area((struct point){3, 3}); break;
  default: s = -1;
  }
  /* a new object in each iteration, initialized again */
  for (int k = 0; k < 3; k++) {
    int *q = (int[4]){k};
    q[1] += k + 1;
    s += q[0] + q[1] + q[2]++ + q[3];
  }
  return s;
}

int main(void) {
  int n = emit(0, ADD, '+');
  check(1, n == 2 && code[0].op == ADD && code[0].sign == '+' && code[0].arg == 0);
  check(2, code[1].op == SUB && code[1].sign == 0 && code[1].arg == 10);
  check(3, dist(&(struct point){1, 2}, &(struct point){.y = 6, .x = 4}) == 25);
  check(4, area(swap((struct point){3, 4})) + area(swap(swap((struct point){1, 4}))) == 16);
  check(5, sum((const int[]){1, 2, 3, [5] = 6}, 6) == 12);
  check(6, sizeof (int[]){1, 2, [9] = 0} == 10 * sizeof(int) && sizeof((char[]){"abc"}) == 4);
  check(7, length((char[]){"hello"}) == 5 && length((char[8]){'a', 'b'}) == 2);
  char *s = (char[]){"abc"};
  s[1] = 'x';
  check(8, s[0] == 'a' && s[1] == 'x' && s[2] == 'c' && !s[3]);
  struct line l = (struct line){{1, 2}, .to.y = 5, 9};
  check(9, l.from.x == 1 && l.from.y == 2 && l.to.x == 0 && l.to.y == 5 && l.w == 9);
  l = (struct line){(struct point){7, 8}, *&(struct point){.y = l.w}};
  check(10, l.from.x == 7 && l.from.y == 8 && l.to.x == 0 && l.to.y == 9 && l.w == 0);
  union num u = (union num){.b = {1, 2}};
  check(11, u.i == 0x201 && (union num){.l = 1LL << 33}.i == 0);
  struct flags g = (struct flags){.b = 17, .a = 6}, *h = &(struct flags){9, 33, -1};
  check(12, g.b == 17 && g.a == 6 && !g.rest && h->a == 1 && h->b == 1 && h->rest == -1);
  check(13, (struct point){1, 2}.y + (int[]){3, 4}[1] + *(int[]){5} == 11);
  check(14, ((struct point){1, 2}.x = 40) + 2 == 42);
  int *p = &(int){3}, *q = &(int){3};
  *p += 1;
  check(15, p != q && *p == 4 && *q == 3);
  check(16, again());
  check(17, keeps() == 1530);
  check(18, depth(3, 0) == 14 + 3 + 2 + 1);
  check(19, loops() == 12403);
  const char *names[2] = {(const char[]){'n', 0}, "m"};
  check(20, names[0][0] == 'n' && !names[0][1] && names[1][0] == 'm');
  int x = 1;
  { int y = x, x = (int){y + 1}; check(21, x == 2); }
  if (x) for (int i = 0; i < 2; i++) x += sum((int[2]){i, i}, 2); else x = (int){9};
  check(22, x == 3);
  check(23, (x ? &(struct point){x, 1} : &(struct point){0, x})->y == 1);
  check(24, sizeof (struct line){{1}} == sizeof l && !*(char *){""});
  int *vals = x > 2 ? (int[]){1, 2} : (int[]){3, 4};
  check(25, vals[0] + vals[1] == 3 && (void *)0 == (int *){0});
  return failed;
}
