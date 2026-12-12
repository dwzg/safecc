/* Compound literals (C17 6.5.2.5): in functions and outside, arrays,
   structures, unions and scalars, as lvalues, with designators. */
struct pt { int x, y; };
struct line { struct pt a, b; int tag[3]; };
union u { int i; unsigned char c[4]; };

static int sum(const int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }
static int dist(struct pt p) { return p.x * 10 + p.y; }
static int dline(const struct line *l) { return l->a.x + l->a.y * 2 + l->b.x * 3 + l->b.y * 4 + l->tag[2]; }

int *gp = (int[]){ 4, 5, 6 };
struct pt *gpt = &(struct pt){ .y = 7 };
const char *gs = (const char[]){ "hey" };
int gsz = sizeof (int[]){ 1, 2, 3, 4, 5 };

int main(void) {
  int r = 0;
  r += sum((int[]){ 1, 2, 3 }, 3);                 /* 6 */
  r += dist((struct pt){ 2, 3 });                  /* 23 */
  r += dline(&(struct line){ .b = { 1, 2 }, .tag = { [2] = 5 } }); /* 3+8+5 = 16 */
  r += (struct pt){ .y = 4 }.y;                    /* 4 */
  r += (int){ 9 };                                 /* 9 */
  int *p = (int[4]){ [1] = 2 };
  p[0] = 11; p[3] += 1;
  r += p[0] + p[1] + p[2] + p[3];                  /* 14 */
  struct pt *q = 0;
  int i = 0;
again:;
  struct pt *n = &(struct pt){ i, i * 2 };
  if (q) r += (q == n);                            /* same object each time: +2 */
  q = n;
  r += n->x + n->y;                                /* 0 + 3 + 6 = 9 */
  if (++i < 3) goto again;
  (struct pt){ 1, 2 }.x = 5;
  (int){ 3 }++;
  r += gp[0] + gp[2] + gpt->x + gpt->y;            /* 4+6+0+7 = 17 */
  gp[1] = 20; r += gp[1];                          /* 20 */
  r += gs[0] == 'h' && gs[3] == 0;                 /* 1 */
  r += gsz / sizeof(int);                          /* 5 */
  r += (union u){ .c = { 1, 0, 0, 0 } }.c[0];      /* 1 */
  r += sizeof (char[]){ "abcd" };                  /* 5 */
  unsigned char *b = (unsigned char[]){ "xy" };
  r += b[1] - b[0];                                /* 1 */
  return r & 0xff;
}
