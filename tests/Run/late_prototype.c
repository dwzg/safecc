/* Functions that are declared without a prototype, called, and given one later
   (C17 6.7.6.3p14, p15): before, the arguments are promoted (6.5.2.2p6); after,
   they are converted to the types of the parameters (6.5.2.2p7), also after
   another declaration without a prototype (6.2.7p3, p4). */
struct point { int x, y; };
typedef long count;

int add();
count total();
double half();
struct point *move();
struct point mirror();
static int depth();
void note();
int seen;

int before(void) {
  char c = 3;
  short s = -1;
  float q = 5.0f;
  struct point p = { 1, 2 };
  int r = add(c, s) * 10;                           /* 20 */
  r += add(add(1, 1), add(2, 1));                   /* 25 */
  if (total(7L, 2) != 9 || half(q) != 2.5) return 100;
  if (move(&p, 4)->x != 5 || p.x != 5) return 101;
  if (mirror(p).x != 2) return 102;
  note(1), note('\1');
  return r + depth(3);                              /* 28 */
}

int add(int a, int b);

int between(void) { return add(4.9, 1L); }          /* 5 */

int add(int a, int b) { return a + b; }
int add();
count total(count a, int b) { return a + b; }
double half(double x) { return x / 2; }
struct point *move(struct point *p, int dx) { p->x += dx; return p; }
struct point mirror(struct point p) { struct point r = { p.y, p.x }; return r; }
static int depth(int n) { return n ? 1 + depth(n - 1.0) : 0; }
void note(int x) { seen += x; }

int main(void) { return before() + between() + add(5.5, 1.5) + seen + (half(2) == 1); }   /* 28 + 5 + 6 + 2 + 1 = 42 */
