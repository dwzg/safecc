/* Declarators of many forms (C17 6.7.6): in parentheses (6.7.6p6), pointers to arrays, functions and arrays as
   parameters (6.7.6.3p7, p8), and pointers to functions that return pointers to functions. */
struct point { int x, y; };

static int (max)(int a, int b) { return a > b ? a : b; }
static int (min)(int a, int (b)) { return a < b ? a : b; }
static int twice(int x) { return 2 * x; }
static int next(int x) { return x + 1; }

static int apply(int f(int), int (*g)(int), int x) { return f(g(x)); }
static int row(int (*m)[3], int i) { return m[i][0] + m[i][1] + m[i][2]; }
static int corner(const int (*m)[2][3]) { return (*m)[1][2]; }
static int last(const struct point p[], int n) { return p[n - 1].x * 10 + p[n - 1].y; }
static int (*choose(int which))(int) { return which ? next : twice; }

static int (*(*const makers[2])(int))(int) = { choose, choose };

int main(void) {
  int (a) = 3, (*(p)) = &a;
  int m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
  struct point q[2] = { { 1, 2 }, { 3, 4 } };
  int (*(*pick)(int))(int) = choose;
  int (*r)[3] = m + 1;
  int s = 0;
  s += (max)(*p, 2) + min(*p, 2);            /* 3 + 2 */
  s += apply(twice, next, 4);                /* 10 */
  s += row(m, 1) + row(r, 0) + (*r)[2];      /* 15 + 15 + 6 */
  s += corner((const int (*)[2][3])&m);      /* 6 */
  s += last(q, 2);                           /* 34 */
  s += pick(0)(5) + makers[1](1)(6);         /* 10 + 7 */
  return s;                                  /* 108 */
}
