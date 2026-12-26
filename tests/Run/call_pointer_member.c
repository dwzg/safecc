/* Calls through pointers of which a member is selected (C17 6.5.2.2p1, 6.5.2.3p3), and
   elements of arrays in the values of calls (6.2.4p8). */
struct in { short h; char k; unsigned char b[2]; };
struct s { int x; struct in i[2]; int a[3], m[2][2]; struct in j; const char *str; };
typedef struct s (*maker)(int);
typedef int row[2];
typedef struct { row r; int n; } R;
struct ops { struct s (*make)(int); maker alt[2]; R (*mr)(int); };
static int calls;
static struct s mk(int n) {
  struct s r = { n, {{2, 3, {4, 5}}, {n, 7, {8, 9}}}, {n, 5, 6}, {{1, n}, {3, 4}}, {10, 11, {n, 13}}, "abc" };
  calls++; return r;
}
static struct s mk2(int n) { struct s r = mk(n + 100); return r; }
static R mkr(int n) { R r = { { n, n + 1 }, 5 }; calls++; return r; }
static const struct ops tab = { mk, { mk, mk2 }, mkr };
static maker gp = mk2;
static struct s (*const fps[2])(int) = { mk, mk2 };
static int via(struct s (*f)(int), const struct ops *o, int i) {
  int r = f(3).x + (*f)(4).a[1] + (**f)(5).i[1].h;       /* 3 + 5 + 5 */
  r += o->make(6).a[0] + o->alt[i](7).a[0] + tab.alt[0](8).m[0][1];   /* 6 + 107 + 8 */
  return r + o->mr(20).r[i] + o->mr(1).n;                /* 21 + 5 */
}
int main(void) {
  int i = 1, r;
  if (via(gp, &tab, i) != 103 + 5 + 105 + 121 + 26) return 1;
  if (calls != 8) return 2;
  if (mk(4).a[i] != 5 || mk(4).i[i].b[0] != 8 || mk(9).j.b[0] != 9 || *mk(9).a != 9) return 3;
  if (mk(4).m[i][0] + *mk(4).m[0] != 4 || mk(7).str[2] != 'c') return 4;
  if ((i ? mk(1) : mk(2)).a[0] != 1 || (calls = 0, mk(5)).a[0] != 5 || calls != 1) return 5;
  if (sizeof mk(3).a != 3 * sizeof(int) || calls != 1) return 6;
  if (fps[0](2).a[0] + fps[i](2).x + gp(1).a[0] != 2 + 102 + 101) return 7;
  { struct s (*mk2)(int) = mk; r = mk2(3).a[0]; { maker mk2[1] = { gp }; r += mk2[0](3).a[0]; } r += mk2(1).x; }
  if (r != 3 + 103 + 1 || mk2(1).a[0] != 101) return 8;
  for (maker f = mk; i < f(4).a[0]; i++) r++;
  return r + (int)mkr(mk(2).a[0]).r[1];                  /* 110 + 3 */
}
