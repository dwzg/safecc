#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Initializers (C17 6.7.9): designators, overrides, brace elision,
   completion of arrays, zero for the rest, evaluation again each time. */
struct p { int x, y; };
struct q { struct p a[2]; int z; union { int i; char c; } u; };
struct r { char name[5]; short k; };
int g1[] = {[2] = 5, 6, [0] = 1};
struct q g2 = {.a[1].y = 4, 9, .a[0] = {1}, .a[0].y = 2};
struct q g3 = {{{1, 2}, 3}, .u.c = 'x'};
char s1[] = "ab", s2[2] = "ab", s3[5] = {'h', [3] = 'i'}, s4[] = {"xyz"};
int m[2][3] = {1, 2, 3, 4}, m2[][2] = {{1}, {2, 3}, 4};
struct r tab[3] = {{"one", 1}, {.k = 2, .name = "two"}, {"four", 4}};
int *gp = &g2.a[1].y, *ge = g1 + 4; char *str = "hello" + 1;
int cnt; int next(void) { return ++cnt; }
int main(void) {
  int n = 0;
  T(sizeof g1 / sizeof *g1 == 4 && g1[0] == 1 && g1[1] == 0 && g1[2] == 5 && g1[3] == 6);
  T(g2.a[0].x == 1 && g2.a[0].y == 2 && g2.a[1].x == 0 && g2.a[1].y == 4 && g2.z == 9 && g2.u.i == 0);
  T(g3.a[0].y == 2 && g3.a[1].x == 3 && g3.a[1].y == 0 && g3.z == 0 && g3.u.c == 'x');
  T(sizeof s1 == 3 && s1[2] == 0 && s2[1] == 'b' && s3[1] == 0 && s3[3] == 'i' && s3[4] == 0 && sizeof s4 == 4);
  T(m[0][2] == 3 && m[1][0] == 4 && m[1][1] == 0 && sizeof m2 == 24 && m2[0][1] == 0 && m2[1][1] == 3 && m2[2][0] == 4);
  T(sizeof tab == 24 && tab[1].name[2] == 'o' && tab[1].name[3] == 0 && tab[2].name[3] == 'r' && tab[2].k == 4);
  T(*gp == 4 && ge[-1] == 6 && *str == 'e');
  struct q l = {.a = {[1] = {.y = 7}}, .z = next()}; T(l.a[1].y == 7 && l.a[0].x == 0 && l.z == 1 && l.u.i == 0);
  struct p o = {1, 2}; struct q c = {o, {3, 4}, 5}; T(c.a[0].y == 2 && c.a[1].x == 3 && c.a[1].y == 4 && c.z == 5);
  int v[3] = {next(), next()}; T(v[0] + v[1] == 5 && v[2] == 0);
  int t = 0;
  for (int i = 0; i < 3; i++) { int w[4] = {i}; t += w[0] + w[3]; w[3] = 50; static int st = 5; st++; t += st; }
  T(t == 3 + 6 + 7 + 8);
  int self = sizeof self; T(self == 4);
  int sc = {3}; int *ps = {&sc}; T(*ps == 3);
  struct p *h = &(struct p){.y = 3}; h->x += 2; T(h->x == 2 && h->y == 3);
  T(((int[]){1, 2, 3})[1] == 2); T(sizeof((char[]){"abc"}) == 4);
  union { int i; struct p s; } u = {.s = {1, 2}, .s.y = 5}; T(u.s.y == 5);
  return 0;
}
