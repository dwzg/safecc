/* Members of structure and union values that are no lvalues: of the result
   of an assignment, of ?:, of a comma and of a call (6.5.2.3p3, 6.2.4p8). */
struct in { short h; char *s; };
struct P { int x; long y; struct in i; char c[3]; };
union U { int a; unsigned char b[4]; };

static struct P a = { 1, 2, { 3, "k" }, "ab" }, b = { 10, 20, { 30, "z" }, "cd" };

static struct P mk(int n) { struct P r = { n, n + 1, { 7, "q" }, "xy" }; return r; }

int main(void) {
  struct P t, u, *p = &t;
  union U v = { 5 }, w = { 9 };
  int n = 0, r = 0;
  r += (n ? a : b).x;
  r += (int)(t = a).y;
  r += (n++, *p).i.h;
  r += (n ? *p : b).i.s[0] == 'k';
  r += (t = u = b).i.h;
  r += (v = w).a;
  if ((t = mk(40)).y == 41) r += t.x;
  r += sizeof (n ? a : b).i == sizeof(struct in);
  r += (r > 0 ? (t.x = 3, t) : u).x;
  r += (p->i = b.i).h + ((u = t).i.s == t.i.s);
  r += mk(4).x + mk(5).i.h + ((t = a).c[1] == 'b') + (n ? a : b).c[0] - 'a';
  return r;
}
