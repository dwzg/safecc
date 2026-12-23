#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Pointers (C17 6.5.6p8, p9, 6.5.8p5, 6.5.9p6, 6.3.2.3). */
struct s { int a, b; char c[4]; } g;
int a[5] = {1, 2, 3, 4, 5}, m[3][4];
int add(int x, int y) { return x + y; } int sub(int x, int y) { return x - y; }
int (*pick(int k))(int, int) { return k ? add : sub; }
int sum(const int *p, const int *e) { int s = 0; while (p != e) s += *p++; return s; }
int main(void) {
  int n = 0;
  T(&a[1] < &a[3] && a + 5 > &a[4] && &a[5] - a == 5 && &a[2] - &a[4] == -2);
  T(sum(a, a + 5) == 15 && sum(a + 5, a + 5) == 0);
  T(&g.a < &g.b && (char *)&g.b < g.c && &g.c[4] > g.c);
  T((void *)&g == (void *)&g.a && &m[0][0] == m[0] && (void *)m == m[0]);
  T(&m[2] - m == 2 && m[1] - m[0] == 4 && *(*(m + 1) + 2) == 0 && sizeof m[0] == 16 && sizeof(*m)[0] == 4);
  m[1][2] = 9; int (*r)[4] = m + 1; T((*r)[2] == 9 && r[0][2] == 9 && *(r[-1] + 6 - 4) == 0);
  T(2[a] == 3 && *(a + 1) == 2 && &*a == a && &a[0] + 1 == a + 1);
  int *p = a, *q = 0, **pp = &p; ++*pp; T(*p == 2 && p != q && !q); *(*pp)++ = 20; T(a[1] == 20 && *p == 3);
  T(p >= a && p <= a + 5 && !(p < a)); q = &a[4]; T(q[-4] == 1 && *q-- == 5 && *--q == 3);
  int (*t[2])(int, int) = {add, sub}, (*f)(int, int) = &add; T(t[1](5, 3) == 2 && (*f)(1, 2) == 3 && (**f)(2, 2) == 4 && pick(0)(9, 4) == 5 && f == add && f != sub);
  const char *s = "abc"; int l = 0; while (*s++) l++; T(l == 3 && s[-2] == 'c' && *"xyz" == 'x' && "xyz"[2] == 'z' && sizeof "xyz" == 4);
  unsigned char *b = (unsigned char *)&a[0]; a[0] = 0x01020304; T(b[0] == 4 && b[3] == 1); b[1] = 0; T(a[0] == 0x01020004);
  long x = (long)&g; T((struct s *)x == &g && x % 4 == 0); T((int *)0 == 0 && (void *)0 == (int *)0);
  p = &a[3]; T((p > a ? p : a) == a + 3 && (p - a) * 2 == 6 && (p -= 2) == a + 1 && (p += 1, *p) == 3);
  return 0;
}
