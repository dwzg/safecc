#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Structures as values (C17 6.5.16.1, 6.5.2.2p4, 6.5.2.3p3, 6.8.6.4p3). */
struct in { char c; int v[3]; };
struct out { struct in a, b; struct out *next; };
struct in mk(int k) { struct in r = {k, {k, k + 1, k + 2}}; return r; }
int byval(struct in s) { s.v[1] = 99; s.c++; return s.v[1] + s.c; }
struct in swapv(struct in s) { int t = s.v[0]; s.v[0] = s.v[2]; s.v[2] = t; return s; }
union un { int i; struct in s; };
union un mu(int k) { union un u; u.s = mk(k); return u; }
int main(void) {
  int n = 0;
  struct in a = mk(4), b, c; T(a.c == 4 && a.v[2] == 6);
  c = b = a; b.v[0] = 40; T(c.v[0] == 4 && a.v[0] == 4 && b.v[0] == 40);
  T(byval(a) == 104 && a.v[1] == 5 && a.c == 4);
  a = swapv(a); T(a.v[0] == 6 && a.v[2] == 4);
  T(mk(7).c == 7 && (b = swapv(mk(1))).c == 1 && b.v[0] == 3 && (a = mk(2)).c == 2 && a.v[2] == 4);
  struct out x = {mk(1), mk(2), 0}, y; x.next = &x; y = x; y.next->a.v[0] = 77; T(x.a.v[0] == 77 && y.a.v[0] == 1);
  x.a = x.b; T(x.a.c == 2 && x.a.v[2] == 4); *x.next = y; T(x.a.v[0] == 1);
  x = x; T(x.a.v[1] == 2);
  struct in arr[3]; arr[0] = mk(0); arr[1] = mk(10); arr[2] = arr[1]; arr[1] = arr[0]; T(arr[2].v[1] == 11 && arr[1].v[1] == 1);
  struct in *p = arr; T((*p++).c == 0 && p->v[2] == 2 && (++p)->c == 10 && p - arr == 2);
  int k = 1; T((k ? a : b).c == 2 && (k--, b).c == 1 && k == 0);
  union un u = mu(3), w = u; w.s.v[1] = 0; T(u.s.v[1] == 4);
  T(sizeof(struct in) == 16 && (char *)&a.v - (char *)&a == 4);
  return 0;
}
