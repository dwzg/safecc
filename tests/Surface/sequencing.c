#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Sequence points (C17 6.5.13p4, 6.5.14p4, 6.5.15p4, 6.5.17p2, 6.8p4) and
   operands that are not evaluated (6.5.3.4p2). */
int c; int f(int r) { c++; return r; }
struct node { int v; struct node *next; } n1 = {1, 0}, n2 = {2, 0};
int main(void) {
  int n = 0, i = 0, a[4] = {0};
  T((0 && f(1)) == 0 && c == 0); T((3 || f(1)) == 1 && c == 0); T((f(0) || f(7)) == 1 && c == 2);
  T(i++ == 0 && i == 1); T((i++, i) == 2); T((i++ ? i : 0) == 3); T((i = 5, i + 1) == 6);
  i = 0; i = i + 1; T(i == 1); i = (i++, i); T(i == 2); a[i] = i; T(a[2] == 2);
  int *p = a, *q = a + 2; *p++ = *q++; T(a[0] == 2 && p == a + 1 && q == a + 3);
  a[a[0]] = 7; T(a[2] == 7); a[1] = 1; a[a[1]] = 3; T(a[1] == 3);
  struct node *h = &n1, *t = &n1; t = t->next = &n2; T(n1.next == &n2 && t == &n2); h = h->next; T(h->v == 2);
  int x = 4, y; y = x = x * 2; T(y == 8 && x == 8); x = y = x; T(x == 8);
  (x = 2) && (x += 3); T(x == 5); T((x = 1) + (y = 2) == 3); T(((x = 1, x) + (y = 2, y)) == 3);
  T(sizeof(i++) == 4 && sizeof f(1) == 4 && i == 2 && c == 2);
  T(f(1) + f(2) * f(3) == 7 && c == 5); T((c = 0, f(f(f(2)))) == 2 && c == 3);
  i = 0; while (i++ < 3) ; T(i == 4); do i--; while (i > 1 && (i -= 1)); T(i == 1);
  for (i = 0, c = 0; i < 6; i++) { if (i % 2) continue; c += i; if (i == 4) break; } T(i == 4 && c == 6);
  int s = 0; for (;;) { if (++s > 4) break; } T(s == 5);
  T((1 ? 2 : 3 ? 4 : 5) == 2 && (0 ? 2 : 0 ? 4 : 5) == 5); T((1, 2, 3) == 3); T(-i++ == -4 && i == 5); T(- -3 == 3 && 3 - -3 == 6);
  return 0;
}
