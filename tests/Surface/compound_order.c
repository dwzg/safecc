#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Compound assignment and calls (C17 6.5.16.2p3, 6.5.2.2p10): the object is
   read after the call that gives the right operand. */
int x = 1, y = 10, calls;
int a[4] = {1, 2, 3, 4};
struct s { int v; unsigned b : 5; short h; } g;
int bump(void) { x += 100; calls++; return 5; }
int setb(void) { g.b = 9; g.v = 70; g.h = -3; return 2; }
int *at(int i) { calls++; return &a[i]; }
int seta(void) { a[2] = 50; return 1; }
int main(void) {
  int n = 0; g.v = 7; g.b = 3; g.h = 9;
  x += bump(); T(x == 106);
  x = 1; x *= bump(); T(x == 505);
  x = 1; x = x + (bump() - 5); T(x == 1 || x == 101);
  g.b += setb(); T(g.b == 11);
  g.b = 3; g.v -= setb(); T(g.v == 68);
  g.h += setb(); T(g.h == -1);
  calls = 0; *at(1) += 5; T(a[1] == 7 && calls == 1);
  calls = 0; (*at(1))++; T(a[1] == 8 && calls == 1);
  calls = 0; --*at(1); T(a[1] == 7 && calls == 1);
  a[2] += seta(); T(a[2] == 51);
  a[2] <<= seta(); T(a[2] == 100);
  int *p = a; *p++ += 4; T(a[0] == 5 && p == a + 1);
  *++p -= 1; T(a[2] == 99 && p - a == 2);
  p[-1] ^= p[0]; T(a[1] == (7 ^ 99));
  unsigned char c = 250; c += 10; T(c == 4);
  c = 3; c -= 4; T(c == 255);
  c = 200; c = c * 2; T(c == 144);
  signed char sc = 100; sc += 100; T(sc == -56);
  return 0;
}
