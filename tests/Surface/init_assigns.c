#define T(c) do { n++; if (!(c)) return n; } while (0)
/* The initializer of an object is a full expression (C17 6.8p4), so its side
   effects, on the object too (6.2.1p7: it is in scope), come before the object
   takes the value (5.1.2.3p3). */
struct s { int a, b; };
int main(void) {
  int n = 0;
  int x = x = 3; T(x == 3);
  int y = (y = 4) + 1; T(y == 5);
  int *p = (p = &x, p); T(p == &x);
  struct s u = {1, 2}, v = (v.a = 7, u); T(v.a == 1 && v.b == 2);
  volatile int w = w = 6; T(w == 6);
  double d = d = 2; T(d == 2);
  char c = c = 'c'; T(c == 'c');
  for (int i = i = 0; i < 2; i++) { int z = z = i; T(z == i); }
  return 0;
}
