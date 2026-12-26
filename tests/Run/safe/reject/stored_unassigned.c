/* A pointer in a structure of automatic storage duration is read before
   it is assigned on every path (C17 6.3.2.1p2). */
struct s { int n; int *p; };
static int g = 1;
static int f(int k) {
  struct s s;
  s.n = 1;
  if (k) s.p = &g;
  return *s.p;
}
int main(void) { return f(1); }
