/* An array converted to a pointer to its first element (C17 6.3.2.1p3)
   that is passed on: the pointer points to one object, the first element. */
int a[3] = {5, 6, 7};
struct s { int k; int v[2]; };
static int first(const int *p) { return *p; }
static void set(int *p, int v) { *p = v; }
int main(void) {
  struct s x = {1, {2, 3}};
  int t[2] = {8, 9};
  set(a, 4);
  set(x.v, 10);
  set(t, first(a) + first(x.v));
  return t[0] + a[1] + x.v[0] + x.v[1];
}
