/* `static` in the brackets of a parameter: every call passes at least as many elements
   (C17 6.7.6.3p7). */
enum { N = 4 };
struct s { int v[N]; };
static int at(const int a[static N], int i);
static int last(const int a[const static sizeof(struct s) / sizeof(int)]) { return a[N - 1]; }
static void swap(int a[static 2]) { int t = a[0]; a[0] = a[1]; a[1] = t; }

int main(void) {
  int x[9] = {1, 2, 3, 4, 5, 6, 7, 8, 9};
  struct s y = {{10, 11, 12, 13}};
  swap(x + 7);
  swap(y.v);
  return at(x, 2) + at(x + 5, 3) * 3 + at(y.v, 0) + last(y.v) + last(x);
}
static int at(const int *a, int i) { return a[i]; }
