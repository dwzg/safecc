/* Prototypes before the definitions (C17 6.7.6.3): parameters that are pointers
   to functions, arrays with qualifiers, static and more dimensions, with names
   and without, and types that agree with those of the definitions. */
struct node { int v; struct node *next; };
static void sort(int *a, int n, int (*cmp)(const void *, const void *));
static int each(struct node *, int (*)(struct node *, void *), void *);
static int sum(int n, const int [static 2]);
static int trace(int n, const int m[const][3], int (*pick)(int [], int));
extern int grid(int rows, int cols, char cells[restrict][8], const char *const names[]);
static int (*choose(int which, int (*a)(int), int (*b)(int)))(int);
int swap(int *a, int *b);
static int by_size(const void *x, const void *y) { return *(const int *)x - *(const int *)y; }
static int inc(int x) { return x + 1; }
static int dec(int x) { return x - 1; }
static int add_to(struct node *n, void *p) { *(int *)p += n->v; return 1; }
static int at(int a[], int i) { return a[i]; }
int main(void) {
  int a[5] = { 5, 3, 9, 1, 7 }, m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } }, t = 0;
  struct node n2 = { 4, 0 }, n1 = { 3, &n2 };
  char cells[2][8] = { "ab", "cd" };
  const char *names[] = { "x", "yz" };
  sort(a, 5, by_size);
  for (int i = 1; i < 5; i++) if (a[i - 1] > a[i]) return 1;
  if (each(&n1, add_to, &t) != 2 || t != 7) return 2;
  if (sum(5, a) != 25 || trace(2, m, at) != 1 + 5) return 3;
  if (grid(2, 2, cells, names) != 'd' + 'z') return 4;
  if (choose(1, inc, dec)(5) != 6 || choose(0, inc, dec)(5) != 4) return 5;
  return swap(&a[0], &a[4]) - 10;
}
static void sort(int *a, int n, int (*cmp)(const void *, const void *)) {
  for (int i = 0; i < n; i++) for (int j = i; j > 0 && cmp(&a[j - 1], &a[j]) > 0; j--) swap(&a[j], &a[j - 1]);
}
static int each(struct node *l, int (*f)(struct node *, void *), void *p) { int k = 0; for (; l; l = l->next) k += f(l, p); return k; }
static int sum(int n, const int a[static 2]) { int s = 0; while (n--) s += a[n]; return s; }
static int trace(int n, const int m[const][3], int (*pick)(int [], int)) {
  int s = 0;
  for (int i = 0; i < n; i++) { int row[3] = { m[i][0], m[i][1], m[i][2] }; s += pick(row, i); }
  return s;
}
int grid(int rows, int cols, char cells[restrict][8], const char *const names[]) { return cells[rows - 1][cols - 1] + names[1][1]; }
static int (*choose(int which, int (*a)(int), int (*b)(int)))(int) { return which ? a : b; }
int swap(int *a, int *b) { int t = *a; *a = *b; *b = t; return *a + *b; }
