/* Declarators (C17 6.7.6) and type names (6.7.7): pointers, arrays and
   functions in combination, parameters of array and function type
   (6.7.6.3p7-p8), qualifiers (6.7.3), and typedef names (6.7.8). */
#include <stddef.h>

static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

static int inc(int x) { return x + 1; }
static int dbl(int x) { return x * 2; }

/* a function that returns a pointer to a function */
static int (*choose(int which))(int) { return which ? inc : dbl; }
/* a function that returns a pointer to an array of 3 int */
static int rows[2][3] = {{1, 2, 3}, {4, 5, 6}};
static int (*row(int i))[3] { return &rows[i]; }
/* an array of pointers to functions that return a pointer to a function */
static int (*(*makers[2])(int))(int) = {choose, choose};
/* parameters: an array is a pointer, a function is a pointer to it */
static int sum(int a[], int n) { int s = 0; while (n--) s += *a++; return s; }
static int sum2(int a[][3], int n) { int s = 0; for (int i = 0; i < n; i++) s += sum(a[i], 3); return s; }
static int call(int f(int), int x) { return f(x) + sizeof f / sizeof(void *); }
static int psize(char a[100]) { return sizeof a == sizeof(char *); }
static int konst(const int a[2], int *const p, const int *const q) { return a[0] + *p + *q; }
/* a pointer to a pointer to const, a const pointer to a pointer */
static const char *names[] = {"zero", "one", "two"};
static const char **cursor = names;
static const char *const *const fixed = names + 1;

typedef int vec[3];
typedef vec mat[2];                    /* an array of 2 arrays of 3 int */
typedef int (*unary)(int);
typedef unary (*maker)(int);
typedef const char *str;
typedef struct pair { str key; unary f; } pair, *pair_ptr;

static pair table[] = {{"inc", inc}, {"dbl", dbl}};

int main(void) {
  mix(choose(0)(10)); mix(choose(1)(10)); mix((*row(1))[2]); mix(row(0)[1][0]);
  mix(makers[0](1)(5)); mix((*(*makers[1])(0))(5));
  int a[4] = {1, 2, 3, 4};
  mix(sum(a, 4)); mix(sum2(rows, 2)); mix(call(inc, 1)); mix(call(&dbl, 1)); mix(psize(0));
  mix(konst(a, &a[1], a + 2));
  mix(cursor[1][0]); cursor++; mix(**cursor); mix((*fixed)[2]); mix(fixed[1][1]);
  mat m = {{1, 2, 3}, {4, 5, 6}};
  vec *v = m; mix(v[1][1]); mix(sizeof(mat) / sizeof(vec)); mix(sizeof m[0] / sizeof m[0][0]);
  unary u = inc; maker mk = choose; mix(u(1) + mk(0)(4));
  pair_ptr p = table; mix(p[1].f(21)); mix(p->key[0]); mix((p + 1)->key[2]);
  mix(sizeof(int (*)[5]) == sizeof(void *)); mix(sizeof(int [5]) == 5 * sizeof(int));
  mix(sizeof(int (*(*)(void))[3]) == sizeof(void *)); mix(sizeof(char *[4]) == 4 * sizeof(char *));
  mix(sizeof(struct { char c; short s; }) == 4);
  int (*pa)[4] = &a; mix((*pa)[3]); mix(sizeof *pa / sizeof **pa); mix(&(*pa)[2] == a + 2);
  int *const cp = a; *cp = 9; mix(a[0]);
  const int *pc = a; pc++; mix(*pc);
  int (*pf[2])(int) = {inc, dbl}; int (**ppf)(int) = pf; mix((*ppf[1])(8)); mix((**ppf)(8));
  void *vp = &pa; int (**back)[4] = vp; mix((**back)[1]);
  char buf[3][4] = {"ab", "cd", "ef"}; char (*line)[4] = buf; mix(line[2][1]); mix((*++line)[0]);
  ptrdiff_t d = &buf[2] - &buf[0]; mix(d);
  return h % 251;
}
