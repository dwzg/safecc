/* Pointers: arithmetic (C17 6.5.6), comparison (6.5.8, 6.5.9), conversions
   (6.3.2.3), arrays (6.3.2.1p3) and function designators (6.3.2.1p4). */
#include <stddef.h>

static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

static int add(int a, int b) { return a + b; }
static int sub(int a, int b) { return a - b; }
static int apply(int (*f)(int, int), int a, int b) { return f(a, b); }
static int (*pick(int which))(int, int) { return which ? add : sub; }

static void swap(int *a, int *b) { int t = *a; *a = *b; *b = t; }
static int total(const int *p, const int *end) { int s = 0; while (p != end) s += *p++; return s; }
static size_t length(const char *s) { const char *p = s; while (*p) p++; return p - s; }

static int grid[3][4];

int main(void) {
  int a[5] = {10, 20, 30, 40, 50};
  int *p = a, *q = &a[4];
  mix(*p); mix(*q); mix(q - p); mix(p - q); mix(p < q); mix(p == a); mix(q != &a[4]);
  mix(*(p + 2)); mix(p[3]); mix(3[p]); mix(*(q - 1)); mix(q[-2]);
  p++; mix(*p); p += 2; mix(*p); --p; mix(*p); p -= 1; mix(*p);
  mix(*p++); mix(*p); mix(*++p); mix((*p)++); mix(a[4]); mix(*p--); mix(*--p);
  mix(total(a, a + 5));
  mix(&a[5] - &a[0]); mix(&*p == p);
  swap(&a[0], &a[4]); mix(a[0] * 100 + a[4]);
  /* pointers to pointers */
  int **pp = &p; **pp = 7; mix(a[p - a]); *pp = a; mix(*p);
  /* void pointers and null pointers */
  void *v = a; int *r = v; mix(r == a); mix(v == a);
  int *n = 0; mix(n == NULL); mix(!n); mix(n ? 1 : 2); mix(p && !n); mix(n == (void *)0);
  n = NULL; mix(n == 0);
  char *cp = (char *)a; mix((int *)cp == a); mix(cp + sizeof(int) == (char *)&a[1]);
  /* character pointers and string literals */
  const char *s = "pointer";
  mix(length(s)); mix(s[0]); mix(*(s + 6)); mix(s[7]); mix("abc"[1]); mix(sizeof "abc");
  /* two-dimensional arrays */
  for (int i = 0; i < 3; i++) for (int j = 0; j < 4; j++) grid[i][j] = i * 4 + j;
  int (*row)[4] = grid + 1;
  mix((*row)[2]); mix(row[1][3]); mix(*(*(grid + 2) + 1)); mix(*grid[1]);
  mix(sizeof grid / sizeof grid[0]); mix(sizeof grid[0] / sizeof grid[0][0]);
  mix(&grid[2][3] - &grid[2][0]); mix(row - grid); mix((row + 1) - grid);
  int *flat = &grid[0][0]; mix(flat[3]);
  /* function pointers */
  int (*f)(int, int) = add;
  mix(f(3, 4)); mix((*f)(3, 4)); mix((**f)(3, 4)); f = &sub; mix(f(3, 4));
  mix(apply(add, 5, 6)); mix(apply(pick(0), 5, 6)); mix(pick(1)(1, 2));
  mix(f == sub); mix(f != add); mix(pick(1) == add);
  int (*table[2])(int, int) = {add, sub};
  mix(table[0](9, 1) * table[1](9, 1));
  /* const */
  const int k = 5; const int *pk = &k; mix(*pk); int const *const cpk = pk; mix(*cpk + 1);
  mix(sizeof(ptrdiff_t) == sizeof(void *)); mix(sizeof(size_t) == sizeof(char *));
  return h % 251;
}
