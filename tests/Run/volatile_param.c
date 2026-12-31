/* Volatile parameters (C17 6.9.1p9, 6.7.3p7): objects of the function, whose accesses in the
   body are effects. The function's type has no qualifiers of its parameters (6.7.6.3p15). */
typedef struct { int a; char b; } pair;
static int sum(int *volatile p, volatile unsigned n);
static int sum(int *volatile p, volatile unsigned n) {
  int s = 0;
  while (n) { s += *p++; n--; }
  return s;
}
static int second(int a[const volatile 2], register volatile unsigned char c) { c += 1; return a[1] + c; }
static int scaled(volatile float f, const volatile double d) { f *= 2; f += d; return (int)f; }
static int whole(volatile pair p) { p.a += 2; int r = p.a; r += p.b; return r; }
static int apply(int (*volatile f)(int *, unsigned), int *x) { return f(x, 2); }
static int deep(volatile int n) { if (n == 0) return 0; int m = n; n = 100; return m + deep(m - 1); }
int main(void) {
  int x[4] = { 1, 2, 3, 4 }; pair p = { 1, 2 };
  int r = sum(x, 4);           /* 10 */
  r += second(x, 255);         /* 2 -> 12 */
  r += scaled(2.5f, 1.5);      /* 6 -> 18 */
  r += whole(p) + p.a;         /* 6 -> 24 */
  r += apply(sum, x);          /* 3 -> 27 */
  r += deep(5);                /* 15 -> 42 */
  return r;
}
