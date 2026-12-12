/* Generic selections (C17 6.5.1.1): the type of the controlling expression
   after lvalue conversion; what is not selected is not evaluated. */
#define kind(x) _Generic((x), char: 1, signed char: 2, unsigned char: 3, short: 4, \
  unsigned short: 5, int: 6, unsigned: 7, long: 8, unsigned long: 9, long long: 10, \
  unsigned long long: 11, int *: 12, const int *: 13, char *: 14, const char *: 15, \
  void *: 16, int (*)(void): 17, default: 0)
struct s { int a; };
union u { int a; };
enum e { A, B };
static int f(void) { return 40; }
static int g(void) { return 2; }
int undefined_function(void);
int arr[3];
const int carr[2] = { 1, 2 };
int main(void) {
  int r = 0;
  char c = 0; const int ci = 5; short sh = 0; long l = 0; unsigned long ul = 0;
  int *p = 0; const int *cp = 0; volatile int vi = 0;
  struct s s = { 3 }; union u u = { 4 };
  r += kind(c) == 1;
  r += kind('a') == 6;                 /* a character constant has type int */
  r += kind(ci) == 6;                  /* lvalue conversion drops the qualifier */
  r += kind(vi) == 6;
  r += kind(sh) == 4;
  r += kind(sh + sh) == 6;
  r += kind(l) == 8;
  r += kind(ul + 1) == 9;
  r += kind(1u) == 7;
  r += kind(1ll) == 10;
  r += kind(sizeof 0) != 6;
  r += kind(p) == 12;
  r += kind(cp) == 13;
  r += kind(arr) == 12;                /* array to pointer */
  r += kind(carr) == 13;
  r += kind("abc") == 14;
  r += kind((void *)0) == 16;
  r += kind(f) == 17;                  /* function to pointer */
  r += kind(&f) == 17;
  r += kind(s) == 0;
  r += kind(A) == 6;
  r += kind((c, c)) == 1 || kind((c, c)) == 6;
  r += kind(c++) == 1;                 /* not evaluated */
  r += c == 0;
  r += _Generic(s, struct s: s.a, union u: u.a, default: 100);   /* 3 */
  r += _Generic(u, struct s: s.a, union u: u.a);                 /* 4 */
  r += _Generic(0, int: f, default: g)();                        /* 40 */
  r += _Generic(0L, int: undefined_function, long: g)();         /* 2 */
  _Generic(c, char: c, default: r) = 7;                          /* an lvalue */
  r += c;
  r += _Generic((enum e)0, unsigned: 1, int: 2, default: 3) != 3;
  r += _Generic(&arr, int (*)[3]: 1, int **: 2, default: 3);     /* 1 */
  r += _Generic(*"x", char: 1, int: 2);                          /* 1 */
  r += sizeof _Generic(l, long: (char[5]){ 0 }, default: c);     /* 5 */
  return r;
}
