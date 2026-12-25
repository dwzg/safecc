/* Declarations in blocks of identifiers with linkage (C17 6.2.2p4, p5, 6.7.1p7):
   objects with extern and functions, declared at file scope before, after, or
   only there. */
static int count(void);
struct cfg { int a, b[2]; };
int before = 3;
static int priv = 4;
int main(void) {
  extern int later;
  extern struct cfg conf;
  extern int before;
  int helper(int, const char *);
  extern int arr[3];
  int r = later + before;                 /* 10 + 3 */
  if (r != 13 || helper(2, "xyz") != 'z' + 10) return 1;
  later = 5;
  if (count() != 5 + 7 || conf.b[1] != 9 || arr[2] != 6) return 2;
  { extern int priv; priv++; }
  for (int i = 0; i < 2; i++) { extern int before; before += i; int helper(int, const char *); r += helper(i, "a\1"); }
  if (before != 4 || priv != 5 || r != 13 + 'a' + 10 + 1 + 11 - 1) return 3;
  return later - 5;
}
static int count(void) { extern int later; extern struct cfg conf; return later + conf.a; }
int later = 10;
struct cfg conf = { 7, { 8, 9 } };
int helper(int n, const char *s) { return s[n] + 10; }
int arr[3] = { 4, 5, 6 };
