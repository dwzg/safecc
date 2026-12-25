/* How far a pointer has come from the first element of a counted array (C17 6.5.6p9), and
   a range made smaller from both ends. */
#include <safecc.h>
typedef unsigned long size;

static size length1(const char *__counted_by(n) s, size n) {
  const char *p = s;
  while (n && *p) { p++; n--; }
  return (size)(p - s);
}
static size length2(const char *__counted_by(n) s, size n) {
  const char *p;
  for (p = s; p < s + n && *p; p++) ;
  return (size)(p - s);
}
static int find(const int *__counted_by(n) a, int n, int x) {
  const int *p = a;
  while (n-- > 0 && *p != x) p++;
  return n < 0 ? -1 : (int)(p - a);
}
static int trim(char *__counted_by(n) s, int n) {
  char *e = s + n;
  while (s < e && *s == ' ') s++;
  while (e > s && e[-1] == ' ') e--;
  int k = (int)(e - s);
  while (e != s) { e--; if (*e == ' ') *e = '_'; }
  return k;
}

int main(void) {
  static const int a[4] = {5, 6, 7, 8};
  char b[] = "  a b c   ";
  int r = (int)(length1("hello", 6) * 7 + length1("hello", 3) + length2("abc", 4) + length2("abc", 2));
  r += find(a, 4, 7) * 3 + find(a, 4, 9);
  r += trim(b, 10) * 2 + (b[3] == '_') + (b[1] == ' ');
  char none[] = "   ";
  return r + trim(none, 3);
}
