/* Pointers that move over the elements of a counted parameter
   (`__counted_by`), with a pointer to the end, an index, or the count itself
   that goes down with them; and a copy of n bytes. */
#include <safecc.h>

static int sum_end(const int *__counted_by(n) x, int n) {
  int s = 0;
  for (const int *p = x; p != x + n; p++) s += *p;
  return s;
}
static int sum_less(const int *__counted_by(n) p, int n) {
  const int *end = p + n;
  int s = 0;
  while (p < end) s += *p++;
  return s;
}
static int sum_index(const int *__counted_by(n) p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += *p++;
  return s;
}
static void copy(char *__counted_by(n) d, const char *__counted_by(n) s, unsigned long n) {
  while (n--) *d++ = *s++;
}
static void set(unsigned char *__counted_by(n) d, int v, unsigned long n) {
  unsigned char *p = d;
  while (n-- > 0) *p++ = (unsigned char)v;
}
static int cmp(const unsigned char *__counted_by(n) a, const unsigned char *__counted_by(n) b, unsigned long n) {
  while (n--) {
    if (*a != *b) return *a - *b;
    a++, b++;
  }
  return 0;
}
static void fill(int *__counted_by(n) p, int n, int v) {
  for (; n > 0; n--) *p++ = v;
}
static int rises(const int *__counted_by(n) a, int n) {
  for (const int *p = a; n > 1; p++, n--) if (p[0] > p[1]) return 0;
  return 1;
}

int main(void) {
  int a[5] = {1, 2, 3, 4, 9};
  char b[8] = {0};
  unsigned char x[8] = {0}, y[8] = {0};
  copy(b, "abc", 4);
  set(x, 7, 8);
  set(y, 7, 7);
  int r = sum_end(a, 5) + sum_end(a, 0) + sum_less(a, 4) + sum_index(a, 3);
  r += (b[2] - b[0]) + cmp(x, y, 7) + cmp(x, y, 8) * 10 + rises(a, 5) + rises(a, 1);
  fill(a, 5, 4);
  return r + sum_less(a, 5) + rises(a, 5);
}
