/* Functions with more than eight parameters (C17 6.5.2.2, 6.9.1p9): of all
   kinds of types, with prototypes before the definition and with parameters
   that are changed, whose addresses are taken, and that are called with
   conversions, calls and literals as arguments. */
#include <stddef.h>
struct pt { int x; short y; char c; };
typedef unsigned char byte;
static long mix(int, short, const char *, byte, long, unsigned, struct pt, signed char k[], int (*fn)(int), double,
                const int m[][2], struct pt *, long double, _Bool);
static int twice(int x) { return 2 * x; }
static int calls;
static int tick(void) { return ++calls; }
static int sum10(int a, int b, int c, int d, int e, int f, int g, int h, int i, int j) {
  return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i + 10 * j;
}
static int addr(int a, int b, int c, int d, int e, int f, int g, int h, const int i, int j) {
  int *p = &j;
  *p += i;
  h++;
  return j + i + *(&h) + a + b + c + d + e + f + g + (int)(sizeof j);
}
static int down(int n, int a, int b, int c, int d, int e, int f, int g, int h, int i) {
  if (n == 0) return a + b * 2 + c * 3 + g + h + i;
  h += n;
  return down(n - 1, i, a, b, c, d, e, f, g, h) + (h > 100);
}
static struct pt add(int a, int b, int c, int d, int e, int f, int g, int h, struct pt p, struct pt q) {
  p.x += q.x + a + h; p.y += q.y; p.c = q.c;
  { struct pt t = p; p = t; }
  return p;
}
static void put(int a, int b, int c, int d, int e, int f, int g, int h, int out[2], char tag) { out[0] = a + h; out[1] = tag; }
static long mix(int a, short b, const char *c, byte d, long e, unsigned f, struct pt g, signed char *k, int (*fn)(int), double x,
                const int m[][2], struct pt *q, long double y, _Bool z) {
  k++;
  q->x = fn(k[0]);
  m++;
  return a + b + c[1] + d + e + f + g.x + *k + (long)(x * 2) + m[0][1] + q->x + (long)y + z;
}
int main(void) {
  int r[2];
  signed char k[3] = { 1, -7, 3 };
  int m[2][2] = { { 1, 2 }, { 3, 4 } };
  struct pt p = { 3, 4, 'a' }, q;
  if (sum10(1, 2, 3, 4, 5, 6, 7, 8, 9, 10) != 385) return 1;
  if (addr(1, 2, 3, 4, 5, 6, 7, 8, 9, 10) != 19 + 9 + 9 + 28 + 4) return 2;
  if (down(4, 1, 2, 3, 4, 5, 6, 7, 8, 9) != 77) return 3;
  q = add(1, 0, 0, 0, 0, 0, 0, 2, p, (struct pt){ 10, 20, 'b' });
  if (q.x != 16 || q.y != 24 || q.c != 'b' || p.x != 3) return 4;
  put(1, 0, 0, 0, 0, 0, 0, 2, r, 300);
  if (r[0] != 3 || r[1] != (char)300) return 5;
  long s = mix(1, 2, "abc", 256 + 3, 4, 5, p, k, twice, 2.75, m, &q, 6.5L, 7);
  if (s != 1 + 2 + 'b' + 3 + 4 + 5 + 3 - 7 + 5 + 4 - 14 + 6 + 1 || q.x != -14) return 6;
  if (sum10(0, 0, 0, 0, 0, 0, 0, tick(), sum10(0, 0, 0, 0, 0, 0, 0, 0, 0, 1), 2.9) != 8 + 90 + 20 || calls != 1) return 7;
  return add(1, 0, 0, 0, 0, 0, 0, 2, p, p).x - 9;
}
