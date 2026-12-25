/* The storage-class specifiers register and auto (C17 6.7.1p6), of objects and
   of parameters. */
#include <stdint.h>
typedef int (*fun)(const char *);
static int len(register const char *s) { register int n = 0; while (*s++) n++; return n; }
static int dot(register int n, const int *restrict a, register const int *restrict b) {
  register long sum = 0;
  for (register int i = 0; i < n; i++) sum += a[i] * b[i];
  return sum;
}
int main(void) {
  auto int x[3] = { 1, 2, 3 };
  auto struct { int a, b; } p = { 4, 5 };
  register uint8_t w = 255;
  register fun f = len;
  w += 2;
  register unsigned char c = 200;
  c += 100; p.a++;
  { register int c = 1; p.b += c; }
  return len("four") + dot(3, x, x) + c + p.a * p.b + w - 1 + f("xy") - 2 - 4 - 14 - 44 - 30;
}
