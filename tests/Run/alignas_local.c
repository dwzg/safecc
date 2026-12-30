/* Alignment specifiers of automatic objects (C17 6.7.5): with a type name and a constant
   expression, the strictest of several (6.7.5p6), 0 and an alignment no stricter than that of
   the type; the type and the size of the object are those without them. */
#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
enum { A = 8 };
struct s { char c; short h; };
typedef struct { unsigned char a : 3, b : 5; } bits;
static int off(const void *p, unsigned a) { return (int)((uintptr_t)p % a); }
static int fill(unsigned char *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i] = (unsigned char)(i + 1); return s; }
static int jump(int n) {
  int r = 0;
  goto in;
  {
    char pad;
    _Alignas(16) short x = 100;
  in:
    x = (short)n; pad = 1;
    r = x + pad + off(&x, 16);
  }
  return r;
}
static int depth(int n) {
  char pad = (char)n;
  alignas(max_align_t) char here = (char)n;
  if (off(&here, _Alignof(max_align_t)) != 0) return -100;
  return n == 0 ? pad : here + depth(n - 1);
}
int main(void) {
  char c0 = 1;
  _Alignas(16) char c1 = 2;
  _Alignas(A) _Alignas(short) const char c2 = 3;
  alignas(max_align_t) unsigned char buf[24];
  alignas(double) struct s s = { 4, 5 };
  const alignas(16) int *p = &(int){ 6 };
  _Alignas(0) int same = 7;
  _Alignas(int) int same2;
  _Alignas(8) bits b;
  int bad = 0, sum = 0;
  same2 = 8;
  b.a = 1; b.b = 2;
  bad += off(&c1, 16) + off(&c2, 8) + off(buf, _Alignof(max_align_t)) + off(&s, 8) + off(&p, 16) + off(&b, 8);
  for (int i = 0; i < 3; i++) {
    alignas(16) uint32_t w[2] = { (uint32_t)i };
    struct t { _Alignas(8) char x; } t = { 1 };
    _Alignas(16) struct t u = t;
    bad += off(w, 16) + off(&u, 16);
    sum += (int)w[0] + (int)w[1] + u.x;
  }
  { alignas(8) char d1 = 1, d2 = 2, e[3] = { 3 }; bad += off(&d1, 8) + off(&d2, 8) + off(e, 8) + (d1 + d2 + e[0] != 6); }
  bad += fill(buf, (int)sizeof buf) != 300;
  sum += c0 + c1 + c2 + s.c + s.h + *p + same + same2 + b.a + b.b;                 /* 6 + 39 */
  sum += (int)(sizeof c1 + sizeof s + sizeof b) + (int)_Alignof(struct s);         /* 1 + 4 + 1 + 2 */
  return bad == 0 && jump(9) == 10 && depth(5) == 15 ? sum - 11 : 1;               /* 53 - 11 */
}
