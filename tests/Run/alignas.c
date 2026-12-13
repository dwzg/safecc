/* Alignment specifiers (C17 6.7.5): members, objects with static and
   automatic storage duration, compound literals; <stdalign.h>. */
#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
struct s { char c; _Alignas(8) char d; char e; alignas(int) char f; };
struct t { _Alignas(16) int x; char y; };
union u { _Alignas(8) char c; short s; };
struct w { char a; alignas(4) struct { char p, q; }; char z; };
_Static_assert(offsetof(struct s, d) == 8 && offsetof(struct s, e) == 9 && offsetof(struct s, f) == 12, "s");
_Static_assert(sizeof(struct s) == 16 && _Alignof(struct s) == 8, "s2");
_Static_assert(sizeof(struct t) == 16 && alignof(struct t) == 16, "t");
_Static_assert(sizeof(union u) == 8 && _Alignof(union u) == 8, "u");
_Static_assert(offsetof(struct w, q) == 5 && sizeof(struct w) == 8, "w");
char pad1 = 1;
_Alignas(16) char g16[3] = { 1, 2, 3 };
char pad2 = 2;
alignas(8) static char g8;
extern _Alignas(16) int ge;
_Alignas(16) int ge = 7;
_Alignas(0) int g0 = 5;
alignas(double) alignas(2) char gd;
static int al(const void *p) { uintptr_t a = (uintptr_t)p; int n = 1; while (n < 64 && a % (2 * n) == 0) n *= 2; return n; }
int main(void) {
  int r = 0;
  char l0 = 1;
  _Alignas(16) char l16 = 2;
  char l1 = 3;
  alignas(8) short l8[3] = { 4, 5, 6 };
  static _Alignas(16) char s16 = 9;
  struct s ss = { 1, 2, 3, 4 };
  r += al(g16) >= 16; r += al(&g8) >= 8; r += al(&ge) >= 16; r += al(&gd) >= 8;
  r += al(&l16) >= 16; r += al(l8) >= 8; r += al(&s16) >= 16;
  r += al(&ss.d) >= 8; r += al(&ss.f) >= 4;
  r += al(&ss) >= 8;
  r += g16[0] + g16[2] + ge + g0 + l0 + l16 + l1 + l8[2] + s16 + ss.d + ss.f + pad1 + pad2;  /* 1+3+7+5+1+2+3+6+9+2+4+1+2 = 46 */
  r += sizeof l16 + sizeof g16 + sizeof l8;   /* 1 + 3 + 6 */
  return r;
}
