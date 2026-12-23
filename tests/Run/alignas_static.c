/* Alignment specifiers of objects with static storage duration (C17 6.7.5):
   at file scope, with `static`, in blocks, of arrays, structures and
   pointers; the size is that of the type (6.5.3.4p4), and the initializer is
   as without them (6.7.9). */
#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>
struct s { char c[3]; };
char pad1 = 1;
_Alignas(16) char a16[5] = { 1, 2, 3 };
char pad2 = 2;
alignas(8) static unsigned char b8;
static char pad3 = 3;
static alignas(double) _Alignas(2) struct s cd = { { 4, 5, 6 } };
_Alignas(0) char d0 = 7;
const _Alignas(max_align_t) char text[] = "aligned";
_Alignas(16) char *p16 = &a16[2];
alignas(16) short tent[3];
static double *through = (double *)(void *)a16;      /* 6.3.2.3p7: a16 is aligned for it */

static int al(const void *p) { uintptr_t a = (uintptr_t)p; int n = 1; while (n < 16 && a % (2 * n) == 0) n *= 2; return n; }

static void *grab(size_t size, size_t align) {
  static alignas(16) unsigned char pool[64];
  static size_t used;
  size_t start = (used + align - 1) & ~(align - 1);
  if (start + size > sizeof pool) return NULL;
  used = start + size;
  return pool + start;
}

static int next(void) {
  static char before = 1;
  static _Alignas(16) char n = 10;
  static alignas(8) const char step[2] = { 1, 2 };
  n = (char)(n + step[before & 1]);
  before++;
  return n + (al(&n) >= 16) + (al(step) >= 8);
}

int main(void) {
  int r = 0;
  if (al(a16) < 16 || al(&b8) < 8 || al(&cd) < alignof(double) || al(text) < 16) return 1;
  if (al(&p16) < 16 || al(tent) < 16) return 2;
  if (sizeof a16 != 5 || sizeof cd != 3 || sizeof text != 8 || sizeof tent != 6) return 3;
  if ((void *)through != a16) return 4;
  tent[2] = 9; b8 = 200;
  r += a16[0] + a16[2] + a16[4] + cd.c[1] + d0 + pad1 + pad2 + pad3 + *p16 + text[6] - 'a' + tent[0] + tent[2];
  char *c = grab(3, 1);
  double *d = grab(sizeof(double), alignof(double));
  int *e = grab(sizeof(int), alignof(int));
  if (!c || !d || !e || (char *)d - c != 8 || (char *)e - c != 16 || grab(64, 1)) return 5;
  *d = 2.5; *e = 7; c[2] = 1;
  r += (int)(*d * 2) + *e + c[2];
  r += next() * 2 + next();
  return r + (b8 == 200);
}
