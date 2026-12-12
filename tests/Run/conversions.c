/* Conversions at the edges: the types of constants (C17 6.4.4.1p5),
   conversion as if by assignment in arguments, results and initializers
   (6.5.2.2p7, 6.8.6.4p3, 6.7.9p11), case labels (6.8.4.2p5), and compound
   assignment between different types (6.5.16.2p3). */
#include <limits.h>

static unsigned h = 2166136261u;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

static unsigned char narrow(int v) { return v; }               /* converted by return */
static int widen(signed char c) { return c; }
static unsigned neg(void) { return -1; }
static _Bool truth(int v) { return v; }
static short half(unsigned short u) { return u / 2; }
static int pick(unsigned char c) {
  switch (c) {                         /* the cases are converted to int, the promoted type */
  case 255: return 1;
  case 256 - 255: return 2;
  case 'a': return 3;
  default: return 4;
  }
}
static int sign(int v) {
  switch (v) { case -1: return 10; case INT_MIN: return 20; case 0x7fffffff: return 30; }
  return 40;
}
static int wide(unsigned v) {
  switch (v) { case -1: return 5; case 0: return 6; }          /* -1 converts to UINT_MAX */
  return 7;
}
enum sign { NEG = -3, ZERO, POS = 1u << 4, BIG = INT_MAX };

static unsigned char sc = 300;         /* 44 */
static signed char ss = -129 + 256;    /* 127 */
static unsigned su = -1;
static int si = 'a' * 2;
static short sarr[3] = {70000 - 65536, -1, 0x7fff};
static _Bool sb = 0x100;
static unsigned long sl = -1;
static int senum = NEG * (BIG / BIG);

int main(void) {
  mix(narrow(511)); mix(narrow(-1)); mix(widen(narrow(200))); mix(neg() == UINT_MAX);
  mix(truth(256)); mix(truth(0)); mix(half(65535)); mix(widen(-5) < 0);
  mix(pick(255)); mix(pick(1)); mix(pick('a')); mix(pick(narrow(511))); mix(pick(0));
  mix(sign(-1)); mix(sign(-INT_MAX - 1)); mix(sign(INT_MAX)); mix(sign(5));
  mix(wide(UINT_MAX)); mix(wide(0)); mix(wide(1));
  mix(NEG + ZERO * 10 + POS * 100); mix(BIG == 2147483647); mix(sizeof(enum sign) == sizeof(int));
  mix(sc); mix(ss); mix(su == UINT_MAX); mix(si); mix(sarr[0] + sarr[1] + sarr[2]); mix(sb);
  mix(sl == ULONG_MAX); mix(senum);
  /* the types of constants */
  mix(sizeof 0x7fffffff == sizeof(int)); mix(sizeof 0xffffffff == sizeof(unsigned));
  mix(0xffffffff > 0); mix(-0x80000000 > 0);           /* unsigned: negation wraps */
  mix(sizeof 017777777777 == 4); mix(037777777777 > 0); mix(4294967295u == 0xffffffff);
  mix(-1 < 0); mix(-1 < 0u); mix(-1L < 0u == (sizeof(long) == 4));
  mix(sizeof 1u == 4); mix(sizeof 1UL == sizeof(long)); mix(sizeof 'x' == 4); mix(sizeof L'x' == 4);
  mix('\377' == 255);                                  /* plain char is unsigned on RISC-V */
  /* compound assignment between types */
  unsigned char c = 200; c *= 3; mix(c); c += 300; mix(c); c -= 1000; mix(c); c /= 7; mix(c);
  c = 255; c <<= 1; mix(c); c = 255; c >>= 1; mix(c); c |= 0x180; mix(c); c ^= -1; mix(c);
  signed char s = 100; s += 27; mix(s); s -= 127; mix(s); s *= 2; mix(s);
  short sh = 30000; sh += 2767; mix(sh); sh /= -3; mix(sh); sh %= 1000; mix(sh);
  int i = 7; i += 3000000000u; mix(i != 7); i -= 3000000000u; mix(i);
  unsigned u = 5; u += -10; mix(u); u >>= 28; mix(u); u *= -1; mix(u); u /= 16; mix(u);
  long l = 1; l <<= 20; l += u; mix(l > 1000000);
  _Bool b = 0; b += 5; mix(b); b -= 1; mix(b); b |= 2; mix(b); b &= 2; mix(b); b ^= 1; mix(b);
  int *p = &i; char *q = (char *)p; q += sizeof(int); p += 1; mix((char *)p == q); p -= 1; mix(p == &i);
  /* the value of an assignment expression has the type of the left operand */
  int r = (c = 300); mix(r); r = (s = 200 - 256); mix(r); mix((u = -1) == UINT_MAX); mix(sizeof(c = 1));
  mix((c += 250) + 0); mix(c++); mix(++c);
  return h % 251;
}
