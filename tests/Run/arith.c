/* Integer arithmetic: promotions (C17 6.3.1.1), conversions (6.3.1.3), the
   usual arithmetic conversions (6.3.1.8), and the operators of 6.5. */
#include <limits.h>
#include <stdbool.h>

static unsigned h;
static void mix(unsigned v) { h = (h ^ v) * 16777619u; }

int main(void) {
  h = 2166136261u;
  /* promotions: unsigned char and short promote to int */
  unsigned char uc = 200;
  signed char sc = -100;
  short s = -30000;
  unsigned short us = 65535;
  mix(uc + uc);              /* 400, not 144 */
  mix(sc * 2);               /* -200 */
  mix(us + 1);               /* 65536 */
  mix(s - 10000);            /* -40000 */
  mix(-uc);                  /* -200 */
  mix(~uc);                  /* -201 */
  /* conversions to narrower types */
  uc = 1000; mix(uc);        /* 232 */
  sc = (signed char)uc; mix(sc);
  us = -1; mix(us);
  bool b = 256; mix(b);      /* 1 */
  b = 0; mix(b);
  char c = 'a' + 1; mix(c);
  /* signed and unsigned operands */
  int i = -1;
  unsigned u = 1;
  mix(i < u);                /* 0: -1 converts to UINT_MAX */
  mix(i + u);                /* 0 */
  mix(u - 2);                /* UINT_MAX */
  mix((u - 2) / 2);
  mix(i / 2); mix(i % 2); mix(-7 / 2); mix(-7 % 2); mix(7 / -2); mix(7 % -2);
  long l = INT_MAX; l = l - 1; mix(l < INT_MAX);
  unsigned long ul = -1; mix(ul == ULONG_MAX);
  mix(sizeof(i + l) == sizeof(long));
  mix(sizeof(uc + uc) == sizeof(int));
  mix(sizeof(us << 1) == sizeof(int));
  mix(sizeof('a') == sizeof(int));
  /* shifts */
  mix(1 << 10); mix(-16 >> 2 == -4 || -16 >> 2 > 0); mix(u << 31); mix(0xf0u >> 4);
  mix(uc << 4);              /* int: 232 * 16 */
  /* bitwise */
  mix(0x0ff0 & 0x00ff); mix(0x0ff0 | 0x00ff); mix(0x0ff0 ^ 0x00ff);
  /* comparisons and logical operators give int 0 or 1 */
  mix((3 < 4) + (4 <= 4) + (5 > 4) + (4 >= 5) + (4 == 4) + (4 != 4));
  mix(!5); mix(!0); mix(3 && 0); mix(3 || 0); mix(0 && (1 / (i + 1)));
  /* conditional operator: usual arithmetic conversions on its arms */
  mix((i ? -1 : 1u) > 0);    /* 1: the result is unsigned */
  mix(sizeof(1 ? uc : sc) == sizeof(int));
  /* comma, assignment values */
  int x, y;
  x = (y = 3, y + 1); mix(x); mix(y);
  x = y = 7; mix(x + y);
  mix((uc = 257));           /* the value of the assignment: 1 */
  /* compound assignment */
  x = 10; x += 5; mix(x); x -= 20; mix(x); x *= -3; mix(x); x /= 2; mix(x); x %= 4; mix(x);
  x = 0x55; x <<= 2; mix(x); x >>= 1; mix(x); x &= 0xf0; mix(x); x |= 3; mix(x); x ^= 0xff; mix(x);
  uc = 250; uc += 10; mix(uc);     /* 4 */
  sc = 100; sc >>= 1; mix(sc);
  us = 1; us <<= 15; mix(us);
  u = 5; u -= 6; mix(u);
  /* increment and decrement */
  x = 5; mix(x++); mix(x); mix(++x); mix(x--); mix(--x);
  uc = 255; uc++; mix(uc);         /* 0 */
  uc--; mix(uc);                   /* 255 */
  /* character constants and limits */
  mix('\n'); mix('\0'); mix('\x41'); mix('\101'); mix(CHAR_BIT); mix(SCHAR_MIN); mix(UCHAR_MAX);
  mix(INT_MIN + 1 == -INT_MAX); mix(UINT_MAX == 4294967295u);
  mix(0x7fffffff + 0u); mix(0xffffffff > 0); mix(-1 < 0u);
  return h % 251;
}
