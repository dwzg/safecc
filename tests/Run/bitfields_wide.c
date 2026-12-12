// rv32: no executable (64-bit integers in registers are not supported there)
/* Bit-fields (C17 6.7.2.1), with some of more than 32 bits: layout,
   signedness, promotion (6.3.1.1p2), assignment, compound assignment,
   increment, initializers with designators, unions. */
#include <stddef.h>
struct a { unsigned x : 3; int y : 5; unsigned z : 9; _Bool f : 1; unsigned : 0; unsigned w : 32; };
struct b { char c; int n : 3; unsigned m : 20; char d; };
struct c { unsigned lo : 4, hi : 4; unsigned char rest[3]; };
struct d { short s : 9; int : 0; long long big : 40; unsigned long long top : 24; };
struct e { int a : 20; int b : 20; };
union u { unsigned bits : 12; struct { unsigned char b0, b1, b2, b3; }; int sgn : 7; };
struct n { struct c in; unsigned k : 2; const int q : 4; };

struct a ga = { 5, -3, 300, 1, 0xdeadbeef };
struct b gb = { .m = 0xabcde, .n = -4, .c = 'x', .d = 'y' };
struct n gn = { { 9, 7, { 1, 2, 3 } }, 3, -8 };
static unsigned char *bytes(void *p) { return p; }
static int sum(struct a v) { return v.x + v.y + (v.z & 0xff) + v.f + (v.w & 0xf); }
static struct b mk(int n, unsigned m) { struct b r; r.c = 1; r.d = 2; r.n = n; r.m = m; return r; }

int main(void) {
  int r = 0;
  r += sizeof(struct a) == 8;  r += sizeof(struct b) == 8;  r += sizeof(struct c) == 4;
  r += sizeof(struct d) == 16; r += sizeof(struct e) == 8;  r += sizeof(union u) == 4;
  r += sizeof(struct n) == 8;  r += _Alignof(struct b) == 4; r += _Alignof(struct d) == 8;
  r += offsetof(struct b, d) == 4; r += offsetof(struct c, rest) == 1;
  /* static initializers */
  r += ga.x == 5; r += ga.y == -3; r += ga.z == 300; r += ga.f == 1; r += ga.w == 0xdeadbeef;
  r += gb.c == 'x'; r += gb.n == -4; r += gb.m == 0xabcde; r += gb.d == 'y';
  r += gn.in.lo == 9; r += gn.in.hi == 7; r += gn.in.rest[2] == 3; r += gn.k == 3; r += gn.q == -8;
  /* the bits where the ABI has them */
  r += bytes(&ga)[0] == (5 | (unsigned char)(-3 * 8));
  r += bytes(&gb)[1] == ((4 | (0xabcde << 3)) & 0xff);
  r += bytes(&gn)[0] == 0x79;
  /* assignment wraps; the value of the assignment is the stored one */
  struct a l;
  l.x = 9; r += l.x == 1;
  r += (l.y = 17) == -15;
  l.z = 511; l.f = 4; l.w = 7;
  r += l.z == 511; r += l.f == 1; r += l.w == 7; r += l.x == 1; r += l.y == -15;
  /* promotion: an unsigned bit-field narrower than int promotes to int */
  l.x = 0;
  r += (l.x - 1 < 0);
  r += (l.w - 8 > 0);                     /* 32 bits: unsigned int */
  r += sizeof(l.x + 0) == sizeof(int);
  /* compound assignment, increment and decrement */
  l.x = 6; l.x += 3; r += l.x == 1;
  r += l.x++ == 1; r += l.x == 2; r += --l.x == 1;
  l.y = -16; r += l.y-- == -16; r += l.y == 15;
  l.y <<= 1; r += l.y == -2;
  l.z ^= 0x1ff; r += l.z == 0;
  struct a *p = &l; int i = 0;
  (p + i++)->z |= 0x155; r += i == 1; r += p->z == 0x155;
  p->f = 0; p->f |= 2; r += p->f == 1;
  r += sum(l) == 1 + -2 + 0x55 + 1 + 7;
  /* automatic initializers, designators, the rest is zero */
  struct b lb = { 'c', -1, 0xfffff, 'd' };
  r += lb.n == -1; r += lb.m == 0xfffff; r += lb.c == 'c'; r += lb.d == 'd';
  struct b lz = { .m = 5 };
  r += lz.n == 0; r += lz.m == 5; r += lz.c == 0;
  struct c lc[2] = { { 1, 2, "ab" }, { .hi = 15 } };
  r += lc[0].lo + lc[0].hi * 16 == 0x21; r += bytes(lc)[0] == 0x21; r += lc[1].hi == 15; r += lc[1].lo == 0;
  struct b fb = mk(3, 77);
  r += fb.n == 3; r += fb.m == 77; r += mk(-1, 1).n == -1;
  /* wide bit-fields */
  struct d ld = { -200, -(1LL << 39), 0xabcdef };
  r += ld.s == -200; r += ld.big == -(1LL << 39); r += ld.top == 0xabcdef;
  ld.big = (1LL << 39) - 1; ld.top++; ld.s = 255;
  r += ld.big == (1LL << 39) - 1; r += ld.top == 0xabcdf0; r += ld.s == 255;
  struct e le = { -1, 1 };
  r += le.a == -1; r += le.b == 1; r += bytes(&le)[4] == 1; le.a = 0x7ffff; r += le.b == 1;
  /* unions */
  union u lu = { 0xabc };
  r += lu.b0 == 0xbc; r += (lu.b1 & 0xf) == 0xa; r += lu.bits == 0xabc;
  lu.b0 = 0x7f; r += lu.sgn == -1; lu.sgn = 3; r += lu.b0 == 3;
  union u lv = { .sgn = -2 };
  r += lv.sgn == -2; r += (lv.b0 & 0x7f) == 0x7e;
  /* generic selection sees the declared type; conditions and comma */
  r += _Generic(l.w, unsigned: 1, int: 2, default: 3) == 1;
  r += l.f ? 1 : 0; r += (0, l.x) == 1; r += !ga.f == 0;
  struct a copy = l; r += copy.z == l.z; copy = ga; r += copy.w == 0xdeadbeef;
  return r;
}
