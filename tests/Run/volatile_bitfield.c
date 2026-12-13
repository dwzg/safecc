/* Volatile bit-fields (C17 6.7.2.1, 6.7.3p7): a member that is declared
   volatile, and the bit-fields of a volatile structure, through an
   lvalue and through a pointer; simple and compound assignment, ++ and
   --, with the members beside them unchanged. */
struct r { unsigned a : 3; volatile unsigned b : 7; int c : 5; volatile long long w : 40; volatile _Bool f : 1; };
struct q { unsigned x : 12; unsigned y : 12; unsigned z : 8; char t; };
union u { volatile unsigned lo : 4; unsigned char byte; };
static struct r g = { 5, 100, -9, -123456789LL, 1 };
static volatile struct q vq = { 0xabc, 0x123, 0x7f, 'x' };
static int get(volatile struct q *p) { return p->y; }
int main(void) {
  int r = 0;
  struct r s = { 1, 2, 3, 4, 0 };
  volatile struct q *p = &vq;
  union u u;
  if (g.a == 5 && g.b == 100 && g.c == -9 && g.w == -123456789LL && g.f) r |= 1;
  g.b = 127; g.b++;                       /* wraps to 0 */
  if (g.b == 0 && g.a == 5 && g.c == -9) r |= 2;
  g.b += 77; g.b -= 7; g.b <<= 1; g.b >>= 2;   /* 70, 140 & 127 = 12, 3 */
  if (g.b == 3 && (g.b = 200) == 72 && g.b == 72) r |= 4;
  g.w = (1LL << 39) - 1; g.w++;
  if (g.w == -(1LL << 39) && g.f == 1 && g.c == -9) r |= 8;
  g.f = 0; g.f |= 4;
  if (g.f == 1 && g.w-- == -(1LL << 39) && g.w == (1LL << 39) - 1) r |= 16;
  if (vq.x == 0xabc && vq.y == 0x123 && vq.z == 0x7f && vq.t == 'x') r |= 32;
  p->y = 0xfff; p->x ^= 0xfff; p->z += 2;
  if (vq.x == 0x543 && get(p) == 0xfff && vq.z == 0x81 && vq.t == 'x') r |= 64;
  s.b = s.a + s.c; s.w = s.b * 1000000007LL; s.f = s.w > 0;
  if (s.b == 4 && s.w == 4000000028LL && s.f && s.a == 1 && s.c == 3) r |= 128;
  u.byte = 0xa5; u.lo = 9; u.lo++;
  if (u.byte == 0xaa && u.lo == 10 && (u.lo += 7) == 1 && u.byte == 0xa1) r |= 256;
  if (++p->y == 0 && p->x-- == 0x543 && vq.x == 0x542) r |= 512;
  return r == 1023 ? 99 : (r & 63) + 1;
}
