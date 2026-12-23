#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Bit-fields (C17 6.7.2.1p10, 6.3.1.1p2, 6.5.16p3). */
struct f { int a : 4; unsigned b : 3; signed int c : 1; _Bool d : 1; unsigned e : 32; int : 0; unsigned w : 9; };
union u { unsigned lo : 4; unsigned char byte; };
struct f mk(int k) { struct f r = {k, k, k, k, k, k}; return r; }
int main(void) {
  int n = 0;
  struct f s = {0};
  T((s.a = 9) == -7); T(s.a == -7);
  T((s.b = 9) == 1);
  T((s.c = 1) == -1); T((s.d = 4) == 1);
  s.b = 2; T(s.b - 4 < 0);
  s.e = 0; T(s.e - 1 > 0);
  s.b = 7; T(s.b++ == 7); T(s.b == 0); T(--s.b == 7);
  s.a = 7; T(++s.a == -8); T(s.a-- == -8); T(s.a == 7);
  s.w = 511; s.w += 2; T(s.w == 1); s.w <<= 8; T(s.w == 256); s.w <<= 1; T(s.w == 0);
  s.b = 5; s.a = s.b; T(s.a == 5); s.a = 4; s.w = s.b = 12; T(s.w == 4 && s.a == 4 && s.b == 4);
  T(-s.b == -4 && ~s.b == -5 && (s.b << 28) != 0);
  struct f t = s; t.a = -1; T(s.a == 4 && t.a == -1 && t.w == 4 && t.e == s.e);
  struct f *p = &t; p->w -= 5; T(t.w == 511); p->d ^= 1; T(t.d == !s.d);
  t = mk(10); T(t.a == -6 && t.b == 2); t = mk(3); T(t.c == -1); t = mk(2); T(t.d == 1);
  static union u v; v.byte = 0; v.lo = 17; T((v.byte & 15) == 1);
  T(sizeof(struct f) == 12);
  T((s.d ? s.b : s.a) == 4);
  T((1 ? s.b : -1) > -5);
  s.a = -3; T((s.a < s.b) == 1);
  switch (s.a) { case -3: break; default: return 99; }
  return 0;
}
