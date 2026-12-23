#define T(c) do { n++; if (!(c)) return n; } while (0)
/* Conversions (C17 6.3.1.1, 6.3.1.3, 6.3.1.8, 6.3.2.3, 6.5.15p5). char is
   unsigned, as on RISC-V. */
unsigned short us(int x) { return x; }
signed char sc(int x) { return x; }
_Bool tb(int x) { return x; }
char ch(int x) { return x; }
long long wide(unsigned x) { return x; }
int main(void) {
  int n = 0;
  T(us(-1) == 65535); T(sc(200) == -56); T(tb(256) == 1); T(ch(-1) == 255); T(wide(-1) == 4294967295ll);
  T(-1 > 0u); T(-1 < (unsigned short)1); T((long long)-1 < 0u); T(-1ll < 1u);
  unsigned short a = 65535, b = 1; T(a + b == 65536); T((unsigned short)(a + b) == 0); T(~b == -2);
  T((unsigned char)~(unsigned char)1 == 254); T((unsigned char)1 - 2 == -1);
  T(sizeof(a + b) == 4 && sizeof(+(char)1) == 4 && sizeof('a') == 4 && sizeof(1 ? (char)1 : (char)1) == 4);
  T((1 ? -1 : 0u) > 0); T((0 ? 1ll : -1) == -1 && sizeof(0 ? 1ll : -1) == 8);
  T((signed char)-1 == (unsigned char)255 ? 0 : 1);
  T(5 / -2 == -2 && 5 % -2 == 1 && -5 / 2 == -2 && -5 % 2 == -1);
  T((-1 >> 1) == -1 && (0xffffffffu >> 31) == 1 && 1u << 31 == 2147483648u);
  T((unsigned)-5 / 2 == 2147483645u); T((unsigned char)300 == 44);
  T((_Bool)0.5 == 1); T((int)3.99 == 3 && (int)-3.99 == -3); T((unsigned char)3.7f == 3);
  T(1 / 2 * 2.0 == 0.0 && 1 / 2.0 * 2 == 1.0); T((float)16777217 == 16777216.0f);
  int z = 7; double d = z; d += 0.5; z += d; T(z == 14); z *= 1.5; T(z == 21); z -= 0.5; T(z == 20);
  char c = 'a'; c += 1.9; T(c == 'b');
  int *p = 0; T(!p && p == 0 && (void *)0 == p); T((p ? 1 : 2) == 2);
  const int k = 3; int const *q = &k; void const *v = q; T(*(const int *)v == 3);
  T((int)(char)0x1ff == 255); T((short)0x18000 == -32768); T('\377' == 255); T(0x80000000 > 0); T(2147483647 + 1u == 0x80000000);
  T(!5 == 0 && !!5 == 1 && !0.0 == 1); T((5 == 5) + (5 != 5) == 1);
  T((unsigned long long)-1 == 18446744073709551615ull); T(0xffffffff == 4294967295ll);
  T((1 << 3 | 1) == 9 && (6 & 3 ^ 1) == 3 && (1 + 2 << 1) == 6);
  return 0;
}
