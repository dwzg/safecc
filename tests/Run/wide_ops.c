/* The operators on 64-bit integers, on pairs of values around the
   boundaries of the words (C17 6.5.3.3, 6.5.5-6.5.14, 6.3.1.3): on RV32
   they are calls of functions on two words (safecc.Front.Wide). */
typedef long long ll;
typedef unsigned long long ull;

static const ull vals[] = {
  0, 1, 3, 0xff, 0x10000, 0x7fffffff, 0x80000000ULL, 0xffffffffULL,
  0x100000000ULL, 0x123456789abcdefULL, 0x7fffffffffffffffULL,
  0x8000000000000000ULL, 0xffffffffffffffffULL, 0xfedcba9876543210ULL,
  0xffffffff00000000ULL, 1000000007ULL, 0xdeadbeefcafebabeULL
};
enum { N = sizeof vals / sizeof vals[0] };

#define MIX(v) (t = (ull)(v), h = (h ^ (unsigned)(t >> 32)) * 16777619u, h = (h ^ (unsigned)t) * 16777619u)

int main(void) {
  unsigned h = 2166136261u;
  ull t, a, b;
  ll sa, sb;
  int i, j, s;
  for (i = 0; i < N; i++) {
    a = vals[i];
    sa = (ll)a;
    MIX(~a); MIX(-a); MIX(!a); MIX(a + 1); MIX((int)a); MIX((unsigned)a);
    MIX((short)a); MIX((unsigned char)a); MIX((_Bool)a); MIX((ll)(signed char)a);
    for (s = 0; s < 64; s += 3) {
      MIX(a << s); MIX(a >> s); MIX(sa >> s);
      if (sa >= 0 && s < 62 && (a << s >> s) == a && (a << s >> 63) == 0) MIX(sa << s);
    }
    for (j = 0; j < N; j++) {
      b = vals[j];
      sb = (ll)b;
      MIX(a + b); MIX(a - b); MIX(a * b); MIX(a & b); MIX(a | b); MIX(a ^ b);
      MIX((a < b) + 2 * (a <= b) + 4 * (a > b) + 8 * (a >= b) + 16 * (a == b) + 32 * (a != b));
      MIX((sa < sb) + 2 * (sa <= sb) + 4 * (sa > sb) + 8 * (sa >= sb));
      MIX((a && b) + 2 * (a || b));
      if (b) { MIX(a / b); MIX(a % b); }
      if (b && !(sa == (ll)0x8000000000000000ULL && sb == -1)) { MIX(sa / sb); MIX(sa % sb); }
      MIX(a ? b : a);
    }
  }
  return (int)(h % 251);
}
