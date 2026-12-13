/* 64-bit integers (C17 6.5.5 to 6.5.14): 100 values in pairs with every
   operator; one of the slices of the hash. On RV32 each operation is a
   call (safecc.Front.Wide). */
typedef long long ll;
typedef unsigned long long ull;

static const ull vals[] = {
  0x0ULL,
  0x1ULL,
  0x2ULL,
  0x3ULL,
  0x7ULL,
  0xffULL,
  0x100ULL,
  0xffffULL,
  0x10000ULL,
  0x7fffffffULL,
  0x80000000ULL,
  0xffffffffULL,
  0x100000000ULL,
  0x100000001ULL,
  0x123456789abcdefULL,
  0x7fffffffffffffffULL,
  0x8000000000000000ULL,
  0xfffffffffffffffeULL,
  0xffffffffffffffffULL,
  0xfedcba9876543210ULL,
  0x1ffffffffULL,
  0xffffffff00000000ULL,
  0xffff0000ffffULL,
  0xaULL,
  0x3b9aca07ULL,
  0x8000000000000001ULL,
  0xdeadbeefcafebabeULL,
  0xdeadbeefULL,
  0x269ef2a74de4ULL,
  0xffff595c9aecd8f2ULL,
  0x12ULL,
  0xffffffffffffff2eULL,
  0x5d9dULL,
  0xffffffffffff6acfULL,
  0xe8ULL,
  0xffffffffffffff7fULL,
  0x99950d8ULL,
  0xffffffffe9ff5ca6ULL,
  0x8f105c76b0d549bULL,
  0xf4638413c263e8dcULL,
  0x69d64a570f21ddb6ULL,
  0xf02741ee6f3e6d31ULL,
  0xa170b338ULL,
  0xffffffff5f60894bULL,
  0x93ULL,
  0xffffffffffffff6bULL,
  0x7cf5ed660cb1e29cULL,
  0xfa099427c7672e70ULL,
  0x2511eacbULL,
  0xffffffffca59a6dfULL,
  0x453531f6ULL,
  0xfffffffff0ec2f20ULL,
  0x18f6d0558ULL,
  0xffffffff5168456cULL,
  0x94e3ULL,
  0xffffffffffff6dc6ULL,
  0x5f557203ULL,
  0xffffffffe70eca2eULL,
  0x907aULL,
  0xfffffffffffff0beULL,
  0x7f150524ULL,
  0xffffffff51d14eacULL,
  0x2835f977c6f87718ULL,
  0xb50c4f1788ce50f0ULL,
  0x4cbd87ad5c90a958ULL,
  0x34a38bd8c0671d89ULL,
  0x5978a64aULL,
  0xffffffff9c2e8af0ULL,
  0x14f4733fULL,
  0xffffffff6cf29151ULL,
  0x86734721ULL,
  0xffffffff1ff6fd39ULL,
  0x9be4bcfc49b64a08ULL,
  0xed42b531051342c8ULL,
  0x830eULL,
  0xffffffffffff94f6ULL,
  0x60e9fe7fULL,
  0xffffffffd43783e9ULL,
  0x777565f1ULL,
  0xffffffffc169a83fULL,
  0x7b2370fa0a097c97ULL,
  0xf610883c54efce30ULL,
  0xb1fe57124242ULL,
  0xffff67d7a65ab585ULL,
  0xcc011cdd9474031bULL,
  0xee658d2e8b362096ULL,
  0xf1d6ULL,
  0xffffffffffffbae6ULL,
  0xaa05e11ab2715945ULL,
  0xf077f7f4ef5c294eULL,
  0x1a5aa3c81ULL,
  0xfffffffe01c476f5ULL,
  0xb774eb5248db40afULL,
  0x1ceaed779d3cc5b1ULL,
  0xf0ce05c6af07ULL,
  0xffffa50089ce566eULL,
  0x4e329c9cULL,
  0xfffffffff1030144ULL,
  0x37dc76fb0f17a300ULL,
  0xb66adc663b55153fULL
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
    for (s = 0; s < 64; s += 1) {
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
  return (int)((h >> 21) % 233);
}
