/* 64-bit integers of which only a part is asked for: a comparison, a
   conversion, a condition, or an operator in another one (§6.3.1.3, §6.5.7,
   §6.5.8, §6.5.9, §6.8.4.1). On RV32 they are computed on their two words. */
typedef unsigned long long U;
typedef long long L;

static U seed = 88172645463325252ULL;
static U next(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }

struct pair { int tag; U u; L s; };

static unsigned h;
static void mix(unsigned x) { h = (h ^ x) * 16777619u; h ^= h >> 15; }

static int calls;
static U count(U x) { calls++; return x; }

static void compare(U a, U b, int i, signed char c, unsigned short w) {
  L s = (L)a, t = (L)b;
  mix((a < b) | (a <= b) << 1 | (a > b) << 2 | (a >= b) << 3 | (a == b) << 4 | (a != b) << 5);
  mix((s < t) | (s <= t) << 1 | (s > t) << 2 | (s >= t) << 3 | (s == t) << 4 | (s != t) << 5);
  mix((s < i) | (a < (U)i) << 1 | (s == c) << 2 | (a > w) << 3 | (s >= -1) << 4 | (a == 0) << 5);
  mix(((a & 0xffffffff00000000ULL) == 0) | ((a ^ b) < (a | b)) << 1 | ((a + b) < a) << 2 | ((a - b) > a) << 3);
  mix(((s >> 40) < (t >> 33)) | ((a << 31) < (b >> 1)) << 1);
}

static void narrow(U a, U b, unsigned n) {
  L s = (L)a;
  mix((unsigned)(a >> 52) & 0x7ff);
  mix((unsigned)(a + b));
  mix((unsigned)((a + b) >> 32));
  mix((unsigned)((a - b) >> 32));
  mix((unsigned char)(a >> 13) + (unsigned short)(b >> 47));
  mix((unsigned)(int)(s >> 35));
  mix((unsigned)(a >> n) ^ (unsigned)(b << n));
  mix((unsigned)((a >> n) >> 32) ^ (unsigned)((b << n) >> 32));
  mix((unsigned)(s >> n) + (unsigned)((s >> n) >> 32));
  mix((_Bool)(a & b) + (_Bool)(a >> 63) * 2);
}

static void test(U a, U b, unsigned n) {
  L s = (L)b;
  int k = 0;
  if (a >> 32) k += 1;
  if (!(a << n)) k += 2;
  if ((a & 1) && (b & 0x8000000000000000ULL)) k += 4;
  if ((a & 0xf00000000ULL) || (b & 0xf)) k += 8;
  k += (a ^ b) ? 16 : 32;
  k += count(a & 3) ? 64 : 128;                 /* a call: evaluated once */
  while (a) { a >>= 9; k += 256; }
  do { b <<= 21; k += 4096; } while (b & ~0ULL);
  for (; s & 0xff00000000LL; s -= s & -s) k += 65536;
  mix((unsigned)k);
}

static void change(U a, U b, unsigned n, struct pair *p, U *q) {
  U x = a, y = b;
  struct pair r;
  r.u = a; r.s = (L)b;
  x += y; mix((unsigned)x ^ (unsigned)(x >> 32));
  x -= a; mix((unsigned)x ^ (unsigned)(x >> 32));
  x ^= y << 3; y |= x; y &= a; mix((unsigned)(x ^ y) + (unsigned)(y >> 32));
  x += x; x ^= x >> 5; x <<= n; x >>= n / 2; mix((unsigned)x ^ (unsigned)(x >> 32));
  r.u += (unsigned)n; r.s >>= n; r.u ^= (U)r.s; mix((unsigned)r.u ^ (unsigned)(r.u >> 32));
  p->u = (p->u ^ a) + ((b >> 7) | (b << 57)); p->s ^= (L)(p->u >> 1);
  q[n & 3] = (q[(n + 1) & 3] & a) | (p->u & ~b);
  mix((unsigned)(q[n & 3] >> 29));
  mix(p->u < q[n & 3]);
  y = x++; mix((unsigned)(y ^ x));
  y = x--; mix((unsigned)(y - x));
}

int main(void) {
  static const U edge[] = { 0, 1, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000ULL,
    0x7fffffffffffffffULL, 0x8000000000000000ULL, 0xffffffff00000000ULL, 0xffffffffffffffffULL };
  struct pair p = { 1, 2, 3 };
  U q[4] = { 4, 5, 6, 7 };
  unsigned i, j;
  for (i = 0; i < 10; i++)
    for (j = i % 3; j < 10; j += 3) {
      U a = edge[i], b = edge[j];
      compare(a, b, (int)i - 4, (signed char)(j * 29), (unsigned short)(i * 7919));
      narrow(a, b, (i * 10 + j) % 64);
      test(a, b, (i * 7 + j) % 64);
      change(a, b, (i * 11 + j) % 64, &p, q);
    }
  for (i = 0; i < 20; i++) {
    U a = next(), b = next();
    unsigned n = (unsigned)(next() % 64);
    if (i & 1) b = a ^ (1ULL << n);
    compare(a, b, (int)a, (signed char)b, (unsigned short)b);
    narrow(a, b, n);
    test(a, b, n);
    change(a, b, n, &p, q);
  }
  mix((unsigned)calls);
  return (int)(h % 251);
}
