/* MT19937-64, Montgomery multiplication, Miller-Rabin and Pollard rho on 64-bit numbers */
typedef unsigned long long u64; typedef long long i64; typedef unsigned u32;
static u64 mt[312]; static int mi = 313;
static void seed(u64 s) { mt[0] = s; for (mi = 1; mi < 312; mi++) mt[mi] = 6364136223846793005ULL * (mt[mi - 1] ^ (mt[mi - 1] >> 62)) + (u64)mi; }
static u64 rnd(void) { static const u64 mag[2] = {0ULL, 0xB5026F5AA96619E9ULL}; u64 x; if (mi >= 312) { int i; for (i = 0; i < 312; i++) { x = (mt[i] & 0xFFFFFFFF80000000ULL) | (mt[(i + 1) % 312] & 0x7FFFFFFFULL); mt[i] = mt[(i + 156) % 312] ^ (x >> 1) ^ mag[(int)(x & 1ULL)]; } mi = 0; }
  x = mt[mi++]; x ^= (x >> 29) & 0x5555555555555555ULL; x ^= (x << 17) & 0x71D67FFFEDA60000ULL; x ^= (x << 37) & 0xFFF7EEE000000000ULL; x ^= (x >> 43); return x; }
struct w { u64 hi, lo; };
static struct w mul(u64 a, u64 b) { struct w r; u64 a0 = (u32)a, a1 = a >> 32, b0 = (u32)b, b1 = b >> 32, m = a1 * b0 + (a0 * b0 >> 32), n = a0 * b1 + (u32)m; r.lo = a * b; r.hi = a1 * b1 + (m >> 32) + (n >> 32); return r; }
struct mont { u64 n, inv, r2; };
static u64 redc(const struct mont *m, struct w t) { u64 q = t.lo * m->inv; struct w p = mul(q, m->n); u64 r = t.hi - p.hi; return t.hi < p.hi ? r + m->n : r; }
static u64 mm(const struct mont *m, u64 a, u64 b) { return redc(m, mul(a, b)); }
static void init(struct mont *m, u64 n) { int i; u64 x = n, r; m->n = n; for (i = 0; i < 5; i++) x *= 2 - n * x; m->inv = x; r = -n % n; for (i = 0; i < 64; i++) { u64 o = r >> 63; r += r; if (o || r >= n) r -= n; } m->r2 = r; }
static u64 pw(const struct mont *m, u64 b, u64 e) { struct w o; u64 r; o.hi = 0; o.lo = m->r2; r = redc(m, o); b = mm(m, b % m->n, m->r2); for (; e; e >>= 1) { if (e & 1) r = mm(m, r, b); b = mm(m, b, b); } o.lo = r; return redc(m, o); }
static int prime(u64 n) { static const int a[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}; int i, s = 0; u64 d = n - 1; struct mont m; if (n < 2) return 0; for (i = 0; i < 12; i++) if (n % (unsigned)a[i] == 0) return n == (u64)a[i]; while (!(d & 1)) d >>= 1, s++; init(&m, n);
  for (i = 0; i < 12; i++) { u64 x = pw(&m, (u64)a[i], d); int j; if (x == 1 || x == n - 1) continue; for (j = 1; j < s; j++) { x = pw(&m, x, 2); if (x == n - 1) break; } if (j >= s) return 0; } return 1; }
static u64 gcd(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static u64 rho(u64 n) { u64 c; if (!(n & 1)) return 2; for (c = 1;; c++) { u64 x = 2, y = 2, d = 1; struct mont m; init(&m, n); while (d == 1) { x = mm(&m, x, x) + c; if (x >= n) x -= n; y = mm(&m, y, y) + c; if (y >= n) y -= n; y = mm(&m, y, y) + c; if (y >= n) y -= n; d = gcd(x > y ? x - y : y - x, n); } if (d != n) return d; } }
int main(void) { u64 h = 0; int i, c = 0; seed(5489ULL); for (i = 0; i < 9999; i++) h ^= rnd(); if (rnd() != 9981545732273789042ULL) return 1;
  if (!prime(18446744073709551557ULL) || prime(18446744073709551555ULL) || !prime(2305843009213693951ULL) || prime(3215031751ULL)) return 2;
  for (i = 0; i < 60; i++) { u64 n = (rnd() >> 1) | 1; c += prime(n); h = h * 3 + (u64)prime(n >> 20 | 1); }
  for (i = 0; i < 12; i++) { u64 a = rnd() >> 44 | 1, b = rnd() >> 45 | 1, n = a * b, d; if (n < 100 || prime(n)) continue; d = rho(n); if (n % d) return 3; h += d; }
  { i64 s = (i64)h; s /= 1000003; s -= (i64)rnd() % 977; s >>= 3; h ^= (u64)s; }
  return 100 + (int)((h ^ h >> 21 ^ h >> 42) % 100) + c % 7; }
