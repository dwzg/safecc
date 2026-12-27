/* SHA-512 with constants computed from the roots of the primes, SipHash-2-4 and xorshift, on 64-bit words */
typedef unsigned long long u64; typedef unsigned char u8; typedef unsigned u32;
static u64 K[80], H0[8];
/* the first 64 bits of the fraction of the n-th root of p, by bisection on 128-bit products */
static void mul(u64 a, u64 b, u64 *hi, u64 *lo) { u64 a0 = a & 0xffffffffu, a1 = a >> 32, b0 = b & 0xffffffffu, b1 = b >> 32, p = a0 * b0, q = a0 * b1, r = a1 * b0, s = a1 * b1, m = (p >> 32) + (q & 0xffffffffu) + (r & 0xffffffffu); *lo = m << 32 | (p & 0xffffffffu); *hi = s + (q >> 32) + (r >> 32) + (m >> 32); }
/* big numbers of 32-bit digits, low first */
static void bmul(const u32 *a, int n, const u32 *b, int k, u32 *r) { int i, j; for (i = 0; i < n + k; i++) r[i] = 0; for (i = 0; i < n; i++) { u64 c = 0; for (j = 0; j < k; j++) { c += (u64)a[i] * b[j] + r[i + j]; r[i + j] = (u32)c; c >>= 32; } r[i + k] = (u32)c; } }
static u64 root(u32 p, int cube) { u32 x[3] = {0, 0, 0}, y[6], z[9]; int b; for (b = 68; b >= 0; b--) { int w = b / 32, big, i; x[w] |= 1u << b % 32; bmul(x, 3, x, 3, y);
    if (cube) { bmul(y, 6, x, 3, z); big = 0; for (i = 8; i > 6; i--) if (z[i]) big = 1; if (!big) big = z[6] >= p; } else { big = y[5] != 0; if (!big) big = y[4] >= p; }
    if (big) x[w] &= ~(1u << b % 32); } return (u64)x[1] << 32 | x[0]; }
#define R(x, n) ((x) >> (n) | (x) << (64 - (n)))
static void block(u64 *h, const u8 *p) { u64 w[80], a[8]; int i, j; for (i = 0; i < 16; i++) { w[i] = 0; for (j = 0; j < 8; j++) w[i] = w[i] << 8 | p[8 * i + j]; }
  for (; i < 80; i++) { u64 s0 = R(w[i - 15], 1) ^ R(w[i - 15], 8) ^ w[i - 15] >> 7, s1 = R(w[i - 2], 19) ^ R(w[i - 2], 61) ^ w[i - 2] >> 6; w[i] = w[i - 16] + s0 + w[i - 7] + s1; }
  for (i = 0; i < 8; i++) a[i] = h[i];
  for (i = 0; i < 80; i++) { u64 t1 = a[7] + (R(a[4], 14) ^ R(a[4], 18) ^ R(a[4], 41)) + ((a[4] & a[5]) ^ (~a[4] & a[6])) + K[i] + w[i], t2 = (R(a[0], 28) ^ R(a[0], 34) ^ R(a[0], 39)) + ((a[0] & a[1]) ^ (a[0] & a[2]) ^ (a[1] & a[2])); for (j = 7; j > 0; j--) a[j] = a[j - 1]; a[4] += t1; a[0] = t1 + t2; }
  for (i = 0; i < 8; i++) h[i] += a[i]; }
static void sha512(const u8 *m, u32 n, u64 *h) { u8 b[128]; u32 i, k; for (i = 0; i < 8; i++) h[i] = H0[i]; for (k = n; k >= 128; k -= 128, m += 128) block(h, m); for (i = 0; i < k; i++) b[i] = m[i]; b[i++] = 0x80; if (i > 112) { while (i < 128) b[i++] = 0; block(h, b); i = 0; } while (i < 120) b[i++] = 0; { u64 l = (u64)n << 3; for (; i < 128; i++) b[i] = (u8)(l >> (8 * (127 - i))); } block(h, b); }
#define SR do { v0 += v1; v1 = v1 << 13 | v1 >> 51; v1 ^= v0; v0 = v0 << 32 | v0 >> 32; v2 += v3; v3 = v3 << 16 | v3 >> 48; v3 ^= v2; v0 += v3; v3 = v3 << 21 | v3 >> 43; v3 ^= v0; v2 += v1; v1 = v1 << 17 | v1 >> 47; v1 ^= v2; v2 = v2 << 32 | v2 >> 32; } while (0)
static u64 sip(const u8 *k, const u8 *m, u32 n) { u64 k0 = 0, k1 = 0, v0, v1, v2, v3, w; u32 i, j; for (i = 0; i < 8; i++) { k0 |= (u64)k[i] << 8 * i; k1 |= (u64)k[i + 8] << 8 * i; }
  v0 = k0 ^ 0x736f6d6570736575ull; v1 = k1 ^ 0x646f72616e646f6dull; v2 = k0 ^ 0x6c7967656e657261ull; v3 = k1 ^ 0x7465646279746573ull;
  for (i = 0; i + 8 <= n; i += 8) { w = 0; for (j = 0; j < 8; j++) w |= (u64)m[i + j] << 8 * j; v3 ^= w; SR; SR; v0 ^= w; } w = (u64)n << 56; for (j = 0; i < n; i++, j++) w |= (u64)m[i] << 8 * j; v3 ^= w; SR; SR; v0 ^= w; v2 ^= 0xff; SR; SR; SR; SR; return v0 ^ v1 ^ v2 ^ v3; }
int main(void) { u32 p = 2; int n = 0; u64 h[8]; u8 m[300], k[16]; u32 i; u64 x = 0;
  while (n < 80) { u32 d; for (d = 2; d * d <= p; d++) if (p % d == 0) break; if (d * d > p) { K[n] = root(p, 1); if (n < 8) H0[n] = root(p, 0); n++; } p++; }
  if (K[0] != 0x428a2f98d728ae22ull || K[79] != 0x6c44198c4a475817ull || H0[7] != 0x5be0cd19137e2179ull) return 1;
  sha512((const u8 *)"abc", 3, h); if (h[0] != 0xddaf35a193617abaull || h[7] != 0x2a9ac94fa54ca49full) return 2;
  for (i = 0; i < 300; i++) m[i] = (u8)(i * 7 + (i >> 3)); for (i = 0; i < 16; i++) k[i] = (u8)i;
  for (i = 0; i < 300; i += 37) { sha512(m, i, h); x ^= h[i & 7] + i; }
  { u8 t[15]; for (i = 0; i < 15; i++) t[i] = (u8)i; if (sip(k, t, 15) != 0xa129ca6149be45e5ull) return 3; }
  for (i = 0; i < 64; i++) x = x * 31 + sip(k, m, i);
  { u64 hi, lo; mul(x | 1, ~x, &hi, &lo); x ^= hi + lo; }
  return (int)((x ^ x >> 32 ^ x >> 16 ^ x >> 48 ^ x >> 8) & 127) + 100; }
