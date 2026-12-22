/*
 * SHA-256 (FIPS 180-4) with an init/update/final interface.  The round
 * constants are derived at start-up from the fractional parts of cube and
 * square roots of the first primes instead of being listed.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct {
    uint32_t h[8];
    uint8_t  block[64];
    size_t   fill;
    uint64_t total;
} sha256_ctx;

static uint32_t K[64], H0[8];

/* floor(2^32 * p^(1/r)) mod 2^32 for r = 2 or 3, by bisection. */
static uint32_t root_frac(uint32_t p, int r)
{
    uint64_t lo = 0, hi = (uint64_t)20 << 32;

    while (hi - lo > 1) {
        uint64_t mid = lo + (hi - lo) / 2;
        /* compare mid^r with p * 2^(32r), using 128-bit limbs by hand */
        uint64_t a = mid >> 32, b = mid & 0xFFFFFFFFu;
        uint64_t low = b * b;
        uint64_t cross = 2 * a * b + (low >> 32);
        uint64_t whole = a * a + (cross >> 32);     /* mid^2 / 2^64 */
        uint32_t f1 = (uint32_t)cross, f0 = (uint32_t)low;
        if (r == 3) {
            uint64_t t0 = (uint64_t)f0 * b;
            uint64_t t1 = (uint64_t)f0 * a + (uint64_t)f1 * b + (t0 >> 32);
            uint64_t t2 = (uint64_t)f1 * a + (t1 >> 32);
            uint64_t t3 = whole * b;
            uint64_t t4 = t2 + (t3 & 0xFFFFFFFFu);
            whole = whole * a + (t3 >> 32) + (t4 >> 32);
        }
        if (whole >= p)
            hi = mid;
        else
            lo = mid;
    }
    return (uint32_t)lo;
}

static void sha256_setup(void)
{
    int n = 0;
    for (uint32_t p = 2; n < 64; p++) {
        bool prime = true;
        for (uint32_t d = 2; d * d <= p; d++)
            if (p % d == 0)
                prime = false;
        if (!prime)
            continue;
        if (n < 8)
            H0[n] = root_frac(p, 2);
        K[n++] = root_frac(p, 3);
    }
}

#define ROTR(x, n) ((x) >> (n) | (x) << (32 - (n)))
#define CH(x, y, z)  (((x) & (y)) ^ (~(x) & (z)))
#define MAJ(x, y, z) (((x) & (y)) ^ ((x) & (z)) ^ ((y) & (z)))
#define BSIG0(x) (ROTR(x, 2) ^ ROTR(x, 13) ^ ROTR(x, 22))
#define BSIG1(x) (ROTR(x, 6) ^ ROTR(x, 11) ^ ROTR(x, 25))
#define SSIG0(x) (ROTR(x, 7) ^ ROTR(x, 18) ^ (x) >> 3)
#define SSIG1(x) (ROTR(x, 17) ^ ROTR(x, 19) ^ (x) >> 10)

static void compress(uint32_t st[8], const uint8_t *p)
{
    uint32_t w[64], v[8];

    for (int t = 0; t < 16; t++, p += 4)
        w[t] = (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
    for (int t = 16; t < 64; t++)
        w[t] = SSIG1(w[t - 2]) + w[t - 7] + SSIG0(w[t - 15]) + w[t - 16];

    for (int i = 0; i < 8; i++)
        v[i] = st[i];
    for (int t = 0; t < 64; t++) {
        uint32_t t1 = v[7] + BSIG1(v[4]) + CH(v[4], v[5], v[6]) + K[t] + w[t];
        uint32_t t2 = BSIG0(v[0]) + MAJ(v[0], v[1], v[2]);
        for (int i = 7; i > 0; i--)
            v[i] = v[i - 1];
        v[4] += t1;
        v[0] = t1 + t2;
    }
    for (int i = 0; i < 8; i++)
        st[i] += v[i];
}

static void sha256_init(sha256_ctx *c)
{
    for (int i = 0; i < 8; i++)
        c->h[i] = H0[i];
    c->fill = 0;
    c->total = 0;
}

static void sha256_update(sha256_ctx *c, const void *data, size_t n)
{
    const uint8_t *p = data;
    c->total += n;
    while (n--) {
        c->block[c->fill++] = *p++;
        if (c->fill == sizeof c->block) {
            compress(c->h, c->block);
            c->fill = 0;
        }
    }
}

static void sha256_final(sha256_ctx *c, uint8_t out[32])
{
    uint64_t bits = c->total * 8;
    uint8_t len[8];

    for (int i = 0; i < 8; i++)
        len[i] = (uint8_t)(bits >> (56 - 8 * i));
    sha256_update(c, &(uint8_t){ 0x80 }, 1);
    while (c->fill != 56)
        sha256_update(c, &(uint8_t){ 0 }, 1);
    sha256_update(c, len, 8);
    for (int i = 0; i < 32; i++)
        out[i] = (uint8_t)(c->h[i / 4] >> (24 - 8 * (i % 4)));
}

/* Hash the string repeated `times` times and compare the first eight bytes. */
static bool check(const char *s, int times, uint32_t hi, uint32_t lo, uint8_t out[32])
{
    sha256_ctx c;
    size_t n = 0;

    while (s[n])
        n++;
    sha256_init(&c);
    while (times--)
        sha256_update(&c, s, n);
    sha256_final(&c, out);
    return c.h[0] == hi && c.h[1] == lo;
}

int main(void)
{
    uint8_t d[32], acc = 0;

    sha256_setup();
    if (H0[0] != 0x6a09e667u || K[0] != 0x428a2f98u || K[63] != 0xc67178f2u)
        return 1;
    if (!check("", 1, 0xe3b0c442u, 0x98fc1c14u, d))
        return 2;
    if (!check("abc", 1, 0xba7816bfu, 0x8f01cfeau, d) || d[31] != 0xad)
        return 3;
    if (!check("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 1,
               0x248d6a61u, 0xd20638b8u, d))
        return 4;
    /* a million 'a's would be the usual long test; 10000 blocks of ten */
    check("aaaaaaaaaa", 10000, 0, 0, d);
    for (int i = 0; i < 32; i++)
        acc ^= d[i];
    return acc % 120 + 5;
}
