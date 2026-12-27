/*
 * SHA-256 (FIPS 180-4) and HMAC (RFC 2104).
 *
 * Properties: no secret dependent branches or table indices, working state
 * is wiped, message lengths up to 2^61 - 1 bytes.
 */
#include <stdint.h>
#include <stddef.h>

#define SHA256_BLOCK_BYTES  64
#define SHA256_DIGEST_BYTES 32

typedef struct {
    uint32_t h[8];
    uint64_t total;
    uint8_t  block[SHA256_BLOCK_BYTES];
    size_t   fill;
} sha256_ctx;

typedef struct {
    sha256_ctx inner;
    sha256_ctx outer;
} hmac_sha256_ctx;

static const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
};

#define ROTR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
#define CH(x, y, z)  (((x) & (y)) ^ (~(x) & (z)))
#define MAJ(x, y, z) (((x) & (y)) ^ ((x) & (z)) ^ ((y) & (z)))
#define BSIG0(x) (ROTR(x, 2) ^ ROTR(x, 13) ^ ROTR(x, 22))
#define BSIG1(x) (ROTR(x, 6) ^ ROTR(x, 11) ^ ROTR(x, 25))
#define SSIG0(x) (ROTR(x, 7) ^ ROTR(x, 18) ^ ((x) >> 3))
#define SSIG1(x) (ROTR(x, 17) ^ ROTR(x, 19) ^ ((x) >> 10))

static uint32_t load32_be(const uint8_t *p)
{
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static void store32_be(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)v;
}

/* volatile keeps the compiler from dropping the stores */
static void secure_wipe(void *p, size_t n)
{
    volatile uint8_t *v = p;
    while (n--)
        *v++ = 0;
}

static void sha256_compress(uint32_t h[8], const uint8_t block[SHA256_BLOCK_BYTES])
{
    uint32_t w[64], s[8], t1, t2;
    int t;

    for (t = 0; t < 16; t++)
        w[t] = load32_be(block + 4 * t);
    for (; t < 64; t++)
        w[t] = SSIG1(w[t - 2]) + w[t - 7] + SSIG0(w[t - 15]) + w[t - 16];
    for (t = 0; t < 8; t++)
        s[t] = h[t];
    for (t = 0; t < 64; t++) {
        t1 = s[7] + BSIG1(s[4]) + CH(s[4], s[5], s[6]) + K[t] + w[t];
        t2 = BSIG0(s[0]) + MAJ(s[0], s[1], s[2]);
        s[7] = s[6]; s[6] = s[5]; s[5] = s[4]; s[4] = s[3] + t1;
        s[3] = s[2]; s[2] = s[1]; s[1] = s[0]; s[0] = t1 + t2;
    }
    for (t = 0; t < 8; t++)
        h[t] += s[t];
    secure_wipe(w, sizeof w);
    secure_wipe(s, sizeof s);
}

void sha256_init(sha256_ctx *c)
{
    static const uint32_t iv[8] = {
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
    };
    for (int i = 0; i < 8; i++)
        c->h[i] = iv[i];
    c->total = 0;
    c->fill = 0;
}

void sha256_update(sha256_ctx *c, const void *data, size_t len)
{
    const uint8_t *p = data;

    c->total += len;
    while (len > 0) {
        c->block[c->fill++] = *p++;
        len--;
        if (c->fill == SHA256_BLOCK_BYTES) {
            sha256_compress(c->h, c->block);
            c->fill = 0;
        }
    }
}

void sha256_final(sha256_ctx *c, uint8_t out[SHA256_DIGEST_BYTES])
{
    static const uint8_t pad[SHA256_BLOCK_BYTES] = { 0x80 };
    const uint64_t bits = c->total * 8;
    const size_t npad = (c->fill < 56 ? 56 : 120) - c->fill;
    uint8_t length[8];

    store32_be(length, (uint32_t)(bits >> 32));
    store32_be(length + 4, (uint32_t)bits);
    sha256_update(c, pad, npad);
    sha256_update(c, length, sizeof length);
    for (int i = 0; i < 8; i++)
        store32_be(out + 4 * i, c->h[i]);
    secure_wipe(c, sizeof *c);
}

void hmac_sha256_init(hmac_sha256_ctx *c, const uint8_t *key, size_t keylen)
{
    uint8_t k[SHA256_BLOCK_BYTES] = { 0 };

    if (keylen > sizeof k) {
        sha256_init(&c->inner);
        sha256_update(&c->inner, key, keylen);
        sha256_final(&c->inner, k);
    } else {
        for (size_t i = 0; i < keylen; i++)
            k[i] = key[i];
    }
    for (size_t i = 0; i < sizeof k; i++)
        k[i] ^= 0x36;
    sha256_init(&c->inner);
    sha256_update(&c->inner, k, sizeof k);
    for (size_t i = 0; i < sizeof k; i++)
        k[i] ^= 0x36 ^ 0x5c;
    sha256_init(&c->outer);
    sha256_update(&c->outer, k, sizeof k);
    secure_wipe(k, sizeof k);
}

void hmac_sha256_final(hmac_sha256_ctx *c, uint8_t mac[SHA256_DIGEST_BYTES])
{
    uint8_t tmp[SHA256_DIGEST_BYTES];

    sha256_final(&c->inner, tmp);
    sha256_update(&c->outer, tmp, sizeof tmp);
    sha256_final(&c->outer, mac);
    secure_wipe(tmp, sizeof tmp);
}

/* 1 if equal, 0 if not, in time independent of the contents */
int ct_equal(const uint8_t *a, const uint8_t *b, size_t n)
{
    uint32_t diff = 0;
    for (size_t i = 0; i < n; i++)
        diff |= (uint32_t)(a[i] ^ b[i]);
    return (int)(1 & ((diff - 1) >> 8));
}

/* ---- known answers ---- */

static const uint8_t sha_abc[32] = {
    0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
    0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad
};
/* RFC 4231, test case 2 */
static const uint8_t mac_jefe[32] = {
    0x5b, 0xdc, 0xc1, 0x46, 0xbf, 0x60, 0x75, 0x4e, 0x6a, 0x04, 0x24, 0x26, 0x08, 0x95, 0x75, 0xc7,
    0x5a, 0x00, 0x3f, 0x08, 0x9d, 0x27, 0x39, 0x83, 0x9d, 0xec, 0x58, 0xb9, 0x64, 0xec, 0x38, 0x43
};

int main(void)
{
    static const char question[] = "what do ya want for nothing?";
    uint8_t out[SHA256_DIGEST_BYTES], longkey[131];
    sha256_ctx sha;
    hmac_sha256_ctx mac;
    int passed = 0;

    sha256_init(&sha);
    sha256_update(&sha, "abc", 3);
    sha256_final(&sha, out);
    passed += ct_equal(out, sha_abc, sizeof out);

    hmac_sha256_init(&mac, (const uint8_t *)"Jefe", 4);
    sha256_update(&mac.inner, question, 10);
    sha256_update(&mac.inner, question + 10, sizeof question - 1 - 10);
    hmac_sha256_final(&mac, out);
    passed += ct_equal(out, mac_jefe, sizeof out);
    out[31] ^= 0x80;
    passed += !ct_equal(out, mac_jefe, sizeof out);
    if (passed != 3)
        return passed;

    for (size_t i = 0; i < sizeof longkey; i++)
        longkey[i] = 0xaa;
    hmac_sha256_init(&mac, longkey, sizeof longkey);
    for (int i = 0; i < 100; i++)
        sha256_update(&mac.inner, longkey, (size_t)i);
    hmac_sha256_final(&mac, out);
    return out[0] ^ out[31];
}
