#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

/* SHA-256 (FIPS 180-4), HMAC (RFC 2104), HKDF (RFC 5869) */

enum { SHA256_BLOCK = 64, SHA256_DIGEST = 32 };

typedef struct {
    uint32_t h[8];
    uint64_t total;
    uint8_t  block[SHA256_BLOCK];
} Sha256;

typedef struct {
    Sha256 inner, outer;
} Hmac;

static const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
};

static inline uint32_t ror(uint32_t x, unsigned n) { return x >> n | x << (32 - n); }

static void *mem_copy(void *restrict dst, const void *restrict src, size_t n)
{
    unsigned char *d = dst;
    const unsigned char *s = src;
    while (n--) *d++ = *s++;
    return dst;
}

static bool mem_equal(const void *a, const void *b, size_t n)
{
    const unsigned char *x = a, *y = b;
    unsigned char acc = 0;
    while (n--) acc |= (unsigned char)(*x++ ^ *y++);
    return acc == 0;
}

static size_t str_len(const char *s)
{
    const char *p = s;
    while (*p) p++;
    return (size_t)(p - s);
}

static void compress(uint32_t h[8], const uint8_t *p)
{
    uint32_t w[16];
    uint32_t s[8];

    for (int i = 0; i < 16; i++, p += 4)
        w[i] = (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
    for (int i = 0; i < 8; i++)
        s[i] = h[i];

    for (int i = 0; i < 64; i++) {
        if (i >= 16) {
            uint32_t a = w[(i + 1) & 15], b = w[(i + 14) & 15];
            w[i & 15] += (ror(a, 7) ^ ror(a, 18) ^ a >> 3) + w[(i + 9) & 15]
                       + (ror(b, 17) ^ ror(b, 19) ^ b >> 10);
        }
        uint32_t t1 = s[7] + (ror(s[4], 6) ^ ror(s[4], 11) ^ ror(s[4], 25))
                    + ((s[4] & s[5]) ^ (~s[4] & s[6])) + K[i] + w[i & 15];
        uint32_t t2 = (ror(s[0], 2) ^ ror(s[0], 13) ^ ror(s[0], 22))
                    + ((s[0] & s[1]) ^ (s[0] & s[2]) ^ (s[1] & s[2]));
        for (int j = 7; j > 0; j--)
            s[j] = s[j - 1];
        s[4] += t1;
        s[0] = t1 + t2;
    }
    for (int i = 0; i < 8; i++)
        h[i] += s[i];
}

static void sha256_init(Sha256 *c)
{
    static const uint32_t iv[8] = {
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
    };
    mem_copy(c->h, iv, sizeof iv);
    c->total = 0;
}

static void sha256_update(Sha256 *c, const void *data, size_t n)
{
    const uint8_t *p = data;
    size_t have = (size_t)(c->total % SHA256_BLOCK);

    c->total += n;
    if (have) {
        size_t take = SHA256_BLOCK - have;
        if (take > n) take = n;
        mem_copy(c->block + have, p, take);
        p += take;
        n -= take;
        if (have + take < SHA256_BLOCK) return;
        compress(c->h, c->block);
    }
    for (; n >= SHA256_BLOCK; n -= SHA256_BLOCK, p += SHA256_BLOCK)
        compress(c->h, p);
    if (n) mem_copy(c->block, p, n);
}

static void sha256_final(Sha256 *c, uint8_t out[SHA256_DIGEST])
{
    static const uint8_t pad[SHA256_BLOCK] = { 0x80 };
    uint64_t bits = c->total * 8;
    uint8_t len[8];
    size_t have = (size_t)(c->total % SHA256_BLOCK);

    for (int i = 0; i < 8; i++)
        len[i] = (uint8_t)(bits >> (56 - 8 * i));
    sha256_update(c, pad, have < 56 ? 56 - have : 120 - have);
    sha256_update(c, len, sizeof len);
    for (int i = 0; i < SHA256_DIGEST; i++)
        out[i] = (uint8_t)(c->h[i / 4] >> (24 - 8 * (i % 4)));
}

static void hmac_init(Hmac *m, const uint8_t *key, size_t n)
{
    uint8_t k[SHA256_BLOCK] = { 0 };

    if (n > sizeof k) {
        Sha256 c;
        sha256_init(&c);
        sha256_update(&c, key, n);
        sha256_final(&c, k);
    } else if (n) {
        mem_copy(k, key, n);
    }
    for (size_t i = 0; i < sizeof k; i++) k[i] ^= 0x36;
    sha256_init(&m->inner);
    sha256_update(&m->inner, k, sizeof k);
    for (size_t i = 0; i < sizeof k; i++) k[i] ^= 0x36 ^ 0x5c;
    sha256_init(&m->outer);
    sha256_update(&m->outer, k, sizeof k);
}

static void hmac_final(Hmac *m, uint8_t out[SHA256_DIGEST])
{
    sha256_final(&m->inner, out);
    sha256_update(&m->outer, out, SHA256_DIGEST);
    sha256_final(&m->outer, out);
}

static void hkdf_extract(uint8_t prk[SHA256_DIGEST], const uint8_t *salt, size_t salt_len,
                         const uint8_t *ikm, size_t ikm_len)
{
    Hmac m;
    hmac_init(&m, salt, salt_len);
    sha256_update(&m.inner, ikm, ikm_len);
    hmac_final(&m, prk);
}

static bool hkdf_expand(uint8_t *out, size_t out_len, const uint8_t prk[SHA256_DIGEST],
                        const uint8_t *info, size_t info_len)
{
    if (out_len > 255 * SHA256_DIGEST) return false;

    Hmac keyed;
    hmac_init(&keyed, prk, SHA256_DIGEST);

    uint8_t t[SHA256_DIGEST];
    size_t t_len = 0;
    for (uint8_t i = 1; out_len > 0; i++) {
        Hmac m = keyed;
        sha256_update(&m.inner, t, t_len);
        sha256_update(&m.inner, info, info_len);
        sha256_update(&m.inner, &i, 1);
        hmac_final(&m, t);
        t_len = sizeof t;
        size_t take = out_len < sizeof t ? out_len : sizeof t;
        mem_copy(out, t, take);
        out += take;
        out_len -= take;
    }
    return true;
}

static int unhex(char c)
{
    return c >= 'a' ? c - 'a' + 10 : c - '0';
}

static size_t from_hex(uint8_t *out, const char *hex)
{
    size_t n = 0;
    for (; hex[0] && hex[1]; hex += 2)
        out[n++] = (uint8_t)(unhex(hex[0]) << 4 | unhex(hex[1]));
    return n;
}

static bool check_hash(const char *msg, unsigned repeat, const char *hex)
{
    Sha256 c;
    uint8_t got[SHA256_DIGEST], want[SHA256_DIGEST];
    size_t n = str_len(msg);

    sha256_init(&c);
    while (repeat--) sha256_update(&c, msg, n);
    sha256_final(&c, got);
    from_hex(want, hex);
    return mem_equal(got, want, sizeof got);
}

int main(void)
{
    unsigned score = 0;

    score += check_hash("", 1, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    score += 2u * check_hash("abc", 1, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    score += 4u * check_hash("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", 1,
                             "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");

    /* RFC 4231, test case 2 */
    {
        Hmac m;
        uint8_t mac[SHA256_DIGEST], want[SHA256_DIGEST];
        static const char msg[] = "what do ya want for nothing?";
        hmac_init(&m, (const uint8_t *)"Jefe", 4);
        sha256_update(&m.inner, msg, sizeof msg - 1);
        hmac_final(&m, mac);
        from_hex(want, "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843");
        score += 8u * mem_equal(mac, want, sizeof mac);
    }

    /* RFC 5869, test case 1 */
    uint8_t ikm[22], salt[13], info[10], prk[SHA256_DIGEST], okm[300], want[42];
    for (size_t i = 0; i < sizeof ikm; i++) ikm[i] = 0x0b;
    from_hex(salt, "000102030405060708090a0b0c");
    from_hex(info, "f0f1f2f3f4f5f6f7f8f9");
    hkdf_extract(prk, salt, sizeof salt, ikm, sizeof ikm);
    if (!hkdf_expand(okm, 42, prk, info, sizeof info)) return 249;
    from_hex(want, "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865");
    score += 16u * mem_equal(okm, want, sizeof want);

    /* split updates must not matter; chain some output for the checksum */
    uint8_t d1[SHA256_DIGEST], d2[SHA256_DIGEST];
    unsigned same = 0, sum = 0;
    if (!hkdf_expand(okm, sizeof okm, prk, info, 3)) return 250;
    for (size_t cut = 0; cut <= sizeof okm; cut += 23) {
        Sha256 c;
        sha256_init(&c);
        sha256_update(&c, okm, cut);
        sha256_update(&c, okm + cut, sizeof okm - cut);
        sha256_final(&c, d2);
        if (cut == 0) mem_copy(d1, d2, sizeof d1);
        same += mem_equal(d1, d2, sizeof d1);
    }
    for (size_t i = 0; i < sizeof d1; i++) sum = sum * 3 + d1[i];
    if (score != 31 || same != 14) return (int)score + 1;
    return 40 + (int)(sum % 200);
}
