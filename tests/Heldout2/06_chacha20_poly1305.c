/*
 * ChaCha20-Poly1305 AEAD as in RFC 8439.
 * Poly1305 uses five 26-bit limbs so that it needs only 32x32->64 products.
 */

#include <stdint.h>
#include <stddef.h>

#define ROTL32(v, n) (((v) << (n)) | ((v) >> (32 - (n))))

#define QUARTERROUND(a, b, c, d)                \
    do {                                        \
        a += b; d ^= a; d = ROTL32(d, 16);      \
        c += d; b ^= c; b = ROTL32(b, 12);      \
        a += b; d ^= a; d = ROTL32(d, 8);       \
        c += d; b ^= c; b = ROTL32(b, 7);       \
    } while (0)

static uint32_t load32_le(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 |
           (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void store32_le(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
}

static void store64_le(uint8_t *p, uint64_t v)
{
    store32_le(p, (uint32_t)v);
    store32_le(p + 4, (uint32_t)(v >> 32));
}

static void wipe(void *p, size_t n)
{
    volatile uint8_t *v = p;
    while (n--)
        *v++ = 0;
}

/* ---------------------------------------------------------------- ChaCha20 */

static void chacha20_block(const uint32_t state[16], uint8_t out[64])
{
    uint32_t x[16];
    int i;

    for (i = 0; i < 16; i++)
        x[i] = state[i];
    for (i = 0; i < 10; i++) {
        QUARTERROUND(x[0], x[4], x[8],  x[12]);
        QUARTERROUND(x[1], x[5], x[9],  x[13]);
        QUARTERROUND(x[2], x[6], x[10], x[14]);
        QUARTERROUND(x[3], x[7], x[11], x[15]);
        QUARTERROUND(x[0], x[5], x[10], x[15]);
        QUARTERROUND(x[1], x[6], x[11], x[12]);
        QUARTERROUND(x[2], x[7], x[8],  x[13]);
        QUARTERROUND(x[3], x[4], x[9],  x[14]);
    }
    for (i = 0; i < 16; i++)
        store32_le(out + 4 * i, x[i] + state[i]);
}

static void chacha20_setup(uint32_t state[16], const uint8_t key[32],
                           const uint8_t nonce[12], uint32_t counter)
{
    static const uint32_t sigma[4] = {
        0x61707865, 0x3320646e, 0x79622d32, 0x6b206574
    };
    int i;

    for (i = 0; i < 4; i++)
        state[i] = sigma[i];
    for (i = 0; i < 8; i++)
        state[4 + i] = load32_le(key + 4 * i);
    state[12] = counter;
    for (i = 0; i < 3; i++)
        state[13 + i] = load32_le(nonce + 4 * i);
}

static void chacha20_xor(uint8_t *out, const uint8_t *in, size_t len,
                         const uint8_t key[32], const uint8_t nonce[12],
                         uint32_t counter)
{
    uint32_t state[16];
    uint8_t ks[64];
    size_t i, n;

    chacha20_setup(state, key, nonce, counter);
    while (len > 0) {
        chacha20_block(state, ks);
        state[12]++;
        n = len < 64 ? len : 64;
        for (i = 0; i < n; i++)
            out[i] = in[i] ^ ks[i];
        out += n;
        in += n;
        len -= n;
    }
    wipe(ks, sizeof ks);
    wipe(state, sizeof state);
}

/* ---------------------------------------------------------------- Poly1305 */

typedef struct {
    uint32_t r[5], h[5], pad[4];
    uint8_t  buf[16];
    size_t   used;
} poly1305_ctx;

static void poly1305_init(poly1305_ctx *st, const uint8_t key[32])
{
    int i;

    st->r[0] = (load32_le(key + 0)) & 0x3ffffff;
    st->r[1] = (load32_le(key + 3) >> 2) & 0x3ffff03;
    st->r[2] = (load32_le(key + 6) >> 4) & 0x3ffc0ff;
    st->r[3] = (load32_le(key + 9) >> 6) & 0x3f03fff;
    st->r[4] = (load32_le(key + 12) >> 8) & 0x00fffff;
    for (i = 0; i < 5; i++)
        st->h[i] = 0;
    for (i = 0; i < 4; i++)
        st->pad[i] = load32_le(key + 16 + 4 * i);
    st->used = 0;
}

static void poly1305_block(poly1305_ctx *st, const uint8_t m[16], uint32_t hibit)
{
    const uint32_t *r = st->r;
    uint32_t *h = st->h;
    uint64_t d[5], c;
    int i, j;

    h[0] += (load32_le(m + 0)) & 0x3ffffff;
    h[1] += (load32_le(m + 3) >> 2) & 0x3ffffff;
    h[2] += (load32_le(m + 6) >> 4) & 0x3ffffff;
    h[3] += (load32_le(m + 9) >> 6);
    h[4] += (load32_le(m + 12) >> 8) | hibit;

    for (i = 0; i < 5; i++) {
        d[i] = 0;
        for (j = 0; j < 5; j++) {
            uint32_t f = j <= i ? r[i - j] : 5 * r[5 + i - j];
            d[i] += (uint64_t)h[j] * f;
        }
    }
    c = 0;
    for (i = 0; i < 5; i++) {
        d[i] += c;
        h[i] = (uint32_t)d[i] & 0x3ffffff;
        c = d[i] >> 26;
    }
    c = h[0] + c * 5;
    h[0] = (uint32_t)c & 0x3ffffff;
    h[1] += (uint32_t)(c >> 26);
}

static void poly1305_update(poly1305_ctx *st, const uint8_t *m, size_t len)
{
    while (len-- > 0) {
        st->buf[st->used++] = *m++;
        if (st->used == 16) {
            poly1305_block(st, st->buf, 1u << 24);
            st->used = 0;
        }
    }
}

static void poly1305_final(poly1305_ctx *st, uint8_t tag[16])
{
    uint32_t *h = st->h, g[5], c, mask, w[4];
    uint64_t f;
    int i;

    if (st->used) {
        st->buf[st->used++] = 1;
        while (st->used < 16)
            st->buf[st->used++] = 0;
        poly1305_block(st, st->buf, 0);
    }

    c = 0;
    for (i = 1; i <= 5; i++) {      /* full carry, wrapping round to h[0] */
        int k = i % 5;
        h[k] += c;
        c = h[k] >> 26;
        h[k] &= 0x3ffffff;
    }
    h[0] += c * 5;
    c = h[0] >> 26;
    h[0] &= 0x3ffffff;
    h[1] += c;

    c = 5;                          /* g = h - p */
    for (i = 0; i < 5; i++) {
        g[i] = h[i] + c;
        c = g[i] >> 26;
        g[i] &= 0x3ffffff;
    }
    mask = 0u - c;                  /* all ones if h >= p */
    for (i = 0; i < 5; i++)
        h[i] = (h[i] & ~mask) | (g[i] & mask);

    w[0] = h[0] | h[1] << 26;
    w[1] = h[1] >> 6 | h[2] << 20;
    w[2] = h[2] >> 12 | h[3] << 14;
    w[3] = h[3] >> 18 | h[4] << 8;
    f = 0;
    for (i = 0; i < 4; i++) {
        f += (uint64_t)w[i] + st->pad[i];
        store32_le(tag + 4 * i, (uint32_t)f);
        f >>= 32;
    }
    wipe(st, sizeof *st);
}

/* -------------------------------------------------------------------- AEAD */

static void aead_tag(uint8_t tag[16], const uint8_t key[32],
                     const uint8_t nonce[12], const uint8_t *aad, size_t aadlen,
                     const uint8_t *ct, size_t ctlen)
{
    static const uint8_t zeros[32];
    uint8_t otk[32], lens[16];
    poly1305_ctx st;

    chacha20_xor(otk, zeros, sizeof otk, key, nonce, 0);
    poly1305_init(&st, otk);
    poly1305_update(&st, aad, aadlen);
    poly1305_update(&st, zeros, (16 - aadlen % 16) % 16);
    poly1305_update(&st, ct, ctlen);
    poly1305_update(&st, zeros, (16 - ctlen % 16) % 16);
    store64_le(lens, aadlen);
    store64_le(lens + 8, ctlen);
    poly1305_update(&st, lens, sizeof lens);
    poly1305_final(&st, tag);
    wipe(otk, sizeof otk);
}

static void aead_seal(uint8_t *ct, uint8_t tag[16], const uint8_t key[32],
                      const uint8_t nonce[12], const uint8_t *aad, size_t aadlen,
                      const uint8_t *pt, size_t len)
{
    chacha20_xor(ct, pt, len, key, nonce, 1);
    aead_tag(tag, key, nonce, aad, aadlen, ct, len);
}

static int aead_open(uint8_t *pt, const uint8_t tag[16], const uint8_t key[32],
                     const uint8_t nonce[12], const uint8_t *aad, size_t aadlen,
                     const uint8_t *ct, size_t len)
{
    uint8_t want[16];
    unsigned diff = 0;
    int i;

    aead_tag(want, key, nonce, aad, aadlen, ct, len);
    for (i = 0; i < 16; i++)
        diff |= (unsigned)(want[i] ^ tag[i]);
    if (diff != 0)
        return -1;
    chacha20_xor(pt, ct, len, key, nonce, 1);
    return 0;
}

/* RFC 8439, section 2.8.2 */
static const char sunscreen[] =
    "Ladies and Gentlemen of the class of '99: If I could offer you only one "
    "tip for the future, sunscreen would be it.";

int main(void)
{
    static const uint8_t nonce[12] = {
        0x07, 0, 0, 0, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47
    };
    static const uint8_t aad[12] = {
        0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7
    };
    static const uint8_t rfc_tag[16] = {
        0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a,
        0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91
    };
    static uint8_t msg[700], ct[700], pt[700];
    uint8_t key[32], tag[16];
    uint32_t acc = 0;
    size_t i, len;
    int passed = 0, rounds = 0;

    for (i = 0; i < 32; i++)
        key[i] = (uint8_t)(0x80 + i);
    len = sizeof sunscreen - 1;
    for (i = 0; i < len; i++)
        msg[i] = (uint8_t)sunscreen[i];
    aead_seal(ct, tag, key, nonce, aad, sizeof aad, msg, len);
    for (i = 0; i < 16; i++)
        if (tag[i] != rfc_tag[i])
            return 1;
    if (ct[0] != 0xd3 || ct[1] != 0x1a || ct[len - 1] != 0x16)
        return 2;

    for (len = 0; len <= sizeof msg; len += 1 + len / 5) {
        for (i = 0; i < len; i++)
            msg[i] = (uint8_t)(i * len + 0xff);
        key[len % 32] ^= (uint8_t)len;
        aead_seal(ct, tag, key, nonce, msg, len / 3, msg, len);
        rounds++;
        if (aead_open(pt, tag, key, nonce, msg, len / 3, ct, len) != 0)
            continue;
        for (i = 0; i < len && pt[i] == msg[i]; i++)
            ;
        if (i != len)
            continue;
        if (len > 0) {
            ct[len / 2] ^= 0x04;
            if (aead_open(pt, tag, key, nonce, msg, len / 3, ct, len) == 0)
                continue;
        }
        passed++;
        for (i = 0; i < 16; i++)
            acc = ROTL32(acc, 5) ^ tag[i];
    }
    if (passed != rounds)
        return 3;
    return (int)(4 + (acc ^ acc >> 16) % 246);
}
