/* LZSS with a 4 KiB window, hash-chain match finder and lazy matching.
 *
 * Stream: bits, LSB first.  1 + 8 bits: literal.  0 + 12 bits distance-1 +
 * 4 bits length-MIN_MATCH: match.  The uncompressed size precedes the stream
 * as a 32-bit little-endian integer. */

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#define WINDOW_BITS 12
#define WINDOW_SIZE (1 << WINDOW_BITS)
#define LENGTH_BITS 4
#define MIN_MATCH   3
#define MAX_MATCH   (MIN_MATCH + (1 << LENGTH_BITS) - 1)
#define HASH_BITS   11
#define MAX_CHAIN   48
#define NIL         (-1)

typedef struct bit_writer {
    uint8_t *out;
    size_t cap, len;
    uint32_t acc;
    int nbits;
    bool overflow;
} bit_writer;

typedef struct bit_reader {
    const uint8_t *in;
    size_t len, pos;
    uint32_t acc;
    int nbits;
} bit_reader;

typedef struct match { int length, distance; } match;

typedef struct matcher {
    const uint8_t *src;
    int32_t size;
    int32_t head[1 << HASH_BITS];
    int32_t prev[WINDOW_SIZE];
} matcher;

static void bw_put(bit_writer *w, uint32_t value, int count)
{
    w->acc |= value << w->nbits;
    w->nbits += count;
    while (w->nbits >= 8) {
        if (w->len == w->cap) {
            w->overflow = true;
            w->nbits -= 8;
            w->acc >>= 8;
            continue;
        }
        w->out[w->len++] = (uint8_t)w->acc;
        w->acc >>= 8;
        w->nbits -= 8;
    }
}

static void bw_flush(bit_writer *w)
{
    if (w->nbits > 0)
        bw_put(w, 0, 8 - w->nbits);
}

/* Returns the bits, or -1 at the end of the input. */
static int32_t br_get(bit_reader *r, int count)
{
    while (r->nbits < count) {
        if (r->pos == r->len)
            return -1;
        r->acc |= (uint32_t)r->in[r->pos++] << r->nbits;
        r->nbits += 8;
    }
    int32_t v = (int32_t)(r->acc & ((1u << count) - 1u));
    r->acc >>= count;
    r->nbits -= count;
    return v;
}

static uint32_t hash3(const uint8_t *p)
{
    uint32_t v = p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16);
    return (v * 2654435761u) >> (32 - HASH_BITS);
}

static void matcher_insert(matcher *m, int32_t pos)
{
    if (pos + MIN_MATCH > m->size)
        return;
    uint32_t h = hash3(m->src + pos);
    m->prev[pos & (WINDOW_SIZE - 1)] = m->head[h];
    m->head[h] = pos;
}

static match matcher_find(const matcher *m, int32_t pos)
{
    match best = { 0, 0 };
    int32_t limit = m->size - pos;
    if (limit > MAX_MATCH)
        limit = MAX_MATCH;
    if (limit < MIN_MATCH)
        return best;

    int32_t cand = m->head[hash3(m->src + pos)];
    int chain = MAX_CHAIN;
    while (cand != NIL && pos - cand <= WINDOW_SIZE && chain-- > 0) {
        int len = 0;
        while (len < limit && m->src[cand + len] == m->src[pos + len])
            len++;
        if (len > best.length) {
            best.length = len;
            best.distance = (int)(pos - cand);
            if (len == limit)
                break;
        }
        int32_t next = m->prev[cand & (WINDOW_SIZE - 1)];
        if (next >= cand)
            break;          /* slot was reused by a newer position */
        cand = next;
    }
    if (best.length < MIN_MATCH)
        best.length = 0;
    return best;
}

static size_t lzss_compress(matcher *m, const uint8_t *src, size_t n,
                            uint8_t *dst, size_t cap)
{
    if (cap < 4)
        return 0;
    for (int i = 0; i < 4; i++)
        dst[i] = (uint8_t)(n >> (8 * i));
    bit_writer w = { .out = dst + 4, .cap = cap - 4 };

    m->src = src;
    m->size = (int32_t)n;
    for (size_t i = 0; i < sizeof m->head / sizeof m->head[0]; i++)
        m->head[i] = NIL;

    int32_t pos = 0;
    match cur = matcher_find(m, 0);
    while (pos < m->size) {
        matcher_insert(m, pos);
        match next = { 0, 0 };
        if (cur.length && cur.length < MAX_MATCH && pos + 1 < m->size)
            next = matcher_find(m, pos + 1);
        if (cur.length == 0 || next.length > cur.length) {
            bw_put(&w, 1u | (uint32_t)src[pos] << 1, 9);
            pos++;
            cur = next.length ? next : matcher_find(m, pos);
            continue;
        }
        bw_put(&w, 0, 1);
        bw_put(&w, (uint32_t)(cur.distance - 1), WINDOW_BITS);
        bw_put(&w, (uint32_t)(cur.length - MIN_MATCH), LENGTH_BITS);
        for (int i = 1; i < cur.length; i++)
            matcher_insert(m, pos + i);
        pos += cur.length;
        cur = matcher_find(m, pos);
    }
    bw_flush(&w);
    return w.overflow ? 0 : w.len + 4;
}

/* Returns the decompressed size, or -1 for a corrupt stream. */
static long lzss_decompress(const uint8_t *src, size_t n, uint8_t *dst, size_t cap)
{
    if (n < 4)
        return -1;
    uint32_t want = src[0] | ((uint32_t)src[1] << 8) | ((uint32_t)src[2] << 16)
                  | ((uint32_t)src[3] << 24);
    if (want > cap)
        return -1;
    bit_reader r = { .in = src + 4, .len = n - 4 };
    size_t out = 0;
    while (out < want) {
        int32_t flag = br_get(&r, 1);
        if (flag < 0)
            return -1;
        if (flag) {
            int32_t c = br_get(&r, 8);
            if (c < 0)
                return -1;
            dst[out++] = (uint8_t)c;
        } else {
            int32_t d = br_get(&r, WINDOW_BITS);
            int32_t l = br_get(&r, LENGTH_BITS);
            if (d < 0 || l < 0)
                return -1;
            size_t dist = (size_t)d + 1, len = (size_t)l + MIN_MATCH;
            if (dist > out || len > want - out)
                return -1;
            while (len--) {
                dst[out] = dst[out - dist];
                out++;
            }
        }
    }
    return (long)out;
}

static uint32_t adler32(const uint8_t *p, size_t n)
{
    uint32_t a = 1, b = 0;
    while (n--) {
        a = (a + *p++) % 65521;
        b = (b + a) % 65521;
    }
    return b << 16 | a;
}

/* Log-like text with a few varying fields. */
static size_t make_log(uint8_t *out, size_t cap)
{
    static const char *const words[] = {
        "connection ", "accepted ", "from ", "10.0.", "error: ", "timeout ",
        "retry ", "in ", "seconds\n", "warning: ", "disk ", "queue ", "full\n"
    };
    uint32_t seed = 2463534242u;
    size_t n = 0;
    for (;;) {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        const char *s = words[seed % (sizeof words / sizeof *words)];
        for (; *s; s++) {
            if (n == cap)
                return n;
            out[n++] = (uint8_t)*s;
        }
        if ((seed >> 8) % 3 == 0 && n + 2 < cap) {
            out[n++] = (uint8_t)('0' + (seed >> 16) % 10);
            out[n++] = ' ';
        }
    }
}

static matcher the_matcher;
static uint8_t plain[12000], packed[16000], back[12000];

static int roundtrip(size_t n, uint32_t *sum, size_t *packed_size)
{
    size_t c = lzss_compress(&the_matcher, plain, n, packed, sizeof packed);
    if (c == 0)
        return 0;
    long d = lzss_decompress(packed, c, back, sizeof back);
    if (d < 0 || (size_t)d != n)
        return 0;
    for (size_t i = 0; i < n; i++)
        if (plain[i] != back[i])
            return 0;
    *sum = *sum * 1000003u + adler32(packed, c);
    *packed_size = c;
    return 1;
}

int main(void)
{
    uint32_t sum = 0;
    size_t text, zeros, noise, empty;
    int ok = 0;

    size_t n = make_log(plain, sizeof plain);
    ok += roundtrip(n, &sum, &text);
    ok += lzss_decompress(packed, text / 2, back, sizeof back) == -1;
    packed[text - 40] ^= 0x5A;          /* must fail or at least stay in bounds */
    long d = lzss_decompress(packed, text, back, sizeof back);
    ok += d == -1 || d == (long)n;

    for (size_t i = 0; i < 5000; i++)
        plain[i] = 0;
    ok += roundtrip(5000, &sum, &zeros);

    uint32_t x = 1;
    for (size_t i = 0; i < 3000; i++) {
        x = x * 1103515245u + 12345u;
        plain[i] = (uint8_t)(x >> 16);
    }
    ok += roundtrip(3000, &sum, &noise);
    ok += roundtrip(0, &sum, &empty);
    ok += text < 6000 && zeros < 800 && noise > 3000 && empty == 4;

    if (ok != 7)
        return ok + 1;
    return (int)(10 + (sum ^ sum >> 15) % 240);
}
