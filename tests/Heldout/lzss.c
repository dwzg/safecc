/*
 * LZSS compressor and decompressor.
 *
 * Format: groups of eight items preceded by a flag byte (LSB first); a set
 * flag means a literal byte, a clear one a two-byte reference holding a
 * 12-bit distance and a 4-bit length.  Match finding uses hash chains.
 */
#include <stdint.h>
#include <stddef.h>

#define WINDOW     4096
#define MIN_MATCH  3
#define MAX_MATCH  (MIN_MATCH + 15)
#define HASH_SIZE  1024
#define MAX_CHAIN  32
#define MAX_INPUT  6000

static int16_t head[HASH_SIZE];
static int16_t chain[MAX_INPUT];

static unsigned hash3(const uint8_t *p)
{
    return ((unsigned)p[0] * 506832829u ^ (unsigned)p[1] * 40503u ^ p[2]) % HASH_SIZE;
}

static void remember(const uint8_t *in, size_t pos, size_t n)
{
    if (pos + MIN_MATCH <= n) {
        unsigned h = hash3(in + pos);
        chain[pos] = head[h];
        head[h] = (int16_t)pos;
    }
}

static int longest_match(const uint8_t *in, size_t pos, size_t n, size_t *dist)
{
    int best = 0, limit = MAX_MATCH, tries = MAX_CHAIN;

    if (n - pos < MIN_MATCH)
        return 0;
    if (n - pos < MAX_MATCH)
        limit = (int)(n - pos);
    for (int cand = head[hash3(in + pos)]; cand >= 0 && tries--; cand = chain[cand]) {
        if (pos - (size_t)cand >= WINDOW)
            break;
        int len = 0;
        while (len < limit && in[(size_t)cand + (size_t)len] == in[pos + (size_t)len])
            len++;
        if (len > best) {
            best = len;
            *dist = pos - (size_t)cand;
            if (len == limit)
                break;
        }
    }
    return best >= MIN_MATCH ? best : 0;
}

static size_t compress(const uint8_t *in, size_t n, uint8_t *out, size_t cap)
{
    size_t pos = 0, o = 0, flag_at = 0;
    int item = 8;

    for (int i = 0; i < HASH_SIZE; i++)
        head[i] = -1;

    while (pos < n) {
        if (item == 8) {
            if (o + 17 > cap)
                return 0;
            item = 0;
            flag_at = o++;
            out[flag_at] = 0;
        }
        size_t dist = 0;
        int len = longest_match(in, pos, n, &dist);
        if (len) {
            unsigned code = (unsigned)dist << 4 | (unsigned)(len - MIN_MATCH);
            out[o++] = (uint8_t)(code >> 8);
            out[o++] = (uint8_t)code;
        } else {
            out[flag_at] |= (uint8_t)(1 << item);
            out[o++] = in[pos];
            len = 1;
        }
        while (len--)
            remember(in, pos++, n);
        item++;
    }
    return o;
}

/* Returns the output size, or (size_t)-1 for corrupt input. */
static size_t decompress(const uint8_t *in, size_t n, uint8_t *out, size_t cap)
{
    const uint8_t *end = in + n;
    size_t o = 0;

    while (in < end) {
        unsigned flags = *in++;
        for (int i = 0; i < 8 && in < end; i++, flags >>= 1) {
            if (flags & 1) {
                if (o == cap)
                    return (size_t)-1;
                out[o++] = *in++;
                continue;
            }
            if (end - in < 2)
                return (size_t)-1;
            unsigned code = (unsigned)in[0] << 8 | in[1];
            size_t dist = code >> 4, len = (code & 15) + MIN_MATCH;
            in += 2;
            if (dist == 0 || dist > o || len > cap - o)
                return (size_t)-1;
            while (len--) {             /* may overlap: copy forwards */
                out[o] = out[o - dist];
                o++;
            }
        }
    }
    return o;
}

static uint8_t input[MAX_INPUT], packed[MAX_INPUT * 9 / 8 + 32], output[MAX_INPUT];

/* Returns the packed size, 0 on failure. */
static size_t roundtrip(size_t n)
{
    size_t c = compress(input, n, packed, sizeof packed);
    if (c == 0 || decompress(packed, c, output, sizeof output) != n)
        return 0;
    for (size_t i = 0; i < n; i++)
        if (input[i] != output[i])
            return 0;
    return c;
}

int main(void)
{
    static const char *const words[] = {
        "alpha ", "beta ", "gamma ", "delta ", "the ", "of ", "and\n", "omega ",
    };
    uint32_t seed = 2024;
    size_t n = 0, c_text, c_run, c_noise;

    while (n < MAX_INPUT - 8) {
        seed = seed * 1664525u + 1013904223u;
        for (const char *w = words[seed >> 29]; *w; w++)
            input[n++] = (uint8_t)*w;
    }
    c_text = roundtrip(n);
    if (c_text == 0 || c_text > n / 2)
        return 1;

    for (n = 0; n < 1000; n++)
        input[n] = 'z';
    c_run = roundtrip(n);
    if (c_run == 0 || c_run > 130)
        return 2;

    for (n = 0; n < 3000; n++) {
        seed = seed * 1664525u + 1013904223u;
        input[n] = (uint8_t)(seed >> 24);
    }
    c_noise = roundtrip(n);
    if (c_noise < n || c_noise > n + n / 8 + 1)
        return 3;

    if (decompress((const uint8_t[]){ 0x00, 0x00, 0x10 }, 3, output, 10) != (size_t)-1)
        return 4;       /* reference before the start */
    if (decompress((const uint8_t[]){ 0x01, 'a', 0x00 }, 3, output, 10) != (size_t)-1)
        return 5;       /* truncated reference */

    return (int)((c_text * 7 + c_run * 3 + c_noise) % 120) + 6;
}
