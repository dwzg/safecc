/*
 * lzh.c - LZ77 + canonical Huffman, a toy relative of deflate
 *
 * Stream layout (bits are packed LSB first):
 *     16 bits   number of uncompressed bytes
 *     288 x 4   code lengths of the literal/length alphabet, run length coded:
 *                   0..12   a length          (4 bits)
 *                   15      zeros, 3..34 of them (5 more bits)
 *     codes     0..255 literal, 256+n match of length n+3 followed by a
 *               12 bit distance
 */
#include <stdint.h>
#include <stddef.h>

#define WINDOW      4096
#define MIN_MATCH   3
#define MAX_MATCH   34
#define NSYM        (256 + MAX_MATCH - MIN_MATCH + 1)
#define MAX_BITS    12

typedef struct {
    uint8_t *p;
    size_t   cap;
    size_t   pos;           /* in bits */
    int      overflow;
} bitwriter;

typedef struct {
    const uint8_t *p;
    size_t         nbits;
    size_t         pos;
    int            underflow;
} bitreader;

static void put_bits(bitwriter *w, uint32_t v, int n)
{
    for (int i = 0; i < n; i++, w->pos++) {
        if (w->pos / 8 >= w->cap) {
            w->overflow = 1;
            return;
        }
        if (w->pos % 8 == 0)
            w->p[w->pos / 8] = 0;
        w->p[w->pos / 8] |= (uint8_t)((v >> i & 1) << w->pos % 8);
    }
}

static uint32_t get_bits(bitreader *r, int n)
{
    uint32_t v = 0;
    for (int i = 0; i < n; i++, r->pos++) {
        if (r->pos >= r->nbits) {
            r->underflow = 1;
            return 0;
        }
        v |= (uint32_t)(r->p[r->pos / 8] >> r->pos % 8 & 1) << i;
    }
    return v;
}

/* ------------------------------------------------------- code lengths */

/*
 * Plain Huffman with an O(n^2) search for the two smallest weights. If a
 * code gets too long, the weights are flattened and everything is redone.
 */
static void build_lengths(const uint32_t *freq, uint8_t *len)
{
    static uint32_t weight[2 * NSYM];
    static int parent[2 * NSYM];
    uint32_t f[NSYM];
    int longest;

    for (int i = 0; i < NSYM; i++)
        f[i] = freq[i];
    do {
        int n = NSYM;
        for (int i = 0; i < NSYM; i++) {
            weight[i] = f[i];
            parent[i] = -1;
        }
        for (;;) {
            int a = -1, b = -1;
            for (int i = 0; i < n; i++) {
                if (weight[i] == 0 || parent[i] >= 0)
                    continue;
                if (a < 0 || weight[i] < weight[a]) {
                    b = a;
                    a = i;
                } else if (b < 0 || weight[i] < weight[b]) {
                    b = i;
                }
            }
            if (b < 0) {
                if (a >= 0 && a < NSYM)     /* a single symbol needs a bit */
                    parent[a] = a;
                break;
            }
            weight[n] = weight[a] + weight[b];
            parent[n] = -1;
            parent[a] = parent[b] = n++;
        }
        longest = 0;
        for (int i = 0; i < NSYM; i++) {
            int d = 0;
            if (f[i] != 0 && parent[i] == i)
                d = 1;
            else if (f[i] != 0)
                for (int k = i; parent[k] >= 0; k = parent[k])
                    d++;
            len[i] = (uint8_t)d;
            if (d > longest)
                longest = d;
            if (f[i] != 0)
                f[i] = f[i] / 2 + 1;
        }
    } while (longest > MAX_BITS);
}

typedef struct {
    uint16_t code[NSYM];            /* for the encoder, already reversed */
    uint16_t count[MAX_BITS + 1];   /* for the decoder */
    uint16_t sorted[NSYM];
} codebook;

static void build_codes(const uint8_t *len, codebook *cb)
{
    uint16_t next[MAX_BITS + 2] = { 0 }, offs[MAX_BITS + 2] = { 0 };

    for (int i = 0; i <= MAX_BITS; i++)
        cb->count[i] = 0;
    for (int i = 0; i < NSYM; i++)
        cb->count[len[i]]++;
    cb->count[0] = 0;
    for (int i = 1; i <= MAX_BITS; i++) {
        next[i + 1] = (uint16_t)((next[i] + cb->count[i]) << 1);
        offs[i + 1] = (uint16_t)(offs[i] + cb->count[i]);
    }
    for (int i = 0; i < NSYM; i++) {
        if (len[i] == 0)
            continue;
        unsigned c = next[len[i]]++, rev = 0;
        for (int k = 0; k < len[i]; k++)
            rev = rev << 1 | (c >> k & 1);
        cb->code[i] = (uint16_t)rev;
        cb->sorted[offs[len[i]]++] = (uint16_t)i;
    }
}

static int decode_symbol(bitreader *r, const codebook *cb)
{
    int code = 0, first = 0, index = 0;

    for (int n = 1; n <= MAX_BITS; n++) {
        code |= (int)get_bits(r, 1);
        if (code - first < cb->count[n])
            return cb->sorted[index + code - first];
        index += cb->count[n];
        first = (first + cb->count[n]) << 1;
        code <<= 1;
    }
    return -1;
}

/* ------------------------------------------------------------ matcher */

typedef struct { uint16_t sym, dist; } token;

#define HASH_SIZE 1024
#define MAX_INPUT 6000

static int hash3(const uint8_t *p)
{
    return (int)((p[0] * 2654435761u ^ p[1] * 40503u ^ p[2] * 9973u) >> 7) & (HASH_SIZE - 1);
}

static size_t find_tokens(const uint8_t *in, size_t n, token *out)
{
    static int32_t head[HASH_SIZE], chain[MAX_INPUT];
    size_t count = 0, i = 0;

    for (int k = 0; k < HASH_SIZE; k++)
        head[k] = -1;
    while (i < n) {
        size_t best = 0, dist = 0, step;
        if (i + MIN_MATCH <= n) {
            int tries = 32;
            for (int32_t c = head[hash3(in + i)]; c >= 0 && tries-- > 0; c = chain[c]) {
                size_t l = 0, d = i - (size_t)c;
                if (d >= WINDOW)
                    break;
                while (l < MAX_MATCH && i + l < n && in[(size_t)c + l] == in[i + l])
                    l++;
                if (l > best) {
                    best = l;
                    dist = d;
                }
            }
        }
        if (best >= MIN_MATCH) {
            out[count++] = (token){ (uint16_t)(256 + best - MIN_MATCH), (uint16_t)dist };
            step = best;
        } else {
            out[count++] = (token){ in[i], 0 };
            step = 1;
        }
        for (; step > 0; step--, i++) {
            if (i + MIN_MATCH <= n) {
                int h = hash3(in + i);
                chain[i] = head[h];
                head[h] = (int32_t)i;
            }
        }
    }
    return count;
}

/* --------------------------------------------------------- the codec */

static size_t compress(const uint8_t *in, size_t n, uint8_t *out, size_t cap)
{
    static token tokens[MAX_INPUT];
    static codebook cb;
    uint32_t freq[NSYM] = { 0 };
    uint8_t len[NSYM];
    bitwriter w = { out, cap, 0, 0 };
    size_t count;

    if (n > MAX_INPUT)
        return 0;
    count = find_tokens(in, n, tokens);
    for (size_t i = 0; i < count; i++)
        freq[tokens[i].sym]++;
    build_lengths(freq, len);
    build_codes(len, &cb);

    put_bits(&w, (uint32_t)n, 16);
    for (int i = 0; i < NSYM;) {
        int run = 0;
        while (i + run < NSYM && run < 34 && len[i + run] == 0)
            run++;
        if (run >= 3) {
            put_bits(&w, 15, 4);
            put_bits(&w, (uint32_t)run - 3, 5);
            i += run;
        } else {
            put_bits(&w, len[i++], 4);
        }
    }
    for (size_t i = 0; i < count; i++) {
        put_bits(&w, cb.code[tokens[i].sym], len[tokens[i].sym]);
        if (tokens[i].sym >= 256)
            put_bits(&w, tokens[i].dist, 12);
    }
    return w.overflow ? 0 : (w.pos + 7) / 8;
}

/* returns the number of bytes or -1 for a damaged stream */
static long decompress(const uint8_t *in, size_t n, uint8_t *out, size_t cap)
{
    static codebook cb;
    uint8_t len[NSYM] = { 0 };
    bitreader r = { in, n * 8, 0, 0 };
    size_t total = get_bits(&r, 16), pos = 0;

    if (total > cap)
        return -1;
    for (int i = 0; i < NSYM && !r.underflow;) {
        uint32_t l = get_bits(&r, 4);
        if (l == 15)
            i += (int)get_bits(&r, 5) + 3;
        else if (l > MAX_BITS)
            return -1;
        else
            len[i++] = (uint8_t)l;
    }
    build_codes(len, &cb);
    while (pos < total) {
        int s = decode_symbol(&r, &cb);
        if (s < 0 || r.underflow)
            return -1;
        if (s < 256) {
            out[pos++] = (uint8_t)s;
        } else {
            size_t l = (size_t)s - 256 + MIN_MATCH, d = get_bits(&r, 12);
            if (d == 0 || d > pos || l > total - pos)
                return -1;
            for (; l > 0; l--, pos++)
                out[pos] = out[pos - d];
        }
    }
    return r.underflow ? -1 : (long)pos;
}

/* ------------------------------------------------------------ samples */

static size_t sample_text(uint8_t *p)
{
    static const char *const words[] = {
        "the ", "quick ", "brown ", "fox ", "jumps ", "over ", "lazy ", "dog, ",
        "compression ", "is ", "prediction ", "and ", "a ", "good ", "model ", "wins.\n"
    };
    uint32_t s = 99;
    size_t n = 0;
    while (n < 4000) {
        s = s * 69069 + 1;
        for (const char *w = words[s >> 28]; *w; w++)
            p[n++] = (uint8_t)*w;
    }
    return n;
}

static size_t sample_noise(uint8_t *p)
{
    uint32_t s = 7;
    for (size_t i = 0; i < 1500; i++) {
        s = s * 1664525 + 1013904223;
        p[i] = (uint8_t)(s >> 24);
    }
    return 1500;
}

static size_t sample_zeros(uint8_t *p)
{
    for (size_t i = 0; i < 5000; i++)
        p[i] = 0;
    return 5000;
}

static size_t sample_tiny(uint8_t *p)
{
    p[0] = 'x';
    return 1;
}

int main(void)
{
    static size_t (*const samples[])(uint8_t *) = {
        sample_text, sample_noise, sample_zeros, sample_tiny
    };
    static uint8_t in[MAX_INPUT], packed[MAX_INPUT], out[MAX_INPUT];
    uint32_t digest = 0, damaged = 0;

    for (int k = 0; k < 4; k++) {
        size_t n = samples[k](in);
        size_t m = compress(in, n, packed, sizeof packed);
        if (m == 0 || decompress(packed, m, out, sizeof out) != (long)n)
            return 1 + k;
        for (size_t i = 0; i < n; i++)
            if (in[i] != out[i])
                return 11 + k;
        if (k == 0 && m * 3 > n)                /* text shrinks to a third */
            return 21;
        digest = digest * 31 + (uint32_t)m;

        /* damaged streams may decode to rubbish, but only within bounds */
        for (size_t i = 0; i < m; i += 1 + m / 16) {
            packed[i] ^= 0x55;
            damaged += decompress(packed, m, out, sizeof out) < 0;
            packed[i] ^= 0x55;
        }
    }
    return (int)((digest + damaged * 3) % 256);
}
