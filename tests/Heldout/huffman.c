/* Canonical Huffman coding.  Code lengths are derived from symbol counts,
 * codes are assigned canonically, and the decoder works from the per-length
 * counts alone.  Checks the round trip, Kraft equality and optimality against
 * the sum of internal node weights. */

#include <stddef.h>
#include <stdint.h>

#define NSYM 256
#define MAXLEN 24

struct code {
    uint8_t  len[NSYM];
    uint32_t bits[NSYM];
    int      count[MAXLEN + 1];     /* codes of each length */
    uint8_t  sorted[NSYM];          /* symbols by (length, value) */
    int      nsyms;
};

/* Builds the tree over parent links; returns the total cost in bits. */
static unsigned long build_lengths(const unsigned freq[NSYM], struct code *c)
{
    static unsigned weight[2 * NSYM];
    static int parent[2 * NSYM];
    unsigned long cost = 0;
    int sym[NSYM], n = 0, nodes, s, i;

    for (s = 0; s < NSYM; s++) {
        c->len[s] = 0;
        if (freq[s]) {
            sym[n] = s;
            weight[n] = freq[s];
            parent[n] = -1;
            n++;
        }
    }
    c->nsyms = n;
    if (n == 1) {
        c->len[sym[0]] = 1;
        return freq[sym[0]];
    }

    for (nodes = n; nodes < 2 * n - 1; nodes++) {
        int a = -1, b = -1;

        for (i = 0; i < nodes; i++) {
            if (parent[i] >= 0)
                continue;
            if (a < 0 || weight[i] < weight[a]) {
                b = a;
                a = i;
            } else if (b < 0 || weight[i] < weight[b]) {
                b = i;
            }
        }
        weight[nodes] = weight[a] + weight[b];
        parent[nodes] = -1;
        parent[a] = parent[b] = nodes;
        cost += weight[nodes];
    }
    for (i = 0; i < n; i++) {
        int p, depth = 0;
        for (p = parent[i]; p >= 0; p = parent[p])
            depth++;
        c->len[sym[i]] = (uint8_t)depth;
    }
    return cost;
}

/* Returns 0 if the lengths do not form a complete prefix code. */
static int assign_codes(struct code *c)
{
    uint32_t code = 0, kraft = 0;
    int l, s, k = 0;

    for (l = 0; l <= MAXLEN; l++)
        c->count[l] = 0;
    for (l = 1; l <= MAXLEN; l++) {
        for (s = 0; s < NSYM; s++) {
            if (c->len[s] == l) {
                c->bits[s] = code++;
                c->sorted[k++] = (uint8_t)s;
                c->count[l]++;
                kraft += 1u << (MAXLEN - l);
            }
        }
        code <<= 1;
    }
    return k == c->nsyms && (k == 1 || kraft == 1u << MAXLEN);
}

static size_t encode(const struct code *c, const char *in, uint8_t *out)
{
    size_t nbits = 0;

    for (; *in; in++) {
        unsigned char s = (unsigned char)*in;
        for (int i = c->len[s] - 1; i >= 0; i--, nbits++) {
            if (nbits % 8 == 0)
                out[nbits / 8] = 0;
            if (c->bits[s] >> i & 1)
                out[nbits / 8] |= (uint8_t)(0x80 >> nbits % 8);
        }
    }
    return nbits;
}

static size_t decode(const struct code *c, const uint8_t *in, size_t nbits, char *out)
{
    size_t pos = 0, n = 0;

    while (pos < nbits) {
        int code = 0, first = 0, index = 0, l;

        for (l = 1; l <= MAXLEN && pos < nbits; l++) {
            code |= in[pos / 8] >> (7 - pos % 8) & 1;
            pos++;
            if (code - first < c->count[l]) {
                out[n++] = (char)c->sorted[index + code - first];
                break;
            }
            index += c->count[l];
            first = (first + c->count[l]) << 1;
            code <<= 1;
        }
        if (l > MAXLEN)
            return 0;
    }
    out[n] = '\0';
    return n;
}

static int equal(const char *a, const char *b)
{
    while (*a && *a == *b)
        a++, b++;
    return *a == *b;
}

/* Returns the encoded size in bits or a negative failure code. */
static long trial(const char *text)
{
    static struct code c;
    static uint8_t enc[512];
    static char dec[512];
    unsigned freq[NSYM] = { 0 };
    unsigned long cost;
    size_t nbits, n;

    for (n = 0; text[n]; n++)
        freq[(unsigned char)text[n]]++;
    cost = build_lengths(freq, &c);
    if (!assign_codes(&c))
        return -1;
    nbits = encode(&c, text, enc);
    if (nbits != cost)
        return -2;
    if (decode(&c, enc, nbits, dec) != n || !equal(text, dec))
        return -3;
    return (long)nbits;
}

int main(void)
{
    static const char *const texts[] = {
        "aaaaaaaa",
        "abracadabra",
        "she sells sea shells on the sea shore; the shells she sells are "
        "surely seashells",
        "abbccccddddddddeeeeeeeeeeeeeeeeffffffffffffffffffffffffffffffff",
    };
    long total = 0;

    for (size_t i = 0; i < sizeof texts / sizeof texts[0]; i++) {
        long bits = trial(texts[i]);
        if (bits < 0)
            return (int)(4 * i - (size_t)bits);
        total = total * 3 + bits;
    }
    if (trial("abracadabra") != 23)
        return 17;
    return (int)(total % 107) + 18;
}
