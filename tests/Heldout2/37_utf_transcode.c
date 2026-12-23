/* UTF-8 <-> UTF-16 conversion with strict validation or replacement, simple
 * case folding for a few scripts, and folded comparison. */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef uint32_t codepoint;

#define CP_INVALID      ((codepoint)0xFFFFFFFF)
#define CP_REPLACEMENT  ((codepoint)0xFFFD)
#define CP_MAX          ((codepoint)0x10FFFF)
#define IS_SURROGATE(c) (((c) & 0xFFFFF800u) == 0xD800u)
#define IS_HIGH(u)      (((u) & 0xFC00u) == 0xD800u)
#define IS_LOW(u)       (((u) & 0xFC00u) == 0xDC00u)

typedef enum { UTF_STRICT, UTF_REPLACE } utf_policy;

typedef struct {
    size_t read;        /* units consumed; at an error, its position */
    size_t written;     /* units produced, or needed if there is no room */
    int    replaced;
    bool   ok;
} utf_result;

/*
 * Decodes one code point.  For ill-formed input returns CP_INVALID and sets
 * *used to the length of the maximal subpart, as recommended by Unicode
 * (chapter 3, table 3-8).
 */
static codepoint utf8_decode(const uint8_t *s, size_t n, size_t *used)
{
    uint8_t b = s[0], lo = 0x80, hi = 0xBF;
    codepoint c;
    size_t need, i;

    *used = 1;
    if (b < 0x80)
        return b;
    if (b >= 0xC2 && b <= 0xDF) {
        need = 1;
        c = b & 0x1F;
    } else if ((b & 0xF0) == 0xE0) {
        need = 2;
        c = b & 0x0F;
        if (b == 0xE0) lo = 0xA0;       /* overlong */
        if (b == 0xED) hi = 0x9F;       /* surrogates */
    } else if (b >= 0xF0 && b <= 0xF4) {
        need = 3;
        c = b & 0x07;
        if (b == 0xF0) lo = 0x90;
        if (b == 0xF4) hi = 0x8F;       /* above U+10FFFF */
    } else {
        return CP_INVALID;
    }
    for (i = 1; i <= need; i++) {
        if (i >= n || s[i] < lo || s[i] > hi) {
            *used = i;
            return CP_INVALID;
        }
        c = c << 6 | (s[i] & 0x3Fu);
        lo = 0x80;
        hi = 0xBF;
    }
    *used = need + 1;
    return c;
}

static size_t utf8_encode(codepoint c, uint8_t out[4])
{
    if (c < 0x80) {
        out[0] = (uint8_t)c;
        return 1;
    }
    if (c < 0x800) {
        out[0] = (uint8_t)(0xC0 | c >> 6);
        out[1] = (uint8_t)(0x80 | (c & 0x3F));
        return 2;
    }
    if (c < 0x10000) {
        out[0] = (uint8_t)(0xE0 | c >> 12);
        out[1] = (uint8_t)(0x80 | (c >> 6 & 0x3F));
        out[2] = (uint8_t)(0x80 | (c & 0x3F));
        return 3;
    }
    out[0] = (uint8_t)(0xF0 | c >> 18);
    out[1] = (uint8_t)(0x80 | (c >> 12 & 0x3F));
    out[2] = (uint8_t)(0x80 | (c >> 6 & 0x3F));
    out[3] = (uint8_t)(0x80 | (c & 0x3F));
    return 4;
}

static codepoint utf16_decode(const uint16_t *s, size_t n, size_t *used)
{
    *used = 1;
    if (!IS_SURROGATE(s[0]))
        return s[0];
    if (IS_HIGH(s[0]) && n > 1 && IS_LOW(s[1])) {
        *used = 2;
        return 0x10000 + ((codepoint)(s[0] & 0x3FF) << 10 | (s[1] & 0x3FF));
    }
    return CP_INVALID;
}

static size_t utf16_encode(codepoint c, uint16_t out[2])
{
    if (c < 0x10000) {
        out[0] = (uint16_t)c;
        return 1;
    }
    c -= 0x10000;
    out[0] = (uint16_t)(0xD800 | c >> 10);
    out[1] = (uint16_t)(0xDC00 | (c & 0x3FF));
    return 2;
}

/* The two converters differ only in the direction. */
#define DEFINE_CONVERTER(name, in_t, decode, out_t, encode, MAXOUT)             \
static utf_result name(const in_t *in, size_t n, out_t *out, size_t cap,        \
                       utf_policy policy)                                       \
{                                                                               \
    utf_result r = { 0, 0, 0, true };                                           \
    while (r.read < n) {                                                        \
        size_t used, len, i;                                                    \
        out_t tmp[MAXOUT];                                                      \
        codepoint c = decode(in + r.read, n - r.read, &used);                   \
        if (c == CP_INVALID) {                                                  \
            if (policy == UTF_STRICT) {                                         \
                r.ok = false;                                                   \
                return r;                                                       \
            }                                                                   \
            c = CP_REPLACEMENT;                                                 \
            r.replaced++;                                                       \
        }                                                                       \
        len = encode(c, tmp);                                                   \
        for (i = 0; i < len; i++, r.written++)                                  \
            if (r.written < cap)                                                \
                out[r.written] = tmp[i];                                        \
        r.read += used;                                                         \
    }                                                                           \
    r.ok = r.written <= cap;                                                    \
    return r;                                                                   \
}

DEFINE_CONVERTER(utf8_to_utf16, uint8_t, utf8_decode, uint16_t, utf16_encode, 2)
DEFINE_CONVERTER(utf16_to_utf8, uint16_t, utf16_decode, uint8_t, utf8_encode, 4)

/* ---- simple case folding -------------------------------------------------- */

/* step 1: the whole range is shifted; step 2: upper and lower alternate */
static const struct fold_range {
    codepoint first, last;
    int32_t   delta;
    int       step;
} folds[] = {
    { 0x0041, 0x005A,  32, 1 },         /* Basic Latin */
    { 0x00B5, 0x00B5, 775, 1 },         /* micro sign -> mu */
    { 0x00C0, 0x00D6,  32, 1 },
    { 0x00D8, 0x00DE,  32, 1 },
    { 0x0100, 0x012E,   1, 2 },         /* Latin Extended-A */
    { 0x0139, 0x0147,   1, 2 },
    { 0x014A, 0x0176,   1, 2 },
    { 0x0178, 0x0178, -121, 1 },
    { 0x0391, 0x03A1,  32, 1 },         /* Greek */
    { 0x03A3, 0x03AB,  32, 1 },
    { 0x03C2, 0x03C2,   1, 1 },         /* final sigma */
    { 0x0400, 0x040F,  80, 1 },         /* Cyrillic */
    { 0x0410, 0x042F,  32, 1 },
    { 0x1E00, 0x1E94,   1, 2 },         /* Latin Extended Additional */
    { 0x10400, 0x10427, 40, 1 },        /* Deseret */
};

static codepoint fold(codepoint c)
{
    size_t lo = 0, hi = sizeof folds / sizeof folds[0];

    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        const struct fold_range *f = &folds[mid];
        if (c < f->first)
            hi = mid;
        else if (c > f->last)
            lo = mid + 1;
        else
            return (c - f->first) % (codepoint)f->step ? c : (codepoint)((int32_t)c + f->delta);
    }
    return c;
}

static size_t length(const char *s)
{
    size_t n = 0;
    while (s[n])
        n++;
    return n;
}

/* Compares by folded code points; ill-formed bytes compare as U+FFFD. */
static int compare_folded(const char *a, const char *b)
{
    const uint8_t *p = (const uint8_t *)a, *q = (const uint8_t *)b;
    size_t na = length(a), nb = length(b), used;

    while (na > 0 && nb > 0) {
        codepoint x = utf8_decode(p, na, &used), y;
        p += used;
        na -= used;
        y = utf8_decode(q, nb, &used);
        q += used;
        nb -= used;
        x = x == CP_INVALID ? CP_REPLACEMENT : fold(x);
        y = y == CP_INVALID ? CP_REPLACEMENT : fold(y);
        if (x != y)
            return x < y ? -1 : 1;
    }
    return (na > 0) - (nb > 0);
}

/* ---- checks ---------------------------------------------------------------- */

static const struct {
    const char *text;
    size_t units;               /* UTF-16 length, with replacement */
    int replaced;
    size_t error_at;            /* strict mode; (size_t)-1 if well-formed */
} samples[] = {
    { "plain", 5, 0, SIZE_MAX },
    { "Gr\xC3\xBC\xC3\x9F" "e \xE2\x82\xAC", 7, 0, SIZE_MAX },
    { "\xF0\x9F\x98\x80!\xF4\x8F\xBF\xBF", 5, 0, SIZE_MAX },
    { "\xC0\xAF.", 3, 2, 0 },                                   /* overlong slash */
    { "a\xED\xA0\x80z", 5, 3, 1 },                              /* a surrogate */
    { "\xE2\x82", 1, 1, 0 },                                    /* truncated */
    { "x\xF0\x90\x80y\xF5\x80", 5, 3, 1 },
    { "a\xF1\x80\x80\xE1\x80\xC2" "b\x80" "c\x80\xBF" "d", 10, 6, 1 },
};

static const struct { const char *a, *b; int order; } pairs[] = {
    { "STRASSE", "strasse", 0 },
    { "\xC3\x89" "cole", "\xC3\xA9" "COLE", 0 },
    { "\xCE\xA3\xCE\x91\xCE\xA3", "\xCF\x83\xCE\xB1\xCF\x82", 0 },   /* sigma, final sigma */
    { "\xD0\x9C\xD0\x98\xD0\xA0", "\xD0\xBC\xD0\xB8\xD1\x80", 0 },
    { "\xC5\x81" "odz", "\xC5\x82" "ODZ", 0 },
    { "abc", "ABD", -1 },
    { "abcd", "ABC", 1 },
    { "z", "\xC3\xA4", -1 },
};

int main(void)
{
    uint16_t wide[64];
    uint8_t narrow[64], one[4];
    uint32_t h = 17;
    size_t i, k, used;
    codepoint c;

    /* every scalar value makes the round trip */
    for (c = 0; c <= CP_MAX; c += c < 0x3000 ? 1 : 13) {
        uint16_t w[2];
        size_t n = utf8_encode(c, one), m = utf16_encode(c, w);
        codepoint back = utf8_decode(one, n, &used);
        if (IS_SURROGATE(c)) {
            if (back != CP_INVALID)
                return 1;
            continue;
        }
        if (back != c || used != n || utf16_decode(w, m, &used) != c || used != m)
            return 2;
        h = h * 31 + (uint32_t)(n * 4 + m) + fold(c);
    }

    for (i = 0; i < sizeof samples / sizeof samples[0]; i++) {
        const uint8_t *s = (const uint8_t *)samples[i].text;
        size_t n = length(samples[i].text);
        utf_result r = utf8_to_utf16(s, n, wide, 64, UTF_REPLACE), q;

        if (!r.ok || r.read != n || r.written != samples[i].units || r.replaced != samples[i].replaced)
            return 10 + (int)i;
        q = utf8_to_utf16(s, n, wide + 32, 32, UTF_STRICT);
        if (q.ok != (samples[i].error_at == SIZE_MAX) || (!q.ok && q.read != samples[i].error_at))
            return 20 + (int)i;
        q = utf16_to_utf8(wide, r.written, narrow, sizeof narrow, UTF_STRICT);
        if (!q.ok)
            return 30 + (int)i;
        if (r.replaced == 0)
            for (k = 0; k < n; k++)
                if (narrow[k] != s[k])
                    return 40 + (int)i;
        for (k = 0; k < q.written; k++)
            h = h * 31 + narrow[k];
    }

    /* lone surrogates, and too small a buffer */
    wide[0] = 0xDC00; wide[1] = 0xD83D; wide[2] = 0xD83D; wide[3] = 0xDE00; wide[4] = 0xD800;
    utf_result r = utf16_to_utf8(wide, 5, narrow, 6, UTF_REPLACE);
    if (r.ok || r.written != 13 || r.replaced != 3)
        return 50;

    for (i = 0; i < sizeof pairs / sizeof pairs[0]; i++)
        if (compare_folded(pairs[i].a, pairs[i].b) != pairs[i].order
            || compare_folded(pairs[i].b, pairs[i].a) != -pairs[i].order)
            return 60 + (int)i;
    return 70 + (int)((h ^ h >> 16) % 180u);
}
