// UTF-8 decoding, encoding and validation.
//
// The decoder rejects overlong forms, surrogates, values above U+10FFFF and
// truncated sequences, and resynchronises by replacing with U+FFFD.

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define REPLACEMENT 0xFFFDu

typedef uint32_t rune;

// Decode one rune from [p, end). Returns bytes consumed (at least 1).
static size_t utf8_decode(const uint8_t *p, const uint8_t *end, rune *out)
{
    static const rune min_for_len[] = { 0, 0, 0x80, 0x800, 0x10000 };
    uint8_t b = *p;
    size_t len;
    rune r;

    *out = REPLACEMENT;
    if (b < 0x80) {
        *out = b;
        return 1;
    } else if ((b & 0xE0) == 0xC0) {
        len = 2, r = b & 0x1F;
    } else if ((b & 0xF0) == 0xE0) {
        len = 3, r = b & 0x0F;
    } else if ((b & 0xF8) == 0xF0) {
        len = 4, r = b & 0x07;
    } else {
        return 1;
    }

    for (size_t i = 1; i < len; i++) {
        if (p + i == end || (p[i] & 0xC0) != 0x80)
            return i;
        r = r << 6 | (p[i] & 0x3F);
    }
    if (r < min_for_len[len] || r > 0x10FFFF || (r >= 0xD800 && r <= 0xDFFF))
        return len;
    *out = r;
    return len;
}

static size_t utf8_encode(rune r, uint8_t out[static 4])
{
    if (r < 0x80) {
        out[0] = (uint8_t)r;
        return 1;
    }
    if (r < 0x800) {
        out[0] = (uint8_t)(0xC0 | r >> 6);
        out[1] = (uint8_t)(0x80 | (r & 0x3F));
        return 2;
    }
    if (r >= 0xD800 && r <= 0xDFFF)
        r = REPLACEMENT;
    if (r < 0x10000) {
        out[0] = (uint8_t)(0xE0 | r >> 12);
        out[1] = (uint8_t)(0x80 | (r >> 6 & 0x3F));
        out[2] = (uint8_t)(0x80 | (r & 0x3F));
        return 3;
    }
    out[0] = (uint8_t)(0xF0 | r >> 18);
    out[1] = (uint8_t)(0x80 | (r >> 12 & 0x3F));
    out[2] = (uint8_t)(0x80 | (r >> 6 & 0x3F));
    out[3] = (uint8_t)(0x80 | (r & 0x3F));
    return 4;
}

struct scan {
    size_t runes;
    size_t errors;
    rune   max;
    uint32_t hash;
};

static struct scan scan(const void *data, size_t n)
{
    const uint8_t *p = data, *end = p + n;
    struct scan s = { .hash = 5381 };

    while (p < end) {
        rune r;
        size_t used = utf8_decode(p, end, &r);
        // A genuine U+FFFD is three bytes that re-encode to themselves.
        if (r == REPLACEMENT && !(used == 3 && p[0] == 0xEF && p[1] == 0xBF && p[2] == 0xBD))
            s.errors++;
        if (r > s.max)
            s.max = r;
        s.hash = s.hash * 33 ^ r;
        s.runes++;
        p += used;
    }
    return s;
}

static bool roundtrip_all(void)
{
    uint8_t buf[4];
    for (rune r = 0; r <= 0x10FFFF; r += (r < 0x3000 ? 1 : 251)) {
        if (r >= 0xD800 && r <= 0xDFFF)
            continue;
        size_t n = utf8_encode(r, buf);
        rune back;
        if (utf8_decode(buf, buf + n, &back) != n || back != r)
            return false;
        // Every proper prefix must be rejected.
        for (size_t k = 1; k < n; k++)
            if (utf8_decode(buf, buf + k, &back) != k || back != REPLACEMENT)
                return false;
    }
    return true;
}

int main(void)
{
    static const char text[] = "na\xC3\xAFve caf\xC3\xA9 \xE2\x82\xAC" "5 \xF0\x9F\x98\x80";
    static const struct {
        const char *bytes;
        size_t n, runes, errors;
    } bad[] = {
        { "\xC0\xAF",             2, 1, 1 },    // overlong '/'
        { "\xE0\x80\xAF",         3, 1, 1 },
        { "\xED\xA0\x80",         3, 1, 1 },    // surrogate
        { "\xF4\x90\x80\x80",     4, 1, 1 },    // above the range
        { "\x80" "a\xBF",         3, 3, 2 },    // stray continuations
        { "\xE2\x82" "x",         3, 2, 1 },    // truncated then resync
        { "\xFF\xFE",             2, 2, 2 },
        { "\xEF\xBF\xBD",         3, 1, 0 },    // a real U+FFFD
    };

    if (!roundtrip_all())
        return 1;

    struct scan s = scan(text, sizeof text - 1);
    if (s.runes != 15 || s.errors != 0 || s.max != 0x1F600)
        return 2;

    uint32_t h = s.hash;
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++) {
        struct scan b = scan(bad[i].bytes, bad[i].n);
        if (b.runes != bad[i].runes || b.errors != bad[i].errors)
            return 3 + (int)i;
        h = h * 31 + b.hash;
    }
    return (int)(h % 110) + 15;
}
