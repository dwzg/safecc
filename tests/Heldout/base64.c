/*
 * Base64 (standard and URL alphabets) and hexadecimal codecs.  Decoding is
 * strict: wrong length, foreign characters, misplaced padding and non-zero
 * trailing bits are all errors.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum b64_flavor { B64_STD, B64_URL };

static const char alphabet[2][65] = {
    [B64_STD] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",
    [B64_URL] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_",
};

static size_t b64_encode(enum b64_flavor fl, const uint8_t *in, size_t n, char *out)
{
    const char *abc = alphabet[fl];
    char *o = out;

    for (; n >= 3; n -= 3, in += 3) {
        uint32_t v = (uint32_t)in[0] << 16 | (uint32_t)in[1] << 8 | in[2];
        *o++ = abc[v >> 18];
        *o++ = abc[v >> 12 & 63];
        *o++ = abc[v >> 6 & 63];
        *o++ = abc[v & 63];
    }
    if (n) {
        uint32_t v = (uint32_t)in[0] << 16 | (n == 2 ? (uint32_t)in[1] << 8 : 0);
        *o++ = abc[v >> 18];
        *o++ = abc[v >> 12 & 63];
        if (n == 2)
            *o++ = abc[v >> 6 & 63];
        if (fl == B64_STD) {
            if (n == 1)
                *o++ = '=';
            *o++ = '=';
        }
    }
    *o = '\0';
    return (size_t)(o - out);
}

static int sextet(enum b64_flavor fl, char c)
{
    if (c >= 'A' && c <= 'Z') return c - 'A';
    if (c >= 'a' && c <= 'z') return c - 'a' + 26;
    if (c >= '0' && c <= '9') return c - '0' + 52;
    if (c == alphabet[fl][62]) return 62;
    if (c == alphabet[fl][63]) return 63;
    return -1;
}

/* Returns the number of bytes written, or -1. */
static ptrdiff_t b64_decode(enum b64_flavor fl, const char *in, size_t n, uint8_t *out)
{
    uint8_t *o = out;
    uint32_t acc = 0;
    int nbits = 0;

    if (fl == B64_STD) {
        if (n % 4)
            return -1;
        if (n && in[n - 1] == '=')
            n--;
        if (n && n % 4 == 3 && in[n - 1] == '=')
            n--;
    }
    if (n % 4 == 1)
        return -1;
    while (n--) {
        int s = sextet(fl, *in++);
        if (s < 0)
            return -1;
        acc = acc << 6 | (uint32_t)s;
        nbits += 6;
        if (nbits >= 8) {
            nbits -= 8;
            *o++ = (uint8_t)(acc >> nbits);
            acc &= (1u << nbits) - 1;
        }
    }
    return acc ? -1 : o - out;
}

static void hex_encode(const uint8_t *in, size_t n, char *out)
{
    static const char hex[] = "0123456789abcdef";
    while (n--) {
        *out++ = hex[*in >> 4];
        *out++ = hex[*in++ & 15];
    }
    *out = '\0';
}

static size_t slen(const char *s)
{
    const char *p = s;
    while (*p) p++;
    return (size_t)(p - s);
}

static bool streq(const char *a, const char *b)
{
    while (*a && *a == *b) a++, b++;
    return *a == *b;
}

int main(void)
{
    static const struct { const char *plain, *std; } vec[] = {
        { "", "" }, { "f", "Zg==" }, { "fo", "Zm8=" }, { "foo", "Zm9v" },
        { "foob", "Zm9vYg==" }, { "fooba", "Zm9vYmE=" }, { "foobar", "Zm9vYmFy" },
    };
    static const char *const bad[] = {
        "Zg=", "Zg", "Zh==", "Zm9=", "Z===", "====", "Zg==Zg==", "Zm 9v", "Zm9-", "=Zm9",
    };
    uint8_t raw[100], back[100];
    char text[140], hex[24];

    for (size_t i = 0; i < sizeof vec / sizeof vec[0]; i++) {
        b64_encode(B64_STD, (const uint8_t *)vec[i].plain, slen(vec[i].plain), text);
        if (!streq(text, vec[i].std))
            return 1;
    }
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++)
        if (b64_decode(B64_STD, bad[i], slen(bad[i]), back) != -1)
            return 10 + (int)i;

    unsigned sum = 0;
    for (size_t n = 0; n <= sizeof raw; n++) {
        for (size_t i = 0; i < n; i++)
            raw[i] = (uint8_t)(i * i * 7 + n * 13 + 251);
        for (int fl = B64_STD; fl <= B64_URL; fl++) {
            size_t len = b64_encode((enum b64_flavor)fl, raw, n, text);
            if (b64_decode((enum b64_flavor)fl, text, len, back) != (ptrdiff_t)n)
                return 2;
            for (size_t i = 0; i < n; i++)
                if (back[i] != raw[i])
                    return 3;
            for (size_t i = 0; i < len; i++)
                sum = sum * 37 + (unsigned)text[i];
        }
    }

    ptrdiff_t n = b64_decode(B64_URL, "3q2-7wD_", 8, back);
    if (n != 6)
        return 4;
    hex_encode(back, (size_t)n, hex);
    if (!streq(hex, "deadbeef00ff"))
        return 5;
    return (int)(sum % 101) + 20;
}
