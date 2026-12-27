/*
 * tinyfmt.c: the part of <stdio.h> and <stdlib.h> that fits into 2K of ROM
 *
 *   tiny_vsnprintf, tiny_snprintf    %d %i %u %x %X %o %c %s %%, flags
 *                                    "-+ #0", width, precision, '*', and the
 *                                    lengths hh h l ll z
 *   tiny_strtol, tiny_strtoul        full error handling
 *
 * Differences from the standard: no floating point, no %n, no wide strings,
 * and an unknown conversion is copied to the output.
 */
#include <limits.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>

/* ---- output -------------------------------------------------------------- */

struct sink {
    char  *buf;
    size_t cap;
    size_t len;         /* what would have been written */
};

static void emit(struct sink *s, char c)
{
    if (s->len + 1 < s->cap)
        s->buf[s->len] = c;
    s->len++;
}

static void pad(struct sink *s, char c, int n)
{
    while (n-- > 0)
        emit(s, c);
}

/* ---- conversions --------------------------------------------------------- */

#define F_LEFT   0x01u
#define F_PLUS   0x02u
#define F_SPACE  0x04u
#define F_ALT    0x08u
#define F_ZERO   0x10u
#define F_UPPER  0x20u

enum length { LEN_INT, LEN_CHAR, LEN_SHORT, LEN_LONG, LEN_LLONG, LEN_SIZE };

struct spec {
    unsigned    flags;
    int         width;
    int         prec;           /* -1 if absent */
    enum length length;
};

static void put_number(struct sink *s, const struct spec *sp,
                       unsigned long long v, unsigned base, const char *prefix)
{
    const char *digits = sp->flags & F_UPPER ? "0123456789ABCDEF"
                                             : "0123456789abcdef";
    char tmp[sizeof v * CHAR_BIT / 3 + 1];
    int n = 0, nprefix = 0, zeros, spaces;

    while (v != 0) {
        tmp[n++] = digits[v % base];
        v /= base;
    }
    while (prefix[nprefix] != '\0')
        nprefix++;

    if (sp->prec >= 0)
        zeros = sp->prec > n ? sp->prec - n : 0;
    else if ((sp->flags & (F_ZERO | F_LEFT)) == F_ZERO)
        zeros = sp->width > n + nprefix ? sp->width - n - nprefix : 0;
    else
        zeros = 0;
    if (sp->prec < 0 && n + zeros == 0)
        zeros = 1;
    if (base == 8 && (sp->flags & F_ALT) && zeros == 0)
        zeros = 1;

    spaces = sp->width - nprefix - zeros - n;
    if (!(sp->flags & F_LEFT))
        pad(s, ' ', spaces);
    while (*prefix != '\0')
        emit(s, *prefix++);
    pad(s, '0', zeros);
    while (n > 0)
        emit(s, tmp[--n]);
    if (sp->flags & F_LEFT)
        pad(s, ' ', spaces);
}

static void put_text(struct sink *s, const struct spec *sp, const char *t, int len)
{
    if (!(sp->flags & F_LEFT))
        pad(s, ' ', sp->width - len);
    for (int i = 0; i < len; i++)
        emit(s, t[i]);
    if (sp->flags & F_LEFT)
        pad(s, ' ', sp->width - len);
}

static int text_length(const char *t, int limit)
{
    int n = 0;

    while ((limit < 0 || n < limit) && t[n] != '\0')
        n++;
    return n;
}

static int parse_int(const char **f)
{
    int n = 0;

    while (**f >= '0' && **f <= '9')
        n = n * 10 + (*(*f)++ - '0');
    return n;
}

static int tiny_vsnprintf(char *buf, size_t cap, const char *fmt, va_list ap)
{
    struct sink out = { buf, cap, 0 };

    for (; *fmt != '\0'; fmt++) {
        struct spec sp = { 0, 0, -1, LEN_INT };
        const char *start = fmt;
        unsigned long long u;
        long long d;
        const char *str;
        char c;

        if (*fmt != '%') {
            emit(&out, *fmt);
            continue;
        }

        for (;;) {
            switch (*++fmt) {
            case '-': sp.flags |= F_LEFT;  continue;
            case '+': sp.flags |= F_PLUS;  continue;
            case ' ': sp.flags |= F_SPACE; continue;
            case '#': sp.flags |= F_ALT;   continue;
            case '0': sp.flags |= F_ZERO;  continue;
            }
            break;
        }
        if (*fmt == '*') {
            sp.width = va_arg(ap, int);
            if (sp.width < 0) {
                sp.flags |= F_LEFT;
                sp.width = -sp.width;
            }
            fmt++;
        } else {
            sp.width = parse_int(&fmt);
        }
        if (*fmt == '.') {
            fmt++;
            if (*fmt == '*') {
                sp.prec = va_arg(ap, int);
                fmt++;
            } else {
                sp.prec = parse_int(&fmt);
            }
        }
        switch (*fmt) {
        case 'h':
            sp.length = LEN_SHORT;
            if (*++fmt == 'h') {
                sp.length = LEN_CHAR;
                fmt++;
            }
            break;
        case 'l':
            sp.length = LEN_LONG;
            if (*++fmt == 'l') {
                sp.length = LEN_LLONG;
                fmt++;
            }
            break;
        case 'z':
            sp.length = LEN_SIZE;
            fmt++;
            break;
        }

        switch (*fmt) {
        case 'd':
        case 'i':
            switch (sp.length) {
            case LEN_CHAR:  d = (signed char)va_arg(ap, int); break;
            case LEN_SHORT: d = (short)va_arg(ap, int); break;
            case LEN_LONG:  d = va_arg(ap, long); break;
            case LEN_LLONG: d = va_arg(ap, long long); break;
            case LEN_SIZE:  d = va_arg(ap, ptrdiff_t); break;
            default:        d = va_arg(ap, int); break;
            }
            u = d < 0 ? 0ULL - (unsigned long long)d : (unsigned long long)d;
            put_number(&out, &sp, u, 10,
                       d < 0 ? "-" : sp.flags & F_PLUS ? "+" : sp.flags & F_SPACE ? " " : "");
            break;
        case 'X':
            sp.flags |= F_UPPER;
            /* fall through */
        case 'x':
        case 'u':
        case 'o':
            switch (sp.length) {
            case LEN_CHAR:  u = (unsigned char)va_arg(ap, unsigned); break;
            case LEN_SHORT: u = (unsigned short)va_arg(ap, unsigned); break;
            case LEN_LONG:  u = va_arg(ap, unsigned long); break;
            case LEN_LLONG: u = va_arg(ap, unsigned long long); break;
            case LEN_SIZE:  u = va_arg(ap, size_t); break;
            default:        u = va_arg(ap, unsigned); break;
            }
            if (*fmt == 'u')
                put_number(&out, &sp, u, 10, "");
            else if (*fmt == 'o')
                put_number(&out, &sp, u, 8, "");
            else
                put_number(&out, &sp, u, 16,
                           !(sp.flags & F_ALT) || u == 0 ? "" : *fmt == 'x' ? "0x" : "0X");
            break;
        case 'c':
            c = (char)va_arg(ap, int);
            put_text(&out, &sp, &c, 1);
            break;
        case 's':
            str = va_arg(ap, const char *);
            if (str == NULL)
                str = "(null)";
            put_text(&out, &sp, str, text_length(str, sp.prec));
            break;
        case '%':
            emit(&out, '%');
            break;
        default:                        /* unknown: copy it as it is */
            while (start < fmt)
                emit(&out, *start++);
            if (*fmt == '\0')
                goto done;
            emit(&out, *fmt);
            break;
        }
    }
done:
    if (cap > 0)
        buf[out.len < cap ? out.len : cap - 1] = '\0';
    return out.len > INT_MAX ? -1 : (int)out.len;
}

static int tiny_snprintf(char *buf, size_t cap, const char *fmt, ...)
{
    va_list ap;
    int n;

    va_start(ap, fmt);
    n = tiny_vsnprintf(buf, cap, fmt, ap);
    va_end(ap);
    return n;
}

/* ---- strtol and friends -------------------------------------------------- */

#define TINY_ERANGE 34

static int tiny_errno;

static int digit_value(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'z') return c - 'a' + 10;
    if (c >= 'A' && c <= 'Z') return c - 'A' + 10;
    return 99;
}

/* magnitude and sign; *overflow is set if more than limit */
static unsigned long parse_magnitude(const char *s, char **end, int base,
                                     int *negative, int *overflow)
{
    const char *p = s, *digits;
    unsigned long v = 0;

    *negative = *overflow = 0;
    while (*p == ' ' || (*p >= '\t' && *p <= '\r'))
        p++;
    if (*p == '-' || *p == '+')
        *negative = *p++ == '-';
    if ((base == 0 || base == 16) && p[0] == '0' && (p[1] == 'x' || p[1] == 'X') &&
        digit_value(p[2]) < 16) {
        p += 2;
        base = 16;
    }
    if (base == 0)
        base = *p == '0' ? 8 : 10;
    for (digits = p; digit_value(*p) < base; p++) {
        unsigned long d = (unsigned long)digit_value(*p);

        if (v > (ULONG_MAX - d) / (unsigned long)base)
            *overflow = 1;
        else
            v = v * (unsigned long)base + d;
    }
    if (end != NULL)
        *end = (char *)(p == digits ? s : p);
    return v;
}

static unsigned long tiny_strtoul(const char *s, char **end, int base)
{
    int neg, over;
    unsigned long v = parse_magnitude(s, end, base, &neg, &over);

    if (over) {
        tiny_errno = TINY_ERANGE;
        return ULONG_MAX;
    }
    return neg ? 0UL - v : v;
}

static long tiny_strtol(const char *s, char **end, int base)
{
    int neg, over;
    unsigned long v = parse_magnitude(s, end, base, &neg, &over);

    if (over || v > (unsigned long)LONG_MAX + (neg ? 1UL : 0UL)) {
        tiny_errno = TINY_ERANGE;
        return neg ? LONG_MIN : LONG_MAX;
    }
    if (neg)
        return v == 0 ? 0 : -(long)(v - 1) - 1;
    return (long)v;
}

/* ---- self test ----------------------------------------------------------- */

static int failures, passes;
static char line[80];

static void expect(int n, const char *want)
{
    int i = 0;

    while (want[i] != '\0' && line[i] == want[i])
        i++;
    if (want[i] == '\0' && line[i] == '\0' && n == i)
        passes++;
    else
        failures++;
}

#define T(want, ...) expect(tiny_snprintf(line, sizeof line, __VA_ARGS__), want)

static void check(int ok)
{
    if (ok) passes++; else failures++;
}

int main(void)
{
    char *end;
    const char *num = "  -0x1fz";

    T("hello", "hello");
    T("42 -42 +42", "%d %i %+d", 42, -42, 42);
    T("|   42|42   |00042|", "|%5d|%-5d|%05d|", 42, 42, 42);
    T("|  007|", "|%5.3d|", 7);
    T("||", "|%.0d|", 0);
    T("ff FF 0xff 0XFF 377 0377", "%x %X %#x %#X %o %#o", 255, 255, 255, 255, 255, 255);
    T("-2147483648", "%d", INT_MIN);
    T("18446744073709551615", "%llu", (unsigned long long)UINT64_MAX);
    T("-9223372036854775808", "%lld", (long long)INT64_MIN);
    T("-1 255 44", "%hhd %hhu %hd", 255, 255, 65536 + 44);
    T("[abc  ][  abc][ab]", "[%-5s][%*s][%.*s]", "abc", 5, "abc", 2, "abc");
    T("(null) 100% x", "%s %d%% %c", (const char *)NULL, 100, 'x');
    T("12 bytes, -7", "%zu bytes, %ld", (size_t)12, -7L);
    T("%q 5", "%q %d", 5);
    T("-0005", "%05d", -5);

    check(tiny_snprintf(line, 6, "%s", "truncated") == 9 && line[4] == 'c' && line[5] == '\0');
    check(tiny_snprintf(NULL, 0, "%d", 12345) == 5);

    check(tiny_strtol(num, &end, 0) == -31 && *end == 'z');
    check(tiny_strtol("0755", NULL, 0) == 493);
    check(tiny_strtol("zz", NULL, 36) == 35 * 37);
    check(tiny_strtol("none", &end, 10) == 0 && *end == 'n');
    check(tiny_errno == 0);
    check(tiny_strtol("-99999999999999999999999", NULL, 10) == LONG_MIN);
    check(tiny_errno == TINY_ERANGE);
    check(tiny_strtoul("-1", NULL, 10) == ULONG_MAX);

    return failures ? failures : passes * 5 + (int)tiny_strtol("0x1F", NULL, 16);
}
