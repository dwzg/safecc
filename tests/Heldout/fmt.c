/* A small snprintf: %d %i %u %x %X %o %c %s with flags - 0 + space and #,
 * field width and precision (also through '*'), and the length modifiers
 * hh, h, l, ll and z.  Returns the untruncated length. */
#include <limits.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct sink {
    char  *buf;
    size_t cap, len;
};

static void emit(struct sink *s, char c)
{
    if (s->len + 1 < s->cap)
        s->buf[s->len] = c;
    s->len++;
}

static void emit_n(struct sink *s, char c, int n)
{
    while (n-- > 0)
        emit(s, c);
}

struct spec {
    bool left, zero, plus, space, alt;
    int  width, prec;           /* prec < 0: not given */
};

static int length(const char *s)
{
    int n = 0;
    while (s[n])
        n++;
    return n;
}

static void put_field(struct sink *s, const struct spec *f,
                      const char *prefix, const char *body, int len, int zeros)
{
    int plen = length(prefix);
    int pad = f->width - plen - zeros - len;

    if (!f->left)
        emit_n(s, ' ', pad);
    for (int i = 0; i < plen; i++)
        emit(s, prefix[i]);
    emit_n(s, '0', zeros);
    while (len--)
        emit(s, *body++);
    if (f->left)
        emit_n(s, ' ', pad);
}

static void put_number(struct sink *s, const struct spec *f, uintmax_t v,
                       bool neg, unsigned base, bool upper)
{
    const char *digits = upper ? "0123456789ABCDEF" : "0123456789abcdef";
    char tmp[sizeof(uintmax_t) * CHAR_BIT / 3 + 1], *end = tmp + sizeof tmp, *p = end;
    const char *prefix = neg ? "-" : f->plus ? "+" : f->space ? " " : "";

    if (f->alt && base == 16 && v)
        prefix = upper ? "0X" : "0x";
    for (uintmax_t t = v; t; t /= base)
        *--p = digits[t % base];
    int len = (int)(end - p), min = f->prec < 0 ? 1 : f->prec;
    if (f->alt && base == 8 && min <= len)
        min = len + 1;
    if (f->prec < 0 && f->zero && !f->left) {
        int fill = f->width - length(prefix);
        min = fill > min ? fill : min;
    }
    put_field(s, f, prefix, p, len, min > len ? min - len : 0);
}

static int parse_int(const char **fmt, va_list *ap)
{
    int n = 0;
    if (**fmt == '*')
        return ++*fmt, va_arg(*ap, int);
    while (**fmt >= '0' && **fmt <= '9')
        n = n * 10 + (*(*fmt)++ - '0');
    return n;
}

static int my_vsnprintf(char *buf, size_t cap, const char *fmt, va_list args)
{
    struct sink s = { buf, cap, 0 };
    va_list ap;

    va_copy(ap, args);
    for (; *fmt; fmt++) {
        if (*fmt != '%') {
            emit(&s, *fmt);
            continue;
        }
        struct spec f = { .prec = -1 };
        for (fmt++; ; fmt++) {
            if (*fmt == '-')      f.left = true;
            else if (*fmt == '0') f.zero = true;
            else if (*fmt == '+') f.plus = true;
            else if (*fmt == ' ') f.space = true;
            else if (*fmt == '#') f.alt = true;
            else break;
        }
        f.width = parse_int(&fmt, &ap);
        if (f.width < 0) {
            f.left = true;
            f.width = -f.width;
        }
        if (*fmt == '.')
            fmt++, f.prec = parse_int(&fmt, &ap);
        int size = 0;           /* -2 hh, -1 h, 1 l, 2 ll, 3 z */
        for (; *fmt == 'h' || *fmt == 'l' || *fmt == 'z'; fmt++)
            size = *fmt == 'z' ? 3 : *fmt == 'l' ? size + 1 : size - 1;
        switch (*fmt) {
        case 'd': case 'i': {
            intmax_t v = size == 2 ? va_arg(ap, long long) : size == 1 ? va_arg(ap, long)
                       : size == 3 ? va_arg(ap, ptrdiff_t) : va_arg(ap, int);
            if (size == -1) v = (short)v;
            if (size == -2) v = (signed char)v;
            put_number(&s, &f, v < 0 ? 0 - (uintmax_t)v : (uintmax_t)v, v < 0, 10, false);
            break;
        }
        case 'u': case 'x': case 'X': case 'o': {
            uintmax_t v = size == 2 ? va_arg(ap, unsigned long long) : size == 3 ? va_arg(ap, size_t)
                        : size == 1 ? va_arg(ap, unsigned long) : va_arg(ap, unsigned);
            if (size == -1) v = (unsigned short)v;
            if (size == -2) v = (unsigned char)v;
            f.plus = f.space = false;
            put_number(&s, &f, v, false, *fmt == 'u' ? 10 : *fmt == 'o' ? 8 : 16, *fmt == 'X');
            break;
        }
        case 'c': put_field(&s, &f, "", &(char){ (char)va_arg(ap, int) }, 1, 0); break;
        case 's': {
            const char *arg = va_arg(ap, char *), *str = arg ? arg : "(null)";
            int n = 0;
            while ((f.prec < 0 || n < f.prec) && str[n])
                n++;
            put_field(&s, &f, "", str, n, 0);
            break;
        }
        default:  emit(&s, *fmt);       /* includes %% */
        }
    }
    va_end(ap);
    if (cap)
        buf[s.len < cap ? s.len : cap - 1] = '\0';
    return (int)s.len;
}

static unsigned failures, checks, digest;

static void check(const char *want, const char *fmt, ...)
{
    char buf[48];
    int i = 0;
    va_list ap;

    va_start(ap, fmt);
    int n = my_vsnprintf(buf, sizeof buf, fmt, ap);
    va_end(ap);
    while (want[i] && buf[i] == want[i])
        digest = digest * 31 + (unsigned)buf[i++];
    checks++;
    failures += buf[i] != want[i] || n != i;
}

static int truncated(char *buf, size_t cap, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int n = my_vsnprintf(buf, cap, fmt, ap);
    va_end(ap);
    return n;
}

int main(void)
{
    char small[6];

    check("[   42|42   |00042|+42| 42]", "[%5d|%-5d|%05d|%+d|% d]", 42, 42, 42, 42, 42);
    check("-2147483648 4294967295", "%d %u", INT_MIN, UINT_MAX);
    check("0xff FF 0377 0 0", "%#x %X %#o %#x %#o", 255u, 255u, 255u, 0u, 0u);
    check("  -007|-07  |", "%6.3d|%-5.2d|", -7, -7);
    check("[  abc][ab ][(null)]", "[%*s][%-*.*s][%s]", 5, "abc", 3, 2, "abc", (char *)NULL);
    check("-9223372036854775807 5 7", "%lld %ld %zu", -9223372036854775807LL, 5L, (size_t)7);
    check("44 -128 100%", "%hhu %hhd %d%%", 300, -128, 100);
    check("a,   b,c  ;", "%c,%4c,%-3c;", 'a', 'b', 'c');
    if (failures)
        return (int)failures;

    if (truncated(small, sizeof small, "%s-%d", "hello", 1234) != 10
        || small[4] != 'o' || small[5] != '\0' || truncated(NULL, 0, "%08x", 1u) != 8)
        return 20;
    return (int)(digest % 90 + 21 + checks);
}
