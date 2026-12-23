/*
 * Small printf for targets without a C library.  Output goes through a sink
 * callback.  Supported: %% c s d i u x X o b p f, flags "-+ 0#", width and
 * precision (also as *), length modifiers hh h l ll z t j.
 */
#include <limits.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef void (*sink_fn)(void *cookie, const char *s, size_t n);

struct out {
	sink_fn sink;
	void *cookie;
	int total;
};

enum {
	F_LEFT  = 1 << 0,
	F_PLUS  = 1 << 1,
	F_SPACE = 1 << 2,
	F_ZERO  = 1 << 3,
	F_ALT   = 1 << 4,
	F_UPPER = 1 << 5,
	F_NEG   = 1 << 6,
};

enum len { L_INT, L_CHAR, L_SHORT, L_LONG, L_LLONG, L_SIZE, L_PTRDIFF, L_MAX };

struct spec {
	unsigned flags;
	int width;
	int prec;		/* -1 if absent */
	enum len len;
};

static void put(struct out *o, const char *s, size_t n)
{
	if (n > 0)
		o->sink(o->cookie, s, n);
	o->total += (int)n;
}

static void pad(struct out *o, char c, int n)
{
	static const char spaces[] = "                ";
	static const char zeros[] = "0000000000000000";
	const char *src = c == '0' ? zeros : spaces;

	for (; n > 16; n -= 16)
		put(o, src, 16);
	if (n > 0)
		put(o, src, (size_t)n);
}

static size_t bounded_len(const char *s, int max)
{
	size_t n = 0;

	while ((max < 0 || n < (size_t)max) && s[n] != '\0')
		n++;
	return n;
}

/* [spaces] prefix [zeros] body [spaces] */
static void put_field(struct out *o, const struct spec *sp, const char *prefix,
		      int zeros, const char *body, size_t len)
{
	size_t plen = bounded_len(prefix, -1);
	int fill = sp->width - (int)plen - zeros - (int)len;

	if ((sp->flags & (F_LEFT | F_ZERO)) == F_ZERO && fill > 0) {
		zeros += fill;
		fill = 0;
	}
	if (!(sp->flags & F_LEFT))
		pad(o, ' ', fill);
	put(o, prefix, plen);
	pad(o, '0', zeros);
	put(o, body, len);
	if (sp->flags & F_LEFT)
		pad(o, ' ', fill);
}

static const char *sign_prefix(unsigned flags)
{
	return flags & F_NEG ? "-" : flags & F_PLUS ? "+" : flags & F_SPACE ? " " : "";
}

static void put_unsigned(struct out *o, struct spec *sp, uintmax_t v, unsigned base,
			 const char *prefix)
{
	const char *digits = sp->flags & F_UPPER ? "0123456789ABCDEF" : "0123456789abcdef";
	char buf[sizeof v * CHAR_BIT];
	char *p = buf + sizeof buf;
	int len, zeros = 0;

	if (v == 0 && !(sp->flags & F_ALT && base == 8))
		prefix = base == 10 ? prefix : "";
	while (v != 0) {
		*--p = digits[v % base];
		v /= base;
	}
	len = (int)(buf + sizeof buf - p);
	if (sp->prec >= 0)
		sp->flags &= ~(unsigned)F_ZERO;		/* as in C */
	if (len < (sp->prec < 0 ? 1 : sp->prec))
		zeros = (sp->prec < 0 ? 1 : sp->prec) - len;
	if (base == 8 && sp->flags & F_ALT && zeros == 0)
		zeros = 1;
	put_field(o, sp, prefix, zeros, p, (size_t)len);
}

/* Fixed notation only, for |v| < 2^63; ties are rounded away from zero. */
static void put_fixed(struct out *o, struct spec *sp, double v)
{
	char buf[48];
	char *p = buf + sizeof buf;
	int prec = sp->prec < 0 ? 6 : sp->prec > 9 ? 9 : sp->prec, i;
	uint64_t ip, frac, scale = 1;
	if (v != v) {
		sp->flags &= ~(unsigned)F_ZERO;
		put_field(o, sp, "", 0, "nan", 3);
		return;
	}
	if (v < 0) {
		v = -v;
		sp->flags |= F_NEG;
	}
	if (v >= 9223372036854775808.0) {
		sp->flags &= ~(unsigned)F_ZERO;
		put_field(o, sp, sign_prefix(sp->flags), 0, "inf", 3);
		return;
	}
	for (i = 0; i < prec; i++)
		scale *= 10;
	ip = (uint64_t)v;
	frac = (uint64_t)((v - (double)ip) * (double)scale + 0.5);
	if (frac >= scale) {
		frac -= scale;
		ip++;
	}
	for (i = 0; i < prec; i++) {
		*--p = (char)('0' + (int)(frac % 10));
		frac /= 10;
	}
	if (prec > 0 || sp->flags & F_ALT)
		*--p = '.';
	do {
		*--p = (char)('0' + (int)(ip % 10));
		ip /= 10;
	} while (ip != 0);
	put_field(o, sp, sign_prefix(sp->flags), 0, p, (size_t)(buf + sizeof buf - p));
}

static int parse_number(const char **fmt)
{
	int n = 0;

	while (**fmt >= '0' && **fmt <= '9')
		n = n * 10 + (*(*fmt)++ - '0');
	return n;
}

static enum len parse_length(const char **fmt)
{
	switch (**fmt) {
	case 'h':
		if (*++*fmt != 'h')
			return L_SHORT;
		++*fmt;
		return L_CHAR;
	case 'l':
		if (*++*fmt != 'l')
			return L_LONG;
		++*fmt;
		return L_LLONG;
	case 'z': ++*fmt; return L_SIZE;
	case 't': ++*fmt; return L_PTRDIFF;
	case 'j': ++*fmt; return L_MAX;
	default:  return L_INT;
	}
}

static int xvprintf(sink_fn sink, void *cookie, const char *fmt, va_list ap)
{
	struct out o = { sink, cookie, 0 };

	for (;;) {
		struct spec sp = { 0, 0, -1, L_INT };
		const char *start = fmt;
		uintmax_t u = 0;
		intmax_t d;
		char c;

		while (*fmt != '\0' && *fmt != '%')
			fmt++;
		put(&o, start, (size_t)(fmt - start));
		if (*fmt == '\0')
			return o.total;
		start = fmt++;
		for (;; fmt++) {
			static const char flag_chars[] = "-+ 0#";
			int i = 0;

			while (flag_chars[i] != '\0' && flag_chars[i] != *fmt)
				i++;
			if (flag_chars[i] == '\0')
				break;
			sp.flags |= 1u << i;
		}
		if (*fmt == '*') {
			fmt++;
			sp.width = va_arg(ap, int);
			if (sp.width < 0) {
				sp.width = -sp.width;
				sp.flags |= F_LEFT;
			}
		} else {
			sp.width = parse_number(&fmt);
		}
		if (*fmt == '.') {
			if (*++fmt == '*') {
				fmt++;
				sp.prec = va_arg(ap, int);
			} else {
				sp.prec = parse_number(&fmt);
			}
		}
		sp.len = parse_length(&fmt);
		c = *fmt++;
		switch (c) {
		case 'd':
		case 'i':
			switch (sp.len) {
			case L_CHAR:    d = (signed char)va_arg(ap, int); break;
			case L_SHORT:   d = (short)va_arg(ap, int); break;
			case L_LONG:    d = va_arg(ap, long); break;
			case L_LLONG:   d = va_arg(ap, long long); break;
			case L_SIZE:
			case L_PTRDIFF: d = va_arg(ap, ptrdiff_t); break;
			case L_MAX:     d = va_arg(ap, intmax_t); break;
			default:        d = va_arg(ap, int); break;
			}
			if (d < 0)
				sp.flags |= F_NEG;
			put_unsigned(&o, &sp, d < 0 ? 0 - (uintmax_t)d : (uintmax_t)d, 10,
				     sign_prefix(sp.flags));
			break;
		case 'X':
			sp.flags |= F_UPPER;
			/* fall through */
		case 'u': case 'x': case 'o': case 'b':
			switch (sp.len) {
			case L_CHAR:    u = (unsigned char)va_arg(ap, unsigned); break;
			case L_SHORT:   u = (unsigned short)va_arg(ap, unsigned); break;
			case L_LONG:    u = va_arg(ap, unsigned long); break;
			case L_LLONG:   u = va_arg(ap, unsigned long long); break;
			case L_SIZE:
			case L_PTRDIFF: u = va_arg(ap, size_t); break;
			case L_MAX:     u = va_arg(ap, uintmax_t); break;
			default:        u = va_arg(ap, unsigned); break;
			}
			if (c == 'u' || c == 'o')
				put_unsigned(&o, &sp, u, c == 'u' ? 10 : 8, "");
			else
				put_unsigned(&o, &sp, u, c == 'b' ? 2 : 16, !(sp.flags & F_ALT) ? ""
					     : c == 'b' ? "0b" : c == 'x' ? "0x" : "0X");
			break;
		case 'p':
			u = (uintptr_t)va_arg(ap, void *);
			sp.prec = 8;
			put_unsigned(&o, &sp, u, 16, "");
			break;
		case 'f':
			put_fixed(&o, &sp, va_arg(ap, double));
			break;
		case 'c':
			c = (char)va_arg(ap, int);
			sp.flags &= ~(unsigned)F_ZERO;
			put_field(&o, &sp, "", 0, &c, 1);
			break;
		case 's': {
			const char *s = va_arg(ap, const char *);

			if (s == NULL)
				s = "(null)";
			sp.flags &= ~(unsigned)F_ZERO;
			put_field(&o, &sp, "", 0, s, bounded_len(s, sp.prec));
			break;
		}
		case '%':
			put(&o, "%", 1);
			break;
		case '\0':
			return o.total;
		default:			/* echo what is not understood */
			put(&o, start, (size_t)(fmt - start));
			break;
		}
	}
}

/* ---- sinks ---- */

struct membuf { char *p; size_t cap, len; };

static void mem_sink(void *cookie, const char *s, size_t n)
{
	struct membuf *m = cookie;

	while (n-- > 0) {
		if (m->len + 1 < m->cap)
			m->p[m->len] = *s;
		m->len++;
		s++;
	}
}

static int fmt_buf(char *buf, size_t cap, const char *fmt, ...)
{
	struct membuf m = { buf, cap, 0 };
	va_list ap;
	int n;

	va_start(ap, fmt);
	n = xvprintf(mem_sink, &m, fmt, ap);
	va_end(ap);
	if (cap > 0)
		buf[m.len < cap ? m.len : cap - 1] = '\0';
	return n;
}

static uint32_t console_hash = 5381;
static void console_sink(void *cookie, const char *s, size_t n)
{
	(void)cookie;
	while (n-- > 0)
		console_hash = console_hash * 33 ^ (unsigned char)*s++;
}

static int kprintf(const char *fmt, ...)
{
	va_list ap;
	int n;

	va_start(ap, fmt);
	n = xvprintf(console_sink, NULL, fmt, ap);
	va_end(ap);
	return n;
}

static int failures, checks;
static char line[96];

static void expect(int n, const char *want)
{
	size_t i = 0;

	checks++;
	while (line[i] != '\0' && line[i] == want[i])
		i++;
	if (line[i] != want[i] || (size_t)n != bounded_len(want, -1))
		failures++;
	kprintf("%s: %3d [%s]\n", failures ? "FAIL" : "ok", checks, line);
}

#define T(want, ...) expect(fmt_buf(line, sizeof line, __VA_ARGS__), want)

int main(void)
{
	char tiny[8];
	int n, total;

	T("hello, world", "%s, %s", "hello", "world");
	T("[   42][42   ][00042][  +42]", "[%5d][%-5d][%05d][%+5d]", 42, 42, 42, 42);
	T("-2147483648 4294967295", "%d %u", INT32_MIN, UINT32_MAX);
	T("-9223372036854775808", "%lld", (long long)INT64_MIN);
	T("ffffffffffffffff 0XBEEF", "%llx %#06X", 0xFFFFFFFFFFFFFFFFULL, 0xBEEFu);
	T("-1 255 -2 65534", "%hhd %hhu %hd %hu", -1, 255u, -2, 65534u);
	T("017 0b101 0 0", "%#o %#b %#x %#o", 15u, 5u, 0u, 0u);
	T("[00123][     00123][]", "[%.5d][%10.5d][%.0d]", 123, 123, 0);
	T("[abc  ][  abc][ab]", "[%-*s][%*s][%.*s]", 5, "abc", 5, "abc", 2, "abc");
	T("x%y (null)", "%c%%%c %s", 'x', 'y', (const char *)NULL);
	T("3.141593 2.72 -0.5 1000000", "%f %.2f %.1f %.0f", 3.14159265358979, 2.718281828, -0.5, 999999.75);
	T("[  1.50][-01.50][+1.50 ]", "[%6.2f][%06.2f][%-+6.2f]", 1.5, -1.5, 1.5);
	T("12 34 56", "%zu %td %jd", (size_t)12, (ptrdiff_t)34, (intmax_t)56);
	T("%q 7", "%q %d", 7);
	T("123456789", "%ld", 123456789L);

	n = fmt_buf(tiny, sizeof tiny, "%d-%d", 12345, 67890);
	if (n != 11 || tiny[6] != '6' || tiny[7] != '\0')
		failures++;
	total = kprintf("%-20s|%20s|%08.3f|%p\n", "left", "right", 98.7654, (void *)0);
	if (failures != 0)
		return 200 + failures;
	return 1 + (int)((console_hash + (uint32_t)total) % 199u);
}
