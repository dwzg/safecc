/* glob(7) matching: * ? [a-z] [!a-z] and \ for quoting */

struct test { const char *pat, *str; int want; };

static const char *set(const char *p, int c, int *hit);

static int
match(const char *p, const char *s)
{
	int hit;

	for (; *p; p++, s++) {
		switch (*p) {
		case '*':
			while (*p == '*')
				p++;
			do
				if (match(p, s))
					return 1;
			while (*s++);
			return 0;
		case '?':
			if (!*s)
				return 0;
			break;
		case '[':
			if (!*s)
				return 0;
			p = set(p + 1, *s, &hit);
			if (!hit)
				return 0;
			break;
		case '\\':
			if (p[1])
				p++;
			/* fall through */
		default:
			if (*p != *s)
				return 0;
		}
	}
	return !*s;
}

/* p is behind the '['; returns the position of the closing ']' */
static const char *
set(const char *p, int c, int *hit)
{
	int neg = 0;
	const char *start;

	if (*p == '!' || *p == '^')
		neg = 1, p++;
	*hit = 0;
	for (start = p; *p && (*p != ']' || p == start); p++) {
		if (p[1] == '-' && p[2] && p[2] != ']') {
			if (c >= p[0] && c <= p[2])
				*hit = 1;
			p += 2;
		} else if (*p == c)
			*hit = 1;
	}
	if (!*p) {		/* no closing bracket: matches nothing */
		*hit = 0;
		return p - 1;
	}
	*hit ^= neg;
	return p;
}

static const struct test tests[] = {
	{ "*.c",		"main.c",		1 },
	{ "*.c",		"main.cc",		0 },
	{ "*.[ch]",		"util.h",		1 },
	{ "?akefile",		"Makefile",		1 },
	{ "?akefile",		"akefile",		0 },
	{ "[!.]*",		".profile",		0 },
	{ "[a-m]*[0-9]",	"backup-2019",		1 },
	{ "[a-m]*[0-9]",	"zbackup-2019",		0 },
	{ "a*b*c*d",		"axxbyyczzcd",		1 },
	{ "a*b*c*d",		"axxbyyczzc",		0 },
	{ "[]x]y",		"]y",			1 },
	{ "\\*",		"*",			1 },
	{ "\\*",		"x",			0 },
	{ "**",			"",			1 },
	{ "[abc",		"a",			0 },
};

int
main(void)
{
	unsigned bits = 0, n = sizeof tests / sizeof *tests;
	unsigned i, bad = 0;

	for (i = 0; i < n; i++) {
		int m = match(tests[i].pat, tests[i].str);
		bits = bits << 1 | (unsigned)m;
		bad += m != tests[i].want;
	}
	return bad ? (int)bad : (int)(bits % 241 + n);
}
