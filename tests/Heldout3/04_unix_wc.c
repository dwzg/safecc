/*
 * wcfold - count lines, words and bytes, or fold long lines
 *
 * usage: wcfold [-clw] [-f width] file ...
 *
 * There is no file system here, so files live in a table and output
 * goes to a buffer.
 */
#include <stddef.h>

struct file {
	const char	*name;
	const char	*data;
};

struct counts {
	unsigned long	lines, words, bytes;
};

static const struct file files[] = {
	{ "motd",	"Welcome to the machine.\nBe excellent to each other.\n" },
	{ "passwd",	"root:x:0:0:root:/root:/bin/sh\ndaemon:x:1:1::/:/bin/false\n" },
	{ "poem",	"The fog comes\non little cat feet.\n\nIt sits looking\n"
			"over harbor and city\non silent haunches\nand then moves on." },
	{ "empty",	"" },
	{ NULL,		NULL }
};

static char	outbuf[2048];
static size_t	outlen;
static int	cflag, lflag, wflag;
static int	fold;
static int	errors;
static const char *progname;

static int
streq(const char *a, const char *b)
{
	while (*a && *a == *b)
		a++, b++;
	return *a == *b;
}

static void
out(int c)
{
	if (outlen < sizeof outbuf)
		outbuf[outlen++] = (char)c;
}

static void
outs(const char *s)
{
	while (*s)
		out(*s++);
}

static void
outnum(unsigned long n, int width)
{
	char tmp[24], *p = tmp + sizeof tmp;

	*--p = '\0';
	do
		*--p = (char)('0' + n % 10);
	while ((n /= 10) != 0);
	for (width -= (int)(tmp + sizeof tmp - 1 - p); width > 0; width--)
		out(' ');
	outs(p);
}

static void
print_counts(const struct counts *c, const char *name)
{
	if (lflag)
		outnum(c->lines, 8);
	if (wflag)
		outnum(c->words, 8);
	if (cflag)
		outnum(c->bytes, 8);
	out(' ');
	outs(name);
	out('\n');
}

static void
count_file(const struct file *f, struct counts *total)
{
	struct counts c = { 0, 0, 0 };
	const char *p;
	int gotsp = 1;

	for (p = f->data; *p != '\0'; p++) {
		c.bytes++;
		switch (*p) {
		case '\n':
			c.lines++;
			/* FALLTHROUGH */
		case ' ':
		case '\t':
			gotsp = 1;
			break;
		default:
			if (gotsp) {
				gotsp = 0;
				c.words++;
			}
		}
	}
	print_counts(&c, f->name);
	total->lines += c.lines;
	total->words += c.words;
	total->bytes += c.bytes;
}

static void
fold_file(const struct file *f)
{
	int col = 0;
	const char *p;

	for (p = f->data; *p; p++) {
		if (*p == '\n')
			col = 0;
		else if (col++ == fold) {
			out('\n');
			col = 1;
		}
		out(*p);
	}
}

static const struct file *
lookup(const char *name)
{
	const struct file *f;

	for (f = files; f->name != NULL; f++)
		if (streq(f->name, name))
			return f;
	return NULL;
}

static int
usage(void)
{
	outs("usage: ");
	outs(progname);
	outs(" [-clw] [-f width] file ...\n");
	return 2;
}

static int
wcfold_main(int argc, char *argv[])
{
	struct counts total = { 0, 0, 0 };
	const struct file *f;
	int nfiles;

	progname = argv[0];
	cflag = lflag = wflag = fold = 0;
	for (argc--, argv++; argc > 0 && argv[0][0] == '-'; argc--, argv++) {
		const char *s = argv[0] + 1;

		if (streq(s, "-")) {
			argc--, argv++;
			break;
		}
		for (; *s; s++)
			switch (*s) {
			case 'c':	cflag = 1;	break;
			case 'l':	lflag = 1;	break;
			case 'w':	wflag = 1;	break;
			case 'f':
				if (argc < 2)
					return usage();
				argc--, argv++;
				for (const char *d = argv[0]; *d; d++) {
					if (*d < '0' || *d > '9')
						return usage();
					fold = fold * 10 + (*d - '0');
				}
				goto nextarg;
			default:
				return usage();
			}
nextarg:	;
	}
	if (!cflag && !lflag && !wflag)
		cflag = lflag = wflag = 1;

	for (nfiles = argc; argc > 0; argc--, argv++) {
		if ((f = lookup(*argv)) == NULL) {
			outs(progname);
			outs(": ");
			outs(*argv);
			outs(": No such file\n");
			errors++;
			continue;
		}
		if (fold)
			fold_file(f);
		else
			count_file(f, &total);
	}
	if (nfiles > 1 && !fold)
		print_counts(&total, "total");
	return errors != 0;
}

int
main(void)
{
	static char a0[] = "wcfold", lw[] = "-lw", df[] = "-f", ten[] = "10",
	    bad[] = "-x", motd[] = "motd", passwd[] = "passwd", poem[] = "poem",
	    empty[] = "empty", nope[] = "nope";
	char *run1[] = { a0, motd, passwd, poem, empty, NULL };
	char *run2[] = { a0, lw, poem, nope, NULL };
	char *run3[] = { a0, df, ten, poem, NULL };
	char *run4[] = { a0, bad, NULL };
	unsigned int sum = 0;
	int st;
	size_t i;

	st = wcfold_main(5, run1);
	st = st * 3 + wcfold_main(4, run2);
	errors = 0;
	st = st * 3 + wcfold_main(4, run3);
	st = st * 3 + wcfold_main(2, run4);

	/* as in sum(1) */
	for (i = 0; i < outlen; i++) {
		sum = (sum >> 1) + ((sum & 1) << 15);
		sum = (sum + (unsigned char)outbuf[i]) & 0xffff;
	}
	return (int)((sum ^ (sum >> 8) ^ (unsigned)st) & 0xff);
}
