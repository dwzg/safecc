/* Paragraph formatter: collapses white space, wraps at a given width and
 * optionally justifies every line but the last of a paragraph.  Blank lines
 * separate paragraphs. */

#include <stddef.h>

#define OUTMAX 1024
#define MAXWORDS 40

struct word { const char *s; int len; };

struct out {
    char buf[OUTMAX];
    int len;
    int overflow;
};

static void putch(struct out *o, char c)
{
    if (o->len < OUTMAX - 1) {
        o->buf[o->len++] = c;
        o->buf[o->len] = '\0';
    } else
        o->overflow = 1;
}

static void pad(struct out *o, int n) { while (n-- > 0) putch(o, ' '); }

static void putword(struct out *o, struct word w)
{
    while (w.len--) putch(o, *w.s++);
}

/* Emit n words; spread the slack over the gaps, wider gaps from alternating
 * ends so that rivers do not form. */
static void emit(struct out *o, const struct word *w, int n, int slack, int fromleft)
{
    int gaps = n - 1, i;

    for (i = 0; i < n; i++) {
        putword(o, w[i]);
        if (i < gaps) {
            int extra = slack / gaps;
            int odd = slack % gaps;
            if (fromleft ? i < odd : i >= gaps - odd)
                extra++;
            pad(o, 1 + extra);
        }
    }
    putch(o, '\n');
}

static int isblank_(char c) { return c == ' ' || c == '\t'; }

static void format(const char *p, int width, int justify, struct out *o)
{
    struct word line[MAXWORDS];
    int n = 0, used = 0, lineno = 0;

    o->len = o->overflow = 0;
    o->buf[0] = '\0';
    for (;;) {
        int newlines = 0;
        struct word w;

        while (isblank_(*p) || *p == '\n')
            newlines += *p++ == '\n';
        if (newlines > 1 || *p == '\0') {
            if (n)
                emit(o, line, n, 0, 0);
            n = used = 0;
            if (*p == '\0')
                return;
            if (o->len)
                putch(o, '\n');
        }

        w.s = p;
        while (*p && !isblank_(*p) && *p != '\n')
            p++;
        w.len = (int)(p - w.s);

        if (n && (used + 1 + w.len > width || n == MAXWORDS)) {
            emit(o, line, n, justify && n > 1 ? width - used : 0, lineno++ % 2);
            n = used = 0;
        }
        used += w.len + (n > 0);
        line[n++] = w;
    }
}

struct metrics { int lines, longest, blanks, full; };

static struct metrics measure(const char *s, int width)
{
    struct metrics m = {0};
    int col = 0;

    for (; *s; s++) {
        if (*s != '\n') { col++; continue; }
        m.lines++;
        if (col == 0) m.blanks++;
        if (col == width) m.full++;
        if (col > m.longest) m.longest = col;
        col = 0;
    }
    return m;
}

static int same(const char *a, const char *b)
{
    while (*a && *a == *b) a++, b++;
    return *a == *b;
}

/* Text equality ignoring all white space. */
static int same_ink(const char *a, const char *b)
{
    for (;; a++, b++) {
        while (isblank_(*a) || *a == '\n') a++;
        while (isblank_(*b) || *b == '\n') b++;
        if (*a != *b) return 0;
        if (!*a) return 1;
    }
}

static const char sample[] =
    "It was a   bright cold day in the harbour, and the gulls\n"
    "were arguing\tabout fish. Nobody on the pier paid them any\n"
    "attention.\n"
    "\n\n"
    "A small boat, painted the colour of old bricks, came round the\n"
    "breakwater with its engine coughing and its lamp still lit, although\n"
    "the sun had been up for hours.\n";

int main(void)
{
    static struct out a, b;
    unsigned h = 0;
    int width, i;

    format("a bb  ccc dddd", 8, 1, &a);
    if (!same(a.buf, "a bb ccc\ndddd\n"))
        return 1;
    format("aa b c dd eeeeeeeeeeeeeeeeee f", 10, 1, &a);
    if (!same(a.buf, "aa b c  dd\neeeeeeeeeeeeeeeeee\nf\n"))
        return 2;
    format(" \n\n ", 10, 1, &a);
    if (a.len != 0)
        return 3;

    for (width = 20; width <= 60; width += 8) {
        struct metrics ma, mb;

        format(sample, width, 0, &a);
        format(sample, width, 1, &b);
        ma = measure(a.buf, width);
        mb = measure(b.buf, width);
        if (a.overflow || b.overflow || !same_ink(a.buf, sample) || !same_ink(b.buf, sample))
            return 4;
        if (ma.longest > width || mb.longest != width || ma.lines != mb.lines)
            return 5;
        if (mb.blanks != 1 || mb.full < mb.lines - 3)
            return 6;
        for (i = 0; i < b.len; i++)
            h = h * 131 + (unsigned)b.buf[i];
    }
    return (int)(h % 119) + 7;
}
