/*
 * Small backtracking regular expression matcher.
 * Supports: literals, '.', [a-z] and [^...], \d \w \s, ^ $, and the greedy
 * operators * + ? applied to a single item.  search() returns the leftmost
 * match and its length.
 */
#include <stdbool.h>
#include <stddef.h>

struct match {
    int start, len;
};

static bool in_range(int c, int lo, int hi)
{
    return lo <= c && c <= hi;
}

static bool match_escape(int e, int c)
{
    switch (e) {
    case 'd':
        return in_range(c, '0', '9');
    case 'w':
        return in_range(c, 'a', 'z') || in_range(c, 'A', 'Z') ||
               in_range(c, '0', '9') || c == '_';
    case 's':
        return c == ' ' || c == '\t' || c == '\n';
    default:
        return c == e;
    }
}

/* Length in the pattern of the item that starts at p. */
static size_t item_len(const char *p)
{
    if (*p == '\\' && p[1])
        return 2;
    if (*p == '[') {
        size_t n = 1;
        if (p[n] == '^')
            n++;
        if (p[n] == ']')        /* a leading ] is literal */
            n++;
        while (p[n] && p[n] != ']')
            n += (p[n] == '\\' && p[n + 1]) ? 2 : 1;
        return p[n] ? n + 1 : n;
    }
    return 1;
}

static bool match_class(const char *p, const char *end, int c)
{
    bool negate = false, hit = false;

    if (*p == '^') {
        negate = true;
        p++;
    }
    while (p < end) {
        if (*p == '\\' && p + 1 < end) {
            hit |= match_escape(p[1], c);
            p += 2;
        } else if (p + 2 < end && p[1] == '-') {
            hit |= in_range(c, p[0], p[2]);
            p += 3;
        } else {
            hit |= *p++ == c;
        }
    }
    return hit != negate;
}

static bool match_item(const char *p, size_t len, int c)
{
    if (c == '\0')
        return false;
    switch (*p) {
    case '.':  return c != '\n';
    case '[':  return match_class(p + 1, p + len - 1, c);
    case '\\': return match_escape(p[1], c);
    default:   return *p == c;
    }
}

/* Returns the end of the match, or NULL. */
static const char *match_here(const char *p, const char *s)
{
    while (*p) {
        if (*p == '$' && p[1] == '\0')
            return *s ? NULL : s;

        size_t len = item_len(p);
        const char *next = p + len;

        if (*next == '*' || *next == '+' || *next == '?') {
            size_t min = *next == '+' ? 1 : 0;
            size_t max = *next == '?' ? 1 : (size_t)-1;
            size_t n = 0;

            while (n < max && match_item(p, len, s[n]))
                n++;
            for (;; n--) {
                if (n < min)
                    return NULL;
                const char *e = match_here(next + 1, s + n);
                if (e)
                    return e;
                if (n == 0)
                    return NULL;
            }
        }
        if (!match_item(p, len, *s))
            return NULL;
        p = next;
        s++;
    }
    return s;
}

static bool search(const char *re, const char *text, struct match *m)
{
    bool anchored = *re == '^';
    const char *s = text;

    if (anchored)
        re++;
    do {
        const char *e = match_here(re, s);
        if (e) {
            m->start = (int)(s - text);
            m->len = (int)(e - s);
            return true;
        }
    } while (!anchored && *s++);
    return false;
}

static int count_all(const char *re, const char *text)
{
    struct match m;
    int n = 0;
    while (search(re, text, &m)) {
        n++;
        text += m.start + (m.len ? m.len : 1);
        if (m.len == 0 && text[-1] == '\0')
            break;
    }
    return n;
}

static const struct {
    const char *re, *text;
    int start, len;             /* start -1: no match */
} cases[] = {
    { "abc",               "xxabcxx",               2,  3 },
    { "^abc",              "xabc",                  -1, 0 },
    { "a*b",               "caaab",                 1,  4 },
    { "a+b",               "b ab",                  2,  2 },
    { "colou?r",           "my color",              3,  5 },
    { "[0-9]+\\.[0-9]*",   "pi is 3.14159!",        6,  7 },
    { "[^ ]+$",            "last word here",        10, 4 },
    { "\\w+@\\w+\\.com",   "mail joe_1@site.com",   5,  14 },
    { ".*x.*y",            "axbxcyd",               0,  6 },
    { "^\\s*#",            "  \t# comment",         0,  4 },
    { "[]x]+",             "ab]x]c",                2,  3 },
    { "a.c",               "a\nc abd",              -1, 0 },
    { "",                  "zzz",                   0,  0 },
    { "\\d\\d:\\d\\d$",    "at 12:34:56",           6,  5 },
    { "q*",                "",                      0,  0 },
};

int main(void)
{
    int sum = 0;

    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; i++) {
        struct match m = { -1, 0 };
        search(cases[i].re, cases[i].text, &m);
        if (m.start != cases[i].start || m.len != cases[i].len)
            return (int)i + 1;
        sum += (m.start + 2) * (m.len + 1);
    }

    const char *log = "err=3 warn=17 info=204 err=9";
    int numbers = count_all("[0-9]+", log);
    int errs = count_all("err=\\d", log);
    if (numbers != 4 || errs != 2)
        return 20;
    return (sum + 10 * numbers + errs) % 100 + 21;
}
