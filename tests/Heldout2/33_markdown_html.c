/* md2html - converts a useful subset of Markdown.
 *
 * Blocks: ATX headings, paragraphs, bullet and numbered lists (one level),
 * block quotes, fenced code, thematic breaks.
 * Inline: *em*, **strong**, `code`, [text](url), backslash escapes.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef struct {
    char  *buf;
    size_t cap;
    size_t len;         /* may exceed cap: the size that would be needed */
} Writer;

typedef struct {
    const char *p;
    size_t n;
} Span;

typedef enum {
    LINE_BLANK, LINE_TEXT, LINE_HEADING, LINE_BULLET, LINE_NUMBER, LINE_QUOTE, LINE_FENCE, LINE_RULE
} LineKind;

typedef struct {
    LineKind kind;
    int      level;     /* of a heading */
    Span     body;
} Line;

static void w_char(Writer *w, char c)
{
    if (w->len + 1 < w->cap)
        w->buf[w->len] = c;
    w->len++;
}

static void w_str(Writer *w, const char *s)
{
    while (*s)
        w_char(w, *s++);
}

static void w_escaped(Writer *w, const char *p, size_t n)
{
    for (; n > 0; n--, p++) {
        switch (*p) {
        case '<': w_str(w, "&lt;"); break;
        case '>': w_str(w, "&gt;"); break;
        case '&': w_str(w, "&amp;"); break;
        case '"': w_str(w, "&quot;"); break;
        default:  w_char(w, *p); break;
        }
    }
}

static bool is_space(char c) { return c == ' ' || c == '\t'; }
static bool is_punct(char c)
{
    static const char set[] = "\\`*_{}[]()#+-.!<>";
    for (const char *s = set; *s; s++)
        if (*s == c)
            return true;
    return false;
}

static Span trim(Span s)
{
    while (s.n > 0 && is_space(s.p[0])) {
        s.p++;
        s.n--;
    }
    while (s.n > 0 && (is_space(s.p[s.n - 1]) || s.p[s.n - 1] == '\r'))
        s.n--;
    return s;
}

/* Index of `what` in s at or after `from`, skipping escapes; s.n if absent. */
static size_t find(Span s, size_t from, const char *what)
{
    size_t w = 0;
    while (what[w])
        w++;
    for (size_t i = from; i + w <= s.n; i++) {
        size_t k = 0;
        if (s.p[i] == '\\' && what[0] != '`') {
            i++;
            continue;
        }
        while (k < w && s.p[i + k] == what[k])
            k++;
        if (k == w)
            return i;
    }
    return s.n;
}

/* ---- inline level --------------------------------------------------------- */

static void inline_spans(Writer *w, Span s, int depth);

static void wrap(Writer *w, const char *tag, Span inner, int depth)
{
    w_char(w, '<');
    w_str(w, tag);
    w_char(w, '>');
    inline_spans(w, inner, depth + 1);
    w_str(w, "</");
    w_str(w, tag);
    w_char(w, '>');
}

static void inline_spans(Writer *w, Span s, int depth)
{
    size_t i = 0;

    while (i < s.n) {
        char c = s.p[i];
        size_t end;

        if (c == '\\' && i + 1 < s.n && is_punct(s.p[i + 1])) {
            w_escaped(w, &s.p[i + 1], 1);
            i += 2;
            continue;
        }
        if (c == '`' && (end = find(s, i + 1, "`")) < s.n) {
            w_str(w, "<code>");
            w_escaped(w, s.p + i + 1, end - i - 1);
            w_str(w, "</code>");
            i = end + 1;
            continue;
        }
        if (c == '*' && depth < 6) {
            bool strong = i + 1 < s.n && s.p[i + 1] == '*';
            size_t open = strong ? 2 : 1;
            end = find(s, i + open, strong ? "**" : "*");
            if (end < s.n && end > i + open && !is_space(s.p[i + open])) {
                wrap(w, strong ? "strong" : "em", (Span){ s.p + i + open, end - i - open }, depth);
                i = end + open;
                continue;
            }
        }
        if (c == '[' && depth < 6) {
            size_t close = find(s, i + 1, "](");
            size_t paren = close < s.n ? find(s, close + 2, ")") : s.n;
            if (paren < s.n) {
                w_str(w, "<a href=\"");
                w_escaped(w, s.p + close + 2, paren - close - 2);
                w_str(w, "\">");
                inline_spans(w, (Span){ s.p + i + 1, close - i - 1 }, depth + 1);
                w_str(w, "</a>");
                i = paren + 1;
                continue;
            }
        }
        w_escaped(w, &s.p[i], 1);
        i++;
    }
}

/* ---- block level ----------------------------------------------------------- */

static bool is_rule(Span s)
{
    size_t marks = 0;
    if (s.n == 0 || (s.p[0] != '-' && s.p[0] != '*' && s.p[0] != '_'))
        return false;
    for (size_t i = 0; i < s.n; i++) {
        if (s.p[i] == s.p[0])
            marks++;
        else if (!is_space(s.p[i]))
            return false;
    }
    return marks >= 3;
}

static Line classify(Span raw)
{
    Line l = { LINE_TEXT, 0, trim(raw) };
    Span s = l.body;
    size_t k = 0;

    if (s.n == 0) {
        l.kind = LINE_BLANK;
    } else if (is_rule(s)) {
        l.kind = LINE_RULE;
    } else if (s.n >= 3 && s.p[0] == '`' && s.p[1] == '`' && s.p[2] == '`') {
        l.kind = LINE_FENCE;
        l.body = trim((Span){ s.p + 3, s.n - 3 });
    } else if (s.p[0] == '#') {
        while (k < s.n && s.p[k] == '#')
            k++;
        if (k <= 6 && k < s.n && is_space(s.p[k])) {
            l.kind = LINE_HEADING;
            l.level = (int)k;
        }
    } else if (s.p[0] == '>') {
        l.kind = LINE_QUOTE;
        k = 1;
    } else if (s.n > 1 && (s.p[0] == '-' || s.p[0] == '*' || s.p[0] == '+') && is_space(s.p[1])) {
        l.kind = LINE_BULLET;
        k = 2;
    } else {
        while (k < s.n && s.p[k] >= '0' && s.p[k] <= '9')
            k++;
        if (k > 0 && k + 1 < s.n && s.p[k] == '.' && is_space(s.p[k + 1]))
            l.kind = LINE_NUMBER;
        k++;
    }
    if (l.kind == LINE_HEADING || l.kind == LINE_QUOTE || l.kind == LINE_BULLET || l.kind == LINE_NUMBER)
        l.body = trim((Span){ s.p + k, s.n - k });
    return l;
}

/* One block may be open at a time; lists have an open <li> as well. */
typedef struct {
    LineKind open;      /* LINE_BLANK: none */
} BlockState;

static void close_block(Writer *w, BlockState *st)
{
    switch (st->open) {
    case LINE_TEXT:   w_str(w, "</p>\n"); break;
    case LINE_BULLET: w_str(w, "</li>\n</ul>\n"); break;
    case LINE_NUMBER: w_str(w, "</li>\n</ol>\n"); break;
    case LINE_QUOTE:  w_str(w, "</p></blockquote>\n"); break;
    case LINE_FENCE:  w_str(w, "</code></pre>\n"); break;
    default: break;
    }
    st->open = LINE_BLANK;
}

static void continue_or_open(Writer *w, BlockState *st, const Line *l)
{
    const bool item = l->kind == LINE_BULLET || l->kind == LINE_NUMBER;

    if (st->open == l->kind) {
        w_str(w, item ? "</li>\n<li>" : "\n");
    } else if (l->kind == LINE_TEXT && st->open != LINE_BLANK) {
        w_char(w, '\n');                /* lazy continuation */
    } else {
        close_block(w, st);
        w_str(w, l->kind == LINE_TEXT ? "<p>" : l->kind == LINE_BULLET ? "<ul>\n<li>"
                 : l->kind == LINE_NUMBER ? "<ol>\n<li>" : "<blockquote><p>");
        st->open = l->kind;
    }
    inline_spans(w, l->body, 0);
}

static size_t markdown_to_html(const char *src, char *out, size_t cap)
{
    Writer w = { out, cap, 0 };
    BlockState st = { LINE_BLANK };

    while (*src) {
        Span raw = { src, 0 };
        while (src[raw.n] && src[raw.n] != '\n')
            raw.n++;
        src += raw.n + (src[raw.n] == '\n');

        Line l = classify(raw);
        if (st.open == LINE_FENCE) {
            if (l.kind == LINE_FENCE) {
                close_block(&w, &st);
            } else {
                w_escaped(&w, raw.p, raw.n);
                w_char(&w, '\n');
            }
            continue;
        }
        switch (l.kind) {
        case LINE_BLANK:
            close_block(&w, &st);
            break;
        case LINE_RULE:
            close_block(&w, &st);
            w_str(&w, "<hr>\n");
            break;
        case LINE_HEADING: {
            char tag[3] = { 'h', (char)('0' + l.level), '\0' };
            close_block(&w, &st);
            wrap(&w, tag, l.body, 0);
            w_char(&w, '\n');
            break;
        }
        case LINE_FENCE:
            close_block(&w, &st);
            w_str(&w, "<pre><code");
            if (l.body.n > 0) {
                w_str(&w, " class=\"language-");
                w_escaped(&w, l.body.p, l.body.n);
                w_char(&w, '"');
            }
            w_char(&w, '>');
            st.open = LINE_FENCE;
            break;
        default:
            continue_or_open(&w, &st, &l);
            break;
        }
    }
    close_block(&w, &st);
    if (cap > 0)
        out[w.len < cap ? w.len : cap - 1] = '\0';
    return w.len;
}

static const struct { const char *md, *html; } cases[] = {
    { "# Hello *world*", "<h1>Hello <em>world</em></h1>\n" },
    { "one\ntwo\n\nthree", "<p>one\ntwo</p>\n<p>three</p>\n" },
    { "a < b && \"c\"", "<p>a &lt; b &amp;&amp; &quot;c&quot;</p>\n" },
    { "- x\n- **y *z* y**\n* * *\n", "<ul>\n<li>x</li>\n<li><strong>y <em>z</em> y</strong></li>\n</ul>\n<hr>\n" },
    { "1. a\n2. b\nlazy\n", "<ol>\n<li>a</li>\n<li>b\nlazy</li>\n</ol>\n" },
    { "see [the `docs`](http://x.org/?a&b).", "<p>see <a href=\"http://x.org/?a&amp;b\">the <code>docs</code></a>.</p>\n" },
    { "\\*not em\\* and 2 * 3 * 4", "<p>*not em* and 2 * 3 * 4</p>\n" },
    { "```c\nif (a<b)\n  *p = 1;\n\n```\ndone", "<pre><code class=\"language-c\">if (a&lt;b)\n  *p = 1;\n\n</code></pre>\n<p>done</p>\n" },
    { "> q1\n> q2\n\n#nospace\n####### 7", "<blockquote><p>q1\nq2</p></blockquote>\n<p>#nospace\n####### 7</p>\n" },
    { "*open [x](y `z", "<p>*open [x](y `z</p>\n" },
    { "```\nunclosed", "<pre><code>unclosed\n</code></pre>\n" },
    { "", "" },
};

int main(void)
{
    char out[512], tiny[10];
    uint32_t h = 2166136261u;
    int n = (int)(sizeof cases / sizeof cases[0]);

    for (int i = 0; i < n; i++) {
        size_t len = markdown_to_html(cases[i].md, out, sizeof out), k = 0;
        while (out[k] && out[k] == cases[i].html[k])
            k++;
        if (out[k] != cases[i].html[k] || k != len)
            return 1 + i;
        /* the needed length does not depend on the buffer */
        if (markdown_to_html(cases[i].md, tiny, sizeof tiny) != len || tiny[len < 9 ? len : 9] != '\0')
            return 20 + i;
        for (k = 0; k < len; k++)
            h = (h ^ (unsigned char)out[k]) * 16777619u;
    }
    return 40 + (int)((h ^ h >> 16) % 210u);
}
