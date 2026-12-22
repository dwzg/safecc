/*
 * JSON parser that produces a flat array of tokens in document order.  Each
 * records how many tokens its subtree spans, so siblings can be skipped.
 */
#include <stdbool.h>
#include <stddef.h>

#define MAX_DEPTH 16

typedef enum { J_NULL, J_BOOL, J_NUMBER, J_STRING, J_ARRAY, J_OBJECT } JsonType;

typedef struct {
    JsonType type;
    int start, end;     /* text range; strings exclude the quotes */
    int count, span;    /* children (or pairs); tokens in the subtree */
} JsonTok;

typedef struct {
    const char *src;
    JsonTok *toks;
    int pos, ntoks, max, depth;
} JsonParser;

static void skip_ws(JsonParser *p)
{
    char c;
    while ((c = p->src[p->pos]) == ' ' || c == '\t' || c == '\n' || c == '\r')
        p->pos++;
}

static bool accept(JsonParser *p, char c)
{
    skip_ws(p);
    if (p->src[p->pos] != c)
        return false;
    p->pos++;
    return true;
}

static bool literal(JsonParser *p, const char *word)
{
    while (*word && p->src[p->pos] == *word)
        p->pos++, word++;
    return *word == '\0';
}

static bool is_digit(char c) { return c >= '0' && c <= '9'; }

static bool digits(JsonParser *p)
{
    int from = p->pos;
    while (is_digit(p->src[p->pos]))
        p->pos++;
    return p->pos > from;
}

static bool number(JsonParser *p)
{
    p->pos += p->src[p->pos] == '-';
    if (p->src[p->pos] == '0')
        p->pos++;
    else if (!digits(p))
        return false;
    if (p->src[p->pos] == '.' && (p->pos++, !digits(p)))
        return false;
    if (p->src[p->pos] == 'e' || p->src[p->pos] == 'E') {
        p->pos++;
        if (p->src[p->pos] == '+' || p->src[p->pos] == '-')
            p->pos++;
        return digits(p);
    }
    return true;
}

static bool string(JsonParser *p)
{
    while (p->src[p->pos] != '"') {
        unsigned char c = (unsigned char)p->src[p->pos];
        if (c < 0x20)
            return false;       /* also catches the terminating NUL */
        if (c == '\\' && p->src[++p->pos] == '\0')
            return false;
        p->pos++;
    }
    return true;
}

static bool value(JsonParser *p)
{
    skip_ws(p);
    if (p->ntoks == p->max || p->depth == MAX_DEPTH)
        return false;

    int self = p->ntoks++;
    JsonTok *t = &p->toks[self];
    bool ok = true;

    *t = (JsonTok){ .start = p->pos };
    p->depth++;
    switch (p->src[p->pos]) {
    case 'n': t->type = J_NULL; ok = literal(p, "null");  break;
    case 't': t->type = J_BOOL; ok = literal(p, "true");  break;
    case 'f': t->type = J_BOOL; ok = literal(p, "false"); break;
    case '"':
        t->type = J_STRING;
        t->start = ++p->pos;
        ok = string(p);
        break;
    case '[':
    case '{': {
        bool obj = p->src[p->pos++] == '{';
        char close = obj ? '}' : ']';
        t->type = obj ? J_OBJECT : J_ARRAY;
        if (accept(p, close))
            break;
        do {
            skip_ws(p);
            if (obj)
                ok = p->src[p->pos] == '"' && value(p) && accept(p, ':');
            ok = ok && value(p);
            t->count++;
        } while (ok && accept(p, ','));
        ok = ok && accept(p, close);
        break;
    }
    default:  t->type = J_NUMBER; ok = number(p); break;
    }
    p->depth--;
    t->end = p->pos;
    if (t->type == J_STRING)
        p->pos++;
    t->span = p->ntoks - self;
    return ok;
}

static int json_parse(const char *src, JsonTok *toks, int max)
{
    JsonParser p = { .src = src, .toks = toks, .max = max };
    if (!value(&p))
        return -1;
    skip_ws(&p);
    return src[p.pos] == '\0' ? p.ntoks : -1;
}

static const JsonTok *member(const char *src, const JsonTok *obj, const char *key)
{
    if (!obj || obj->type != J_OBJECT)
        return NULL;
    const JsonTok *k = obj + 1;
    for (int i = 0; i < obj->count; i++) {
        int n = 0;
        while (key[n] && k->start + n < k->end && src[k->start + n] == key[n])
            n++;
        if (!key[n] && k->start + n == k->end)
            return k + 1;
        k += 1 + k[1].span;
    }
    return NULL;
}

static int to_int(const char *src, const JsonTok *t)
{
    int v = 0;
    bool neg = src[t->start] == '-';
    for (int i = t->start + neg; is_digit(src[i]); i++)
        v = v * 10 + (src[i] - '0');
    return neg ? -v : v;
}

static const char doc[] =
    "{ \"name\": \"sensor \\\"A\\\"\", \"enabled\": true, \"limits\": {\"low\": -12, \"high\": 85},\n"
    "  \"samples\": [3, 14, 15, 92, 65, 35.5e0, []], \"parent\": null }";

int main(void)
{
    static const char *const bad[] = {
        "", "{", "[1,]", "{\"a\" 1}", "tru", "01", "\"abc", "[1] 2", "-", "1.",
        "{a:1}", "[[[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]]]",
    };
    JsonTok toks[40];
    int n = json_parse(doc, toks, 40);

    if (n != 22 || toks[0].count != 5 || toks[0].span != n)
        return 1;
    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++)
        if (json_parse(bad[i], toks + 25, 15) != -1)
            return 2 + (int)i;

    const JsonTok *lim = member(doc, toks, "limits");
    const JsonTok *hi = member(doc, lim, "high"), *lo = member(doc, lim, "low");
    const JsonTok *arr = member(doc, toks, "samples");
    if (!hi || !lo || !arr || member(doc, toks, "sample"))
        return 20;

    int sum = 0;
    for (const JsonTok *e = arr + 1; e < arr + arr->span; e += e->span)
        if (e->type == J_NUMBER)
            sum += to_int(doc, e);
    return (sum + to_int(doc, hi) - to_int(doc, lo)) % 101 + 21;
}
