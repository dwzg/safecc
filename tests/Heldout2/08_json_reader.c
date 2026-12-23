/* json.c - a small JSON reader; the tree lives in caller-supplied memory. */

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

typedef enum json_type {
    JSON_NULL, JSON_BOOL, JSON_NUMBER, JSON_STRING, JSON_ARRAY, JSON_OBJECT
} json_type;

typedef struct json_value json_value;
struct json_value {
    json_type type;
    const char *key;            /* set for members of objects */
    json_value *next;           /* next sibling */
    union {
        bool boolean;
        double number;
        struct { const char *ptr; size_t len; } string;
        struct { json_value *first; size_t count; } items;
    } u;
};

/* Nodes and decoded strings are taken from two caller-supplied arrays. */
typedef struct json_pool {
    json_value *nodes;
    char *text;
    size_t nodes_left, text_left;
} json_pool;

typedef enum json_error {
    JSON_OK, JSON_E_SYNTAX, JSON_E_DEPTH, JSON_E_MEMORY, JSON_E_ESCAPE, JSON_E_NUMBER, JSON_E_TRAILING
} json_error;

typedef struct parser {
    const char *cur;
    json_pool *mem;
    json_error err;
    int depth;
} parser;

enum { MAX_DEPTH = 32 };

static bool fail(parser *p, json_error e)
{
    if (p->err == JSON_OK)
        p->err = e;
    return false;
}

static void skip_ws(parser *p)
{
    while (*p->cur == ' ' || *p->cur == '\t' || *p->cur == '\n' || *p->cur == '\r')
        p->cur++;
}

static bool is_digit(char c) { return c >= '0' && c <= '9'; }

static bool parse_hex4(parser *p, uint32_t *out)
{
    static const char hex[] = "0123456789abcdefABCDEF";
    *out = 0;
    for (int i = 0; i < 4; i++, p->cur++) {
        unsigned d = 0;
        while (hex[d] && hex[d] != *p->cur)
            d++;
        if (!hex[d])
            return fail(p, JSON_E_ESCAPE);
        *out = *out << 4 | (d < 16 ? d : d - 6);
    }
    return true;
}

/* after "\\u"; combines surrogate pairs */
static bool parse_codepoint(parser *p, uint32_t *out)
{
    uint32_t lo;

    if (!parse_hex4(p, out))
        return false;
    if (*out < 0xD800 || *out > 0xDBFF)
        return true;
    if (p->cur[0] != '\\' || p->cur[1] != 'u')
        return fail(p, JSON_E_ESCAPE);
    p->cur += 2;
    if (!parse_hex4(p, &lo))
        return false;
    if (lo < 0xDC00 || lo > 0xDFFF)
        return fail(p, JSON_E_ESCAPE);
    *out = 0x10000 + ((*out - 0xD800) << 10) + (lo - 0xDC00);
    return true;
}

static char *put_utf8(char *o, uint32_t c)
{
    if (c < 0x80) {
        *o++ = (char)c;
    } else if (c < 0x800) {
        *o++ = (char)(0xC0 | c >> 6);
        *o++ = (char)(0x80 | (c & 0x3F));
    } else {
        if (c < 0x10000) {
            *o++ = (char)(0xE0 | c >> 12);
        } else {
            *o++ = (char)(0xF0 | c >> 18);
            *o++ = (char)(0x80 | (c >> 12 & 0x3F));
        }
        *o++ = (char)(0x80 | (c >> 6 & 0x3F));
        *o++ = (char)(0x80 | (c & 0x3F));
    }
    return o;
}

static bool parse_string(parser *p, const char **out, size_t *len)
{
    const char *q = p->cur + 1;
    while (*q && *q != '"')
        q += (*q == '\\' && q[1]) ? 2 : 1;
    if (!*q)
        return fail(p, JSON_E_SYNTAX);

    /* the decoded form is never longer than the source */
    char *buf = p->mem->text, *o = buf;
    if ((size_t)(q - p->cur) > p->mem->text_left)
        return fail(p, JSON_E_MEMORY);

    p->cur++;
    while (*p->cur != '"') {
        unsigned char c = (unsigned char)*p->cur++;
        if (c < 0x20)
            return fail(p, JSON_E_SYNTAX);
        if (c != '\\') {
            *o++ = (char)c;
            continue;
        }
        c = (unsigned char)*p->cur++;
        if (c == 'u') {
            uint32_t cp;
            if (!parse_codepoint(p, &cp))
                return false;
            o = put_utf8(o, cp);
        } else {
            static const char esc[] = "\"\\/bfnrt", val[] = "\"\\/\b\f\n\r\t";
            size_t k = 0;
            while (esc[k] && esc[k] != (char)c)
                k++;
            if (!esc[k])
                return fail(p, JSON_E_ESCAPE);
            *o++ = val[k];
        }
    }
    p->cur++;
    *o = '\0';
    *out = buf;
    *len = (size_t)(o - buf);
    p->mem->text += *len + 1;
    p->mem->text_left -= *len + 1;
    return true;
}

static bool parse_number(parser *p, double *out)
{
    bool neg = false;
    double v = 0;
    int exp10 = 0;

    if (*p->cur == '-')
        neg = *p->cur++ == '-';
    if (!is_digit(*p->cur) || (p->cur[0] == '0' && is_digit(p->cur[1])))
        return fail(p, JSON_E_NUMBER);
    while (is_digit(*p->cur))
        v = v * 10 + (*p->cur++ - '0');
    if (*p->cur == '.') {
        if (!is_digit(*++p->cur))
            return fail(p, JSON_E_NUMBER);
        for (; is_digit(*p->cur); exp10--)
            v = v * 10 + (*p->cur++ - '0');
    }
    if (*p->cur == 'e' || *p->cur == 'E') {
        bool eneg = false;
        int e = 0;
        p->cur++;
        if (*p->cur == '+' || *p->cur == '-')
            eneg = *p->cur++ == '-';
        if (!is_digit(*p->cur))
            return fail(p, JSON_E_NUMBER);
        for (; is_digit(*p->cur); p->cur++)
            if (e < 1000)
                e = e * 10 + (*p->cur - '0');
        exp10 += eneg ? -e : e;
    }
    double scale = 1;
    for (int e = exp10 < 0 ? -exp10 : exp10; e > 0 && scale < 1e300; e--)
        scale *= 10;
    v = exp10 < 0 ? v / scale : v * scale;
    *out = neg ? -v : v;
    return true;
}

static bool literal(parser *p, const char *word)
{
    for (; *word; word++)
        if (*p->cur++ != *word)
            return fail(p, JSON_E_SYNTAX);
    return true;
}

static json_value *parse_value(parser *p);

static bool parse_items(parser *p, json_value *v, char close)
{
    json_value **link = &v->u.items.first;

    v->u.items.first = NULL;
    v->u.items.count = 0;
    p->cur++;
    skip_ws(p);
    if (*p->cur == close)
        return p->cur++, true;
    for (;;) {
        const char *key = NULL;
        size_t klen;

        if (close == '}') {
            skip_ws(p);
            if (*p->cur != '"')
                return fail(p, JSON_E_SYNTAX);
            if (!parse_string(p, &key, &klen))
                return false;
            skip_ws(p);
            if (*p->cur++ != ':')
                return fail(p, JSON_E_SYNTAX);
        }
        json_value *item = parse_value(p);
        if (!item)
            return false;
        item->key = key;
        *link = item;
        link = &item->next;
        v->u.items.count++;
        skip_ws(p);
        if (*p->cur == close)
            return p->cur++, true;
        if (*p->cur++ != ',')
            return fail(p, JSON_E_SYNTAX);
    }
}

static json_value *parse_value(parser *p)
{
    bool ok;
    json_value *v = p->mem->nodes;

    if (p->mem->nodes_left == 0 || ++p->depth > MAX_DEPTH) {
        fail(p, p->mem->nodes_left ? JSON_E_DEPTH : JSON_E_MEMORY);
        return NULL;
    }
    p->mem->nodes++;
    p->mem->nodes_left--;
    v->key = NULL;
    v->next = NULL;
    skip_ws(p);
    switch (*p->cur) {
    case '{': v->type = JSON_OBJECT; ok = parse_items(p, v, '}'); break;
    case '[': v->type = JSON_ARRAY;  ok = parse_items(p, v, ']'); break;
    case '"': v->type = JSON_STRING; ok = parse_string(p, &v->u.string.ptr, &v->u.string.len); break;
    case 't': v->type = JSON_BOOL; v->u.boolean = true;  ok = literal(p, "true");  break;
    case 'f': v->type = JSON_BOOL; v->u.boolean = false; ok = literal(p, "false"); break;
    case 'n': v->type = JSON_NULL; ok = literal(p, "null"); break;
    default:  v->type = JSON_NUMBER; ok = parse_number(p, &v->u.number); break;
    }
    p->depth--;
    return ok ? v : NULL;
}

static json_value *json_parse(const char *text, json_pool *mem, json_error *err)
{
    parser p = { .cur = text, .mem = mem, .err = JSON_OK };
    json_value *v = parse_value(&p);

    if (v)
        skip_ws(&p);
    if (v && *p.cur)
        fail(&p, JSON_E_TRAILING);
    *err = p.err;
    return p.err == JSON_OK ? v : NULL;
}

/* Path syntax: "orders[1].lines[0].sku" */
static const json_value *json_query(const json_value *v, const char *path)
{
    while (v && *path) {
        if (*path == '[') {
            size_t n = 0;
            for (path++; is_digit(*path); path++)
                n = n * 10 + (size_t)(*path - '0');
            if (*path++ != ']' || v->type != JSON_ARRAY)
                return NULL;
            for (v = v->u.items.first; v && n; n--)
                v = v->next;
        } else {
            size_t n = 0;
            if (*path == '.')
                path++;
            while (path[n] && path[n] != '.' && path[n] != '[')
                n++;
            if (v->type != JSON_OBJECT)
                return NULL;
            for (v = v->u.items.first; v; v = v->next) {
                size_t i = 0;
                while (i < n && v->key[i] == path[i])
                    i++;
                if (i == n && v->key[n] == '\0')
                    break;
            }
            path += n;
        }
    }
    return v;
}

static uint32_t digest(const json_value *v, uint32_t h)
{
    h = h * 16777619u ^ (uint32_t)v->type;
    if (v->type == JSON_BOOL) {
        h += v->u.boolean;
    } else if (v->type == JSON_NUMBER) {
        double cents = v->u.number * 100;
        h += (uint32_t)(int32_t)(cents + (cents < 0 ? -0.5 : 0.5));
    } else if (v->type == JSON_STRING) {
        for (size_t i = 0; i < v->u.string.len; i++)
            h = h * 31 + (unsigned char)v->u.string.ptr[i];
    } else if (v->type == JSON_ARRAY || v->type == JSON_OBJECT) {
        for (const json_value *c = v->u.items.first; c; c = c->next) {
            for (const char *k = c->key; k && *k; k++)
                h = h * 31 + (unsigned char)*k;
            h = digest(c, h);
        }
    }
    return h;
}

static const char order_doc[] =
    "{\n"
    "  \"customer\": {\"name\": \"Zo\\u00eb \\\"Z\\\" M\\u00fcller\", \"vip\": true, \"note\": null},\n"
    "  \"orders\": [\n"
    "    {\"id\": 1001, \"total\": 249.90, \"lines\": []},\n"
    "    {\"id\": 1002, \"total\": -12.5e1, \"lines\": [\n"
    "      {\"sku\": \"A\\/7\", \"qty\": 3, \"price\": 0.25},\n"
    "      {\"sku\": \"\\ud83d\\ude00\", \"qty\": 12, \"price\": 1.5E-1}\n"
    "    ]}\n"
    "  ],\n"
    "  \"open\": false, \"tags\": [\"x\", [1, 2, [3]], {}]\n"
    "}\n";

int main(void)
{
    static json_value nodes[64];
    static char chars[256];
    static const struct { const char *text; json_error err; } bad[] = {
        { "", JSON_E_NUMBER }, { "[1, 2", JSON_E_SYNTAX },
        { "[1 2]", JSON_E_SYNTAX }, { "\"abc", JSON_E_SYNTAX },
        { "\"\\q\"", JSON_E_ESCAPE }, { "\"\\ud800x\"", JSON_E_ESCAPE },
        { "012", JSON_E_NUMBER }, { "tru", JSON_E_SYNTAX },
        { "true false", JSON_E_TRAILING }, { "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[]", JSON_E_DEPTH },
    };
    json_error err;
    int good = 0;

    for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++) {
        json_pool a = { nodes, chars, 64, sizeof chars };
        good += !json_parse(bad[i].text, &a, &err) && err == bad[i].err;
    }
    json_pool tiny = { nodes, chars, 64, 100 };
    good += !json_parse(order_doc, &tiny, &err) && err == JSON_E_MEMORY;

    json_pool a = { nodes, chars, 64, sizeof chars };
    json_value *doc = json_parse(order_doc, &a, &err);
    if (!doc)
        return 100 + (int)err;

    const json_value *q = json_query(doc, "orders[1].lines[1].qty");
    good += q && q->type == JSON_NUMBER && q->u.number == 12.0;
    q = json_query(doc, "orders[1].total");
    good += q && q->type == JSON_NUMBER && q->u.number == -125.0;
    q = json_query(doc, "customer.name");
    good += q && q->type == JSON_STRING && q->u.string.len == 16;
    q = json_query(doc, "tags[1][2][0]");
    good += q && q->type == JSON_NUMBER && q->u.number == 3.0;
    good += !json_query(doc, "orders[2]") && !json_query(doc, "customer.vip.x");

    if (good != 16)
        return good + 1;
    return (int)(20 + digest(doc, 7) % 230);
}
