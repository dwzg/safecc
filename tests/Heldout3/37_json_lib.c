/**
 * json.c
 *
 * I normally write services in Go, this one has to run on the gateway.
 * Parses a document into nodes from a fixed pool, supports lookups by path
 * ("servers.1.port"), changing values and compact serialisation.
 *
 * Numbers are integers with an optional decimal fraction, kept as a scaled
 * integer (we only have prices and ports). No exponents.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef enum JsonType {
    JSON_NULL,
    JSON_BOOL,
    JSON_NUMBER,
    JSON_STRING,
    JSON_ARRAY,
    JSON_OBJECT,
} JsonType;

typedef struct JsonNode JsonNode;

struct JsonNode {
    JsonType type;
    const char *key;        // only for members of an object
    union {
        bool boolean;
        struct {
            int64_t mantissa;
            int scale;      // number of decimals
        } number;
        const char *string;
        struct {
            JsonNode *first;
            JsonNode *last;
            size_t length;
        } children;
    } value;
    JsonNode *next;
};

typedef enum JsonError {
    JSON_ERR_NONE,
    JSON_ERR_EOF,
    JSON_ERR_SYNTAX,
    JSON_ERR_NUMBER,
    JSON_ERR_STRING,
    JSON_ERR_DEPTH,
    JSON_ERR_MEMORY,
    JSON_ERR_TRAILING,
} JsonError;

#define JSON_MAX_NODES 128
#define JSON_MAX_TEXT 1024
#define JSON_MAX_DEPTH 8

typedef struct JsonDoc {
    JsonNode nodes[JSON_MAX_NODES];
    size_t nodeCount;
    char text[JSON_MAX_TEXT];       // unescaped strings, zero terminated
    size_t textLen;
    JsonNode *root;
    JsonError err;
    size_t errOffset;
} JsonDoc;

typedef struct Parser {
    const char *input;
    size_t pos;
    int depth;
    JsonDoc *doc;
} Parser;

// ---------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------

static JsonNode *parseValue(Parser *p);

static JsonNode *fail(Parser *p, JsonError err) {
    if (p->doc->err == JSON_ERR_NONE) {
        p->doc->err = err;
        p->doc->errOffset = p->pos;
    }
    return NULL;
}

static char peek(Parser *p) {
    char c = p->input[p->pos];
    while (c == ' ' || c == '\n' || c == '\r' || c == '\t') {
        c = p->input[++p->pos];
    }
    return c;
}

static bool accept(Parser *p, char want) {
    if (peek(p) != want) {
        return false;
    }
    p->pos++;
    return true;
}

static JsonNode *newNode(Parser *p, JsonType type) {
    if (p->doc->nodeCount == JSON_MAX_NODES) {
        return fail(p, JSON_ERR_MEMORY);
    }
    JsonNode *node = &p->doc->nodes[p->doc->nodeCount++];
    *node = (JsonNode){.type = type};
    return node;
}

static bool putText(Parser *p, unsigned c) {
    if (p->doc->textLen == JSON_MAX_TEXT) {
        fail(p, JSON_ERR_MEMORY);
        return false;
    }
    p->doc->text[p->doc->textLen++] = (char)c;
    return true;
}

static bool putUtf8(Parser *p, unsigned cp) {
    if (cp < 0x80) {
        return putText(p, cp);
    }
    if (cp < 0x800) {
        return putText(p, 0xC0 | cp >> 6) && putText(p, 0x80 | (cp & 0x3F));
    }
    return putText(p, 0xE0 | cp >> 12) && putText(p, 0x80 | (cp >> 6 & 0x3F)) &&
           putText(p, 0x80 | (cp & 0x3F));
}

static int hexDigit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

// The opening quote is already consumed.
static const char *parseString(Parser *p) {
    size_t start = p->doc->textLen;

    for (;;) {
        char c = p->input[p->pos];
        if (c == '\0') {
            fail(p, JSON_ERR_EOF);
            return NULL;
        }
        if ((unsigned char)c < 0x20) {
            fail(p, JSON_ERR_STRING);
            return NULL;
        }
        p->pos++;
        if (c == '"') {
            return putText(p, 0) ? &p->doc->text[start] : NULL;
        }
        if (c != '\\') {
            if (!putText(p, (unsigned char)c)) return NULL;
            continue;
        }

        unsigned cp = 0;
        c = p->input[p->pos];
        switch (c) {
            case '"':
            case '\\':
            case '/': cp = (unsigned char)c; break;
            case 'b': cp = '\b'; break;
            case 'f': cp = '\f'; break;
            case 'n': cp = '\n'; break;
            case 'r': cp = '\r'; break;
            case 't': cp = '\t'; break;
            case 'u':
                for (int i = 0; i < 4; i++) {
                    int d = hexDigit(p->input[p->pos + 1]);
                    if (d < 0) {
                        fail(p, JSON_ERR_STRING);
                        return NULL;
                    }
                    cp = cp << 4 | (unsigned)d;
                    p->pos++;
                }
                if (cp == 0 || (cp >= 0xD800 && cp < 0xE000)) {
                    fail(p, JSON_ERR_STRING);       // no surrogates, no NUL
                    return NULL;
                }
                break;
            default:
                fail(p, JSON_ERR_STRING);
                return NULL;
        }
        p->pos++;
        if (!putUtf8(p, cp)) return NULL;
    }
}

static JsonNode *parseNumber(Parser *p) {
    JsonNode *node = newNode(p, JSON_NUMBER);
    if (node == NULL) return NULL;

    bool negative = p->input[p->pos] == '-';
    if (negative) p->pos++;

    int64_t m = 0;
    int digits = 0;
    int scale = -1;
    bool leadingZero = p->input[p->pos] == '0';
    for (;; p->pos++) {
        char c = p->input[p->pos];
        if (c == '.' && scale < 0 && digits > 0) {
            if (leadingZero && digits > 1) return fail(p, JSON_ERR_NUMBER);
            scale = 0;
            continue;
        }
        if (c < '0' || c > '9') break;
        if (m > (INT64_MAX - (c - '0')) / 10) return fail(p, JSON_ERR_NUMBER);
        m = m * 10 + (c - '0');
        digits++;
        if (scale >= 0) scale++;
    }
    if (digits == 0 || scale == 0 || (scale < 0 && leadingZero && digits > 1)) {
        return fail(p, JSON_ERR_NUMBER);
    }
    node->value.number.mantissa = negative ? -m : m;
    node->value.number.scale = scale < 0 ? 0 : scale;
    return node;
}

static JsonNode *parseWord(Parser *p, const char *word, JsonType type, bool value) {
    for (; *word != '\0'; word++, p->pos++) {
        if (p->input[p->pos] != *word) return fail(p, JSON_ERR_SYNTAX);
    }
    JsonNode *node = newNode(p, type);
    if (node != NULL && type == JSON_BOOL) node->value.boolean = value;
    return node;
}

static JsonNode *parseContainer(Parser *p, JsonType type, char close) {
    JsonNode *node = newNode(p, type);
    if (node == NULL) return NULL;
    node->value.children.first = node->value.children.last = NULL;
    node->value.children.length = 0;
    if (++p->depth > JSON_MAX_DEPTH) return fail(p, JSON_ERR_DEPTH);

    if (!accept(p, close)) {
        do {
            const char *key = NULL;
            if (type == JSON_OBJECT) {
                if (!accept(p, '"')) return fail(p, JSON_ERR_SYNTAX);
                if ((key = parseString(p)) == NULL) return NULL;
                if (!accept(p, ':')) return fail(p, JSON_ERR_SYNTAX);
            }
            JsonNode *child = parseValue(p);
            if (child == NULL) return NULL;
            child->key = key;
            if (node->value.children.last != NULL) {
                node->value.children.last->next = child;
            } else {
                node->value.children.first = child;
            }
            node->value.children.last = child;
            node->value.children.length++;
        } while (accept(p, ','));
        if (!accept(p, close)) {
            return fail(p, peek(p) == '\0' ? JSON_ERR_EOF : JSON_ERR_SYNTAX);
        }
    }
    p->depth--;
    return node;
}

static JsonNode *parseValue(Parser *p) {
    char c = peek(p);
    switch (c) {
        case '\0': return fail(p, JSON_ERR_EOF);
        case '{': p->pos++; return parseContainer(p, JSON_OBJECT, '}');
        case '[': p->pos++; return parseContainer(p, JSON_ARRAY, ']');
        case 't': return parseWord(p, "true", JSON_BOOL, true);
        case 'f': return parseWord(p, "false", JSON_BOOL, false);
        case 'n': return parseWord(p, "null", JSON_NULL, false);
        case '"': {
            p->pos++;
            const char *s = parseString(p);
            JsonNode *node = s != NULL ? newNode(p, JSON_STRING) : NULL;
            if (node != NULL) node->value.string = s;
            return node;
        }
        default:
            if (c == '-' || (c >= '0' && c <= '9')) return parseNumber(p);
            return fail(p, JSON_ERR_SYNTAX);
    }
}

bool jsonParse(JsonDoc *doc, const char *input) {
    Parser p = {.input = input, .doc = doc};

    doc->nodeCount = 0;
    doc->textLen = 0;
    doc->err = JSON_ERR_NONE;
    doc->errOffset = 0;
    doc->root = parseValue(&p);
    if (doc->root != NULL && peek(&p) != '\0') {
        fail(&p, JSON_ERR_TRAILING);
    }
    return doc->err == JSON_ERR_NONE;
}

// ---------------------------------------------------------------------------
// Access
// ---------------------------------------------------------------------------

JsonNode *jsonGet(JsonNode *node, const char *path) {
    while (node != NULL && *path != '\0') {
        size_t len = 0;
        size_t index = 0;
        while (path[len] != '\0' && path[len] != '.') {
            index = index * 10 + (size_t)(path[len] - '0');     // for arrays
            len++;
        }
        if (node->type != JSON_ARRAY && node->type != JSON_OBJECT) return NULL;

        JsonNode *child = node->value.children.first;
        for (; child != NULL; child = child->next) {
            if (node->type == JSON_ARRAY) {
                if (index-- == 0) break;
            } else {
                size_t i = 0;
                while (i < len && child->key[i] == path[i]) i++;
                if (i == len && child->key[i] == '\0') break;
            }
        }
        node = child;
        path += len;
        if (*path == '.') path++;
    }
    return node;
}

// ---------------------------------------------------------------------------
// Serialiser
// ---------------------------------------------------------------------------

typedef struct Writer {
    char *buf;
    size_t cap;
    size_t len;
} Writer;

static void writeChar(Writer *w, char c) {
    if (w->len + 1 < w->cap) w->buf[w->len] = c;
    w->len++;
}

static void writeRaw(Writer *w, const char *s) {
    while (*s != '\0') writeChar(w, *s++);
}

static void writeString(Writer *w, const char *s) {
    static const char hex[] = "0123456789abcdef";
    writeChar(w, '"');
    for (; *s != '\0'; s++) {
        unsigned char c = (unsigned char)*s;
        if (c == '"' || c == '\\') {
            writeChar(w, '\\');
            writeChar(w, *s);
        } else if (c == '\n') {
            writeRaw(w, "\\n");
        } else if (c < 0x20) {
            writeRaw(w, "\\u00");
            writeChar(w, hex[c >> 4]);
            writeChar(w, hex[c & 15]);
        } else {
            writeChar(w, *s);
        }
    }
    writeChar(w, '"');
}

static void writeNumber(Writer *w, int64_t m, int scale) {
    char tmp[32];
    int n = 0;
    uint64_t u = m < 0 ? (uint64_t)0 - (uint64_t)m : (uint64_t)m;
    if (m < 0) writeChar(w, '-');
    do {
        if (n == scale && scale > 0) tmp[n++] = '.';
        tmp[n++] = (char)('0' + u % 10);
        u /= 10;
    } while (u != 0 || n <= scale + (scale > 0));
    while (n > 0) writeChar(w, tmp[--n]);
}

static void writeNode(Writer *w, const JsonNode *node) {
    switch (node->type) {
        case JSON_NULL: writeRaw(w, "null"); break;
        case JSON_BOOL: writeRaw(w, node->value.boolean ? "true" : "false"); break;
        case JSON_NUMBER: writeNumber(w, node->value.number.mantissa, node->value.number.scale); break;
        case JSON_STRING: writeString(w, node->value.string); break;
        case JSON_ARRAY:
        case JSON_OBJECT:
            writeChar(w, node->type == JSON_ARRAY ? '[' : '{');
            for (const JsonNode *c = node->value.children.first; c != NULL; c = c->next) {
                if (node->type == JSON_OBJECT) {
                    writeString(w, c->key);
                    writeChar(w, ':');
                }
                writeNode(w, c);
                if (c->next != NULL) writeChar(w, ',');
            }
            writeChar(w, node->type == JSON_ARRAY ? ']' : '}');
            break;
    }
}

size_t jsonWrite(const JsonDoc *doc, char *buf, size_t cap) {
    Writer w = {buf, cap, 0};
    writeNode(&w, doc->root);
    if (cap > 0) buf[w.len < cap ? w.len : cap - 1] = '\0';
    return w.len;
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------

static const char config[] =
    "{\n"
    "  \"name\": \"gateway \\\"A\\\"\",\n"
    "  \"enabled\": true,\n"
    "  \"price\": -12.05, \"ratio\": 0.07,\n"
    "  \"servers\": [\n"
    "    {\"host\": \"10.0.0.1\", \"port\": 8080, \"tags\": []},\n"
    "    {\"host\": \"caf\\u00e9.example\", \"port\": 443, \"tags\": [\"tls\", \"\\u20ac\"]}\n"
    "  ],\n"
    "  \"parent\": null\n"
    "}\n";

static const struct {
    const char *text;
    JsonError err;
    size_t offset;
} invalid[] = {
    {"", JSON_ERR_EOF, 0},
    {"[1, 2", JSON_ERR_EOF, 5},
    {"[1 2]", JSON_ERR_SYNTAX, 3},
    {"{\"a\" 1}", JSON_ERR_SYNTAX, 5},
    {"{a: 1}", JSON_ERR_SYNTAX, 1},
    {"01", JSON_ERR_NUMBER, 2},
    {"[1.]", JSON_ERR_NUMBER, 3},
    {"99999999999999999999", JSON_ERR_NUMBER, 18},
    {"\"\\x\"", JSON_ERR_STRING, 2},
    {"nul", JSON_ERR_SYNTAX, 3},
    {"[[[[[[[[[1]]]]]]]]]", JSON_ERR_DEPTH, 9},
    {"1 1", JSON_ERR_TRAILING, 2},
};

int main(void) {
    static JsonDoc doc, again;
    static char first[512], second[512];

    for (size_t i = 0; i < sizeof invalid / sizeof invalid[0]; i++) {
        if (jsonParse(&doc, invalid[i].text)) return 1;
        if (doc.err != invalid[i].err || doc.errOffset != invalid[i].offset) return 100 + (int)i;
    }

    if (!jsonParse(&doc, config)) return 2;
    JsonNode *port = jsonGet(doc.root, "servers.1.port");
    if (port == NULL || port->value.number.mantissa != 443) return 3;
    if (jsonGet(doc.root, "servers.2.port") != NULL || jsonGet(doc.root, "nam") != NULL) return 4;
    port->value.number.mantissa++;

    size_t len = jsonWrite(&doc, first, sizeof first);
    if (len >= sizeof first || !jsonParse(&again, first)) return 5;
    if (jsonWrite(&again, second, sizeof second) != len) return 6;

    uint32_t hash = 2166136261u;
    for (size_t i = 0; i <= len; i++) {
        if (first[i] != second[i]) return 7;
        hash = (hash ^ (unsigned char)first[i]) * 16777619u;
    }
    return (int)((hash >> 24 ^ hash >> 12 ^ hash) & 0xFF);
}
