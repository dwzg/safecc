/*
 * INI-style configuration parser.  A descriptor table maps "section.key" to
 * a field of struct config, its type and its limits.
 */
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct config {
    char     hostname[24];
    uint16_t port;
    bool     verbose;
    int      retries;
    int      backoff_ms;
    enum log_level { LOG_ERROR, LOG_WARN, LOG_INFO, LOG_DEBUG } level;
};

enum field_type { F_STRING, F_U16, F_INT, F_BOOL, F_LEVEL };

struct field {
    const char     *section;
    const char     *key;
    enum field_type type;
    size_t          offset;
    int             min, max;
};

#define FIELD(sec, name, type, lo, hi) \
    { sec, #name, type, offsetof(struct config, name), lo, hi }

static const struct field fields[] = {
    FIELD("server", hostname,   F_STRING, 0, sizeof(((struct config *)0)->hostname)),
    FIELD("server", port,       F_U16,    1, 65535),
    FIELD("client", retries,    F_INT,    0, 10),
    FIELD("client", backoff_ms, F_INT,    -1, INT_MAX),
    FIELD("log",    verbose,    F_BOOL,   0, 1),
    FIELD("log",    level,      F_LEVEL,  0, 0),
};

struct span {
    const char *p;
    size_t      n;
};

static bool is_space(char c) { return c == ' ' || c == '\t' || c == '\r'; }

static struct span trim(const char *b, const char *e)
{
    while (b < e && is_space(*b))
        b++;
    while (e > b && is_space(e[-1]))
        e--;
    return (struct span){ b, (size_t)(e - b) };
}

static bool span_is(struct span s, const char *z)
{
    size_t i;
    for (i = 0; i < s.n; i++)
        if (z[i] == '\0' || z[i] != s.p[i])
            return false;
    return z[i] == '\0';
}

static bool parse_int(struct span s, int lo, int hi, int *out)
{
    long long v = 0;
    size_t i = 0;
    bool neg = s.n > 0 && s.p[0] == '-';

    if (neg)
        i++;
    if (i == s.n)
        return false;
    for (; i < s.n; i++) {
        if (s.p[i] < '0' || s.p[i] > '9')
            return false;
        v = v * 10 + (s.p[i] - '0');
        if (v > INT_MAX)
            return false;
    }
    if (neg)
        v = -v;
    if (v < lo || v > hi)
        return false;
    *out = (int)v;
    return true;
}

static bool store(struct config *cfg, const struct field *f, struct span val)
{
    static const char *const levels[] = {
        [LOG_ERROR] = "error", [LOG_WARN] = "warn",
        [LOG_INFO]  = "info",  [LOG_DEBUG] = "debug",
    };
    void *dst = (char *)cfg + f->offset;
    int v;

    switch (f->type) {
    case F_STRING: {
        char *s = dst;
        if (val.n >= (size_t)f->max)
            return false;
        for (size_t i = 0; i < val.n; i++)
            s[i] = val.p[i];
        s[val.n] = '\0';
        return true;
    }
    case F_U16:
        if (!parse_int(val, f->min, f->max, &v))
            return false;
        *(uint16_t *)dst = (uint16_t)v;
        return true;
    case F_INT:
        return parse_int(val, f->min, f->max, (int *)dst);
    case F_BOOL:
        if (span_is(val, "yes") || span_is(val, "true") || span_is(val, "1"))
            *(bool *)dst = true;
        else if (span_is(val, "no") || span_is(val, "false") || span_is(val, "0"))
            *(bool *)dst = false;
        else
            return false;
        return true;
    case F_LEVEL:
        for (int i = LOG_ERROR; i <= LOG_DEBUG; i++) {
            if (span_is(val, levels[i])) {
                *(enum log_level *)dst = (enum log_level)i;
                return true;
            }
        }
        return false;
    }
    return false;
}

/* Returns 0, or the number of the first bad line. */
static int parse_config(const char *text, struct config *cfg)
{
    struct span section = { "", 0 };
    int line = 0;

    while (*text) {
        const char *eol = text;
        while (*eol && *eol != '\n')
            eol++;
        struct span s = trim(text, eol);
        line++;
        text = *eol ? eol + 1 : eol;

        if (s.n == 0 || s.p[0] == '#' || s.p[0] == ';')
            continue;
        if (s.p[0] == '[') {
            if (s.p[s.n - 1] != ']')
                return line;
            section = trim(s.p + 1, s.p + s.n - 1);
            continue;
        }

        const char *eq = s.p;
        while (eq < s.p + s.n && *eq != '=')
            eq++;
        if (eq == s.p + s.n)
            return line;
        struct span key = trim(s.p, eq), val = trim(eq + 1, s.p + s.n);

        const struct field *f = fields, *end = fields + sizeof fields / sizeof *fields;
        while (f < end && !(span_is(section, f->section) && span_is(key, f->key)))
            f++;
        if (f == end || !store(cfg, f, val))
            return line;
    }
    return 0;
}

int main(void)
{
    struct config cfg = { .port = 80, .retries = 3, .level = LOG_WARN };
    static const char good[] =
        "# main configuration\n\n[server]\nhostname = node-7.example \r\n"
        "port=8443\n[ client ]\n  backoff_ms = -1\n; retries keeps default\n"
        "[log]\nverbose = yes\nlevel = debug";

    if (parse_config(good, &cfg) != 0)
        return 1;
    if (cfg.port != 8443 || !cfg.verbose || cfg.level != LOG_DEBUG
        || cfg.retries != 3 || cfg.backoff_ms != -1)
        return 2;
    if (!span_is((struct span){ cfg.hostname, 14 }, "node-7.example") || cfg.hostname[14])
        return 3;

    int lines = 0;
    lines = lines * 5 + parse_config("[server]\nport = 70000\n", &cfg);
    lines = lines * 5 + parse_config("[server\n", &cfg);
    lines = lines * 5 + parse_config("\n\n[log]\nlevel = loud\n", &cfg);
    lines = lines * 5 + parse_config("[client]\nretries = 4\nport = 1\n", &cfg);
    if (cfg.retries != 4 || cfg.port != 8443)
        return 4;
    return (lines + cfg.port % 100) % 126;
}
