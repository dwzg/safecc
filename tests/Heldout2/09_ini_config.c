/*
 * Configuration loader: parses INI text and stores the values in a plain C
 * struct, driven by a table that says where every option lives, its type,
 * its default and its permitted range.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <limits.h>

/* ----- application configuration --------------------------------------- */

typedef enum { LOG_ERROR, LOG_WARN, LOG_INFO, LOG_DEBUG } LogLevel;

typedef struct AppConfig {
    struct {
        char     host[32];
        uint16_t port;
        int      backlog;
        bool     keepalive;
    } server;
    struct {
        LogLevel level;
        char     file[48];
        long     rotate_bytes;
    } log;
    struct {
        double   ratio;
        int      workers;
        uint8_t  mac[6];
    } tuning;
} AppConfig;

/* ----- schema ------------------------------------------------------------ */

typedef enum { T_STRING, T_U16, T_INT, T_BOOL, T_SIZE, T_ENUM, T_REAL, T_MAC } OptType;

typedef struct {
    const char        *section;
    const char        *name;
    OptType            type;
    size_t             offset;
    size_t             size;
    const char        *dflt;
    long               min, max;
    const char *const *names;       /* T_ENUM */
} OptDef;

static const char *const kLevelNames[] = { "error", "warn", "info", "debug", NULL };

#define FIELD(sec, name) offsetof(AppConfig, sec.name), sizeof(((AppConfig *)0)->sec.name)

static const OptDef kSchema[] = {
    { "server", "host",         T_STRING, FIELD(server, host),      "0.0.0.0",  0, 0,           NULL },
    { "server", "port",         T_U16,    FIELD(server, port),      "8080",     1, 65535,       NULL },
    { "server", "backlog",      T_INT,    FIELD(server, backlog),   "16",       1, 1024,        NULL },
    { "server", "keepalive",    T_BOOL,   FIELD(server, keepalive), "yes",      0, 0,           NULL },
    { "log",    "level",        T_ENUM,   FIELD(log, level),        "warn",     0, 0,           kLevelNames },
    { "log",    "file",         T_STRING, FIELD(log, file),         "",         0, 0,           NULL },
    { "log",    "rotate_bytes", T_SIZE,   FIELD(log, rotate_bytes), "1M",       0, 1073741824L, NULL },
    { "tuning", "ratio",        T_REAL,   FIELD(tuning, ratio),     "0.75",     0, 1,           NULL },
    { "tuning", "workers",      T_INT,    FIELD(tuning, workers),   "4",        0, 64,          NULL },
    { "tuning", "mac",          T_MAC,    FIELD(tuning, mac),       "00:00:00:00:00:00", 0, 0,  NULL },
};
enum { kSchemaCount = sizeof kSchema / sizeof kSchema[0] };

typedef void (*DiagFn)(void *user, int line, const char *what);

/* ----- helpers ------------------------------------------------------------- */

static int lower(int c) { return c >= 'A' && c <= 'Z' ? c + ('a' - 'A') : c; }
static bool blank(char c) { return c == ' ' || c == '\t' || c == '\r'; }

static bool equalNoCase(const char *a, const char *b)
{
    while (*a && lower((unsigned char)*a) == lower((unsigned char)*b)) {
        a++;
        b++;
    }
    return lower((unsigned char)*a) == lower((unsigned char)*b);
}

static char *trim(char *s)
{
    char *end;

    while (blank(*s))
        s++;
    end = s;
    while (*end)
        end++;
    while (end > s && blank(end[-1]))
        end--;
    *end = '\0';
    return s;
}

static bool parseLong(const char *s, const char **rest, long *out)
{
    bool neg = false;
    long v = 0;

    if (*s == '-' || *s == '+')
        neg = *s++ == '-';
    if (*s < '0' || *s > '9')
        return false;
    for (; *s >= '0' && *s <= '9'; s++) {
        int d = *s - '0';
        if (v > (INT32_MAX - d) / 10)
            return false;
        v = v * 10 + d;
    }
    *rest = s;
    *out = neg ? -v : v;
    return true;
}

static bool parseReal(const char *s, double *out)
{
    double v = 0, scale = 1;
    bool neg = *s == '-', digits = false;

    if (neg)
        s++;
    for (; *s >= '0' && *s <= '9'; s++, digits = true)
        v = v * 10 + (*s - '0');
    if (*s == '.')
        for (s++; *s >= '0' && *s <= '9'; s++, digits = true) {
            v = v * 10 + (*s - '0');
            scale *= 10;
        }
    v /= scale;
    *out = neg ? -v : v;
    return digits && *s == '\0';
}

static int hexDigit(int c)
{
    c = lower(c);
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

/* ----- storing one value ---------------------------------------------------- */

static const char *storeValue(void *cfg, const OptDef *def, const char *text)
{
    void *dst = (char *)cfg + def->offset;
    const char *rest;
    long n;

    switch (def->type) {
    case T_STRING: {
        char *d = dst;
        size_t i;
        for (i = 0; text[i]; i++) {
            if (i + 1 >= def->size)
                return "string too long";
            d[i] = text[i];
        }
        for (; i < def->size; i++)
            d[i] = '\0';
        return NULL;
    }
    case T_U16:
    case T_INT:
        if (!parseLong(text, &rest, &n) || *rest)
            return "not a number";
        if (n < def->min || n > def->max)
            return "out of range";
        if (def->type == T_U16)
            *(uint16_t *)dst = (uint16_t)n;
        else
            *(int *)dst = (int)n;
        return NULL;
    case T_SIZE: {
        long unit = 1;
        if (!parseLong(text, &rest, &n))
            return "not a size";
        switch (lower((unsigned char)*rest)) {
        case 'g': unit *= 1024; /* fall through */
        case 'm': unit *= 1024; /* fall through */
        case 'k': unit *= 1024; rest++; break;
        default: break;
        }
        if (*rest)
            return "unknown unit";
        if (n < 0 || n > def->max / unit)
            return "out of range";
        *(long *)dst = n * unit;
        return NULL;
    }
    case T_BOOL: {
        static const struct { const char *word; bool value; } words[] = {
            { "yes", true }, { "true", true },   { "on", true },   { "1", true },
            { "no", false }, { "false", false }, { "off", false }, { "0", false },
        };
        for (size_t i = 0; i < sizeof words / sizeof words[0]; i++)
            if (equalNoCase(text, words[i].word)) {
                *(bool *)dst = words[i].value;
                return NULL;
            }
        return "not a boolean";
    }
    case T_ENUM:
        for (int i = 0; def->names[i]; i++)
            if (equalNoCase(text, def->names[i])) {
                *(LogLevel *)dst = (LogLevel)i;
                return NULL;
            }
        return "unknown keyword";
    case T_REAL: {
        double d;
        if (!parseReal(text, &d))
            return "not a number";
        if (d < (double)def->min || d > (double)def->max)
            return "out of range";
        *(double *)dst = d;
        return NULL;
    }
    case T_MAC: {
        uint8_t mac[6], *d = dst;
        for (int i = 0; i < 6; i++) {
            int hi = hexDigit((unsigned char)text[0]);
            int lo = hi < 0 ? -1 : hexDigit((unsigned char)text[1]);
            if (lo < 0 || text[2] != (i < 5 ? ':' : '\0'))
                return "bad address";
            mac[i] = (uint8_t)(hi * 16 + lo);
            text += 3;
        }
        for (int i = 0; i < 6; i++)
            d[i] = mac[i];
        return NULL;
    }
    }
    return "internal error";
}

static const OptDef *findOption(const char *section, const char *name)
{
    for (int i = 0; i < kSchemaCount; i++)
        if (equalNoCase(kSchema[i].section, section) && equalNoCase(kSchema[i].name, name))
            return &kSchema[i];
    return NULL;
}

/* Returns the number of diagnostics issued; the config is always usable. */
static int configLoad(AppConfig *cfg, const char *text, DiagFn diag, void *user)
{
    char line[128], section[32] = "";
    int lineNo = 0, errors = 0;

    for (int i = 0; i < kSchemaCount; i++)
        if (storeValue(cfg, &kSchema[i], kSchema[i].dflt))
            return -1;

    while (*text) {
        const char *problem = NULL;
        size_t n = 0;
        bool quoted = false;
        char *s, *eq;

        lineNo++;
        for (; *text && *text != '\n'; text++) {
            if (*text == '"')
                quoted = !quoted;
            if (!quoted && (*text == ';' || *text == '#')) {
                while (*text && *text != '\n')
                    text++;
                break;
            }
            if (n + 1 < sizeof line)
                line[n++] = *text;
            else
                problem = "line too long";
        }
        if (*text == '\n')
            text++;
        line[n] = '\0';

        s = trim(line);
        if (problem || *s == '\0') {
            /* nothing to do here */
        } else if (*s == '[') {
            for (n = 0, s++; *s && *s != ']' && n + 1 < sizeof section; s++)
                section[n++] = *s;
            section[n] = '\0';
            if (*s != ']')
                problem = "unterminated section";
        } else {
            for (eq = s; *eq && *eq != '='; eq++)
                ;
            if (*eq == '\0') {
                problem = "expected name = value";
            } else {
                const OptDef *def;
                *eq++ = '\0';
                def = findOption(section, trim(s));
                eq = trim(eq);
                if (*eq == '"') {
                    char *q = ++eq;
                    while (*q && *q != '"')
                        q++;
                    *q = '\0';
                }
                problem = def ? storeValue(cfg, def, eq) : "unknown option";
            }
        }
        if (problem) {
            errors++;
            if (diag)
                diag(user, lineNo, problem);
        }
    }
    return errors;
}

/* ----- driver ----------------------------------------------------------- */

struct DiagLog { uint32_t hash; int count, lastLine; };

static void collect(void *user, int line, const char *what)
{
    struct DiagLog *log = user;

    log->count++;
    log->lastLine = line;
    log->hash = log->hash * 31u + (uint32_t)line;
    while (*what)
        log->hash = log->hash * 31u + (unsigned char)*what++;
}

static const char kText[] =
    "# deployment: staging\n"
    "[server]\n"
    "host = \"gw;7.example.net\"   ; quoted separator\n"
    "PORT = 9443\r\n"
    "backlog = 5000\n"
    "keepalive = Off\n"
    "\n"
    "[log]\n"
    "level = Debug\n"
    "file = /var/log/app/current.log\n"
    "rotate_bytes = 256k\n"
    "colour = on\n"
    "[tuning]\n"
    "ratio = 0.625\n"
    "workers = twelve\n"
    "mac = 02:42:aC:11:00:7f\n"
    "just some words\n"
    "[tuning\n"
    "workers = 12\n";

int main(void)
{
    AppConfig cfg;
    struct DiagLog log = { 17, 0, 0 };
    uint32_t h;
    int errors = configLoad(&cfg, "", NULL, NULL);

    if (errors != 0 || cfg.server.port != 8080 || cfg.log.rotate_bytes != 1048576L
        || cfg.tuning.ratio != 0.75 || !cfg.server.keepalive || cfg.log.file[0])
        return 1;

    errors = configLoad(&cfg, kText, collect, &log);
    if (errors != log.count || errors != 5 || log.lastLine != 18)
        return 2;
    if (!equalNoCase(cfg.server.host, "GW;7.example.net") || cfg.log.level != LOG_DEBUG)
        return 3;
    if (cfg.tuning.ratio < 0.6249999 || cfg.tuning.ratio > 0.6250001)
        return 4;

    h = log.hash;
    h = h * 31u + cfg.server.port;
    h = h * 31u + (uint32_t)cfg.server.backlog;
    h = h * 31u + cfg.server.keepalive;
    h = h * 31u + (uint32_t)cfg.log.rotate_bytes;
    h = h * 31u + (uint32_t)cfg.tuning.workers;
    for (int i = 0; i < 6; i++)
        h = h * 31u + cfg.tuning.mac[i];
    for (const char *p = cfg.log.file; *p; p++)
        h = h * 31u + (unsigned char)*p;
    return 5 + (int)(h % 245u);
}
