/* ===========================================================================
 * sbuf.h - growable string builder on a caller supplied allocator
 * ======================================================================== */
#ifndef SBUF_H
#define SBUF_H

#include <stddef.h>
#include <stdarg.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SBUF_VERSION_MAJOR 2
#define SBUF_VERSION_MINOR 1
#define SBUF_VERSION_PATCH 3
#define SBUF_VERSION \
    (SBUF_VERSION_MAJOR * 10000 + SBUF_VERSION_MINOR * 100 + SBUF_VERSION_PATCH)

#ifndef SBUF_API
#  define SBUF_API extern
#endif

/** Result codes.  Zero is success, errors are negative. */
typedef enum sbuf_status {
    SBUF_OK        =  0,
    SBUF_E_NOMEM   = -1,
    SBUF_E_RANGE   = -2,
    SBUF_E_INVALID = -3
} sbuf_status;

/** Memory hooks.  `resize(ctx, NULL, 0, n)` allocates, `n == 0` frees. */
typedef struct sbuf_allocator {
    void *(*resize)(void *ctx, void *ptr, size_t old_size, size_t new_size);
    void *ctx;
} sbuf_allocator;

/** Opaque builder handle. */
typedef struct sbuf sbuf;

SBUF_API int         sbuf_version(void);
SBUF_API const char *sbuf_strerror(sbuf_status status);

SBUF_API sbuf_status sbuf_create(sbuf **out, const sbuf_allocator *alloc);
SBUF_API void        sbuf_destroy(sbuf *sb);

SBUF_API const char *sbuf_cstr(const sbuf *sb);
SBUF_API size_t      sbuf_length(const sbuf *sb);
SBUF_API sbuf_status sbuf_error(const sbuf *sb);

SBUF_API sbuf_status sbuf_append(sbuf *sb, const char *text);
SBUF_API sbuf_status sbuf_append_n(sbuf *sb, const char *text, size_t n);
SBUF_API sbuf_status sbuf_append_char(sbuf *sb, char c, size_t count);
SBUF_API sbuf_status sbuf_append_int(sbuf *sb, long long value, int base);
SBUF_API sbuf_status sbuf_append_all(sbuf *sb, ...);    /* NULL terminated */
SBUF_API sbuf_status sbuf_insert(sbuf *sb, size_t pos, const char *text);
SBUF_API sbuf_status sbuf_erase(sbuf *sb, size_t pos, size_t n);
SBUF_API size_t      sbuf_find(const sbuf *sb, const char *needle, size_t from);
SBUF_API sbuf_status sbuf_replace(sbuf *sb, const char *from, const char *to);

/** Returned by sbuf_find() when there is no match. */
#define SBUF_NPOS ((size_t)-1)

#ifdef __cplusplus
}
#endif

#endif /* SBUF_H */

/* ===========================================================================
 * sbuf.c
 * ======================================================================== */

#define SBUF_MIN_CAPACITY 16u

struct sbuf {
    sbuf_allocator alloc;
    char          *data;
    size_t         len;
    size_t         cap;       /* including the terminating zero */
    sbuf_status    err;       /* sticky */
};

static size_t sbuf__strlen(const char *s)
{
    const char *p = s;
    while (*p)
        ++p;
    return (size_t)(p - s);
}

static void sbuf__move(char *dst, const char *src, size_t n, int up)
{
    size_t i;
    if (up) {
        for (i = n; i > 0; --i)
            dst[i - 1] = src[i - 1];
    } else {
        for (i = 0; i < n; ++i)
            dst[i] = src[i];
    }
}

static sbuf_status sbuf__fail(sbuf *sb, sbuf_status st)
{
    if (sb->err == SBUF_OK)
        sb->err = st;
    return st;
}

static sbuf_status sbuf__reserve(sbuf *sb, size_t extra)
{
    size_t need, cap;
    char *p;

    if (sb->err != SBUF_OK)
        return sb->err;
    if (extra > (size_t)-1 - sb->len - 1)
        return sbuf__fail(sb, SBUF_E_RANGE);
    need = sb->len + extra + 1;
    if (need <= sb->cap)
        return SBUF_OK;
    cap = sb->cap ? sb->cap : SBUF_MIN_CAPACITY;
    while (cap < need) {
        if (cap > (size_t)-1 / 2) {
            cap = need;
            break;
        }
        cap *= 2;
    }
    p = sb->alloc.resize(sb->alloc.ctx, sb->data, sb->cap, cap);
    if (p == NULL)
        return sbuf__fail(sb, SBUF_E_NOMEM);
    if (sb->data == NULL)
        p[0] = '\0';
    sb->data = p;
    sb->cap = cap;
    return SBUF_OK;
}

int sbuf_version(void)
{
    return SBUF_VERSION;
}

const char *sbuf_strerror(sbuf_status status)
{
    switch (status) {
    case SBUF_OK:        return "success";
    case SBUF_E_NOMEM:   return "out of memory";
    case SBUF_E_RANGE:   return "value out of range";
    case SBUF_E_INVALID: return "invalid argument";
    }
    return "unknown error";
}

sbuf_status sbuf_create(sbuf **out, const sbuf_allocator *alloc)
{
    sbuf *sb;

    if (out == NULL || alloc == NULL || alloc->resize == NULL)
        return SBUF_E_INVALID;
    sb = alloc->resize(alloc->ctx, NULL, 0, sizeof *sb);
    if (sb == NULL)
        return SBUF_E_NOMEM;
    sb->alloc = *alloc;
    sb->data = NULL;
    sb->len = 0;
    sb->cap = 0;
    sb->err = SBUF_OK;
    *out = sb;
    return SBUF_OK;
}

void sbuf_destroy(sbuf *sb)
{
    sbuf_allocator a;

    if (sb == NULL)
        return;
    a = sb->alloc;
    if (sb->data != NULL)
        a.resize(a.ctx, sb->data, sb->cap, 0);
    a.resize(a.ctx, sb, sizeof *sb, 0);
}

const char *sbuf_cstr(const sbuf *sb)
{
    return sb->data ? sb->data : "";
}

size_t sbuf_length(const sbuf *sb)
{
    return sb->len;
}

sbuf_status sbuf_error(const sbuf *sb)
{
    return sb->err;
}

sbuf_status sbuf_append_n(sbuf *sb, const char *text, size_t n)
{
    sbuf_status st = sbuf__reserve(sb, n);
    if (st != SBUF_OK)
        return st;
    sbuf__move(sb->data + sb->len, text, n, 0);
    sb->len += n;
    sb->data[sb->len] = '\0';
    return SBUF_OK;
}

sbuf_status sbuf_append(sbuf *sb, const char *text)
{
    if (text == NULL)
        return sbuf__fail(sb, SBUF_E_INVALID);
    return sbuf_append_n(sb, text, sbuf__strlen(text));
}

sbuf_status sbuf_append_char(sbuf *sb, char c, size_t count)
{
    sbuf_status st = sbuf__reserve(sb, count);
    if (st != SBUF_OK)
        return st;
    while (count-- > 0)
        sb->data[sb->len++] = c;
    sb->data[sb->len] = '\0';
    return SBUF_OK;
}

sbuf_status sbuf_append_int(sbuf *sb, long long value, int base)
{
    char tmp[sizeof(long long) * 8 + 1];
    size_t i = sizeof tmp;
    unsigned long long u;

    if (base < 2 || base > 36)
        return sbuf__fail(sb, SBUF_E_INVALID);
    u = value < 0 ? 0ULL - (unsigned long long)value : (unsigned long long)value;
    do {
        tmp[--i] = "0123456789abcdefghijklmnopqrstuvwxyz"[u % (unsigned)base];
        u /= (unsigned)base;
    } while (u != 0);
    if (value < 0)
        tmp[--i] = '-';
    return sbuf_append_n(sb, tmp + i, sizeof tmp - i);
}

sbuf_status sbuf_append_all(sbuf *sb, ...)
{
    va_list ap;
    const char *s;
    sbuf_status st = SBUF_OK;

    va_start(ap, sb);
    while (st == SBUF_OK && (s = va_arg(ap, const char *)) != NULL)
        st = sbuf_append(sb, s);
    va_end(ap);
    return st;
}

sbuf_status sbuf_insert(sbuf *sb, size_t pos, const char *text)
{
    size_t n;
    sbuf_status st;

    if (text == NULL)
        return sbuf__fail(sb, SBUF_E_INVALID);
    if (pos > sb->len)
        return sbuf__fail(sb, SBUF_E_RANGE);
    n = sbuf__strlen(text);
    st = sbuf__reserve(sb, n);
    if (st != SBUF_OK)
        return st;
    sbuf__move(sb->data + pos + n, sb->data + pos, sb->len - pos + 1, 1);
    sbuf__move(sb->data + pos, text, n, 0);
    sb->len += n;
    return SBUF_OK;
}

sbuf_status sbuf_erase(sbuf *sb, size_t pos, size_t n)
{
    if (sb->err != SBUF_OK)
        return sb->err;
    if (pos > sb->len)
        return sbuf__fail(sb, SBUF_E_RANGE);
    if (sb->data == NULL)
        return SBUF_OK;
    if (n > sb->len - pos)
        n = sb->len - pos;
    sbuf__move(sb->data + pos, sb->data + pos + n, sb->len - pos - n + 1, 0);
    sb->len -= n;
    return SBUF_OK;
}

size_t sbuf_find(const sbuf *sb, const char *needle, size_t from)
{
    size_t n = sbuf__strlen(needle);
    size_t i, j;

    for (i = from; i <= sb->len && n <= sb->len - i; ++i) {
        for (j = 0; j < n && sb->data[i + j] == needle[j]; ++j)
            ;
        if (j == n)
            return i;
    }
    return SBUF_NPOS;
}

sbuf_status sbuf_replace(sbuf *sb, const char *from, const char *to)
{
    size_t at = 0, nfrom, nto;

    if (from == NULL || to == NULL || *from == '\0')
        return sbuf__fail(sb, SBUF_E_INVALID);
    nfrom = sbuf__strlen(from);
    nto = sbuf__strlen(to);
    while (sb->err == SBUF_OK && (at = sbuf_find(sb, from, at)) != SBUF_NPOS) {
        sbuf_erase(sb, at, nfrom);
        sbuf_insert(sb, at, to);
        at += nto;
    }
    return sb->err;
}

/* ===========================================================================
 * example.c
 * ======================================================================== */

#include <stdalign.h>

/* A bump arena: frees nothing, but can grow the last block in place. */
struct arena {
    size_t used;
    size_t limit;
    int    calls;
    alignas(max_align_t) unsigned char mem[1024];
};

static void *arena_resize(void *ctx, void *ptr, size_t old_size, size_t new_size)
{
    struct arena *a = ctx;
    size_t align = alignof(max_align_t);
    unsigned char *p;
    size_t i;

    a->calls++;
    if (new_size == 0)
        return NULL;
    new_size = (new_size + align - 1) / align * align;
    if (new_size > a->limit - a->used)
        return NULL;
    p = a->mem + a->used;
    a->used += new_size;
    for (i = 0; i < old_size; ++i)
        p[i] = ((unsigned char *)ptr)[i];
    return p;
}

static unsigned hash(const char *s)
{
    unsigned h = 5381;
    while (*s)
        h = h * 33 + (unsigned char)*s++;
    return h & 0xffffu;
}

int main(void)
{
    static struct arena arena = { .limit = sizeof arena.mem };
    sbuf_allocator alloc = { arena_resize, &arena };
    sbuf *sb = NULL, *small = NULL;
    unsigned result = 0;

    if (sbuf_version() < 20100 || sbuf_create(&sb, &alloc) != SBUF_OK)
        return 1;

    sbuf_append(sb, "SELECT * FROM t WHERE id=");
    sbuf_append_int(sb, -42, 10);
    sbuf_append_all(sb, " AND ", "name", "='", "x", "'", (const char *)NULL);
    sbuf_insert(sb, 7, "/*c*/ ");
    sbuf_replace(sb, "*", "**");
    sbuf_append_char(sb, ';', 3);
    sbuf_append_int(sb, 255, 16);
    if (sbuf_error(sb) != SBUF_OK)
        return 2;
    result = hash(sbuf_cstr(sb)) + (unsigned)sbuf_length(sb);

    /* errors stick to the builder */
    if (sbuf_insert(sb, 10000, "x") != SBUF_E_RANGE)
        return 3;
    if (sbuf_append(sb, "ignored") != SBUF_E_RANGE)
        return 4;
    result += hash(sbuf_strerror(sbuf_error(sb)));
    sbuf_destroy(sb);

    /* run the arena dry */
    if (sbuf_create(&small, &alloc) != SBUF_OK)
        return 5;
    while (sbuf_append(small, "0123456789") == SBUF_OK)
        result += 3;
    if (sbuf_error(small) != SBUF_E_NOMEM)
        return 6;
    result += (unsigned)sbuf_find(small, "9012", 15);
    sbuf_destroy(small);

    return (int)(result % 256u);
}
