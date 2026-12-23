/* Reader for a small archive container ("PAK1"), together with the error
 * framework it uses: every fallible function returns a Status, the details
 * are kept in an error record with a context trail, and functions that own
 * resources release them in one place at the end. */

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

/* ---- errors --------------------------------------------------------------- */

#define ERROR_LIST(X)                       \
    X(E_OK, "success")                      \
    X(E_EOF, "unexpected end of file")      \
    X(E_MAGIC, "not an archive")            \
    X(E_VERSION, "unsupported version")     \
    X(E_CRC, "checksum mismatch")           \
    X(E_NOMEM, "out of memory")             \
    X(E_CORRUPT, "corrupt data")            \
    X(E_NOENT, "no such member")            \
    X(E_BUSY, "too many open handles")

#define X(name, text) name,
typedef enum Status { ERROR_LIST(X) E_COUNT } Status;
#undef X

static const char *status_text(Status s)
{
#define X(name, text) case name: return text;
    switch (s) { ERROR_LIST(X) case E_COUNT: break; }
#undef X
    return "?";
}

typedef struct ErrorRecord {
    Status code;
    int depth;
    struct { const char *where; uint32_t detail; } trail[6];
} ErrorRecord;

static ErrorRecord last_error;

static Status error_raise(Status code, const char *where, uint32_t detail)
{
    last_error.code = code;
    last_error.depth = 0;
    last_error.trail[last_error.depth].where = where;
    last_error.trail[last_error.depth++].detail = detail;
    return code;
}

static Status error_wrap(Status code, const char *where, uint32_t detail)
{
    if (last_error.depth < 6) {
        last_error.trail[last_error.depth].where = where;
        last_error.trail[last_error.depth++].detail = detail;
    }
    return code;
}

#define THROW(code, detail) do { status = error_raise(code, __func__, detail); goto cleanup; } while (0)
#define CHECK(expr, detail)                                             \
    do {                                                                \
        status = (expr);                                                \
        if (status != E_OK) {                                           \
            error_wrap(status, __func__, detail);                       \
            goto cleanup;                                               \
        }                                                               \
    } while (0)

/* ---- resources: a counting buffer pool and "files" ----------------------------- */

#define POOL_BUFS 4
#define BUF_SIZE  256
static uint8_t pool_mem[POOL_BUFS][BUF_SIZE];
static bool pool_used[POOL_BUFS];
static int pool_live, files_live, fail_alloc_after = -1;

static uint8_t *pool_get(size_t size)
{
    if (size > BUF_SIZE || fail_alloc_after == 0)
        return NULL;
    if (fail_alloc_after > 0)
        fail_alloc_after--;
    for (int i = 0; i < POOL_BUFS; i++)
        if (!pool_used[i]) {
            pool_used[i] = true;
            pool_live++;
            return pool_mem[i];
        }
    return NULL;
}

static void pool_put(uint8_t *p)
{
    for (int i = 0; p != NULL && i < POOL_BUFS; i++)
        if (p == pool_mem[i]) {
            pool_used[i] = false;
            pool_live--;
        }
}

typedef struct File { const uint8_t *data; size_t size, pos; bool open; } File;
static File file_table[2];

static Status file_open(File **out, const uint8_t *image, size_t size)
{
    for (int i = 0; i < 2; i++)
        if (!file_table[i].open) {
            file_table[i] = (File){ image, size, 0, true };
            files_live++;
            *out = &file_table[i];
            return E_OK;
        }
    return error_raise(E_BUSY, __func__, 2);
}

static void file_close(File *f)
{
    if (f) {
        f->open = false;
        files_live--;
    }
}

static Status file_read(File *f, void *buf, size_t n)
{
    uint8_t *d = buf;
    if (n > f->size - f->pos)
        return error_raise(E_EOF, __func__, (uint32_t)f->pos);
    while (n-- > 0)
        *d++ = f->data[f->pos++];
    return E_OK;
}

static Status file_seek(File *f, uint32_t pos)
{
    if (pos > f->size)
        return error_raise(E_EOF, __func__, pos);
    f->pos = pos;
    return E_OK;
}

/* ---- container format -------------------------------------------------------------
 * header: "PAK1" u16 version u16 count
 * member: u8 name_len, u8 method, u16 stored, u16 size, u32 crc, name, data */

enum { STORED = 0, PACKBITS = 1 };

typedef struct Member { char name[17]; uint8_t method; uint16_t stored, size; uint32_t crc; } Member;

static uint16_t le16(const uint8_t *p) { return (uint16_t)(p[0] | p[1] << 8); }
static uint32_t le32(const uint8_t *p) { return le16(p) | (uint32_t)le16(p + 2) << 16; }

static uint32_t crc32_of(const uint8_t *p, size_t n)
{
    uint32_t c = 0xFFFFFFFFu;
    while (n--) {
        c ^= *p++;
        for (int k = 0; k < 8; k++)
            c = c >> 1 ^ (0xEDB88320u & (0u - (c & 1u)));
    }
    return ~c;
}

static Status read_header(File *f, uint16_t *count)
{
    uint8_t h[8];
    Status status;

    CHECK(file_read(f, h, sizeof h), 0);
    if (h[0] != 'P' || h[1] != 'A' || h[2] != 'K' || h[3] != '1')
        THROW(E_MAGIC, h[0]);
    if (le16(h + 4) != 2)
        THROW(E_VERSION, le16(h + 4));
    *count = le16(h + 6);
cleanup:
    return status;
}

static Status read_member(File *f, Member *m)
{
    uint8_t h[10];
    Status status;

    CHECK(file_read(f, h, sizeof h), 0);
    if (h[0] == 0 || h[0] >= sizeof m->name || h[1] > PACKBITS)
        THROW(E_CORRUPT, h[0]);
    m->method = h[1];
    m->stored = le16(h + 2);
    m->size = le16(h + 4);
    m->crc = le32(h + 6);
    CHECK(file_read(f, m->name, h[0]), 1);
    m->name[h[0]] = '\0';
cleanup:
    return status;
}

static Status unpackbits(const uint8_t *in, size_t n, uint8_t *out, size_t want)
{
    size_t i = 0, o = 0;
    Status status = E_OK;

    while (i < n) {
        unsigned c = in[i++];
        size_t run = c < 128 ? c + 1 : 257 - c;
        if (c == 128)
            continue;
        if (run > want - o || (c < 128 ? run : 1) > n - i)
            THROW(E_CORRUPT, (uint32_t)i);
        for (size_t k = 0; k < run; k++)
            out[o++] = c < 128 ? in[i++] : in[i];
        i += c > 128;
    }
    if (o != want)
        THROW(E_CORRUPT, (uint32_t)o);
cleanup:
    return status;
}

static bool name_eq(const char *a, const char *b)
{
    while (*a && *a == *b)
        a++, b++;
    return *a == *b;
}

/* On success the caller owns *data. */
static Status archive_extract(const uint8_t *image, size_t size, const char *name,
                              uint8_t **data, size_t *len)
{
    File *f = NULL;
    uint8_t *packed = NULL, *plain = NULL;
    uint16_t count = 0;
    Member m;
    Status status;

    *data = NULL;
    CHECK(file_open(&f, image, size), 0);
    CHECK(read_header(f, &count), 0);
    for (unsigned i = 0;; i++) {
        if (i == count)
            THROW(E_NOENT, count);
        CHECK(read_member(f, &m), i);
        if (name_eq(m.name, name))
            break;
        CHECK(file_seek(f, (uint32_t)f->pos + m.stored), i);
    }

    if ((plain = pool_get(m.size)) == NULL)
        THROW(E_NOMEM, m.size);
    if (m.method == STORED) {
        if (m.stored != m.size)
            THROW(E_CORRUPT, m.stored);
        CHECK(file_read(f, plain, m.size), 1);
    } else {
        if ((packed = pool_get(m.stored)) == NULL)
            THROW(E_NOMEM, m.stored);
        CHECK(file_read(f, packed, m.stored), 2);
        CHECK(unpackbits(packed, m.stored, plain, m.size), 3);
    }
    if (crc32_of(plain, m.size) != m.crc)
        THROW(E_CRC, m.crc >> 16);

    *data = plain;
    *len = m.size;
    plain = NULL;                       /* handed over */
cleanup:
    pool_put(packed);
    pool_put(plain);
    file_close(f);
    return status;
}

/* ---- building test images ------------------------------------------------------------ */

typedef struct Image { uint8_t b[512]; size_t n; } Image;

static void add8(Image *im, unsigned v) { im->b[im->n++] = (uint8_t)v; }
static void add16(Image *im, unsigned v) { add8(im, v); add8(im, v >> 8); }
static void add_member(Image *im, const char *name, uint8_t method,
                       const uint8_t *data, size_t stored, size_t size, uint32_t crc)
{
    size_t n = 0;
    while (name[n])
        n++;
    add8(im, (unsigned)n);
    add8(im, method);
    add16(im, (unsigned)stored);
    add16(im, (unsigned)size);
    add16(im, crc & 0xFFFF);
    add16(im, crc >> 16);
    while (*name)
        add8(im, (unsigned char)*name++);
    while (stored--)
        add8(im, *data++);
}

static void build(Image *im)
{
    static const uint8_t text[] = "It was a bright cold day in April.\n";
    static const uint8_t packed[] = { 2, 'a', 'b', 'c', 0x81, '-', 128, 0, '!', 0xFE, 'z' };
    uint8_t expect[135];
    size_t n = 0;

    expect[n++] = 'a'; expect[n++] = 'b'; expect[n++] = 'c';
    while (n < 131)
        expect[n++] = '-';
    expect[n++] = '!';
    while (n < sizeof expect)
        expect[n++] = 'z';
    im->n = 0;
    add8(im, 'P'); add8(im, 'A'); add8(im, 'K'); add8(im, '1');
    add16(im, 2);
    add16(im, 3);
    add_member(im, "novel.txt", STORED, text, sizeof text - 1, sizeof text - 1, crc32_of(text, sizeof text - 1));
    add_member(im, "banner", PACKBITS, packed, sizeof packed, sizeof expect, crc32_of(expect, sizeof expect));
    add_member(im, "huge", STORED, text, 4, 4000, 0);
}

int main(void)
{
    static Image im;
    uint32_t h = 2166136261u;
    uint8_t *data;
    size_t len = 0;
    int checks = 0;

    build(&im);
    if (crc32_of((const uint8_t *)"123456789", 9) != 0xCBF43926u)
        return 1;

    checks += archive_extract(im.b, im.n, "novel.txt", &data, &len) == E_OK && len == 35 && data[7] == 'a';
    pool_put(data);
    checks += archive_extract(im.b, im.n, "banner", &data, &len) == E_OK && len == 135 && data[131] == '!';
    pool_put(data);
    checks += archive_extract(im.b, im.n, "missing", &data, &len) == E_NOENT;
    checks += archive_extract(im.b, im.n, "huge", &data, &len) == E_NOMEM;
    checks += pool_live == 0 && files_live == 0;

    fail_alloc_after = 1;               /* the second buffer is refused */
    checks += archive_extract(im.b, im.n, "banner", &data, &len) == E_NOMEM && pool_live == 0;
    fail_alloc_after = -1;

    /* every truncation and every single-byte corruption must be survived */
    for (size_t cut = 0; cut < im.n; cut++) {
        Status s = archive_extract(im.b, cut, "banner", &data, &len);
        pool_put(data);
        h = (h ^ (uint32_t)s ^ (uint32_t)last_error.depth << 8) * 16777619u;
    }
    for (size_t at = 0; at < im.n; at++) {
        im.b[at] ^= 0x15;
        Status s = archive_extract(im.b, im.n, "banner", &data, &len);
        pool_put(data);
        im.b[at] ^= 0x15;
        h = (h ^ (uint32_t)s) * 16777619u;
        if (s != E_OK)
            for (int i = 0; i < last_error.depth; i++) {
                h = (h ^ last_error.trail[i].detail) * 16777619u;
                h = (h ^ (unsigned char)last_error.trail[i].where[5]) * 16777619u;
            }
        h = (h ^ (unsigned char)status_text(s)[3]) * 16777619u;
    }
    checks += pool_live == 0 && files_live == 0;
    checks += archive_extract(im.b, im.n, "banner", &data, &len) == E_OK;
    pool_put(data);
    if (checks != 8)
        return 1 + checks;
    return 10 + (int)((h ^ h >> 16) % 240u);
}
