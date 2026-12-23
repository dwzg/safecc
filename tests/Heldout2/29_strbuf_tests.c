/*
 * Unit tests for a string-builder library, with the little harness that runs
 * them: suites with fixtures, assertions that end the current test, and a
 * summary.
 */
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ===== library under test ================================================= */

/* Memory comes from a hook so that tests can make it fail. */
typedef struct sb_allocator {
    void *(*resize)(void *ctx, void *old, size_t old_size, size_t new_size);
    void *ctx;
} sb_allocator;

typedef struct strbuf {
    char *data;                 /* always terminated when cap > 0 */
    size_t len, cap;
    bool failed;                /* sticky */
    const sb_allocator *alloc;
} strbuf;

static size_t sb_strlen(const char *s)
{
    size_t n = 0;
    while (s[n]) n++;
    return n;
}

static void sb_copy(char *restrict d, const char *restrict s, size_t n)
{
    while (n--) *d++ = *s++;
}

/* both within the same buffer */
static void sb_move(char *d, const char *s, size_t n)
{
    if (d < s) {
        while (n--) *d++ = *s++;
    } else {
        while (n--) d[n] = s[n];
    }
}

static void sb_init(strbuf *b, const sb_allocator *a) { *b = (strbuf){ .alloc = a }; }

static void sb_free(strbuf *b)
{
    if (b->data) b->alloc->resize(b->alloc->ctx, b->data, b->cap, 0);
    sb_init(b, b->alloc);
}

static bool sb_reserve(strbuf *b, size_t extra)
{
    if (b->failed) return false;
    if (b->len + extra + 1 <= b->cap) return true;
    size_t cap = b->cap ? b->cap : 16;
    while (cap < b->len + extra + 1) cap += cap / 2;
    char *p = b->alloc->resize(b->alloc->ctx, b->data, b->cap, cap);
    if (!p) {
        b->failed = true;
        return false;
    }
    b->data = p;
    b->cap = cap;
    return true;
}

/* `s` may point into the buffer itself. */
static bool sb_insert(strbuf *b, size_t at, const char *s, size_t n)
{
    size_t self = SIZE_MAX;
    if (at > b->len) return false;
    if (b->data && b->len)
        for (size_t i = 0; i < b->len; i++)
            if (s == b->data + i) self = i;
    if (!sb_reserve(b, n)) return false;
    sb_move(b->data + at + n, b->data + at, b->len - at);
    if (self == SIZE_MAX) {
        sb_copy(b->data + at, s, n);
    } else {                    /* the source may have been split by the gap */
        for (size_t i = 0; i < n; i++) {
            size_t from = self + i;
            b->data[at + i] = b->data[from < at ? from : from + n];
        }
    }
    b->len += n;
    b->data[b->len] = '\0';
    return true;
}

static bool sb_puts(strbuf *b, const char *s) { return sb_insert(b, b->len, s, sb_strlen(s)); }
static bool sb_putc(strbuf *b, char c) { return sb_insert(b, b->len, &c, 1); }

static void sb_remove(strbuf *b, size_t at, size_t n)
{
    if (at >= b->len) return;
    if (n > b->len - at) n = b->len - at;
    sb_move(b->data + at, b->data + at + n, b->len - at - n + 1);
    b->len -= n;
}

static size_t sb_find(const strbuf *b, const char *needle, size_t from)
{
    size_t n = sb_strlen(needle);
    for (; from + n <= b->len; from++) {
        size_t i = 0;
        while (i < n && b->data[from + i] == needle[i]) i++;
        if (i == n) return from;
    }
    return SIZE_MAX;
}

static int sb_replace_all(strbuf *b, const char *from, const char *to)
{
    size_t nf = sb_strlen(from), nt = sb_strlen(to), at = 0;
    int count = 0;
    if (nf == 0) return 0;
    while ((at = sb_find(b, from, at)) != SIZE_MAX) {
        if (!sb_insert(b, at, to, nt)) return -1;
        sb_remove(b, at + nt, nf);
        at += nt;
        count++;
    }
    return count;
}

/* Joins a NULL-terminated argument list. */
static bool sb_join(strbuf *b, const char *sep, ...)
{
    va_list ap;
    const char *s;
    bool first = true, ok = true;
    va_start(ap, sep);
    while (ok && (s = va_arg(ap, const char *)) != NULL) {
        ok = (first || sb_puts(b, sep)) && sb_puts(b, s);
        first = false;
    }
    va_end(ap);
    return ok;
}

/* ===== harness ============================================================= */

typedef struct test_context {
    const char *name;
    int assertions;
    bool failed;
    int line;
} test_context;

typedef struct test_case {
    const char *name;
    void (*run)(test_context *tc, void *fixture);
} test_case;

typedef struct test_suite {
    const char *name;
    void *fixture;
    void (*setup)(void *fixture);
    bool (*teardown)(void *fixture);    /* false: the test left a mess */
    const test_case *cases;
    size_t ncases;
} test_suite;

typedef struct test_summary { int run, failed, assertions; uint32_t signature; } test_summary;

#define ASSERT(cond)                                    \
    do {                                                \
        tc->assertions++;                               \
        if (!(cond)) {                                  \
            tc->failed = true;                          \
            tc->line = __LINE__;                        \
            return;                                     \
        }                                               \
    } while (0)
#define ASSERT_STR(buf, want) ASSERT(str_same((buf)->data, want) && (buf)->len == sizeof(want) - 1)
#define TEST(fn) static void fn(test_context *tc, void *fixture)
#define CASE(fn) { #fn, fn }
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

static bool str_same(const char *a, const char *b)
{
    if (!a) return false;
    while (*a && *a == *b) a++, b++;
    return *a == *b;
}

static void run_suite(const test_suite *s, test_summary *sum)
{
    for (size_t i = 0; i < s->ncases; i++) {
        test_context tc = { .name = s->cases[i].name };
        s->setup(s->fixture);
        s->cases[i].run(&tc, s->fixture);
        if (!s->teardown(s->fixture)) tc.failed = true;
        sum->run++;
        sum->failed += tc.failed;
        sum->assertions += tc.assertions;
        for (const char *p = tc.name; *p; p++)
            sum->signature = sum->signature * 31 + (unsigned char)*p;
        sum->signature = sum->signature * 31 + (uint32_t)tc.assertions * (tc.failed ? 7u : 3u);
    }
}

/* ===== fixture ================================================================ */

/* A bump allocator that moves the block on every resize and counts. */
typedef struct buffer_fixture {
    char arena[4096];
    size_t used;
    int budget;                 /* resizes left before failure; < 0: no limit */
    int live;
    int resizes;
    sb_allocator alloc;
    strbuf sb;
} buffer_fixture;

static void *arena_resize(void *ctx, void *old, size_t old_size, size_t new_size)
{
    buffer_fixture *f = ctx;
    if (new_size == 0) {
        f->live--;
        return NULL;
    }
    if (f->budget == 0 || new_size > sizeof f->arena - f->used) return NULL;
    if (f->budget > 0) f->budget--;
    char *p = f->arena + f->used;
    f->used += new_size;
    f->resizes++;
    if (old) {
        sb_copy(p, old, old_size);
        for (size_t i = 0; i < old_size; i++) ((char *)old)[i] = '#';   /* catch stale pointers */
    } else {
        f->live++;
    }
    return p;
}

static void buffer_setup(void *fixture)
{
    buffer_fixture *f = fixture;
    f->used = 0;
    f->budget = -1;
    f->live = f->resizes = 0;
    f->alloc = (sb_allocator){ arena_resize, f };
    sb_init(&f->sb, &f->alloc);
}

static bool buffer_teardown(void *fixture)
{
    buffer_fixture *f = fixture;
    sb_free(&f->sb);
    return f->live == 0;
}

/* ===== tests =================================================================== */

TEST(starts_empty)
{
    buffer_fixture *f = fixture;
    ASSERT(f->sb.len == 0 && f->sb.data == NULL);
    ASSERT(sb_find(&f->sb, "a", 0) == SIZE_MAX);
}

TEST(appends_and_grows)
{
    buffer_fixture *f = fixture;
    for (int i = 0; i < 100; i++) {
        ASSERT(sb_putc(&f->sb, (char)('a' + i % 26)));
        ASSERT(f->sb.len == (size_t)i + 1 && f->sb.data[f->sb.len] == '\0');
    }
    ASSERT(f->resizes == 6);            /* 16 24 36 54 81 121 */
    ASSERT(f->sb.data[99] == 'v');
}

TEST(inserts_in_the_middle)
{
    buffer_fixture *f = fixture;
    ASSERT(sb_puts(&f->sb, "held"));
    ASSERT(sb_insert(&f->sb, 3, "lo wor", 6));
    ASSERT_STR(&f->sb, "hello word");
    ASSERT(!sb_insert(&f->sb, 11, "x", 1));
}

TEST(inserts_part_of_itself)
{
    buffer_fixture *f = fixture;
    ASSERT(sb_puts(&f->sb, "abcdefghijkl"));
    ASSERT(sb_insert(&f->sb, 4, f->sb.data + 2, 5));    /* also reallocates */
    ASSERT_STR(&f->sb, "abcdcdefgefghijkl");
    ASSERT(sb_insert(&f->sb, f->sb.len, f->sb.data, 4));
    ASSERT_STR(&f->sb, "abcdcdefgefghijklabcd");
}

TEST(replaces)
{
    buffer_fixture *f = fixture;
    ASSERT(sb_puts(&f->sb, "a-b--c"));
    ASSERT(sb_replace_all(&f->sb, "-", "<->") == 3);
    ASSERT_STR(&f->sb, "a<->b<-><->c");
    ASSERT(sb_replace_all(&f->sb, "<->", "") == 3);
    ASSERT_STR(&f->sb, "abc");
    ASSERT(sb_replace_all(&f->sb, "", "x") == 0);
}

TEST(joins)
{
    buffer_fixture *f = fixture;
    ASSERT(sb_join(&f->sb, ", ", "red", "green", "", "blue", (const char *)NULL));
    ASSERT_STR(&f->sb, "red, green, , blue");
    sb_remove(&f->sb, 10, 100);
    ASSERT_STR(&f->sb, "red, green");
}

TEST(failure_is_sticky)
{
    buffer_fixture *f = fixture;
    f->budget = 1;
    ASSERT(sb_puts(&f->sb, "0123456789"));
    ASSERT(!sb_puts(&f->sb, "0123456789"));
    ASSERT(f->sb.failed && !sb_putc(&f->sb, 'x'));
    ASSERT_STR(&f->sb, "0123456789");
}

/* The harness must notice failures, too. */
TEST(fails_on_purpose) { (void)fixture; ASSERT(1 + 1 == 2); ASSERT(1 + 1 == 3); ASSERT(true); }
TEST(leaks_on_purpose) { buffer_fixture *f = fixture; ASSERT(sb_puts(&f->sb, "x")); sb_init(&f->sb, &f->alloc); }

int main(void)
{
    static buffer_fixture fixture;
    static const test_case good[] = {
        CASE(starts_empty), CASE(appends_and_grows), CASE(inserts_in_the_middle),
        CASE(inserts_part_of_itself), CASE(replaces), CASE(joins), CASE(failure_is_sticky),
    };
    static const test_case bad[] = { CASE(fails_on_purpose), CASE(leaks_on_purpose) };
    const test_suite suites[] = {
        { "strbuf", &fixture, buffer_setup, buffer_teardown, good, COUNT(good) },
        { "harness", &fixture, buffer_setup, buffer_teardown, bad, COUNT(bad) },
    };
    test_summary sum[2] = { { 0, 0, 0, 1 }, { 0, 0, 0, 1 } };

    for (size_t i = 0; i < COUNT(suites); i++) run_suite(&suites[i], &sum[i]);
    if (sum[0].failed) return sum[0].failed;
    if (sum[1].failed != 2 || sum[1].run != 2 || sum[1].assertions != 3) return 10;
    return 11 + (int)((sum[0].signature + sum[1].signature + (uint32_t)sum[0].assertions) % 239u);
}
