/* Two-level segregated fit allocator (Masmano et al., 2004).
 *
 * Free blocks are kept in lists by size class; two levels of bitmaps make
 * allocation and release constant time.  Sizes and links are 32-bit offsets
 * into the pool, so the layout is the same on every target. */

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdalign.h>

#define ALIGN_LOG2   3
#define ALIGNMENT    (1u << ALIGN_LOG2)
#define SL_LOG2      4
#define SL_COUNT     (1u << SL_LOG2)
#define FL_SHIFT     (SL_LOG2 + ALIGN_LOG2)
#define FL_COUNT     12
#define SMALL_LIMIT  (1u << FL_SHIFT)

#define BLOCK_FREE       1u
#define BLOCK_PREV_FREE  2u
#define SIZE_MASK        (~(uint32_t)(ALIGNMENT - 1))
#define NO_BLOCK         UINT32_MAX

/* The pool is an array of words.  A block starts with two header words; the
 * two links lie in the payload and exist in free blocks only. */
enum { PREV_PHYS, SIZE_FLAGS, NEXT_FREE, PREV_FREE, SENTINEL_WORDS };

#define HEADER_SIZE  8u
#define MIN_PAYLOAD  8u

typedef struct {
    uint32_t fl_bitmap;
    uint32_t sl_bitmap[FL_COUNT];
    uint32_t heads[FL_COUNT][SL_COUNT];
    uint32_t *pool;
    uint32_t pool_size;         /* in bytes */
} Tlsf;

/* ------------------------------------------------------------ bit tricks */

static unsigned floor_log2(uint32_t x)
{
    unsigned r = 0;
    if (x >> 16) { x >>= 16; r += 16; }
    if (x >> 8)  { x >>= 8;  r += 8; }
    if (x >> 4)  { x >>= 4;  r += 4; }
    if (x >> 2)  { x >>= 2;  r += 2; }
    return r + (x >> 1);
}

static unsigned lowest_bit(uint32_t x) { return floor_log2(x & (0u - x)); }

/* ----------------------------------------------------------------- blocks */

static uint32_t *block_at(const Tlsf *t, uint32_t off)
{
    return t->pool + off / sizeof(uint32_t);
}

static void *payload(const Tlsf *t, uint32_t off)
{
    return block_at(t, off + HEADER_SIZE);
}

static uint32_t block_of(const Tlsf *t, const void *p)
{
    return (uint32_t)((const unsigned char *)p - (const unsigned char *)t->pool) - HEADER_SIZE;
}

static uint32_t block_size(const uint32_t *b) { return b[SIZE_FLAGS] & SIZE_MASK; }

static uint32_t next_phys(const Tlsf *t, uint32_t off)
{
    return off + HEADER_SIZE + block_size(block_at(t, off));
}

static void mapping(uint32_t size, unsigned *fl, unsigned *sl)
{
    if (size < SMALL_LIMIT) {
        *fl = 0;
        *sl = size / (SMALL_LIMIT / SL_COUNT);
    } else {
        unsigned log = floor_log2(size);
        *sl = (size >> (log - SL_LOG2)) ^ SL_COUNT;
        *fl = log - FL_SHIFT + 1;
    }
}

static void insert_free(Tlsf *t, uint32_t off)
{
    unsigned fl, sl;
    uint32_t *b = block_at(t, off);

    mapping(block_size(b), &fl, &sl);
    b[PREV_FREE] = NO_BLOCK;
    b[NEXT_FREE] = t->heads[fl][sl];
    if (b[NEXT_FREE] != NO_BLOCK)
        block_at(t, b[NEXT_FREE])[PREV_FREE] = off;
    t->heads[fl][sl] = off;
    t->fl_bitmap |= 1u << fl;
    t->sl_bitmap[fl] |= 1u << sl;
}

static void remove_free(Tlsf *t, uint32_t off)
{
    unsigned fl, sl;
    uint32_t *b = block_at(t, off);

    mapping(block_size(b), &fl, &sl);
    if (b[NEXT_FREE] != NO_BLOCK)
        block_at(t, b[NEXT_FREE])[PREV_FREE] = b[PREV_FREE];
    if (b[PREV_FREE] != NO_BLOCK) {
        block_at(t, b[PREV_FREE])[NEXT_FREE] = b[NEXT_FREE];
        return;
    }
    t->heads[fl][sl] = b[NEXT_FREE];
    if (b[NEXT_FREE] == NO_BLOCK) {
        t->sl_bitmap[fl] &= ~(1u << sl);
        if (t->sl_bitmap[fl] == 0)
            t->fl_bitmap &= ~(1u << fl);
    }
}

static void mark(Tlsf *t, uint32_t off, bool is_free)
{
    uint32_t *b = block_at(t, off);
    uint32_t next = next_phys(t, off);
    uint32_t *n = block_at(t, next);       /* there is always a sentinel */

    if (is_free) {
        b[SIZE_FLAGS] |= BLOCK_FREE;
        n[SIZE_FLAGS] |= BLOCK_PREV_FREE;
    } else {
        b[SIZE_FLAGS] &= ~BLOCK_FREE;
        n[SIZE_FLAGS] &= ~BLOCK_PREV_FREE;
    }
    n[PREV_PHYS] = off;
}

/* -------------------------------------------------------------------- API */

static void tlsf_init(Tlsf *t, uint32_t *pool, uint32_t size)
{
    t->pool = pool;
    t->pool_size = size & SIZE_MASK;
    t->fl_bitmap = 0;
    for (unsigned i = 0; i < FL_COUNT; i++) {
        t->sl_bitmap[i] = 0;
        for (unsigned j = 0; j < SL_COUNT; j++)
            t->heads[i][j] = NO_BLOCK;
    }
    /* the final 16 bytes hold a zero-sized, never free sentinel */
    uint32_t last = t->pool_size - SENTINEL_WORDS * 4u;
    block_at(t, last)[SIZE_FLAGS] = 0;
    block_at(t, 0)[PREV_PHYS] = NO_BLOCK;
    block_at(t, 0)[SIZE_FLAGS] = last - HEADER_SIZE;
    mark(t, 0, true);
    insert_free(t, 0);
}

static void trim(Tlsf *t, uint32_t off, uint32_t want)
{
    uint32_t *b = block_at(t, off);
    uint32_t have = block_size(b);

    if (have < want + HEADER_SIZE + MIN_PAYLOAD)
        return;
    b[SIZE_FLAGS] = want | (b[SIZE_FLAGS] & ~SIZE_MASK);
    uint32_t rest = next_phys(t, off);
    block_at(t, rest)[SIZE_FLAGS] = have - want - HEADER_SIZE;
    block_at(t, rest)[PREV_PHYS] = off;
    mark(t, rest, true);
    insert_free(t, rest);
}

static uint32_t adjust(size_t size)
{
    uint32_t s = ((uint32_t)size + ALIGNMENT - 1) & SIZE_MASK;
    return s < MIN_PAYLOAD ? MIN_PAYLOAD : s;
}

static void *tlsf_malloc(Tlsf *t, size_t size)
{
    unsigned fl, sl;
    uint32_t want, search, map;

    if (size == 0 || size >= t->pool_size)
        return NULL;
    want = search = adjust(size);
    if (search >= SMALL_LIMIT)          /* round up to the next class */
        search += (1u << (floor_log2(search) - SL_LOG2)) - 1;
    mapping(search, &fl, &sl);
    if (fl >= FL_COUNT)
        return NULL;
    map = t->sl_bitmap[fl] & (~0u << sl);
    if (map == 0) {
        uint32_t fls = t->fl_bitmap & (~0u << (fl + 1));
        if (fls == 0)
            return NULL;
        fl = lowest_bit(fls);
        map = t->sl_bitmap[fl];
    }
    uint32_t off = t->heads[fl][lowest_bit(map)];
    remove_free(t, off);
    mark(t, off, false);
    trim(t, off, want);
    return payload(t, off);
}

static void tlsf_free(Tlsf *t, void *p)
{
    if (!p)
        return;
    uint32_t off = block_of(t, p);
    uint32_t next = next_phys(t, off);

    if (block_at(t, next)[SIZE_FLAGS] & BLOCK_FREE) {
        remove_free(t, next);
        block_at(t, off)[SIZE_FLAGS] += block_size(block_at(t, next)) + HEADER_SIZE;
    }
    if (block_at(t, off)[SIZE_FLAGS] & BLOCK_PREV_FREE) {
        uint32_t prev = block_at(t, off)[PREV_PHYS];
        remove_free(t, prev);
        block_at(t, prev)[SIZE_FLAGS] += block_size(block_at(t, off)) + HEADER_SIZE;
        off = prev;
    }
    mark(t, off, true);
    insert_free(t, off);
}

static void *tlsf_realloc(Tlsf *t, void *p, size_t size)
{
    if (!p)
        return tlsf_malloc(t, size);
    uint32_t off = block_of(t, p);
    uint32_t have = block_size(block_at(t, off));
    if (size <= have)
        return p;
    unsigned char *q = tlsf_malloc(t, size);
    if (!q)
        return NULL;
    for (uint32_t i = 0; i < have; i++)
        q[i] = ((const unsigned char *)p)[i];
    tlsf_free(t, p);
    return q;
}

/* Walks the pool; returns the free bytes, or NO_BLOCK if it is damaged. */
static uint32_t tlsf_check(const Tlsf *t, unsigned *nfree)
{
    uint32_t off = 0, prev = NO_BLOCK, total = 0, last = t->pool_size - SENTINEL_WORDS * 4u;
    bool prev_free = false;

    *nfree = 0;
    while (off < last) {
        const uint32_t *b = block_at(t, off);
        bool is_free = b[SIZE_FLAGS] & BLOCK_FREE;
        if (b[PREV_PHYS] != prev || prev_free != !!(b[SIZE_FLAGS] & BLOCK_PREV_FREE)
            || (prev_free && is_free))
            return NO_BLOCK;
        if (is_free) {
            total += block_size(b);
            ++*nfree;
        }
        prev = off;
        prev_free = is_free;
        off = next_phys(t, off);
    }
    return off == last ? total : NO_BLOCK;
}

/* ------------------------------------------------------------------- test */

enum { SLOTS = 100, POOL_SIZE = 64 * 1024 };

int main(void)
{
    static alignas(8) uint32_t pool[POOL_SIZE / 4];
    const unsigned char *base = (const unsigned char *)pool;
    static Tlsf heap;
    static struct { unsigned char *p; uint32_t size; uint8_t tag; } slot[SLOTS];
    uint32_t x = 0x9E3779B9u, digest = 0;
    unsigned nfree, failures = 0;

    tlsf_init(&heap, pool, sizeof pool);
    uint32_t initial = tlsf_check(&heap, &nfree);

    for (int step = 0; step < 6000; step++) {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        unsigned i = x % SLOTS;
        uint32_t size = 1 + (x >> 8) % ((x >> 28) == 0 ? 6000 : 500);

        for (uint32_t k = 0; k < slot[i].size; k += 13)
            if (slot[i].p[k] != (unsigned char)(slot[i].tag + k))
                return 1;
        if (slot[i].p && (x & 0x80)) {
            tlsf_free(&heap, slot[i].p);
            slot[i].p = NULL;
            slot[i].size = 0;
            continue;
        }
        unsigned char *p = tlsf_realloc(&heap, slot[i].p, size);
        if (!p) {
            failures++;
            continue;
        }
        if ((uint32_t)(p - base) % ALIGNMENT)
            return 2;
        for (uint32_t k = 0; k < slot[i].size && k < size; k += 13)
            if (p[k] != (unsigned char)(slot[i].tag + k))
                return 3;
        slot[i].p = p;
        slot[i].size = size;
        slot[i].tag = (uint8_t)step;
        for (uint32_t k = 0; k < size; k++)
            p[k] = (unsigned char)(slot[i].tag + k);
        digest = digest * 31 + (uint32_t)(p - base);
        if (step % 64 == 0) {
            uint32_t avail = tlsf_check(&heap, &nfree);
            if (avail == NO_BLOCK)
                return 4;
            digest = digest * 31 + avail + nfree;
        }
    }
    for (int i = 0; i < SLOTS; i++)
        tlsf_free(&heap, slot[i].p);
    if (tlsf_check(&heap, &nfree) != initial || nfree != 1 || tlsf_malloc(&heap, POOL_SIZE))
        return 5;
    return 6 + (int)((digest + failures) % 244u);
}
