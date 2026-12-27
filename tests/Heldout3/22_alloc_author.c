/*
 * tmalloc: a two level segregated fit allocator for a fixed arena.
 *
 * Every block starts with a header that holds its size and two flags. Free
 * blocks also carry list links in their payload and their size in the last
 * word, so a neighbour can be found and merged in constant time.
 *
 *   | size|P|F | payload ........................ |      used
 *   | size|P|F | next | prev | ......... | size   |      free
 *
 *   F: this block is free,  P: the previous block in memory is free
 */
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <stdalign.h>

#define ALIGN_SHIFT   4
#define ALIGNMENT     (1u << ALIGN_SHIFT)
#define FLAG_FREE     1u
#define FLAG_PREVFREE 2u
#define FLAG_MASK     (FLAG_FREE | FLAG_PREVFREE)

#define FL_SHIFT      5                 /* smallest class is 32 bytes */
#define FL_COUNT      12
#define SL_LOG        2
#define SL_COUNT      (1u << SL_LOG)

#define ARENA_SIZE    32768u

/*
 * Offsets instead of pointers keep the layout the same on 32 and 64 bit
 * targets: offset 0 is never a valid block, it stands for "none".
 */
typedef uint32_t blk_t;

typedef struct {
    uint32_t fl_map;
    uint32_t sl_map[FL_COUNT];
    blk_t    heads[FL_COUNT][SL_COUNT];
    size_t   used;
    size_t   peak;
    alignas(16) uint32_t arena[ARENA_SIZE / 4u];    /* words, so headers are plain accesses */
} heap_t;

#define HDR   0u
#define NEXT  16u
#define PREV  20u
#define MINBLOCK 32u                    /* header, links and footer */
#define PAYLOAD  16u

static heap_t heap;

/* ---- raw access ---------------------------------------------------------- */

static uint32_t rd32(blk_t b, uint32_t off)
{
    return heap.arena[(b + off) / 4u];
}

static void wr32(blk_t b, uint32_t off, uint32_t v)
{
    heap.arena[(b + off) / 4u] = v;
}

static unsigned char *arena_bytes(void) { return (unsigned char *)heap.arena; }

static uint32_t blk_size(blk_t b)     { return rd32(b, HDR) & ~FLAG_MASK; }
static bool     blk_is_free(blk_t b)  { return (rd32(b, HDR) & FLAG_FREE) != 0; }
static blk_t    blk_after(blk_t b)    { return b + blk_size(b); }

/* ---- size classes -------------------------------------------------------- */

static int top_bit(uint32_t x)
{
    int n = 0;
    if (x >> 16) { x >>= 16; n += 16; }
    if (x >> 8)  { x >>= 8;  n += 8; }
    if (x >> 4)  { x >>= 4;  n += 4; }
    if (x >> 2)  { x >>= 2;  n += 2; }
    return n + (int)(x >> 1);
}

static int low_bit(uint32_t x)
{
    return top_bit(x & (~x + 1u));
}

static void mapping(uint32_t size, int *fl, int *sl)
{
    int t = top_bit(size);
    *fl = t - FL_SHIFT;
    *sl = (int)((size >> (t - SL_LOG)) & (SL_COUNT - 1u));
}

/* round up so that any block of the class is large enough */
static uint32_t search_size(uint32_t size)
{
    return size + (1u << (top_bit(size) - SL_LOG)) - 1u;
}

/* ---- free lists ---------------------------------------------------------- */

static void list_insert(blk_t b)
{
    int fl, sl;
    blk_t head;

    mapping(blk_size(b), &fl, &sl);
    head = heap.heads[fl][sl];
    wr32(b, NEXT, head);
    wr32(b, PREV, 0);
    if (head)
        wr32(head, PREV, b);
    heap.heads[fl][sl] = b;
    heap.fl_map |= 1u << fl;
    heap.sl_map[fl] |= 1u << sl;
}

static void list_remove(blk_t b)
{
    int fl, sl;
    blk_t next = rd32(b, NEXT), prev = rd32(b, PREV);

    mapping(blk_size(b), &fl, &sl);
    if (next)
        wr32(next, PREV, prev);
    if (prev) {
        wr32(prev, NEXT, next);
        return;
    }
    heap.heads[fl][sl] = next;
    if (!next) {
        heap.sl_map[fl] &= ~(1u << sl);
        if (!heap.sl_map[fl])
            heap.fl_map &= ~(1u << fl);
    }
}

static blk_t list_find(uint32_t size)
{
    int fl, sl;
    uint32_t map;

    mapping(search_size(size), &fl, &sl);
    if (fl >= FL_COUNT)
        return 0;
    map = heap.sl_map[fl] & (~0u << sl);
    if (!map) {
        map = heap.fl_map & ~((2u << fl) - 1u);
        if (!map)
            return 0;
        fl = low_bit(map);
        map = heap.sl_map[fl];
    }
    return heap.heads[fl][low_bit(map)];
}

/* ---- block state --------------------------------------------------------- */

static void mark_free(blk_t b, uint32_t size)
{
    blk_t after = b + size;

    wr32(b, HDR, size | FLAG_FREE | (rd32(b, HDR) & FLAG_PREVFREE));
    wr32(after, HDR, rd32(after, HDR) | FLAG_PREVFREE);
    wr32(after, (uint32_t)-4, size);
    list_insert(b);
}

static void mark_used(blk_t b, uint32_t size)
{
    blk_t after = b + size;

    wr32(b, HDR, size | (rd32(b, HDR) & FLAG_PREVFREE));
    wr32(after, HDR, rd32(after, HDR) & ~FLAG_PREVFREE);
}

/* ---- public interface ---------------------------------------------------- */

static void heap_init(void)
{
    /* the block at 0 is a used sentinel, so is the one at the very end */
    const blk_t first = 32, last = ARENA_SIZE - 16;

    wr32(0, HDR, first);
    wr32(first, HDR, 0);
    wr32(last, HDR, 0);
    mark_free(first, last - first);
}

static void *t_malloc(size_t n)
{
    uint32_t size, whole;
    blk_t b;

    if (n == 0 || n > ARENA_SIZE)
        return NULL;
    size = ((uint32_t)n + PAYLOAD + ALIGNMENT - 1u) & ~(ALIGNMENT - 1u);
    if (size < MINBLOCK)
        size = MINBLOCK;
    b = list_find(size);
    if (!b)
        return NULL;

    list_remove(b);
    whole = blk_size(b);
    if (whole - size >= MINBLOCK) {
        mark_used(b, size);
        wr32(b + size, HDR, 0);
        mark_free(b + size, whole - size);
    } else {
        size = whole;
        mark_used(b, size);
    }
    heap.used += size;
    if (heap.used > heap.peak)
        heap.peak = heap.used;
    return arena_bytes() + b + PAYLOAD;
}

static void t_free(void *p)
{
    blk_t b, after;
    uint32_t size;

    if (!p)
        return;
    b = (blk_t)((unsigned char *)p - arena_bytes()) - PAYLOAD;
    size = blk_size(b);
    heap.used -= size;

    after = b + size;
    if (blk_is_free(after)) {
        list_remove(after);
        size += blk_size(after);
    }
    if (rd32(b, HDR) & FLAG_PREVFREE) {
        uint32_t before = rd32(b, (uint32_t)-4);
        b -= before;
        list_remove(b);
        size += before;
    }
    mark_free(b, size);
}

static void *t_realloc(void *p, size_t n)
{
    unsigned char *q;
    const unsigned char *s = p;
    size_t old, i;

    if (!p)
        return t_malloc(n);
    old = blk_size((blk_t)(s - arena_bytes()) - PAYLOAD) - PAYLOAD;
    if (n <= old)
        return p;
    q = t_malloc(n);
    if (!q)
        return NULL;
    for (i = 0; i < old; i++)
        q[i] = s[i];
    t_free(p);
    return q;
}

/* ---- consistency --------------------------------------------------------- */

/* walks the arena; returns the number of free blocks or -1 */
static int heap_check(size_t *free_bytes)
{
    blk_t b = 32;
    bool prev_free = false;
    int nfree = 0, listed = 0;

    *free_bytes = 0;
    while (blk_size(b) != 0) {
        bool f = blk_is_free(b);

        if (blk_size(b) % ALIGNMENT || blk_after(b) > ARENA_SIZE - 16)
            return -1;
        if (((rd32(b, HDR) & FLAG_PREVFREE) != 0) != prev_free)
            return -1;
        if (f && prev_free)             /* should have been merged */
            return -1;
        if (f) {
            nfree++;
            *free_bytes += blk_size(b);
        }
        prev_free = f;
        b = blk_after(b);
    }
    for (int fl = 0; fl < FL_COUNT; fl++)
        for (unsigned sl = 0; sl < SL_COUNT; sl++)
            for (b = heap.heads[fl][sl]; b; b = rd32(b, NEXT))
                listed++;
    return listed == nfree ? nfree : -1;
}

/* ---- stress -------------------------------------------------------------- */

#define SLOTS 48

static uint32_t seed = 0x2545F491u;

static uint32_t rnd(uint32_t limit)
{
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed % limit;
}

int main(void)
{
    static struct { unsigned char *p; size_t n; unsigned char tag; } slot[SLOTS];
    size_t free_bytes, all;
    unsigned failed = 0, digest = 0;
    int nfree;

    heap_init();
    if (heap_check(&all) != 1)
        return 1;

    for (int step = 0; step < 6000; step++) {
        unsigned i = rnd(SLOTS);

        if (slot[i].p) {
            for (size_t k = 0; k < slot[i].n; k++)
                if (slot[i].p[k] != slot[i].tag)
                    return 2;
            if (rnd(4) == 0) {
                size_t n = slot[i].n + rnd(200);
                unsigned char *q = t_realloc(slot[i].p, n);
                if (!q) {
                    failed++;
                    continue;
                }
                for (size_t k = slot[i].n; k < n; k++)
                    q[k] = slot[i].tag;
                slot[i].p = q;
                slot[i].n = n;
            } else {
                t_free(slot[i].p);
                slot[i].p = NULL;
            }
        } else {
            size_t n = 1 + (rnd(8) ? rnd(300) : rnd(6000));
            unsigned char *p = t_malloc(n);
            if (!p) {
                failed++;
                continue;
            }
            slot[i].p = p;
            slot[i].n = n;
            slot[i].tag = (unsigned char)step;
            for (size_t k = 0; k < n; k++)
                p[k] = slot[i].tag;
            digest = digest * 31u + (unsigned)(p - arena_bytes());
        }
        if (step % 16 == 0) {
            nfree = heap_check(&free_bytes);
            if (nfree < 0 || free_bytes + heap.used != all)
                return 3;
            digest += (unsigned)nfree;
        }
    }
    for (int i = 0; i < SLOTS; i++)
        t_free(slot[i].p);
    if (heap_check(&free_bytes) != 1 || free_bytes != all || heap.used != 0)
        return 4;
    digest += failed + (unsigned)heap.peak;
    return (int)((digest ^ digest >> 8 ^ digest >> 16) & 0xffu);
}
