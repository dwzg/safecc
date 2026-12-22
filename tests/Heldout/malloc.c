/*
 * First-fit heap allocator over a static buffer: address-ordered blocks with
 * boundary headers, splitting on allocation and coalescing on free, plus
 * realloc.  A randomised workload checks payload integrity and structure.
 */
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define HEAP_BYTES 8192

/* The heap is an array of headers, so every size is a multiple of HDR. */
typedef struct block {
    alignas(max_align_t)
    struct block *next;     /* next block in address order, or NULL */
    struct block *prev;
    size_t        size;     /* payload bytes */
    bool          free;
} block_t;

#define HDR            sizeof(block_t)
#define ROUND_UP(n)    (((n) + HDR - 1) / HDR * HDR)
#define HEAP_SIZE      (HEAP_BYTES / HDR * HDR)

static block_t heap[HEAP_BYTES / HDR];
static block_t *const first = heap;

static void *payload(block_t *b) { return b + 1; }
static block_t *header(void *p) { return (block_t *)p - 1; }

static void heap_init(void)
{
    *first = (block_t){ .size = HEAP_SIZE - HDR, .free = true };
}

/* Give the tail of b back to the heap if it is worth a block of its own. */
static void split(block_t *b, size_t size)
{
    if (b->size < size + 2 * HDR)
        return;
    block_t *rest = b + 1 + size / HDR;
    *rest = (block_t){
        .next = b->next, .prev = b, .size = b->size - size - HDR, .free = true,
    };
    if (rest->next)
        rest->next->prev = rest;
    b->next = rest;
    b->size = size;
}

static void absorb_next(block_t *b)
{
    block_t *n = b->next;
    b->size += HDR + n->size;
    b->next = n->next;
    if (b->next)
        b->next->prev = b;
}

static void *my_malloc(size_t size)
{
    if (size == 0 || size > HEAP_BYTES)
        return NULL;
    size = ROUND_UP(size);
    for (block_t *b = first; b; b = b->next) {
        if (b->free && b->size >= size) {
            split(b, size);
            b->free = false;
            return payload(b);
        }
    }
    return NULL;
}

static void my_free(void *p)
{
    if (!p)
        return;
    block_t *b = header(p);
    b->free = true;
    if (b->next && b->next->free)
        absorb_next(b);
    if (b->prev && b->prev->free)
        absorb_next(b->prev);
}

static void *my_realloc(void *p, size_t size)
{
    if (!p)
        return my_malloc(size);
    block_t *b = header(p);
    size_t want = ROUND_UP(size);
    if (b->size < want && b->next && b->next->free && b->size + HDR + b->next->size >= want)
        absorb_next(b);
    if (b->size >= want) {
        split(b, want);
        if (b->next && b->next->free && b->next->next && b->next->next->free)
            absorb_next(b->next);
        return p;
    }
    unsigned char *q = my_malloc(size);
    if (q) {
        const unsigned char *s = p;
        for (size_t i = 0; i < b->size; i++)
            q[i] = s[i];
        my_free(p);
    }
    return q;
}

/* Walks the heap; returns the number of used blocks or -1 if corrupt. */
static int heap_check(void)
{
    size_t total = 0;
    int in_use = 0;
    const block_t *prev = NULL;

    for (const block_t *b = first; b; prev = b, b = b->next) {
        if (b->prev != prev || b->size % HDR)
            return -1;
        if (prev && prev->free && b->free)
            return -1;              /* should have been merged */
        total += HDR + b->size;
        in_use += !b->free;
    }
    return total == HEAP_SIZE ? in_use : -1;
}

struct slot {
    unsigned char *p;
    size_t size;
    unsigned char seed;
};

static void fill(struct slot *s)
{
    for (size_t i = 0; i < s->size; i++)
        s->p[i] = (unsigned char)(s->seed + i * 5);
}

static bool intact(const struct slot *s, size_t n)
{
    for (size_t i = 0; i < n; i++)
        if (s->p[i] != (unsigned char)(s->seed + i * 5))
            return false;
    return true;
}

int main(void)
{
    struct slot slots[24] = { { 0 } };
    uint32_t rng = 7;
    unsigned digest = 0;
    int live = 0;

    heap_init();
    for (int step = 0; step < 3000; step++) {
        rng = rng * 1103515245u + 12345u;
        struct slot *s = &slots[(rng >> 16) % 24];
        size_t size = 1 + (rng >> 8) % 120;

        if (!s->p) {
            s->p = my_malloc(size);
            if (!s->p)
                return 1;           /* worst case is far below capacity */
            if ((uintptr_t)s->p % alignof(max_align_t))
                return 2;
            live++;
        } else if (rng >> 31) {
            if (!intact(s, s->size))
                return 3;
            my_free(s->p);
            s->p = NULL;
            live--;
            continue;
        } else {
            unsigned char *q = my_realloc(s->p, size);
            if (!q)
                return 4;
            s->p = q;
            if (!intact(s, size < s->size ? size : s->size))
                return 5;
        }
        s->size = size;
        s->seed = (unsigned char)step;
        fill(s);
        digest = digest * 17 + (unsigned)size + s->p[size - 1];
        if (heap_check() != live)
            return 6;
    }

    for (int i = 0; i < 24; i++)
        my_free(slots[i].p);
    if (heap_check() != 0 || first->next != NULL)
        return 7;
    if (my_malloc(HEAP_SIZE - HDR + 1) || !my_malloc(HEAP_SIZE - HDR))
        return 8;
    return (int)((digest + (unsigned)live) % 110) + 9;
}
