// Write-back LRU block cache in front of a slow store, with pinning.
// The handle is opaque to clients; the store is reached through callbacks.

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ---------- interface ---------- */

enum { CACHE_BLOCK = 32 };

typedef struct cache cache;

typedef struct cache_backend {
    bool (*read)(void *dev, uint32_t block, uint8_t *data);
    bool (*write)(void *dev, uint32_t block, const uint8_t *data);
    void *dev;
} cache_backend;

typedef struct cache_stats {
    uint32_t hits, misses, evictions, writebacks;
} cache_stats;

static cache *cache_open(const cache_backend *backend, int capacity);
static uint8_t *cache_pin(cache *c, uint32_t block);
static void cache_unpin(cache *c, uint8_t *data, bool dirty);
static bool cache_flush(cache *c);
static void cache_close(cache *c);
static cache_stats cache_get_stats(const cache *c);

/* ---------- implementation ---------- */

#define MAX_FRAMES 32
#define BUCKETS 64          // power of two
#define NONE (-1)

typedef struct frame {
    uint8_t data[CACHE_BLOCK];
    uint32_t block;
    int16_t pins;
    bool valid, dirty;
    int16_t hash_next;
    int16_t newer, older;   // LRU list
} frame;

struct cache {
    cache_backend backend;
    int capacity;
    frame frames[MAX_FRAMES];
    int16_t buckets[BUCKETS];
    int16_t newest, oldest;
    cache_stats stats;
    bool in_use;
};

static cache instances[2];

static unsigned bucket_of(uint32_t block)
{
    return (block * 2654435769u) >> 26;
}

static void lru_unlink(cache *c, int i)
{
    frame *f = &c->frames[i];
    if (f->newer != NONE)
        c->frames[f->newer].older = f->older;
    else
        c->newest = f->older;
    if (f->older != NONE)
        c->frames[f->older].newer = f->newer;
    else
        c->oldest = f->newer;
}

static void lru_push(cache *c, int i)
{
    frame *f = &c->frames[i];
    f->newer = NONE;
    f->older = c->newest;
    if (c->newest != NONE)
        c->frames[c->newest].newer = (int16_t)i;
    else
        c->oldest = (int16_t)i;
    c->newest = (int16_t)i;
}

static cache *cache_open(const cache_backend *backend, int capacity)
{
    if (capacity < 1 || capacity > MAX_FRAMES)
        return NULL;
    for (size_t n = 0; n < sizeof instances / sizeof instances[0]; n++) {
        cache *c = &instances[n];
        if (c->in_use)
            continue;
        *c = (cache){ .backend = *backend, .capacity = capacity, .newest = NONE,
                      .oldest = NONE, .in_use = true };
        for (int b = 0; b < BUCKETS; b++)
            c->buckets[b] = NONE;
        for (int i = 0; i < capacity; i++)
            lru_push(c, i);
        return c;
    }
    return NULL;
}

static bool write_back(cache *c, frame *f)
{
    if (!f->valid || !f->dirty)
        return true;
    if (!c->backend.write(c->backend.dev, f->block, f->data))
        return false;
    f->dirty = false;
    c->stats.writebacks++;
    return true;
}

static void hash_remove(cache *c, int i)
{
    int16_t *link = &c->buckets[bucket_of(c->frames[i].block)];
    while (*link != i)
        link = &c->frames[*link].hash_next;
    *link = c->frames[i].hash_next;
}

// Oldest frame that is not pinned, cleaned and out of the hash table.
static int claim_frame(cache *c)
{
    for (int i = c->oldest; i != NONE; i = c->frames[i].newer) {
        frame *f = &c->frames[i];
        if (f->pins > 0)
            continue;
        if (!write_back(c, f))
            return NONE;
        if (f->valid) {
            hash_remove(c, i);
            f->valid = false;
            c->stats.evictions++;
        }
        return i;
    }
    return NONE;
}

static uint8_t *cache_pin(cache *c, uint32_t block)
{
    int16_t *head = &c->buckets[bucket_of(block)];
    int i = *head;

    while (i != NONE && c->frames[i].block != block)
        i = c->frames[i].hash_next;
    if (i != NONE) {
        c->stats.hits++;
    } else {
        c->stats.misses++;
        i = claim_frame(c);
        if (i == NONE)
            return NULL;
        frame *f = &c->frames[i];
        if (!c->backend.read(c->backend.dev, block, f->data))
            return NULL;
        f->block = block;
        f->valid = true;
        f->dirty = false;
        f->hash_next = *head;
        *head = (int16_t)i;
    }
    c->frames[i].pins++;
    lru_unlink(c, i);
    lru_push(c, i);
    return c->frames[i].data;
}

static void cache_unpin(cache *c, uint8_t *data, bool dirty)
{
    for (int i = 0; i < c->capacity; i++) {
        frame *f = &c->frames[i];
        if (f->data == data && f->pins > 0) {
            f->pins--;
            f->dirty = f->dirty || dirty;
            return;
        }
    }
}

static bool cache_flush(cache *c)
{
    bool ok = true;
    for (int i = 0; i < c->capacity; i++)
        ok = write_back(c, &c->frames[i]) && ok;
    return ok;
}

static void cache_close(cache *c)
{
    cache_flush(c);
    c->in_use = false;
}

static cache_stats cache_get_stats(const cache *c) { return c->stats; }

/* ---------- a RAM disk with a fault switch ---------- */

enum { DISK_BLOCKS = 200 };

typedef struct disk {
    uint8_t blocks[DISK_BLOCKS][CACHE_BLOCK];
    uint32_t reads, writes;
    bool broken;
} disk;

static bool disk_read(void *dev, uint32_t block, uint8_t *data)
{
    disk *d = dev;
    if (d->broken || block >= DISK_BLOCKS)
        return false;
    for (int i = 0; i < CACHE_BLOCK; i++)
        data[i] = d->blocks[block][i];
    d->reads++;
    return true;
}

static bool disk_write(void *dev, uint32_t block, const uint8_t *data)
{
    disk *d = dev;
    if (d->broken || block >= DISK_BLOCKS)
        return false;
    for (int i = 0; i < CACHE_BLOCK; i++)
        d->blocks[block][i] = data[i];
    d->writes++;
    return true;
}

/* ---------- client: a byte store on top of the cache ---------- */

static bool store_add(cache *c, uint32_t addr, uint8_t delta)
{
    uint8_t *p = cache_pin(c, addr / CACHE_BLOCK);
    if (!p)
        return false;
    p[addr % CACHE_BLOCK] = (uint8_t)(p[addr % CACHE_BLOCK] + delta);
    cache_unpin(c, p, true);
    return true;
}

static uint32_t rng_next(uint32_t *s) { return (*s = *s * 1664525u + 1013904223u) >> 10; }

// Same operations, any capacity: the disk must end up identical.
static uint32_t workload(int capacity, cache_stats *st)
{
    static disk d;
    d = (disk){ .broken = false };
    cache *c = cache_open(&(cache_backend){ disk_read, disk_write, &d }, capacity);
    uint32_t rng = 42, h = 2166136261u;

    if (!c)
        return 0;
    for (int i = 0; i < 6000; i++) {
        uint32_t r = rng_next(&rng);
        // skewed: most accesses go to a few blocks
        uint32_t block = r % 10 < 7 ? r / 16 % 12 : r / 16 % DISK_BLOCKS;
        if (!store_add(c, block * CACHE_BLOCK + rng_next(&rng) % CACHE_BLOCK, (uint8_t)i))
            return 0;
    }
    *st = cache_get_stats(c);
    cache_close(c);
    for (int b = 0; b < DISK_BLOCKS; b++)
        for (int i = 0; i < CACHE_BLOCK; i++)
            h = (h ^ d.blocks[b][i]) * 16777619u;
    return h;
}

int main(void)
{
    cache_stats small, large, tiny, st;
    uint32_t h = workload(16, &small);
    if (h == 0 || workload(32, &large) != h || workload(1, &tiny) != h)
        return 1;
    if (large.hits <= small.hits || small.hits <= tiny.hits
        || small.hits + small.misses != 6000 || small.evictions != small.misses - 16)
        return 2;

    static disk d;
    cache *c = cache_open(&(cache_backend){ disk_read, disk_write, &d }, 3);
    if (!c || cache_open(&(cache_backend){ disk_read, disk_write, &d }, 0))
        return 3;

    // pinned frames may not be evicted
    uint8_t *a = cache_pin(c, 1), *b = cache_pin(c, 2), *e = cache_pin(c, 3);
    if (!a || !b || !e || cache_pin(c, 4) || cache_pin(c, 1) != a)
        return 4;
    a[0] = 0xAA;
    cache_unpin(c, a, true);
    cache_unpin(c, a, false);
    cache_unpin(c, b, false);
    if (cache_pin(c, 4) != b || d.writes != 0)      // the older of the two
        return 5;

    // failures must not lose data
    d.broken = true;
    if (cache_pin(c, 5) || cache_flush(c))
        return 6;
    d.broken = false;
    if (!cache_flush(c) || d.blocks[1][0] != 0xAA || d.writes != 1)
        return 7;
    if (cache_pin(c, DISK_BLOCKS) || !cache_pin(c, 1))
        return 8;
    st = cache_get_stats(c);
    cache_close(c);

    h = h * 31 + small.hits * 7 + large.hits * 5 + tiny.hits * 3;
    h = h * 31 + small.writebacks + large.writebacks * 11;
    h = h * 31 + st.hits * 1000 + st.misses * 100 + st.evictions * 10 + st.writebacks;
    return 9 + (int)((h ^ h >> 16) % 241u);
}
