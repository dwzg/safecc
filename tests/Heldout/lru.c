/*
 * LRU page cache in front of a slow "disk".  Entries sit on two intrusive
 * doubly linked lists at once: the recency list and a hash bucket chain.
 */
#include <stddef.h>
#include <stdint.h>

struct list_head {
    struct list_head *prev, *next;
};

#define container_of(ptr, type, member) \
    ((type *)(void *)((char *)(ptr) - offsetof(type, member)))

#define list_for_each(pos, head) \
    for ((pos) = (head)->next; (pos) != (head); (pos) = (pos)->next)

static inline void list_init(struct list_head *h)
{
    h->prev = h->next = h;
}

static inline void list_add(struct list_head *n, struct list_head *head)
{
    n->next = head->next;
    n->prev = head;
    head->next->prev = n;
    head->next = n;
}

static inline void list_del(struct list_head *n)
{
    n->prev->next = n->next;
    n->next->prev = n->prev;
    n->prev = n->next = n;
}

enum { NPAGES = 8, NBUCKETS = 5, DISK_BLOCKS = 64 };

struct page {
    uint32_t         block;
    uint32_t         data;
    unsigned         dirty : 1;
    unsigned         valid : 1;
    struct list_head lru;
    struct list_head hash;
};

struct cache {
    struct page      pages[NPAGES];
    struct list_head lru;               /* most recently used first */
    struct list_head buckets[NBUCKETS];
    struct {
        unsigned hits, misses, writebacks;
    } stats;
};

static uint32_t disk[DISK_BLOCKS];

static void cache_init(struct cache *c)
{
    *c = (struct cache){ 0 };
    list_init(&c->lru);
    for (int i = 0; i < NBUCKETS; i++)
        list_init(&c->buckets[i]);
    for (int i = 0; i < NPAGES; i++) {
        list_init(&c->pages[i].hash);
        list_add(&c->pages[i].lru, &c->lru);
    }
}

static void write_back(struct cache *c, struct page *p)
{
    if (p->valid && p->dirty) {
        disk[p->block] = p->data;
        p->dirty = 0;
        c->stats.writebacks++;
    }
}

static struct page *cache_get(struct cache *c, uint32_t block)
{
    struct list_head *bucket = &c->buckets[block % NBUCKETS];
    struct list_head *pos;
    struct page *p;

    list_for_each(pos, bucket) {
        p = container_of(pos, struct page, hash);
        if (p->block == block) {
            c->stats.hits++;
            list_del(&p->lru);
            list_add(&p->lru, &c->lru);
            return p;
        }
    }

    /* Miss: evict whatever is at the cold end. */
    c->stats.misses++;
    p = container_of(c->lru.prev, struct page, lru);
    write_back(c, p);
    list_del(&p->hash);
    list_del(&p->lru);

    p->block = block;
    p->data = disk[block];
    p->valid = 1;
    p->dirty = 0;
    list_add(&p->hash, bucket);
    list_add(&p->lru, &c->lru);
    return p;
}

static uint32_t cache_read(struct cache *c, uint32_t block)
{
    return cache_get(c, block)->data;
}

static void cache_write(struct cache *c, uint32_t block, uint32_t v)
{
    struct page *p = cache_get(c, block);
    p->data = v;
    p->dirty = 1;
}

static void cache_flush(struct cache *c)
{
    struct list_head *pos;
    list_for_each(pos, &c->lru)
        write_back(c, container_of(pos, struct page, lru));
}

int main(void)
{
    static struct cache cache;
    uint32_t shadow[DISK_BLOCKS];
    uint32_t rng = 0xdeadbeef;

    for (uint32_t i = 0; i < DISK_BLOCKS; i++)
        disk[i] = shadow[i] = i * i + 1;

    cache_init(&cache);
    for (int step = 0; step < 2000; step++) {
        rng ^= rng << 13;
        rng ^= rng >> 17;
        rng ^= rng << 5;
        /* skewed: three quarters of the accesses go to a small hot set */
        uint32_t block = (rng & 3) ? (rng >> 8) % 7 : (rng >> 8) % DISK_BLOCKS;
        if (rng & 0x80) {
            shadow[block] += rng >> 20;
            cache_write(&cache, block, shadow[block]);
        } else if (cache_read(&cache, block) != shadow[block]) {
            return 1;
        }
    }
    cache_flush(&cache);

    for (int i = 0; i < DISK_BLOCKS; i++)
        if (disk[i] != shadow[i])
            return 2;
    if (cache.stats.hits + cache.stats.misses != 2000)
        return 3;
    if (cache.stats.writebacks > cache.stats.misses + NPAGES)
        return 4;

    return (int)((cache.stats.hits * 31 + cache.stats.writebacks) % 120) + 5;
}
