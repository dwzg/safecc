/*
 * strmap.c - string-keyed hash table with open addressing.
 *
 * Linear probing, FNV-1a hashing, tombstones on deletion and a rehash into
 * the second buffer when the table gets too full.  Counts words in a text,
 * deletes some of them, and reduces the remaining contents to a checksum.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define MAX_SLOTS 128

typedef struct {
    const char *key;
    size_t      len;
    uint32_t    hash;
    int         value;
} Slot;

typedef struct {
    Slot   buf[2][MAX_SLOTS];
    int    active;
    size_t cap;     /* always a power of two */
    size_t live;
    size_t used;    /* live entries plus tombstones */
} StrMap;

static const char tombstone[] = "";

static StrMap map;

static uint32_t fnv1a(const char *s, size_t n)
{
    uint32_t h = 2166136261u;
    while (n--) {
        h ^= (unsigned char)*s++;
        h *= 16777619u;
    }
    return h;
}

static bool key_eq(const Slot *s, const char *key, size_t len, uint32_t hash)
{
    if (s->hash != hash || s->len != len)
        return false;
    for (size_t i = 0; i < len; i++)
        if (s->key[i] != key[i])
            return false;
    return true;
}

static void map_init(StrMap *m, size_t cap)
{
    m->active = 0;
    m->cap = cap;
    m->live = m->used = 0;
    for (size_t i = 0; i < cap; i++)
        m->buf[0][i].key = NULL;
}

static Slot *map_find(StrMap *m, const char *key, size_t len)
{
    uint32_t h = fnv1a(key, len);
    Slot *tab = m->buf[m->active];

    for (size_t i = h & (m->cap - 1); tab[i].key != NULL; i = (i + 1) & (m->cap - 1)) {
        if (tab[i].key != tombstone && key_eq(&tab[i], key, len, h))
            return &tab[i];
    }
    return NULL;
}

static bool map_rehash(StrMap *m, size_t newcap)
{
    if (newcap > MAX_SLOTS)
        return false;

    Slot *src = m->buf[m->active];
    Slot *dst = m->buf[!m->active];

    for (size_t i = 0; i < newcap; i++)
        dst[i].key = NULL;
    for (size_t i = 0; i < m->cap; i++) {
        if (src[i].key == NULL || src[i].key == tombstone)
            continue;
        size_t j = src[i].hash & (newcap - 1);
        while (dst[j].key)
            j = (j + 1) & (newcap - 1);
        dst[j] = src[i];
    }
    m->active = !m->active;
    m->cap = newcap;
    m->used = m->live;
    return true;
}

/* Returns a pointer to the value, inserting a zero if the key is new. */
static int *map_slot(StrMap *m, const char *key, size_t len)
{
    Slot *s = map_find(m, key, len);
    if (s)
        return &s->value;

    if ((m->used + 1) * 4 > m->cap * 3) {
        size_t want = m->live * 2 >= m->cap ? m->cap * 2 : m->cap;
        if (!map_rehash(m, want))
            return NULL;
    }

    uint32_t h = fnv1a(key, len);
    Slot *tab = m->buf[m->active];
    size_t i = h & (m->cap - 1);
    while (tab[i].key)
        i = (i + 1) & (m->cap - 1);
    tab[i] = (Slot){ .key = key, .len = len, .hash = h, .value = 0 };
    m->live++;
    m->used++;
    return &tab[i].value;
}

static bool map_remove(StrMap *m, const char *key, size_t len)
{
    Slot *s = map_find(m, key, len);
    if (!s)
        return false;
    s->key = tombstone;
    s->len = 0;
    m->live--;
    return true;
}

static const char text[] =
    "the quick brown fox jumps over the lazy dog while the other fox "
    "sleeps and a third fox watches the dog chase its own tail around "
    "the old oak tree near the river where the water runs over the stones";

static bool is_letter(char c)
{
    return c >= 'a' && c <= 'z';
}

static int count_of(const char *word)
{
    size_t n = 0;
    while (word[n])
        n++;
    Slot *s = map_find(&map, word, n);
    return s ? s->value : 0;
}

int main(void)
{
    map_init(&map, 8);

    for (const char *p = text; *p; ) {
        while (*p && !is_letter(*p))
            p++;
        const char *start = p;
        while (is_letter(*p))
            p++;
        if (p > start) {
            int *v = map_slot(&map, start, (size_t)(p - start));
            if (!v)
                return 1;
            ++*v;
        }
    }

    if (count_of("the") != 8 || count_of("fox") != 3 || count_of("over") != 2)
        return 2;
    if (count_of("cat") != 0)
        return 3;

    if (!map_remove(&map, "the", 3) || map_remove(&map, "the", 3))
        return 4;
    if (!map_remove(&map, "dog", 3) || count_of("dog") != 0)
        return 5;
    *map_slot(&map, "dog", 3) += 40;

    uint32_t sum = 0;
    size_t seen = 0;
    const Slot *tab = map.buf[map.active];
    for (size_t i = 0; i < map.cap; i++) {
        if (tab[i].key && tab[i].key != tombstone) {
            sum += tab[i].hash * (uint32_t)tab[i].value;
            seen++;
        }
    }
    if (seen != map.live)
        return 6;
    return (int)((sum ^ (sum >> 16)) % 113) + 10;
}
