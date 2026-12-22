/* Arena (bump) allocator with alignment, marks for rollback and a string
 * duplicator; exercised by building a trie of words that answers prefix
 * queries and lists its contents in order. */

#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>

typedef struct arena {
    unsigned char *base;
    size_t cap;
    size_t used;
    size_t peak;
} Arena;

static void *arena_alloc_(Arena *a, size_t size, size_t align)
{
    size_t start = (a->used + align - 1) & ~(align - 1);

    if (start > a->cap || size > a->cap - start)
        return NULL;
    a->used = start + size;
    if (a->used > a->peak)
        a->peak = a->used;

    unsigned char *p = a->base + start;
    for (size_t i = 0; i < size; i++)
        p[i] = 0;
    return p;
}

#define arena_new(a, T, n) ((T *)arena_alloc_((a), (n) * sizeof(T), alignof(T)))

static size_t arena_mark(const Arena *a) { return a->used; }
static void arena_reset(Arena *a, size_t mark) { a->used = mark; }

static char *arena_strndup(Arena *a, const char *s, size_t n)
{
    char *d = arena_new(a, char, n + 1);
    if (d)
        for (size_t i = 0; i < n; i++)
            d[i] = s[i];
    return d;
}

/* Children are kept as a sibling list sorted by letter. */
typedef struct Trie {
    struct Trie *child, *sibling;
    const char *word;           /* set on nodes that end a word */
    int weight;
    char ch;
} Trie;

static Trie *descend(Arena *a, Trie *t, char c)
{
    Trie **link = &t->child;

    while (*link && (*link)->ch < c)
        link = &(*link)->sibling;
    if (*link && (*link)->ch == c)
        return *link;
    if (!a)
        return NULL;

    Trie *n = arena_new(a, Trie, 1);
    if (n) {
        n->ch = c;
        n->sibling = *link;
        *link = n;
    }
    return n;
}

static int trie_add(Arena *a, Trie *root, const char *w, size_t len)
{
    Trie *t = root;

    for (size_t i = 0; i < len; i++)
        if ((t = descend(a, t, w[i])) == NULL)
            return 0;
    if (!t->word && !(t->word = arena_strndup(a, w, len)))
        return 0;
    t->weight++;
    return 1;
}

static const Trie *trie_find(Trie *root, const char *prefix)
{
    while (root && *prefix)
        root = descend(NULL, root, *prefix++);
    return root;
}

struct list { const char *items[32]; int n, total; };

static void collect(const Trie *t, struct list *out)
{
    if (t == NULL)
        return;
    if (t->word && out->n < 32) {
        out->items[out->n++] = t->word;
        out->total += t->weight;
    }
    for (const Trie *c = t->child; c; c = c->sibling)
        collect(c, out);
}

static int compare(const char *a, const char *b)
{
    while (*a && *a == *b)
        a++, b++;
    return (*a > *b) - (*a < *b);
}

static int load(Arena *a, Trie *root, const char *text)
{
    int words = 0;

    while (*text) {
        size_t n = 0;
        while (text[n] && text[n] != ' ')
            n++;
        if (n) {
            if (!trie_add(a, root, text, n))
                return -1;
            words++;
        }
        text += n + (text[n] == ' ');
    }
    return words;
}

static const char vocabulary[] =
    "car cart care card carbon cat catalog dog do done car dot carton care cab";

int main(void)
{
    static alignas(16) unsigned char memory[8192];
    Arena a = { .base = memory, .cap = sizeof memory };

    /* mixed alignment */
    char *c = arena_new(&a, char, 3);
    double *d = arena_new(&a, double, 2);
    uint16_t *h = arena_new(&a, uint16_t, 1);
    if (!c || !d || !h || (uintptr_t)d % alignof(double) || (uintptr_t)h % 2)
        return 1;
    arena_reset(&a, 0);

    Trie *root = arena_new(&a, Trie, 1);
    if (load(&a, root, vocabulary) != 15)
        return 2;

    struct list all = { .n = 0 }, car = { .n = 0 };
    collect(root, &all);
    if (all.n != 13 || all.total != 15)
        return 3;
    for (int i = 1; i < all.n; i++)
        if (compare(all.items[i - 1], all.items[i]) >= 0)
            return 4;

    collect(trie_find(root, "car"), &car);
    if (car.n != 6 || car.total != 8 || compare(car.items[1], "carbon") != 0)
        return 5;
    if (trie_find(root, "cow") || !trie_find(root, "catal") || trie_find(root, "catal")->word)
        return 6;

    /* A scratch trie is discarded by resetting to the mark. */
    size_t mark = arena_mark(&a);
    int rounds = 0;
    for (; rounds < 50; rounds++) {
        Trie *tmp = arena_new(&a, Trie, 1);
        if (!tmp || load(&a, tmp, "one two three") != 3)
            return 7;
        arena_reset(&a, mark);
    }
    if (a.used != mark || a.peak <= mark)
        return 8;

    /* Exhaustion is reported, not fatal. */
    if (arena_new(&a, char, sizeof memory) != NULL || a.used != mark)
        return 9;

    int sum = rounds;
    for (int i = 0; i < all.n; i++)
        for (const char *p = all.items[i]; *p; p++)
            sum = (sum * 5 + (*p - 'a') + i) % 9973;
    return sum % 115 + 10;
}
