/* Generic binary min-heap of void* with a caller-supplied comparison
 * function.  Used here three ways: as a task queue ordered by deadline, for
 * sorting strings, and for merging sorted runs. */

#include <stddef.h>
#include <stdbool.h>

typedef int (*heap_cmp)(const void *a, const void *b);

struct heap {
    void   **items;
    size_t   len, cap;
    heap_cmp cmp;
};

static void swap_items(void **a, void **b)
{
    void *t = *a;
    *a = *b;
    *b = t;
}

static bool heap_push(struct heap *h, void *item)
{
    if (h->len == h->cap)
        return false;
    size_t i = h->len++;
    h->items[i] = item;
    while (i > 0) {
        size_t parent = (i - 1) / 2;
        if (h->cmp(h->items[parent], h->items[i]) <= 0)
            break;
        swap_items(&h->items[parent], &h->items[i]);
        i = parent;
    }
    return true;
}

static void *heap_pop(struct heap *h)
{
    if (h->len == 0)
        return NULL;
    void *top = h->items[0];
    h->items[0] = h->items[--h->len];
    for (size_t i = 0;;) {
        size_t l = 2 * i + 1, r = l + 1, m = i;
        if (l < h->len && h->cmp(h->items[l], h->items[m]) < 0) m = l;
        if (r < h->len && h->cmp(h->items[r], h->items[m]) < 0) m = r;
        if (m == i)
            break;
        swap_items(&h->items[i], &h->items[m]);
        i = m;
    }
    return top;
}

struct task {
    const char *name;
    int deadline;
    int priority;
};

static int by_deadline(const void *a, const void *b)
{
    const struct task *x = a, *y = b;
    if (x->deadline != y->deadline)
        return x->deadline < y->deadline ? -1 : 1;
    return y->priority - x->priority;
}

static int by_string(const void *a, const void *b)
{
    const char *s = a, *t = b;
    while (*s && *s == *t)
        s++, t++;
    return (*s > *t) - (*s < *t);
}

struct run {
    const int *cur, *end;
};

static int by_head(const void *a, const void *b)
{
    int x = *((const struct run *)a)->cur;
    int y = *((const struct run *)b)->cur;
    return (x > y) - (x < y);
}

static int test_tasks(void)
{
    static struct task tasks[] = {
        { "flush",  40, 1 }, { "blink",  10, 0 }, { "sample", 10, 5 },
        { "report", 75, 2 }, { "rotate", 40, 3 }, { "wdog",    5, 9 },
    };
    static const char expect[] = "wsbrfr";
    void *store[8];
    struct heap h = { store, 0, 8, by_deadline };

    for (size_t i = 0; i < sizeof tasks / sizeof *tasks; i++)
        heap_push(&h, &tasks[i]);
    for (const char *e = expect; *e; e++) {
        struct task *t = heap_pop(&h);
        if (!t || t->name[0] != *e)
            return 0;
    }
    return heap_pop(&h) == NULL;
}

static int test_strings(void)
{
    char words[][8] = { "pear", "fig", "apple", "figs", "kiwi", "banana", "date" };
    enum { N = sizeof words / sizeof words[0] };
    void *store[N];
    struct heap h = { .items = store, .cap = N, .cmp = by_string };

    for (int i = 0; i < N; i++)
        if (!heap_push(&h, words[i]))
            return 0;
    if (heap_push(&h, words[0]))        /* must refuse when full */
        return 0;
    const char *prev = "";
    int n = 0;
    for (const char *w; (w = heap_pop(&h)) != NULL; prev = w, n++)
        if (by_string(prev, w) > 0)
            return 0;
    return n == N && prev[0] == 'p';
}

static int test_merge(int *digest)
{
    static const int a[] = { 1, 4, 9, 16, 25, 36 };
    static const int b[] = { 2, 3, 5, 7, 11, 13, 17 };
    static const int c[] = { -8, 0, 8, 64 };
    struct run runs[] = { { a, a + 6 }, { b, b + 7 }, { c, c + 4 } };
    void *store[3];
    struct heap h = { store, 0, 3, by_head };
    int last = -1000, pos = 0, acc = 0;

    for (int i = 0; i < 3; i++)
        heap_push(&h, &runs[i]);
    while (h.len) {
        struct run *r = heap_pop(&h);
        int v = *r->cur++;
        if (v < last)
            return 0;
        last = v;
        acc += v * ++pos;
        if (r->cur != r->end)
            heap_push(&h, r);
    }
    *digest = acc;
    return pos == 17;
}

int main(void)
{
    int digest = 0;

    if (!test_tasks())
        return 1;
    if (!test_strings())
        return 2;
    if (!test_merge(&digest))
        return 3;
    return digest % 126;
}
