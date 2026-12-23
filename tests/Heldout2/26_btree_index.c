/*
 * B+tree over fixed-size pages held in a small page file.  Pages are byte
 * arrays with explicit little-endian accessors, as they would be on disk.
 *
 *   page: u8 kind, u8 pad, u16 count, u32 link, then the cells
 *   leaf cell:  u32 key, u32 value          link = right sibling
 *   inner cell: u32 key, u32 child          link = leftmost child
 *   (child holds keys >= key)
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define PAGE_SIZE   128
#define HDR_SIZE    8
#define CELL_SIZE   8
#define MAX_CELLS   ((PAGE_SIZE - HDR_SIZE) / CELL_SIZE)
#define MIN_CELLS   (MAX_CELLS / 2)
#define MAX_PAGES   600
#define NIL_PAGE    0u          /* page 0 holds the free list */

enum { PAGE_FREE, PAGE_LEAF, PAGE_INNER };

typedef struct pager {
    uint8_t  page[MAX_PAGES][PAGE_SIZE];
    uint32_t npages;
    uint32_t free_head;
    uint32_t reads, writes;
} pager;

typedef struct btree {
    pager   *pg;
    uint32_t root;
    int      height;
    uint32_t entries;
} btree;

typedef bool (*scan_fn)(void *ctx, uint32_t key, uint32_t value);

static uint32_t rd32(const uint8_t *p)
{
    return p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void wr32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
}

static int  pg_count(const uint8_t *p) { return p[2] | p[3] << 8; }
static void pg_set_count(uint8_t *p, int n) { p[2] = (uint8_t)n; p[3] = (uint8_t)(n >> 8); }
static uint32_t pg_link(const uint8_t *p) { return rd32(p + 4); }
static void pg_set_link(uint8_t *p, uint32_t v) { wr32(p + 4, v); }
static uint8_t *cell(uint8_t *p, int i) { return p + HDR_SIZE + i * CELL_SIZE; }
static uint32_t cell_key(const uint8_t *p, int i) { return rd32(p + HDR_SIZE + i * CELL_SIZE); }
static uint32_t cell_val(const uint8_t *p, int i) { return rd32(p + HDR_SIZE + i * CELL_SIZE + 4); }

static void cell_set(uint8_t *p, int i, uint32_t key, uint32_t val)
{
    wr32(cell(p, i), key);
    wr32(cell(p, i) + 4, val);
}

/* memmove for whole cells */
static void cells_move(uint8_t *dst, int di, uint8_t *src, int si, int n)
{
    uint8_t *d = cell(dst, di), *s = cell(src, si);
    int bytes = n * CELL_SIZE, i;

    if (dst != src || di < si) {
        for (i = 0; i < bytes; i++)
            d[i] = s[i];
    } else {
        while (bytes-- > 0)
            d[bytes] = s[bytes];
    }
}

static uint8_t *pg_get(pager *pg, uint32_t no) { pg->reads++; return pg->page[no]; }

static uint32_t pg_alloc(pager *pg, uint8_t kind)
{
    uint32_t no = pg->free_head;

    if (no != NIL_PAGE)
        pg->free_head = pg_link(pg->page[no]);
    else if (pg->npages < MAX_PAGES)
        no = pg->npages++;
    else
        return NIL_PAGE;
    pg->page[no][0] = kind;
    pg->page[no][1] = 0;
    pg_set_count(pg->page[no], 0);
    pg_set_link(pg->page[no], NIL_PAGE);
    pg->writes++;
    return no;
}

static void pg_free(pager *pg, uint32_t no)
{
    pg->page[no][0] = PAGE_FREE;
    pg_set_link(pg->page[no], pg->free_head);
    pg->free_head = no;
}

/* first cell with key >= k */
static int lower_bound(const uint8_t *p, uint32_t k)
{
    int lo = 0, hi = pg_count(p);

    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (cell_key(p, mid) < k)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}

/* slot of the child to follow; -1 stands for the leftmost child */
static int child_slot(const uint8_t *p, uint32_t k)
{
    int i = lower_bound(p, k);
    return i < pg_count(p) && cell_key(p, i) == k ? i : i - 1;
}

static uint32_t child_at(const uint8_t *p, int slot) { return slot < 0 ? pg_link(p) : cell_val(p, slot); }

static uint32_t find_leaf(const btree *t, uint32_t key)
{
    uint32_t no = t->root;
    for (int level = 1; level < t->height; level++) {
        const uint8_t *p = pg_get(t->pg, no);
        no = child_at(p, child_slot(p, key));
    }
    return no;
}

static bool bt_get(const btree *t, uint32_t key, uint32_t *val)
{
    const uint8_t *p = pg_get(t->pg, find_leaf(t, key));
    int i = lower_bound(p, key);

    if (i == pg_count(p) || cell_key(p, i) != key)
        return false;
    *val = cell_val(p, i);
    return true;
}

static int bt_scan(const btree *t, uint32_t from, uint32_t to, scan_fn fn, void *ctx)
{
    uint32_t no = find_leaf(t, from);
    int n = 0;

    while (no != NIL_PAGE) {
        const uint8_t *p = pg_get(t->pg, no);
        for (int i = lower_bound(p, from); i < pg_count(p); i++) {
            if (cell_key(p, i) > to)
                return n;
            n++;
            if (!fn(ctx, cell_key(p, i), cell_val(p, i)))
                return n;
        }
        no = pg_link(p);
    }
    return n;
}

typedef struct split { uint32_t key, right; } split;    /* right == NIL: none */

static void insert_cell(uint8_t *p, int i, uint32_t key, uint32_t val)
{
    int n = pg_count(p);
    cells_move(p, i + 1, p, i, n - i);
    cell_set(p, i, key, val);
    pg_set_count(p, n + 1);
}

/* Inserts into a full page by splitting it first. */
static split split_insert(btree *t, uint8_t *p, int i, uint32_t key, uint32_t val)
{
    split s = { 0, pg_alloc(t->pg, p[0]) };
    uint8_t *q = t->pg->page[s.right];
    int left = MAX_CELLS / 2 + (i > MAX_CELLS / 2);

    if (s.right == NIL_PAGE)
        return s;
    cells_move(q, 0, p, left, MAX_CELLS - left);
    pg_set_count(q, MAX_CELLS - left);
    pg_set_count(p, left);
    if (i <= left && !(i == left && left > MAX_CELLS / 2))
        insert_cell(p, i, key, val);
    else
        insert_cell(q, i - left, key, val);
    s.key = cell_key(q, 0);
    if (p[0] == PAGE_LEAF) {
        pg_set_link(q, pg_link(p));
        pg_set_link(p, s.right);
    } else {                            /* the separator moves up */
        pg_set_link(q, cell_val(q, 0));
        cells_move(q, 0, q, 1, pg_count(q) - 1);
        pg_set_count(q, pg_count(q) - 1);
    }
    return s;
}

static split insert_rec(btree *t, uint32_t no, uint32_t key, uint32_t val)
{
    uint8_t *p = pg_get(t->pg, no);
    split none = { 0, NIL_PAGE };
    int i;

    if (p[0] == PAGE_INNER) {
        int slot = child_slot(p, key);
        split s = insert_rec(t, child_at(p, slot), key, val);
        if (s.right == NIL_PAGE)
            return none;
        key = s.key;
        val = s.right;
        i = slot + 1;
    } else {
        i = lower_bound(p, key);
        if (i < pg_count(p) && cell_key(p, i) == key) {
            cell_set(p, i, key, val);   /* replace */
            return none;
        }
        t->entries++;
    }
    if (pg_count(p) == MAX_CELLS)
        return split_insert(t, p, i, key, val);
    insert_cell(p, i, key, val);
    return none;
}

static void bt_put(btree *t, uint32_t key, uint32_t val)
{
    split s = insert_rec(t, t->root, key, val);

    if (s.right != NIL_PAGE) {
        uint32_t root = pg_alloc(t->pg, PAGE_INNER);
        uint8_t *p = t->pg->page[root];
        pg_set_link(p, t->root);
        insert_cell(p, 0, s.key, s.right);
        t->root = root;
        t->height++;
    }
}

static void delete_cell(uint8_t *p, int i)
{
    int n = pg_count(p);
    cells_move(p, i, p, i + 1, n - i - 1);
    pg_set_count(p, n - 1);
}

/* Children `slot` and `slot + 1` of p: merge them, or level them out. */
static void rebalance(btree *t, uint8_t *p, int slot)
{
    uint32_t rno = child_at(p, slot + 1);
    uint8_t *l = pg_get(t->pg, child_at(p, slot)), *r = pg_get(t->pg, rno);
    int nl = pg_count(l), nr = pg_count(r);
    bool inner = l[0] == PAGE_INNER;

    if (nl + nr + inner <= MAX_CELLS) {
        if (inner)
            cell_set(l, nl++, cell_key(p, slot + 1), pg_link(r));
        else
            pg_set_link(l, pg_link(r));
        cells_move(l, nl, r, 0, nr);
        pg_set_count(l, nl + nr);
        delete_cell(p, slot + 1);
        pg_free(t->pg, rno);
    } else if (nl < nr) {               /* first cell of r goes to l */
        uint32_t key = cell_key(r, 0), val = cell_val(r, 0);
        if (inner) {
            insert_cell(l, nl, cell_key(p, slot + 1), pg_link(r));
            pg_set_link(r, val);
        } else {
            insert_cell(l, nl, key, val);
            key = cell_key(r, 1);
        }
        wr32(cell(p, slot + 1), key);
        delete_cell(r, 0);
    } else {                            /* last cell of l goes to r */
        uint32_t key = cell_key(l, nl - 1), val = cell_val(l, nl - 1);
        if (inner) {
            insert_cell(r, 0, cell_key(p, slot + 1), pg_link(r));
            pg_set_link(r, val);
        } else {
            insert_cell(r, 0, key, val);
        }
        wr32(cell(p, slot + 1), key);
        delete_cell(l, nl - 1);
    }
}

static bool delete_rec(btree *t, uint32_t no, uint32_t key)
{
    uint8_t *p = pg_get(t->pg, no);
    int i;

    if (p[0] == PAGE_LEAF) {
        i = lower_bound(p, key);
        if (i == pg_count(p) || cell_key(p, i) != key)
            return false;
        delete_cell(p, i);
        return true;
    }
    i = child_slot(p, key);
    if (!delete_rec(t, child_at(p, i), key))
        return false;
    if (pg_count(t->pg->page[child_at(p, i)]) < MIN_CELLS)
        rebalance(t, p, i == pg_count(p) - 1 ? i - 1 : i);
    return true;
}

static bool bt_delete(btree *t, uint32_t key)
{
    uint8_t *p;

    if (!delete_rec(t, t->root, key))
        return false;
    t->entries--;
    p = t->pg->page[t->root];
    if (p[0] == PAGE_INNER && pg_count(p) == 0) {
        uint32_t old = t->root;
        t->root = pg_link(p);
        t->height--;
        pg_free(t->pg, old);
    }
    return true;
}

struct scan_state { uint32_t hash, last; int limit; bool ordered; };

static bool visit(void *ctx, uint32_t key, uint32_t value)
{
    struct scan_state *s = ctx;
    s->ordered = s->ordered && (s->last == 0 || key > s->last);
    s->last = key;
    s->hash = s->hash * 31 + (key ^ value);
    return --s->limit > 0;
}

enum { KEYS = 4001 };

int main(void)
{
    static pager pg;
    static uint32_t shadow[KEYS];       /* expected value, 0 for absent */
    btree t = { &pg, 0, 1, 0 };
    uint32_t x = 7, h = 0, present = 0, v;

    pg.npages = 1;
    t.root = pg_alloc(&pg, PAGE_LEAF);
    for (int i = 0; i < 14000; i++) {
        x = x * 1103515245u + 12345u;
        uint32_t key = 1 + (x >> 8) % (KEYS - 1);
        bool grow = i < 6000 || (i > 10000 && i < 12000);
        if ((x >> 28) < (grow ? 13u : 3u)) {
            present += shadow[key] == 0;
            shadow[key] = x | 1;
            bt_put(&t, key, x | 1);
        } else {
            if (bt_delete(&t, key) != (shadow[key] != 0))
                return 1;
            present -= shadow[key] != 0;
            shadow[key] = 0;
        }
        if (i % 2000 == 1999) {
            struct scan_state s = { h, 0, 1 << 20, true };
            if (bt_scan(&t, 0, UINT32_MAX, visit, &s) != (int)present || !s.ordered || t.entries != present)
                return 2;
            h = s.hash + (uint32_t)t.height;
            for (uint32_t k = 1; k < KEYS; k++)
                if (bt_get(&t, k, &v) != (shadow[k] != 0) || (shadow[k] && v != shadow[k]))
                    return 3;
        }
    }
    struct scan_state part = { h, 0, 25, true };
    if (bt_scan(&t, 1000, 3000, visit, &part) != 25)
        return 4;
    h = part.hash;
    for (uint32_t k = 1; k < KEYS; k++)
        bt_delete(&t, k);
    if (t.entries != 0 || t.height != 1)
        return 5;
    uint32_t nfree = 0;
    for (uint32_t no = pg.free_head; no != NIL_PAGE; no = pg_link(pg.page[no]))
        nfree++;
    if (nfree + 2 != pg.npages)
        return 6;                       /* pages were leaked */
    h = (h * 31 + pg.npages) * 31 + pg.reads + pg.writes;
    return 7 + (int)((h ^ h >> 15) % 243u);
}
