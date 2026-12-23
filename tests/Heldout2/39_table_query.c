/* A tiny relational engine.  Queries are trees of pull-style operators
 * (open/next through a common header), as in the Volcano design: scan, filter,
 * hash join, sort, aggregate, limit. */

#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>

/* ---- values and tables ---- */

typedef enum { V_NULL, V_INT, V_TEXT } ValueKind;

typedef struct {
    ValueKind kind;
    union { int32_t i; const char *s; } as;
} Value;

#define NUL     { V_NULL, { 0 } }
#define INT(n)  { V_INT, { .i = (n) } }
#define TXT(t)  { V_TEXT, { .s = (t) } }

enum { MAX_COLS = 8, MAX_ROWS = 64 };
typedef struct { Value col[MAX_COLS]; } Row;
typedef struct { const char *name; int ncols, nrows; const Row *rows; } Table;

/* NULL sorts first; texts compare bytewise. */
static int value_cmp(const Value *a, const Value *b)
{
    if (a->kind != b->kind)
        return a->kind < b->kind ? -1 : 1;
    if (a->kind == V_INT)
        return (a->as.i > b->as.i) - (a->as.i < b->as.i);
    if (a->kind == V_TEXT) {
        const unsigned char *p = (const unsigned char *)a->as.s, *q = (const unsigned char *)b->as.s;
        while (*p && *p == *q)
            p++, q++;
        return (*p > *q) - (*p < *q);
    }
    return 0;
}

static uint32_t value_hash(uint32_t h, const Value *v)
{
    h = (h ^ (uint32_t)v->kind) * 16777619u;
    if (v->kind == V_INT)
        h = (h ^ (uint32_t)v->as.i) * 16777619u;
    else if (v->kind == V_TEXT)
        for (const char *s = v->as.s; *s; s++)
            h = (h ^ (unsigned char)*s) * 16777619u;
    return h;
}

/* ---- predicates: small expression trees over a row ---- */

typedef struct Expr Expr;
struct Expr {
    enum { X_COL, X_CONST, X_EQ, X_LT, X_AND, X_OR, X_NOT, X_ISNULL, X_MUL } op;
    int col;
    Value constant;
    const Expr *l, *r;
};

/* Three-valued logic: NULL stands for "unknown". */
static Value eval(const Expr *e, const Row *row)
{
    static const Value null = NUL, yes = INT(1), no = INT(0);
    Value a, b;

    switch (e->op) {
    case X_COL:    return row->col[e->col];
    case X_CONST:  return e->constant;
    case X_ISNULL: a = eval(e->l, row); return a.kind == V_NULL ? yes : no;
    case X_NOT:    a = eval(e->l, row); return a.kind == V_NULL ? null : a.as.i ? no : yes;
    default: break;
    }
    a = eval(e->l, row);
    b = eval(e->r, row);
    if (e->op == X_AND || e->op == X_OR) {
        const int32_t decisive = e->op == X_OR;
        if ((a.kind != V_NULL && !!a.as.i == decisive) || (b.kind != V_NULL && !!b.as.i == decisive))
            return decisive ? yes : no;
        return a.kind == V_NULL || b.kind == V_NULL ? null : decisive ? no : yes;
    }
    if (a.kind == V_NULL || b.kind == V_NULL)
        return null;
    if (e->op == X_MUL) {
        a.as.i *= b.as.i;
        return a;
    }
    const int c = value_cmp(&a, &b);
    return (e->op == X_EQ ? c == 0 : c < 0) ? yes : no;
}

/* ---- operators ---- */

typedef struct Op Op;
struct Op {
    void (*open)(Op *);
    bool (*next)(Op *, Row *);
};

typedef struct { Op op; const Table *t; int pos; } Scan;

static void scan_open(Op *op) { ((Scan *)op)->pos = 0; }
static bool scan_next(Op *op, Row *out)
{
    Scan *s = (Scan *)op;
    if (s->pos == s->t->nrows)
        return false;
    *out = s->t->rows[s->pos++];
    return true;
}
#define SCAN(table) { { scan_open, scan_next }, (table), 0 }

typedef struct { Op op; Op *in; const Expr *where; } Filter;

static void filter_open(Op *op) { Filter *f = (Filter *)op; f->in->open(f->in); }
static bool filter_next(Op *op, Row *out)
{
    Filter *f = (Filter *)op;
    while (f->in->next(f->in, out)) {
        Value v = eval(f->where, out);
        if (v.kind == V_INT && v.as.i)
            return true;
    }
    return false;
}
#define FILTER(in, where) { { filter_open, filter_next }, (in), (where) }

/* Appends the evaluated expression as another column. */
typedef struct { Op op; Op *in; const Expr *what; int col; } Compute;

static void compute_open(Op *op) { Compute *c = (Compute *)op; c->in->open(c->in); }
static bool compute_next(Op *op, Row *out)
{
    Compute *c = (Compute *)op;
    if (!c->in->next(c->in, out))
        return false;
    out->col[c->col] = eval(c->what, out);
    return true;
}
#define COMPUTE(in, what, col) { { compute_open, compute_next }, (in), (what), (col) }

/* Equi-join; the right input is built into a hash table.  Columns of the
 * right side follow the first `left_cols` of the left. */
enum { BUCKETS = 32 };
typedef struct {
    Op op;
    Op *left, *right;
    int lkey, rkey, left_cols;
    bool outer;
    Row built[MAX_ROWS];
    int nbuilt, chain[MAX_ROWS], bucket[BUCKETS];
    Row cur;
    int probe;
    bool have, matched;
} Join;

static void join_open(Op *op)
{
    Join *j = (Join *)op;
    int tail[BUCKETS];
    j->left->open(j->left);
    j->right->open(j->right);
    j->nbuilt = 0;
    j->have = false;
    for (int i = 0; i < BUCKETS; i++)
        j->bucket[i] = tail[i] = -1;
    while (j->nbuilt < MAX_ROWS && j->right->next(j->right, &j->built[j->nbuilt])) {
        int n = j->nbuilt++, b = (int)(value_hash(2166136261u, &j->built[n].col[j->rkey]) % BUCKETS);
        j->chain[n] = -1;
        if (tail[b] < 0)
            j->bucket[b] = n;
        else
            j->chain[tail[b]] = n;
        tail[b] = n;
    }
}

static bool join_next(Op *op, Row *out)
{
    Join *j = (Join *)op;
    for (;;) {
        if (!j->have) {
            if (!j->left->next(j->left, &j->cur))
                return false;
            j->have = true;
            j->matched = false;
            j->probe = j->bucket[value_hash(2166136261u, &j->cur.col[j->lkey]) % BUCKETS];
        }
        const Value *key = &j->cur.col[j->lkey];
        const Row *r = NULL;
        while (j->probe >= 0 && !r) {
            const Row *cand = &j->built[j->probe];
            if (key->kind != V_NULL && value_cmp(key, &cand->col[j->rkey]) == 0)
                r = cand;
            j->probe = j->chain[j->probe];
        }
        if (!r) {
            j->have = false;
            if (j->matched || !j->outer)
                continue;
        }
        j->matched = true;
        *out = j->cur;
        for (int i = j->left_cols; i < MAX_COLS; i++)
            out->col[i] = r ? r->col[i - j->left_cols] : (Value)NUL;
        return true;
    }
}
#define JOIN(l, r, lk, rk, nl, is_outer) \
    { .op = { join_open, join_next }, .left = (l), .right = (r), .lkey = (lk), .rkey = (rk), \
      .left_cols = (nl), .outer = (is_outer) }

/* Materialises, sorts by up to two keys (negative: descending, 1-based), and
 * optionally groups by the first key with COUNT, SUM and MAX of a column. */
typedef struct {
    Op op;
    Op *in;
    int key[2];
    int agg;            /* column to aggregate, or -1 for a plain sort */
    int limit;
    Row rows[MAX_ROWS];
    int n, pos, emitted;
} Sort;

static int sort_cmp(const Sort *s, const Row *a, const Row *b)
{
    for (int i = 0; i < 2 && s->key[i] != 0; i++) {
        const int k = s->key[i] < 0 ? -s->key[i] : s->key[i];
        const int c = value_cmp(&a->col[k - 1], &b->col[k - 1]);
        if (c != 0)
            return s->key[i] < 0 ? -c : c;
    }
    return 0;
}

static void sort_open(Op *op)
{
    Sort *s = (Sort *)op;
    Row row;
    s->in->open(s->in);
    s->n = s->pos = s->emitted = 0;
    while (s->n < MAX_ROWS && s->in->next(s->in, &row)) {       /* stable insertion */
        int i = s->n++;
        for (; i > 0 && sort_cmp(s, &row, &s->rows[i - 1]) < 0; i--)
            s->rows[i] = s->rows[i - 1];
        s->rows[i] = row;
    }
}

static bool sort_next(Op *op, Row *out)
{
    Sort *s = (Sort *)op;
    if (s->pos == s->n || (s->limit > 0 && s->emitted == s->limit))
        return false;
    s->emitted++;
    *out = s->rows[s->pos];
    if (s->agg < 0) {
        s->pos++;
        return true;
    }
    const int k = (s->key[0] < 0 ? -s->key[0] : s->key[0]) - 1;
    Value count = INT(0), sum = NUL, max = NUL;
    const Value group = s->rows[s->pos].col[k];
    for (; s->pos < s->n && value_cmp(&s->rows[s->pos].col[k], &group) == 0; s->pos++) {
        const Value *v = &s->rows[s->pos].col[s->agg];
        count.as.i++;
        if (v->kind != V_INT)
            continue;           /* aggregates ignore NULL */
        sum = (Value)INT(v->as.i + (sum.kind == V_INT ? sum.as.i : 0));
        if (value_cmp(&max, v) < 0)
            max = *v;
    }
    *out = (Row){ { group, count, sum, max } };
    return true;
}
#define SORT(in, k1, k2, limit) { .op = { sort_open, sort_next }, (in), { (k1), (k2) }, -1, (limit) }
#define GROUP(in, k1, agg) { .op = { sort_open, sort_next }, (in), { (k1), 0 }, (agg), 0 }

/* ---- data ---- */

static const Row customer_rows[] = {
    { { INT(1), TXT("Ada"), TXT("London") } },   { { INT(2), TXT("Blaise"), TXT("Paris") } },
    { { INT(3), TXT("Carl"), NUL } },            { { INT(4), TXT("Dorothy"), TXT("London") } },
    { { INT(5), TXT("Emmy"), TXT("Erlangen") } },
};
static const Row order_rows[] = {       /* id, customer, quantity, price */
    { { INT(100), INT(1), INT(3), INT(250) } },  { { INT(101), INT(2), INT(1), INT(999) } },
    { { INT(102), INT(1), INT(10), INT(5) } },   { { INT(103), INT(4), INT(2), INT(400) } },
    { { INT(104), INT(3), INT(7), NUL } },       { { INT(105), INT(4), INT(1), INT(50) } },
    { { INT(106), NUL, INT(1), INT(1) } },       { { INT(107), INT(2), INT(4), INT(75) } },
    { { INT(108), INT(1), INT(1), INT(1200) } }, { { INT(109), INT(9), INT(5), INT(20) } },
};
static const Table customers = { "customers", 3, 5, customer_rows };
static const Table orders = { "orders", 4, 10, order_rows };

static int run(Op *root, uint32_t *h, int ncols, Row *last)
{
    Row r;
    int n = 0;
    for (root->open(root); root->next(root, &r); n++) {
        for (int i = 0; i < ncols; i++)
            *h = value_hash(*h, &r.col[i]);
        *last = r;
    }
    return n;
}

#define COL(n)      { .op = X_COL, .col = (n) }
#define CONST(v)    { .op = X_CONST, .constant = v }
#define EXPR2(o, a, b) { .op = (o), .l = (a), .r = (b) }

int main(void)
{
    static const Expr city = COL(2), total = COL(4), qty = COL(2), price = COL(3), thousand = CONST(INT(1000)),
        london = CONST(TXT("London")), in_london = EXPR2(X_EQ, &city, &london),
        abroad = EXPR2(X_NOT, &in_london, NULL), no_city = EXPR2(X_ISNULL, &city, NULL),
        abroad_or_unknown = EXPR2(X_OR, &abroad, &no_city), amount = EXPR2(X_MUL, &qty, &price),
        big = EXPR2(X_LT, &thousand, &total), unpriced = EXPR2(X_ISNULL, &price, NULL), cheap = EXPR2(X_LT, &price, &thousand),
        unknown_and = EXPR2(X_AND, &unpriced, &cheap);
    uint32_t h = 2166136261u;
    Row last = { { NUL } };
    Scan cs = SCAN(&customers), os = SCAN(&orders);

    /* select * from customers where not city = 'London' [or city is null] */
    Filter f1 = FILTER(&cs.op, &abroad), f2 = FILTER(&cs.op, &abroad_or_unknown);
    if (run(&f1.op, &h, 3, &last) != 2 || run(&f2.op, &h, 3, &last) != 3)
        return 1;

    /* orders with their amount, joined with customers, largest first */
    Compute with_amount = COMPUTE(&os.op, &amount, 4);
    static Join inner, outer;
    static Sort by_amount, by_name, top;
    inner = (Join)JOIN(&with_amount.op, &cs.op, 1, 0, 5, false);
    by_amount = (Sort)SORT(&inner.op, -5, 1, 3);
    if (run(&by_amount.op, &h, 7, &last) != 3 || last.col[4].as.i != 800)
        return 2;
    Filter f3 = FILTER(&inner.op, &big);
    if (run(&f3.op, &h, 7, &last) != 1 || last.col[0].as.i != 108)
        return 3;

    /* turnover per customer, including those without orders */
    outer = (Join)JOIN(&cs.op, &with_amount.op, 0, 1, 3, true);
    by_name = (Sort)GROUP(&outer.op, 2, 7);
    if (run(&by_name.op, &h, 4, &last) != 5 || last.col[1].as.i != 1 || last.col[2].kind != V_NULL)
        return 4;
    top = (Sort)SORT(&by_name.op, -3, 0, 1);
    if (run(&top.op, &h, 4, &last) != 1 || last.col[2].as.i != 2000 || last.col[1].as.i != 3)
        return 5;

    Filter f4 = FILTER(&os.op, &unknown_and);
    if (run(&f4.op, &h, 4, &last) != 0)         /* true and unknown is not true */
        return 6;
    return 7 + (int)((h ^ h >> 16) % 243u);
}
