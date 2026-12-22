/* AVL tree of ints over a static node pool.  Nodes are linked by pointers and
 * recycled through a free list.  Inserts a pseudo-random sequence, deletes
 * part of it, and checks ordering, balance and stored heights throughout. */
#include <stddef.h>

#define POOL 256

struct node {
    int key;
    int height;
    struct node *left, *right;
};

static struct node pool[POOL];
static struct node *freelist;
static int nfree;

static void pool_init(void)
{
    int i;

    freelist = NULL;
    for (i = 0; i < POOL; i++) {
        pool[i].left = freelist;
        freelist = &pool[i];
    }
    nfree = POOL;
}

static struct node *node_new(int key)
{
    struct node *n = freelist;

    if (n == NULL)
        return NULL;
    freelist = n->left;
    nfree--;
    n->key = key;
    n->height = 1;
    n->left = n->right = NULL;
    return n;
}

static void node_free(struct node *n)
{
    n->left = freelist;
    freelist = n;
    nfree++;
}

static int height(const struct node *n) { return n ? n->height : 0; }

static void update(struct node *n)
{
    int l = height(n->left), r = height(n->right);
    n->height = 1 + (l > r ? l : r);
}

static struct node *rotate_right(struct node *y)
{
    struct node *x = y->left;
    y->left = x->right;
    x->right = y;
    update(y);
    update(x);
    return x;
}

static struct node *rotate_left(struct node *x)
{
    struct node *y = x->right;
    x->right = y->left;
    y->left = x;
    update(x);
    update(y);
    return y;
}

static struct node *rebalance(struct node *n)
{
    int bal;

    update(n);
    bal = height(n->left) - height(n->right);
    if (bal > 1) {
        if (height(n->left->left) < height(n->left->right))
            n->left = rotate_left(n->left);
        return rotate_right(n);
    }
    if (bal < -1) {
        if (height(n->right->right) < height(n->right->left))
            n->right = rotate_right(n->right);
        return rotate_left(n);
    }
    return n;
}

static struct node *insert(struct node *n, int key, int *added)
{
    if (n == NULL) {
        n = node_new(key);
        *added = n != NULL;
        return n;
    }
    if (key < n->key)
        n->left = insert(n->left, key, added);
    else if (key > n->key)
        n->right = insert(n->right, key, added);
    else {
        *added = 0;
        return n;
    }
    return rebalance(n);
}

/* Detach the smallest node of a subtree, storing it in *min. */
static struct node *take_min(struct node *n, struct node **min)
{
    if (n->left == NULL) {
        *min = n;
        return n->right;
    }
    n->left = take_min(n->left, min);
    return rebalance(n);
}

static struct node *erase(struct node *n, int key, int *removed)
{
    if (n == NULL) {
        *removed = 0;
        return NULL;
    }
    if (key < n->key) {
        n->left = erase(n->left, key, removed);
    } else if (key > n->key) {
        n->right = erase(n->right, key, removed);
    } else {
        struct node *l = n->left, *r = n->right, *m;

        *removed = 1;
        node_free(n);
        if (r == NULL)
            return l;
        r = take_min(r, &m);
        m->left = l;
        m->right = r;
        n = m;
    }
    return rebalance(n);
}

/* Returns the height, or -1 if some invariant is broken. */
static int check(const struct node *n, const int *lo, const int *hi, int *count)
{
    int l, r;

    if (n == NULL)
        return 0;
    if ((lo && n->key <= *lo) || (hi && n->key >= *hi))
        return -1;
    l = check(n->left, lo, &n->key, count);
    r = check(n->right, &n->key, hi, count);
    if (l < 0 || r < 0 || l - r > 1 || r - l > 1)
        return -1;
    ++*count;
    return n->height == 1 + (l > r ? l : r) ? n->height : -1;
}

int main(void)
{
    struct node *root = NULL;
    unsigned x = 12345;
    int i, flag, size = 0, count;

    pool_init();
    for (i = 0; i < 200; i++) {
        x = (x * 1103515245u + 12345u) & 0x7fffffffu;
        root = insert(root, (int)(x >> 8) % 1000, &flag);
        size += flag;
    }
    count = 0;
    if (check(root, NULL, NULL, &count) < 0 || count != size)
        return 1;

    for (i = 0; i < 1000; i += 3) {
        root = erase(root, i, &flag);
        size -= flag;
        count = 0;
        if (check(root, NULL, NULL, &count) < 0 || count != size)
            return 2;
    }
    if (nfree != POOL - size)
        return 3;

    return (size + 7 * root->height + root->key) % 126;
}
