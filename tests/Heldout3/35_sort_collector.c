/*
 * Sorting lab, reference solution.
 *
 * Every algorithm sorts an array of records through a comparison function
 * that counts its calls. The checks are: sorted, a permutation of the
 * input, and stable where the algorithm promises it.
 */

#include <stddef.h>
#include <stdbool.h>

#define MAX_N 256

struct record {
    int key;
    int serial;     /* position in the input, for the stability check */
};

typedef int (*compare_fn)(const struct record *a, const struct record *b);
typedef void (*sort_fn)(struct record *a, size_t n, compare_fn cmp);

static unsigned long comparisons;

static int by_key(const struct record *a, const struct record *b)
{
    comparisons++;
    return (a->key > b->key) - (a->key < b->key);
}

static void swap(struct record *a, struct record *b)
{
    struct record t = *a;
    *a = *b;
    *b = t;
}

/* ---- quadratic ---- */

static void insertion_sort(struct record *a, size_t n, compare_fn cmp)
{
    for (size_t i = 1; i < n; i++) {
        struct record x = a[i];
        size_t j = i;
        while (j > 0 && cmp(&x, &a[j - 1]) < 0) {
            a[j] = a[j - 1];
            j--;
        }
        a[j] = x;
    }
}

static void selection_sort(struct record *a, size_t n, compare_fn cmp)
{
    for (size_t i = 0; i + 1 < n; i++) {
        size_t least = i;
        for (size_t j = i + 1; j < n; j++)
            if (cmp(&a[j], &a[least]) < 0)
                least = j;
        swap(&a[i], &a[least]);
    }
}

static void bubble_sort(struct record *a, size_t n, compare_fn cmp)
{
    bool swapped = true;
    while (swapped && n > 1) {
        swapped = false;
        for (size_t i = 1; i < n; i++)
            if (cmp(&a[i], &a[i - 1]) < 0) {
                swap(&a[i], &a[i - 1]);
                swapped = true;
            }
        n--;
    }
}

/* ---- n log n ---- */

static void sift_down(struct record *a, size_t root, size_t n, compare_fn cmp)
{
    size_t child;
    while ((child = 2 * root + 1) < n) {
        if (child + 1 < n && cmp(&a[child], &a[child + 1]) < 0)
            child++;
        if (cmp(&a[root], &a[child]) >= 0)
            return;
        swap(&a[root], &a[child]);
        root = child;
    }
}

static void heap_sort(struct record *a, size_t n, compare_fn cmp)
{
    for (size_t i = n / 2; i-- > 0;)
        sift_down(a, i, n, cmp);
    for (size_t end = n; end > 1; end--) {
        swap(&a[0], &a[end - 1]);
        sift_down(a, 0, end - 1, cmp);
    }
}

static void merge_sort(struct record *a, size_t n, compare_fn cmp)
{
    struct record left[MAX_N / 2];      /* only the left half is copied */
    size_t mid = n / 2, i = 0, j = mid, k = 0;

    if (n < 2)
        return;
    merge_sort(a, mid, cmp);
    merge_sort(a + mid, n - mid, cmp);
    for (i = 0; i < mid; i++)
        left[i] = a[i];
    i = 0;
    while (i < mid && j < n)
        a[k++] = cmp(&a[j], &left[i]) < 0 ? a[j++] : left[i++];
    while (i < mid)
        a[k++] = left[i++];
}

static void quick_sort(struct record *a, size_t n, compare_fn cmp)
{
    while (n > 10) {
        size_t mid = n / 2, i = 0, j = n - 1;

        /* median of three goes to the middle */
        if (cmp(&a[mid], &a[0]) < 0) swap(&a[mid], &a[0]);
        if (cmp(&a[n - 1], &a[0]) < 0) swap(&a[n - 1], &a[0]);
        if (cmp(&a[n - 1], &a[mid]) < 0) swap(&a[n - 1], &a[mid]);
        struct record pivot = a[mid];
        for (;;) {
            while (cmp(&a[i], &pivot) < 0) i++;
            while (cmp(&pivot, &a[j]) < 0) j--;
            if (i >= j)
                break;
            swap(&a[i++], &a[j--]);
        }
        /* recursion on the left part, iteration on the right one */
        quick_sort(a, i, cmp);
        a += i;
        n -= i;
    }
    insertion_sort(a, n, cmp);
}

/* ---- grading ---- */

static const struct algorithm {
    const char *name;
    sort_fn sort;
    bool stable;
    unsigned long limit;        /* comparisons allowed for 200 random keys */
} algorithms[] = {
    { "insertion", insertion_sort, true,  20000 },
    { "selection", selection_sort, false, 20000 },
    { "bubble",    bubble_sort,    true,  20000 },
    { "heap",      heap_sort,      false,  3200 },
    { "merge",     merge_sort,     true,   1500 },
    { "quick",     quick_sort,     false,  2600 },
};

enum pattern { RANDOM, ASCENDING, DESCENDING, FEW_KEYS, EQUAL, PATTERNS };

static void fill(struct record *a, size_t n, enum pattern p)
{
    unsigned x = 17;
    for (size_t i = 0; i < n; i++) {
        x = (x * 137u + 43u) % 10007u;
        switch (p) {
        case RANDOM:     a[i].key = (int)x - 5000; break;
        case ASCENDING:  a[i].key = (int)i; break;
        case DESCENDING: a[i].key = -(int)i; break;
        case FEW_KEYS:   a[i].key = (int)(x % 5u); break;
        default:         a[i].key = 7; break;
        }
        a[i].serial = (int)i;
    }
}

static bool correct(const struct record *a, size_t n, const struct record *in, bool stable)
{
    bool seen[MAX_N] = { false };
    for (size_t i = 0; i < n; i++) {
        int s = a[i].serial;
        if (s < 0 || (size_t)s >= n || seen[s] || in[s].key != a[i].key)
            return false;
        seen[s] = true;
        if (i == 0)
            continue;
        if (a[i - 1].key > a[i].key)
            return false;
        if (stable && a[i - 1].key == a[i].key && a[i - 1].serial > s)
            return false;
    }
    return true;
}

int main(void)
{
    static const size_t sizes[] = { 0, 1, 2, 11, 64, 200 };
    static struct record in[MAX_N], a[MAX_N];
    unsigned long digest = 0;
    int points = 0;

    for (size_t k = 0; k < sizeof algorithms / sizeof algorithms[0]; k++) {
        const struct algorithm *alg = &algorithms[k];
        for (int p = 0; p < PATTERNS; p++) {
            for (size_t s = 0; s < sizeof sizes / sizeof sizes[0]; s++) {
                size_t n = sizes[s];
                fill(in, n, (enum pattern)p);
                for (size_t i = 0; i < n; i++)
                    a[i] = in[i];
                comparisons = 0;
                alg->sort(a, n, by_key);
                points += correct(a, n, in, alg->stable);
                digest = (digest * 13 + comparisons) % 9973;
            }
            if (p == RANDOM && comparisons > alg->limit)
                return 1;
        }
        digest = (digest + (unsigned char)alg->name[0]) % 9973;
    }
    if (points != 6 * PATTERNS * 6)
        return 2;
    return (int)(digest % 256);
}
