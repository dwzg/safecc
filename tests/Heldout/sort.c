/*
 * Generic sorting in the manner of qsort(): introspective quicksort with a
 * heapsort fallback and insertion sort for short runs, plus binary search.
 * Exercised on ints, strings and records with several keys.
 */
#include <stdbool.h>
#include <stddef.h>

typedef int cmp_fn(const void *, const void *);

static void swap_bytes(char *a, char *b, size_t n)
{
    while (n--) {
        char t = *a;
        *a++ = *b;
        *b++ = t;
    }
}

static void insertion(char *base, size_t n, size_t w, cmp_fn *cmp)
{
    for (size_t i = 1; i < n; i++)
        for (char *p = base + i * w; p > base && cmp(p - w, p) > 0; p -= w)
            swap_bytes(p - w, p, w);
}

static void sift(char *base, size_t i, size_t n, size_t w, cmp_fn *cmp)
{
    for (size_t c; (c = 2 * i + 1) < n; i = c) {
        if (c + 1 < n && cmp(base + c * w, base + (c + 1) * w) < 0)
            c++;
        if (cmp(base + i * w, base + c * w) >= 0)
            return;
        swap_bytes(base + i * w, base + c * w, w);
    }
}

static void heapsort_(char *base, size_t n, size_t w, cmp_fn *cmp)
{
    for (size_t i = n / 2; i-- > 0; )
        sift(base, i, n, w, cmp);
    while (n > 1) {
        n--;
        swap_bytes(base, base + n * w, w);
        sift(base, 0, n, w, cmp);
    }
}

static void intro(char *base, size_t n, size_t w, cmp_fn *cmp, int depth)
{
    while (n > 8) {
        if (depth-- == 0) {
            heapsort_(base, n, w, cmp);
            return;
        }
        /* median of three to the front, then a Lomuto partition */
        char *mid = base + n / 2 * w, *last = base + (n - 1) * w;
        if (cmp(base, mid) < 0)
            swap_bytes(base, mid, w);
        if (cmp(last, base) < 0) {
            swap_bytes(base, last, w);
            if (cmp(base, mid) < 0)
                swap_bytes(base, mid, w);
        }
        size_t store = 0;
        for (size_t i = 1; i < n; i++)
            if (cmp(base + i * w, base) < 0 && ++store != i)
                swap_bytes(base + store * w, base + i * w, w);
        swap_bytes(base, base + store * w, w);

        /* recurse on the smaller side only */
        size_t right = n - store - 1;
        if (store < right) {
            intro(base, store, w, cmp, depth);
            base += (store + 1) * w;
            n = right;
        } else {
            intro(base + (store + 1) * w, right, w, cmp, depth);
            n = store;
        }
    }
    insertion(base, n, w, cmp);
}

static void sort(void *base, size_t n, size_t w, cmp_fn *cmp)
{
    int depth = 2;
    for (size_t m = n; m > 1; m /= 2)
        depth += 2;
    intro(base, n, w, cmp, depth);
}

static void *search(const void *key, const void *base, size_t n, size_t w, cmp_fn *cmp)
{
    const char *lo = base;
    while (n > 0) {
        const char *mid = lo + n / 2 * w;
        int c = cmp(key, mid);
        if (c == 0)
            return (void *)mid;
        if (c > 0) {
            lo = mid + w;
            n--;
        }
        n /= 2;
    }
    return NULL;
}

static bool sorted(const void *base, size_t n, size_t w, cmp_fn *cmp)
{
    const char *p = base;
    for (size_t i = 1; i < n; i++, p += w)
        if (cmp(p, p + w) > 0)
            return false;
    return true;
}

static int cmp_int(const void *a, const void *b)
{
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}

static int cmp_str(const void *a, const void *b)
{
    const char *s = *(const char *const *)a, *t = *(const char *const *)b;
    while (*s && *s == *t)
        s++, t++;
    return *s - *t;
}

struct employee {
    const char *name;
    int dept;
    double salary;
};

/* department ascending, salary descending, then name */
static int cmp_employee(const void *a, const void *b)
{
    const struct employee *x = a, *y = b;
    if (x->dept != y->dept)
        return cmp_int(&x->dept, &y->dept);
    if (x->salary != y->salary)
        return x->salary > y->salary ? -1 : 1;
    return cmp_str(&x->name, &y->name);
}

int main(void)
{
    static int v[1000];
    const char *names[] = { "mallory", "bob", "eve", "alice", "trent", "carol",
                            "dave", "peggy", "victor", "al", "walter", "bo" };
    struct employee staff[] = {
        { "ann", 3, 4100.5 }, { "ben", 1, 3900 },   { "cat", 3, 5200 },
        { "dan", 2, 3100 },   { "eli", 1, 3900 },   { "fay", 2, 3100.25 },
        { "gus", 1, 6000 },   { "hal", 3, 4100.5 }, { "ivy", 2, 2800 },
        { "joe", 1, 1200 },
    };
    static const char order[] = "gbejfdicah";
    const size_t nnames = sizeof names / sizeof *names, nstaff = sizeof staff / sizeof *staff;

    for (int kind = 0; kind < 4; kind++) {      /* random, sorted, reversed, few keys */
        unsigned r = 1;
        long sum = 0, after = 0;
        for (int i = 0; i < 1000; i++) {
            r = r * 1103515245u + 12345u;
            int noise = (int)(r >> 16 & 0x3fff) - 8192;
            v[i] = kind == 0 ? noise : kind == 1 ? i : kind == 2 ? -i : noise & 3;
            sum += v[i];
        }
        sort(v, 1000, sizeof v[0], cmp_int);
        for (int i = 0; i < 1000; i++)
            after += v[i];
        if (!sorted(v, 1000, sizeof v[0], cmp_int) || sum != after)
            return 1 + kind;
    }

    sort(names, nnames, sizeof names[0], cmp_str);
    if (!sorted(names, nnames, sizeof names[0], cmp_str))
        return 5;
    const char *key = "peggy", *none = "oscar";
    const char **hit = search(&key, names, nnames, sizeof names[0], cmp_str);
    if (!hit || search(&none, names, nnames, sizeof names[0], cmp_str))
        return 6;

    sort(staff, nstaff, sizeof staff[0], cmp_employee);
    int pay = 0;
    for (size_t i = 0; i < nstaff; i++) {
        if (staff[i].name[0] != order[i])
            return 7;
        pay = (pay * 3 + (int)staff[i].salary) % 9999;
    }
    return (pay + (int)(hit - names)) % 110 + 8;
}
