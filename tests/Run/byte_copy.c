/* Copies byte by byte (C17 6.2.6.1p4, p6; 6.5p7): of pointers, of structures
   with padding and of unions, by memcpy, memmove and an exchange written in C.
   Each check that fails returns its number. */
typedef unsigned long size;

struct pad { char c; int i; short s; int *p; };
union mix { int *p; unsigned char b[sizeof(int *)]; short s; };
struct nest { struct pad a; union mix u; char tail; };

static void *copy(void *d, const void *s, size n)
{
    unsigned char *a = d;
    const unsigned char *b = s;
    while (n--) *a++ = *b++;
    return d;
}

static void *move(void *d, const void *s, size n)
{
    char *a = d;
    const char *b = s;
    if (a == b) return d;
    if ((size)a < (size)b) for (size i = 0; i < n; i++) a[i] = b[i];
    else while (n > 0) { n--; a[n] = b[n]; }
    return d;
}

static void swap(void *x, void *y, size n)
{
    signed char *a = x, *b = y;
    while (n-- > 0) { signed char t = *a; *a++ = *b; *b++ = t; }
}

/* The same from the end, and with unsigned char. */
static void swap_down(void *x, void *y, size n)
{
    unsigned char *a = x, *b = y;
    while (n-- > 0) { unsigned char t = a[n]; a[n] = b[n]; b[n] = t; }
}

/* Called through a table: gcc 14.4 at -O2 compiles the exchange wrongly when
   it can see the objects (it takes t.p == &y to be false after it). */
static void (*const table[])(void *, void *, size) = { swap, swap_down };
static volatile int which;

static unsigned char id(unsigned char c) { return c; }
static signed char sid(signed char c) { signed char d = c; return d; }

int main(void)
{
    int x = 1, y = 2;

    /* a pointer */
    int *p = &x, *q = &y, *r;
    copy(&r, &p, sizeof r);
    if (r != &x || *r != 1) return 1;
    *r = 5;
    if (x != 5) return 2;
    table[which](&p, &q, sizeof p);
    if (*p != 2 || *q != 5) return 3;

    /* a structure with padding, some of it never stored to */
    struct pad s, t;
    s.c = 'c'; s.i = 7; s.s = -3; s.p = &y;
    copy(&t, &s, sizeof t);
    if (t.c != 'c' || t.i != 7 || t.s != -3 || *t.p != 2) return 4;
    struct pad u = {'u', 8, 9, &x};
    table[which](&t, &u, sizeof t);
    table[1 - which](&t, &u, sizeof t);
    table[which](&t, &u, sizeof t);
    if (t.c != 'u' || t.i != 8 || *t.p != 5 || u.i != 7 || u.p != &y) return 5;

    /* a member that has no value yet is copied, and stored to later */
    struct pad v, w;
    v.i = 11;
    copy(&w, &v, sizeof w);
    w.c = 1; w.s = 2; w.p = &x;
    if (w.i + w.c + w.s + *w.p != 19) return 6;

    /* a union: the pointer through its bytes */
    union mix m, k;
    m.p = &y;
    for (unsigned i = 0; i < sizeof m.b; i++) k.b[i] = m.b[i];
    if (*k.p != 2) return 7;
    m.s = 4;
    copy(&k, &m, sizeof k);
    if (k.s != 4) return 8;

    /* arrays of structures, overlapping */
    struct nest a[4];
    for (int i = 0; i < 4; i++) {
        a[i].a.c = (char)i; a[i].a.i = 10 * i; a[i].a.s = 1; a[i].a.p = i % 2 ? &x : &y;
        a[i].u.p = &a[i].a.i; a[i].tail = (char)(i + 1);
    }
    move(&a[1], &a[0], 3 * sizeof a[0]);
    if (a[3].a.i != 20 || *a[3].a.p != 2 || *a[2].a.p != 5 || a[3].tail != 3) return 9;
    if (a[3].u.p != &a[2].a.i || *a[3].u.p != 10) return 10;
    move(&a[0], &a[2], 2 * sizeof a[0]);
    if (a[1].a.i != 20 || a[0].a.i != 10) return 11;

    /* through a local, a parameter, a result, casts and the comma */
    unsigned char *f = (unsigned char *)&p, *g = (unsigned char *)&r;
    for (unsigned i = 0; i < sizeof p; i++) {
        unsigned char c, d;
        c = d = id(f[i]);
        g[i] = (unsigned char)sid((signed char)((void)i, c));
        if (d != c) return 12;
    }
    if (*r != 2) return 13;

    /* the numbers of the bytes are those of the object */
    int n = 0x01020304;
    unsigned char *b = (unsigned char *)&n;
    if (b[0] != 4 || b[3] + b[2] != 3) return 14;
    signed char neg = -1;
    unsigned char *z = (unsigned char *)&neg;
    int wide = *z;
    if (wide != 255 || *(signed char *)z != -1) return 15;
    return 0;
}
