/*
 * bignum.c -- fixed-capacity unsigned big integers, base 2^32, little endian.
 *
 * Computes 60!, Fibonacci(300) and 2^400, converts to and from decimal, and
 * checks some identities between them.
 */
#include <stdint.h>
#include <stddef.h>

#define LIMBS 16
#define DIGITS (LIMBS * 10 + 1)

typedef struct {
    int n;                      /* limbs in use; no leading zero limb */
    uint32_t d[LIMBS];
} big;

static void big_set(big *a, uint32_t v)
{
    a->n = v != 0;
    a->d[0] = v;
}

static void big_norm(big *a)
{
    while (a->n > 0 && a->d[a->n - 1] == 0)
        a->n--;
}

static int big_cmp(const big *a, const big *b)
{
    if (a->n != b->n)
        return a->n < b->n ? -1 : 1;
    for (int i = a->n - 1; i >= 0; i--)
        if (a->d[i] != b->d[i])
            return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}

/* r = a * m + c; r may alias a.  Returns the carry that did not fit. */
static uint32_t big_muladd(big *r, const big *a, uint32_t m, uint32_t c)
{
    uint64_t t = c;
    int i, n = a->n;

    for (i = 0; i < n; i++) {
        t += (uint64_t)a->d[i] * m;
        r->d[i] = (uint32_t)t;
        t >>= 32;
    }
    if (t != 0 && i < LIMBS) {
        r->d[i++] = (uint32_t)t;
        t = 0;
    }
    r->n = i;
    big_norm(r);
    return (uint32_t)t;
}

static uint32_t big_add(big *r, const big *a, const big *b)
{
    uint64_t t = 0;
    int i, n = a->n > b->n ? a->n : b->n;

    for (i = 0; i < n; i++) {
        if (i < a->n) t += a->d[i];
        if (i < b->n) t += b->d[i];
        r->d[i] = (uint32_t)t;
        t >>= 32;
    }
    if (t && i < LIMBS) {
        r->d[i++] = (uint32_t)t;
        t = 0;
    }
    r->n = i;
    return (uint32_t)t;
}

/* Divide in place by a small number, returning the remainder. */
static uint32_t big_divsmall(big *a, uint32_t v)
{
    uint64_t rem = 0;
    for (int i = a->n - 1; i >= 0; i--) {
        rem = rem << 32 | a->d[i];
        a->d[i] = (uint32_t)(rem / v);
        rem %= v;
    }
    big_norm(a);
    return (uint32_t)rem;
}

/* Schoolbook product; the result must fit. */
static void big_mul(big *r, const big *a, const big *b)
{
    big t = { .n = a->n + b->n };

    for (int i = 0; i < a->n; i++) {
        uint64_t c = 0;
        for (int j = 0; j < b->n; j++) {
            c += (uint64_t)a->d[i] * b->d[j] + t.d[i + j];
            t.d[i + j] = (uint32_t)c;
            c >>= 32;
        }
        t.d[i + b->n] = (uint32_t)c;
    }
    big_norm(&t);
    *r = t;
}

static char *big_dec(const big *a, char buf[DIGITS])
{
    char *p = buf + DIGITS - 1;
    big t = *a;

    *p = '\0';
    do {
        *--p = (char)('0' + big_divsmall(&t, 10));
    } while (t.n);
    return p;
}

static void big_parse(big *a, const char *s)
{
    for (big_set(a, 0); *s; s++) {
        if (a->n == 0)
            big_set(a, (uint32_t)(*s - '0'));
        else
            big_muladd(a, a, 10, (uint32_t)(*s - '0'));
    }
}

static int streq(const char *a, const char *b)
{
    for (; *a == *b; a++, b++)
        if (*a == '\0')
            return 1;
    return 0;
}

int main(void)
{
    big f, a, b, c, p;
    char buf[DIGITS];
    int i, digits = 0;

    big_set(&f, 1);
    for (i = 2; i <= 60; i++)
        if (big_muladd(&f, &f, (uint32_t)i, 0))
            return 1;
    const char *s = big_dec(&f, buf);
    big_parse(&a, s);
    if (big_cmp(&a, &f) != 0)
        return 2;
    for (; *s; s++)
        digits += *s - '0';
    if (digits % 9 != 0)
        return 3;

    /* Fibonacci; Cassini: F(n-1)F(n+1) = F(n)^2 + 1 for even n */
    big_set(&a, 0);
    big_set(&b, 1);
    for (i = 0; i < 300; i++) {
        big_add(&c, &a, &b);
        a = b;
        b = c;
    }                           /* a = F(300), b = F(301) */
    if (!streq(big_dec(&a, buf),
               "2222322446294204455297398934619099672066"
               "66939096499764990979600"))
        return 4;
    big prev, l, r;
    big_set(&prev, 0);
    big_set(&c, 1);
    for (i = 0; i < 299; i++) {
        big t;
        big_add(&t, &prev, &c);
        prev = c;
        c = t;
    }                           /* prev = F(299), c = F(300) */
    if (big_cmp(&c, &a) != 0)
        return 5;
    big_mul(&l, &prev, &b);
    big_mul(&r, &a, &a);
    big_set(&p, 1);
    big_add(&r, &r, &p);
    if (big_cmp(&l, &r) != 0)
        return 6;

    for (i = 0; i < 400; i++)
        big_add(&p, &p, &p);
    if (p.n != 13 || p.d[12] != 1u << 16)
        return 7;
    for (s = big_dec(&p, buf); *s; s++)
        digits += *s - '0';
    return (digits + (int)big_divsmall(&f, 1000003) % 50) % 118 + 8;
}
