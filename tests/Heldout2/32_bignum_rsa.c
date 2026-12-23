/*
 * Multi-precision integers with 32-bit limbs, Montgomery multiplication, a
 * Miller-Rabin test and RSA with a (far too short) 256-bit modulus.
 */
#include <stdint.h>
#include <stddef.h>

#define LIMBS 16                        /* 512 bits */

typedef uint32_t limb;
typedef struct { limb d[LIMBS]; } bn;   /* little-endian limbs */

/* --- basics ------------------------------------------------------------- */

static void bn_set(bn *r, limb v)
{
    int i;
    for (i = 1; i < LIMBS; i++)
        r->d[i] = 0;
    r->d[0] = v;
}

static int bn_cmp(const bn *a, const bn *b)
{
    int i;
    for (i = LIMBS - 1; i >= 0; i--)
        if (a->d[i] != b->d[i])
            return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}

static limb bn_add(bn *r, const bn *a, const bn *b)
{
    uint64_t c = 0;
    int i;
    for (i = 0; i < LIMBS; i++) {
        c += (uint64_t)a->d[i] + b->d[i];
        r->d[i] = (limb)c;
        c >>= 32;
    }
    return (limb)c;
}

static limb bn_sub(bn *r, const bn *a, const bn *b)
{
    limb borrow = 0;
    int i;
    for (i = 0; i < LIMBS; i++) {
        uint64_t t = (uint64_t)a->d[i] - b->d[i] - borrow;
        r->d[i] = (limb)t;
        borrow = (limb)(t >> 63);
    }
    return borrow;
}

static int bn_bit(const bn *a, int i) { return (int)(a->d[i / 32] >> (i % 32) & 1u); }

static int bn_bits(const bn *a)
{
    int i = LIMBS * 32;
    while (i > 0 && !bn_bit(a, i - 1))
        i--;
    return i;
}

static void bn_shr1(bn *a)
{
    int i;
    for (i = 0; i < LIMBS - 1; i++)
        a->d[i] = a->d[i] >> 1 | a->d[i + 1] << 31;
    a->d[i] >>= 1;
}

/* Low half of the product; operands of up to 256 bits are exact. */
static void bn_mul(bn *r, const bn *a, const bn *b)
{
    bn t;
    int i, j;
    bn_set(&t, 0);
    for (i = 0; i < LIMBS; i++) {
        uint64_t c = 0;
        for (j = 0; i + j < LIMBS; j++) {
            c += (uint64_t)a->d[i] * b->d[j] + t.d[i + j];
            t.d[i + j] = (limb)c;
            c >>= 32;
        }
    }
    *r = t;
}

/* q = a / m, r = a mod m, bit by bit; either result may be omitted */
static void bn_divmod(bn *q, bn *r, const bn *a, const bn *m)
{
    bn rem, quo;
    int i;
    bn_set(&rem, 0);
    bn_set(&quo, 0);
    for (i = bn_bits(a) - 1; i >= 0; i--) {
        limb carry = bn_add(&rem, &rem, &rem);
        rem.d[0] |= (limb)bn_bit(a, i);
        if (carry || bn_cmp(&rem, m) >= 0) {
            bn_sub(&rem, &rem, m);
            quo.d[i / 32] |= (limb)1 << (i % 32);
        }
    }
    if (q)
        *q = quo;
    if (r)
        *r = rem;
}

/* --- Montgomery arithmetic for odd moduli -------------------------------- */

typedef struct {
    bn m, rr;           /* rr = R^2 mod m, R = 2^(32 n) */
    int n;              /* limbs in use */
    limb inv;           /* -1/m mod 2^32 */
} mont;

static void mont_init(mont *ctx, const bn *m)
{
    limb x = 1;
    bn t;
    int i;

    ctx->m = *m;
    ctx->n = (bn_bits(m) + 31) / 32;
    for (i = 0; i < 5; i++)             /* Newton: doubles the correct bits */
        x *= 2 - m->d[0] * x;
    ctx->inv = 0u - x;
    bn_set(&t, 1);
    for (i = 0; i < 64 * ctx->n; i++) {
        limb carry = bn_add(&t, &t, &t);
        if (carry || bn_cmp(&t, m) >= 0)
            bn_sub(&t, &t, m);
    }
    ctx->rr = t;
}

/* r = a b / R mod m */
static void mont_mul(const mont *ctx, bn *r, const bn *a, const bn *b)
{
    limb t[LIMBS + 2] = { 0 };
    const int n = ctx->n;
    bn out;
    int i, j;

    for (i = 0; i < n; i++) {
        uint64_t c = 0;
        limb q;
        for (j = 0; j < n; j++) {
            c += (uint64_t)a->d[i] * b->d[j] + t[j];
            t[j] = (limb)c;
            c >>= 32;
        }
        c += t[n];
        t[n] = (limb)c;
        t[n + 1] = (limb)(c >> 32);

        q = t[0] * ctx->inv;
        c = (uint64_t)q * ctx->m.d[0] + t[0];
        c >>= 32;
        for (j = 1; j < n; j++) {
            c += (uint64_t)q * ctx->m.d[j] + t[j];
            t[j - 1] = (limb)c;
            c >>= 32;
        }
        c += t[n];
        t[n - 1] = (limb)c;
        t[n] = t[n + 1] + (limb)(c >> 32);
    }
    bn_set(&out, 0);
    for (i = 0; i < n; i++)
        out.d[i] = t[i];
    if (t[n] != 0 || bn_cmp(&out, &ctx->m) >= 0) {
        bn_sub(&out, &out, &ctx->m);
        for (i = n; i < LIMBS; i++)     /* the borrow cancels t[n] */
            out.d[i] = 0;
    }
    *r = out;
}

static void bn_powmod(bn *r, const bn *base, const bn *e, const bn *m)
{
    mont ctx;
    bn acc, b, one;
    int i;

    mont_init(&ctx, m);
    bn_divmod(NULL, &b, base, m);
    bn_set(&one, 1);
    mont_mul(&ctx, &b, &b, &ctx.rr);
    mont_mul(&ctx, &acc, &one, &ctx.rr);
    for (i = bn_bits(e) - 1; i >= 0; i--) {
        mont_mul(&ctx, &acc, &acc, &acc);
        if (bn_bit(e, i))
            mont_mul(&ctx, &acc, &acc, &b);
    }
    mont_mul(&ctx, r, &acc, &one);
}

/* --- number theory ---------------------------------------------------------- */

static int is_probable_prime(const bn *n)
{
    static const limb bases[] = { 2, 3, 5, 7, 11, 13 };
    bn one, nm1, d, x, a;
    int s = 0, i, k;
    size_t b;

    bn_set(&one, 1);
    if (!(n->d[0] & 1))
        return 0;
    bn_sub(&nm1, n, &one);
    d = nm1;
    while (!(d.d[0] & 1)) {
        bn_shr1(&d);
        s++;
    }
    for (b = 0; b < sizeof bases / sizeof bases[0]; b++) {
        bn_set(&a, bases[b]);
        bn_powmod(&x, &a, &d, n);
        if (bn_cmp(&x, &one) == 0)
            continue;
        for (i = 0, k = 0; i < s; i++) {
            if (bn_cmp(&x, &nm1) == 0) {
                k = 1;
                break;
            }
            bn_mul(&x, &x, &x);         /* 128-bit candidates: no overflow */
            bn_divmod(NULL, &x, &x, n);
        }
        if (!k)
            return 0;
    }
    return 1;
}

/* Inverse of the small number e modulo m: (1 + m k) / e for the right k. */
static int inverse_small(bn *r, limb e, const bn *m)
{
    bn t, u, rem;
    limb k;

    for (k = 1; k < e; k++) {
        bn_set(&t, k);
        bn_mul(&t, &t, m);
        bn_set(&u, 1);
        bn_add(&t, &t, &u);
        bn_set(&u, e);
        bn_divmod(r, &rem, &t, &u);
        if (bn_bits(&rem) == 0)
            return 1;
    }
    return 0;
}

static uint32_t seed = 0xC0FFEEu;

static void random_prime(bn *p, int bits)
{
    bn two;
    int i;

    bn_set(p, 0);
    for (i = 0; i < bits / 32; i++) {
        seed = seed * 1664525u + 1013904223u;
        p->d[i] = seed ^ seed >> 15;
    }
    p->d[0] |= 1;
    p->d[bits / 32 - 1] |= 0xC0000000u; /* the product gets its full length */
    bn_set(&two, 2);
    while (!is_probable_prime(p))
        bn_add(p, p, &two);
}

static void from_hex(bn *r, const char *s)
{
    int n = 0, i;

    bn_set(r, 0);
    while (s[n])
        n++;
    for (i = 0; i < n; i++) {
        int c = s[n - 1 - i];
        limb v = (limb)(c <= '9' ? c - '0' : c - 'a' + 10);
        r->d[i / 8] |= v << (i % 8 * 4);
    }
}

static uint32_t digest(uint32_t h, const bn *a)
{
    int i;
    for (i = 0; i < LIMBS; i++)
        h = (h ^ a->d[i]) * 16777619u;
    return h;
}

int main(void)
{
    static const char text[] = "Attack at dawn, bring tea";
    const limb e = 17;
    bn p, q, n, phi, d, m, c, back, one, t;
    uint32_t h = 2166136261u;
    size_t i;

    bn_set(&one, 1);
    /* 2^127 - 1 is prime, 2^127 + 1 is not; Fermat for a known value */
    from_hex(&m, "7fffffffffffffffffffffffffffffff");
    if (!is_probable_prime(&m))
        return 1;
    from_hex(&t, "80000000000000000000000000000001");
    if (is_probable_prime(&t))
        return 2;
    from_hex(&t, "123456789abcdef0fedcba9876543210");
    bn_sub(&c, &m, &one);
    bn_powmod(&back, &t, &c, &m);
    if (bn_cmp(&back, &one) != 0)
        return 3;

    /* division: a = q m + r */
    from_hex(&t, "deadbeefcafebabe0123456789abcdef00112233445566778899aabbccddeeff");
    bn_divmod(&q, &back, &t, &m);
    bn_mul(&c, &q, &m);
    bn_add(&c, &c, &back);
    if (bn_cmp(&c, &t) != 0 || bn_cmp(&back, &m) >= 0)
        return 4;

    /* key generation; phi must be prime to e */
    do {
        random_prime(&p, 128);
        random_prime(&q, 128);
        bn_mul(&n, &p, &q);
        bn_sub(&phi, &n, &p);
        bn_sub(&phi, &phi, &q);
        bn_add(&phi, &phi, &one);
    } while (!inverse_small(&d, e, &phi));
    if (bn_bits(&n) != 256)
        return 5;

    bn_set(&m, 0);
    for (i = 0; i < sizeof text - 1; i++)
        m.d[i / 4] |= (limb)(unsigned char)text[i] << (i % 4 * 8);
    bn_set(&t, e);
    bn_powmod(&c, &m, &t, &n);
    bn_powmod(&back, &c, &d, &n);
    if (bn_cmp(&back, &m) != 0 || bn_cmp(&c, &m) == 0)
        return 6;

    h = digest(h, &n);
    h = digest(h, &d);
    h = digest(h, &c);
    return 7 + (int)((h ^ h >> 16) % 243u);
}
