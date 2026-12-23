/* RS(n, n-2t) over GF(2^8) with polynomial 0x11D and first root alpha^0.
 * Systematic encoder; decoder with syndromes, Berlekamp-Massey, Chien search
 * and Forney's formula.  Known erasure positions may be supplied. */

#include <stddef.h>
#include <stdint.h>

#define GF_POLY   0x11D
#define MAX_PAR   32

typedef uint8_t gf;

static gf gf_exp[510];          /* doubled, so that log sums need no modulo */
static gf gf_log[256];

static void gf_init(void)
{
    unsigned x = 1;
    int i;

    for (i = 0; i < 255; i++) {
        gf_exp[i] = gf_exp[i + 255] = (gf)x;
        gf_log[x] = (gf)i;
        x <<= 1;
        if (x & 0x100)
            x ^= GF_POLY;
    }
}

static gf mul(gf a, gf b)
{
    return a && b ? gf_exp[gf_log[a] + gf_log[b]] : 0;
}

static gf divide(gf a, gf b)            /* b != 0 */
{
    return a ? gf_exp[gf_log[a] + 255 - gf_log[b]] : 0;
}

/* Polynomials are stored with the constant term first. */
static gf poly_eval(const gf *p, int deg, gf x)
{
    gf y = p[deg];

    while (deg-- > 0)
        y = mul(y, x) ^ p[deg];
    return y;
}

typedef struct {
    int parity;
    gf  gen[MAX_PAR + 1];
} rs_code;

static void rs_init(rs_code *c, int parity)
{
    int i, j;

    c->parity = parity;
    c->gen[0] = 1;
    for (i = 0; i < parity; i++) {      /* multiply by (x + alpha^i) */
        c->gen[i + 1] = 1;
        for (j = i; j > 0; j--)
            c->gen[j] = c->gen[j - 1] ^ mul(c->gen[j], gf_exp[i]);
        c->gen[0] = mul(c->gen[0], gf_exp[i]);
    }
}

/* Appends the parity bytes to msg[0..k-1]. */
static void rs_encode(const rs_code *c, gf *msg, int k)
{
    gf *rem = msg + k;
    int i, j, p = c->parity;

    for (i = 0; i < p; i++)
        rem[i] = 0;
    for (i = 0; i < k; i++) {
        gf fb = msg[i] ^ rem[0];
        for (j = 0; j < p - 1; j++)
            rem[j] = rem[j + 1] ^ mul(fb, c->gen[p - 1 - j]);
        rem[p - 1] = mul(fb, c->gen[0]);
    }
}

static int syndromes(const rs_code *c, const gf *word, int n, gf *syn)
{
    int i, j, any = 0;

    for (i = 0; i < c->parity; i++) {
        gf s = 0;
        for (j = 0; j < n; j++)
            s = mul(s, gf_exp[i]) ^ word[j];
        syn[i] = s;
        any |= s;
    }
    return any != 0;
}

/* Corrects in place.  Returns the number of corrected symbols, or -1 if the
 * word cannot be decoded (it is then unchanged). */
static int rs_decode(const rs_code *c, gf *word, int n, const uint8_t *erased, int nerased)
{
    gf syn[MAX_PAR], lambda[MAX_PAR + 1], prev[MAX_PAR + 1], tmp[MAX_PAR + 1];
    gf omega[MAX_PAR], value[MAX_PAR];
    int where[MAX_PAR];
    int p = c->parity, L, i, j, r, found;

    if (nerased > p)
        return -1;
    if (!syndromes(c, word, n, syn))
        return 0;

    /* start from the erasure locator polynomial */
    for (i = 0; i <= p; i++)
        lambda[i] = 0;
    lambda[0] = 1;
    for (i = 0; i < nerased; i++) {
        gf x = gf_exp[n - 1 - erased[i]];
        for (j = i + 1; j > 0; j--)
            lambda[j] ^= mul(lambda[j - 1], x);
    }
    for (i = 0; i <= p; i++)
        prev[i] = lambda[i];
    L = nerased;

    for (r = nerased; r < p; r++) {
        gf delta = 0;
        for (i = 0; i <= L && i <= r; i++)
            delta ^= mul(lambda[i], syn[r - i]);
        for (i = p; i > 0; i--)         /* prev *= x */
            prev[i] = prev[i - 1];
        prev[0] = 0;
        if (delta == 0)
            continue;
        for (i = 0; i <= p; i++)
            tmp[i] = lambda[i] ^ mul(delta, prev[i]);
        if (2 * L <= r + nerased) {
            L = r + 1 + nerased - L;
            for (i = 0; i <= p; i++)
                prev[i] = divide(lambda[i], delta);
        }
        for (i = 0; i <= p; i++)
            lambda[i] = tmp[i];
    }
    if (2 * L - nerased > p)
        return -1;

    /* omega = syn * lambda mod x^p */
    for (i = 0; i < p; i++) {
        omega[i] = 0;
        for (j = 0; j <= i; j++)
            omega[i] ^= mul(syn[i - j], lambda[j]);
    }

    found = 0;
    for (i = 0; i < n; i++) {
        int power = n - 1 - i;                  /* locator alpha^power */
        gf xinv = gf_exp[(255 - power) % 255], num, den = 0;

        if (poly_eval(lambda, p, xinv) != 0)
            continue;
        if (found == L)
            return -1;
        num = poly_eval(omega, p - 1, xinv);
        for (j = 1; j <= p; j += 2)             /* formal derivative */
            den ^= mul(lambda[j], gf_exp[(255 - power) * (j - 1) % 255]);
        if (den == 0)
            return -1;
        where[found] = i;
        value[found++] = mul(gf_exp[power], divide(num, den));
    }
    if (found != L)
        return -1;
    for (i = 0; i < found; i++)
        word[where[i]] ^= value[i];
    if (syndromes(c, word, n, syn)) {           /* miscorrection: undo */
        for (i = 0; i < found; i++)
            word[where[i]] ^= value[i];
        return -1;
    }
    return found;
}

/* ------------------------------------------------------------------------- */

static uint32_t lfsr = 0xACE1u;

static uint32_t rnd(uint32_t n)
{
    int i;

    for (i = 0; i < 16; i++)
        lfsr = (lfsr >> 1) ^ ((0u - (lfsr & 1u)) & 0xD0000001u);
    return lfsr % n;
}

static int count_diff(const gf *a, const gf *b, int n)
{
    int d = 0;

    while (n-- > 0)
        d += *a++ != *b++;
    return d;
}

/* QR code, version 1-M: the "HELLO WORLD" codewords from the tutorials. */
static const gf qr_data[16] = {
    32, 91, 11, 120, 209, 114, 220, 77, 67, 64, 236, 17, 236, 17, 236, 17
};
static const gf qr_parity[10] = { 196, 35, 39, 119, 235, 215, 231, 226, 93, 23 };

int main(void)
{
    static const struct { int n, parity; } codes[] = { { 255, 32 }, { 60, 16 }, { 26, 10 }, { 8, 2 } };
    rs_code code;
    gf sent[255], got[255];
    uint8_t pos[255];
    uint32_t digest = 0;
    int c, i, trial, refused = 0, fooled = 0;

    gf_init();
    rs_init(&code, 10);
    for (i = 0; i < 16; i++)
        sent[i] = qr_data[i];
    rs_encode(&code, sent, 16);
    if (count_diff(sent + 16, qr_parity, 10) != 0)
        return 1;

    for (c = 0; c < (int)(sizeof codes / sizeof codes[0]); c++) {
        const int n = codes[c].n, p = codes[c].parity;

        rs_init(&code, p);
        for (i = 0; i <= p; i++)
            digest = digest * 31 + code.gen[i];
        for (trial = 0; trial < 40; trial++) {
            int erasures = trial % (p + 1);
            int errors = (p - erasures) / 2, bad;

            if (trial % 8 == 7)
                errors += 1 + (int)rnd(3);      /* more than it can take */
            if (erasures + errors > n)
                errors = n - erasures;
            for (i = 0; i < n - p; i++)
                sent[i] = (gf)rnd(256);
            rs_encode(&code, sent, n - p);
            for (i = 0; i < n; i++) {
                got[i] = sent[i];
                pos[i] = (uint8_t)i;
            }
            /* damage distinct random positions; tell about the first ones */
            for (i = 0; i < erasures + errors; i++) {
                int j = i + (int)rnd((uint32_t)(n - i));
                uint8_t t = pos[i];
                pos[i] = pos[j];
                pos[j] = t;
                got[pos[i]] ^= (gf)(1 + rnd(255));
            }
            bad = count_diff(sent, got, n);
            i = rs_decode(&code, got, n, pos, erasures);
            if (trial % 8 != 7) {
                if (count_diff(sent, got, n) != 0 || i < bad)
                    return 2 + c;
                digest = digest * 31 + (uint32_t)i;
            } else if (i < 0) {
                refused++;
                if (count_diff(sent, got, n) != bad)
                    return 6;
            } else {
                fooled++;
            }
            digest = digest * 31 + got[n - 1];
        }
    }
    if (refused < 10)
        return 7;
    digest = digest * 31 + (uint32_t)(refused * 64 + fooled);
    return 8 + (int)((digest ^ digest >> 13) % 242u);
}
