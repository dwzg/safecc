// Playing with big numbers: limbs in base 10^9, least significant first.
// Questions from the back of an envelope:
//   - digit sum of 100!          (known: 648)
//   - digit sum of 2^1000        (known: 1366)
//   - first Fibonacci number with 200 digits
//   - Lucas-Lehmer for a few Mersenne exponents
//   - is 1 + the product of the first primes prime? smallest factor
#include <stdint.h>
#include <stdbool.h>

#define BASE  1000000000u
#define LIMBS 40

typedef struct { int n; uint32_t d[LIMBS]; } big;   // n == 0 is zero

static big big_from(uint32_t v)
{
    big r = { 0 };
    while (v) { r.d[r.n++] = v % BASE; v /= BASE; }
    return r;
}

static void trim(big *a)
{
    while (a->n > 0 && a->d[a->n - 1] == 0) a->n--;
}

static void mul_small(big *a, uint32_t m, uint32_t add)
{
    uint64_t carry = add;
    for (int i = 0; i < a->n || carry; i++) {
        if (i == a->n) a->d[a->n++] = 0;
        carry += (uint64_t)a->d[i] * m;
        a->d[i] = (uint32_t)(carry % BASE);
        carry /= BASE;
    }
}

static uint32_t divmod_small(big *a, uint32_t m)
{
    uint64_t rest = 0;
    for (int i = a->n - 1; i >= 0; i--) {
        rest = rest * BASE + a->d[i];
        a->d[i] = (uint32_t)(rest / m);
        rest %= m;
    }
    trim(a);
    return (uint32_t)rest;
}

static void add_to(big *a, const big *b)
{
    uint32_t carry = 0;
    for (int i = 0; i < b->n || carry; i++) {
        if (i == a->n) a->d[a->n++] = 0;
        uint32_t s = a->d[i] + (i < b->n ? b->d[i] : 0) + carry;
        carry = s >= BASE;
        a->d[i] = carry ? s - BASE : s;
    }
}

static int cmp(const big *a, const big *b)
{
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (int i = a->n - 1; i >= 0; i--)
        if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}

static void sub_from(big *a, const big *b)          // a >= b
{
    uint32_t borrow = 0;
    for (int i = 0; i < a->n; i++) {
        uint32_t s = (i < b->n ? b->d[i] : 0) + borrow;
        borrow = a->d[i] < s;
        a->d[i] = borrow ? a->d[i] + BASE - s : a->d[i] - s;
    }
    trim(a);
}

static big mul(const big *a, const big *b)
{
    big r = { 0 };
    r.n = a->n + b->n;
    for (int i = 0; i < a->n; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < b->n; j++) {
            carry += r.d[i + j] + (uint64_t)a->d[i] * b->d[j];
            r.d[i + j] = (uint32_t)(carry % BASE);
            carry /= BASE;
        }
        r.d[i + b->n] = (uint32_t)carry;
    }
    trim(&r);
    return r;
}

// binary long division, slow and obviously right
static big mod(big a, const big *m)
{
    big shifted[300];
    int k = 0;
    shifted[0] = *m;
    while (cmp(&shifted[k], &a) <= 0 && k < 299) {
        shifted[k + 1] = shifted[k];
        mul_small(&shifted[k + 1], 2, 0);
        k++;
    }
    for (; k >= 0; k--)
        if (cmp(&shifted[k], &a) <= 0) sub_from(&a, &shifted[k]);
    return a;
}

static int digit_sum(big a)
{
    int s = 0;
    while (a.n) s += (int)divmod_small(&a, 10);
    return s;
}

static int digits(big a)
{
    int c = 0;
    while (a.n) { divmod_small(&a, 10); c++; }
    return c;
}

static bool mersenne_prime(int p)
{
    big m = big_from(1), s = big_from(4), two = big_from(2);
    for (int i = 0; i < p; i++) mul_small(&m, 2, 0);
    big one = big_from(1);
    sub_from(&m, &one);
    for (int i = 0; i < p - 2; i++) {
        s = mul(&s, &s);
        if (cmp(&s, &two) < 0) add_to(&s, &m);
        sub_from(&s, &two);
        s = mod(s, &m);
    }
    return s.n == 0;
}

static uint32_t euclid_factor(int count)
{
    big e = big_from(1);
    uint32_t p = 2;
    for (int found = 0; found < count; p++) {
        bool prime = true;
        for (uint32_t q = 2; q * q <= p; q++) if (p % q == 0) prime = false;
        if (prime) { mul_small(&e, p, 0); found++; }
    }
    add_to(&e, &(big){ 1, { 1 } });
    for (uint32_t f = 2; f < 1000; f++) {
        big copy = e;
        if (divmod_small(&copy, f) == 0) return f;
    }
    return 0;
}

int main(void)
{
    big f = big_from(1);
    for (uint32_t i = 2; i <= 100; i++) mul_small(&f, i, 0);
    int s1 = digit_sum(f);

    big t = big_from(1);
    for (int i = 0; i < 1000; i++) mul_small(&t, 2, 0);
    int s2 = digit_sum(t);
    if (s1 != 648 || s2 != 1366) return 1;

    big a = big_from(1), b = big_from(1);
    int index = 2;
    while (digits(b) < 200) {
        big c = b;
        add_to(&b, &a);
        a = c;
        index++;
    }

    int mask = 0;
    static const int exponents[] = { 11, 13, 17, 23, 31, 61, 67 };
    for (int i = 0; i < 7; i++)
        mask = mask * 2 + mersenne_prime(exponents[i]);
    if (mask != 0x36) return 2;                     // 13, 17, 31 and 61

    return (int)((uint32_t)(s1 + s2 + index + mask) + euclid_factor(6) + euclid_factor(8)) % 256;
}
