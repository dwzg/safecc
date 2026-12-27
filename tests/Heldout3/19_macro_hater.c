// Exact fractions. Constants are enums and const objects, small functions
// are inline, and there is nothing for the preprocessor to do.
#include <stdbool.h>
#include <stdint.h>

enum { harmonic_terms = 20, continued_terms = 10, exit_broken = 1 };

struct fraction {
    int64_t num;
    int64_t den;    // always positive, gcd(num, den) == 1
};

static const struct fraction zero = { 0, 1 };
static const struct fraction one = { 1, 1 };

static inline int64_t absolute(int64_t x)
{
    return x < 0 ? -x : x;
}

static inline int64_t gcd(int64_t a, int64_t b)
{
    while (b != 0) {
        const int64_t rest = a % b;
        a = b;
        b = rest;
    }
    return a;
}

static inline struct fraction make(int64_t num, int64_t den)
{
    const int64_t common = gcd(absolute(num), absolute(den));
    const int64_t sign = den < 0 ? -1 : 1;
    const struct fraction result = { sign * num / common, sign * den / common };
    return result;
}

static struct fraction add(struct fraction a, struct fraction b)
{
    const int64_t common = gcd(a.den, b.den);
    return make(a.num * (b.den / common) + b.num * (a.den / common),
                a.den / common * b.den);
}

static struct fraction negate(struct fraction a)
{
    a.num = -a.num;
    return a;
}

static struct fraction invert(struct fraction a)
{
    return make(a.den, a.num);
}

static inline bool equal(struct fraction a, struct fraction b)
{
    return a.num == b.num && a.den == b.den;
}

static struct fraction harmonic(int n)
{
    struct fraction sum = zero;
    for (int k = 1; k <= n; k++)
        sum = add(sum, make(1, k));
    return sum;
}

// [1; 2, 2, 2, ...] approaches the square root of two
static struct fraction sqrt2_convergent(int n)
{
    const struct fraction two = { 2, 1 };
    struct fraction tail = two;
    for (int k = 1; k < n; k++)
        tail = add(two, invert(tail));
    return add(one, invert(tail));
}

int main(void)
{
    const struct fraction h = harmonic(harmonic_terms);
    const struct fraction known = { 55835135, 15519504 };
    if (!equal(h, known))
        return exit_broken;

    struct fraction back = h;
    for (int k = harmonic_terms; k > 0; k--)
        back = add(back, negate(make(-1, -k)));
    if (!equal(back, zero))
        return exit_broken;

    const struct fraction r = sqrt2_convergent(continued_terms);
    const int64_t error = r.num * r.num - 2 * r.den * r.den;
    if (absolute(error) != 1)
        return exit_broken;

    return (int)((r.num + h.den + (error + 1)) % 199) + 50;
}
