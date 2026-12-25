# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with defined behaviour, for scripts/difftest-random.sh.

Usage: gen_rounding.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

The operations on `float`, `double` and `long double` where they are hard:
results at the middle of two values of the type and just beside it, sums whose
smaller operand is mostly shifted out, subnormal results, results at the limit
of the type, infinities, NaNs, zeros of both signs (C17 6.5.5, 6.5.6, 6.5.8,
6.5.9, Annex F: IEC 60559, rounding to nearest, ties to even); conversions
between the types and with integers (6.3.1.4, 6.3.1.5), those to an integer
type only of a value whose integral part the type has; and decimal constants at
the middle of two values and just beside it (6.4.4.2p3).

The generator computes every result itself, with rational numbers, so nothing
is taken from a compiler. main returns 0, or the number of the first check that
fails. `long double` is binary128 for safecc, as on RISC-V. A host that has the
format, as `long double` or as `_Float128`, makes these checks too; another one
(macOS, or clang on x86) leaves them out, and makes those of the other types.
"""
import random
import sys
from fractions import Fraction as Q

# precision and least exponent of a normal number; the largest is 1 - it
FMT = {'f': (24, -126), 'd': (53, -1022), 'q': (113, -16382)}
NAME = {'f': 'float', 'd': 'double', 'q': 'quad'}
BITS = {'f': 32, 'd': 64}
INTS = {'int': (-2**31, 2**31 - 1), 'unsigned': (0, 2**32 - 1), 'long long': (-2**63, 2**63 - 1),
        'unsigned long long': (0, 2**64 - 1), 'short': (-2**15, 2**15 - 1), 'unsigned char': (0, 255)}
TO = {'int': 'i', 'unsigned': 'u', 'long long': 'l', 'unsigned long long': 'w', 'short': 's', 'unsigned char': 'c'}


def exponent(x):
    """The exponent of the leading digit of `x` > 0 in base 2."""
    e = x.numerator.bit_length() - x.denominator.bit_length()
    return e if Q(2) ** e <= x else e - 1


class V:
    """A value: a number and its sign (that of a zero counts), an infinity
    (`x` None) or a NaN."""
    def __init__(self, x, neg=False, nan=False):
        self.x, self.neg, self.nan = x, neg if x is None or x == 0 else x < 0, nan

    def key(self):
        return 'nan' if self.nan else (self.x, self.neg)


NAN = V(None, nan=True)


def inf(neg):
    return V(None, neg)


def ulp(t, x):
    """The distance of the values of the type around `x`."""
    p, emin = FMT[t]
    return Q(2) ** (max(exponent(abs(x)), emin) - p + 1 if x else emin - p + 1)


def rnd(t, x, neg=False):
    """`x` rounded to the type; `neg` is the sign of a zero."""
    if x == 0:
        return V(Q(0), neg)
    p, emin = FMT[t]
    u = ulp(t, x)
    n = abs(x) / u
    m = n.numerator // n.denominator
    r = n - m
    if r > Q(1, 2) or (r == Q(1, 2) and m % 2):
        m += 1
    y = m * u
    if y >= Q(2) ** (2 - emin):
        return inf(x < 0)
    return V(-y if x < 0 else y, x < 0)


def op(t, o, a, b):
    """`a o b` in the type `t`, for values of it."""
    if a.nan or b.nan:
        return NAN
    if o == '-':
        return op(t, '+', a, V(-b.x, not b.neg) if b.x is not None else inf(not b.neg))
    neg = a.neg != b.neg
    if o == '+':
        if a.x is None or b.x is None:
            return NAN if a.x is None and b.x is None and neg else a if a.x is None else b
        return rnd(t, a.x + b.x, a.neg and b.neg)
    if o == '*':
        if a.x is None or b.x is None:
            return NAN if a.x == 0 or b.x == 0 else inf(neg)
        return rnd(t, a.x * b.x, neg)
    if a.x is None:
        return NAN if b.x is None else inf(neg)
    if b.x is None:
        return V(Q(0), neg)
    if b.x == 0:
        return NAN if a.x == 0 else inf(neg)
    return rnd(t, a.x / b.x, neg)


def rel(o, a, b):
    if a.nan or b.nan:
        return o == '!='
    big = Q(2) ** 20000
    x, y = [(-big if v.neg else big) if v.x is None else v.x for v in (a, b)]
    return {'<': x < y, '<=': x <= y, '>': x > y, '>=': x >= y, '==': x == y, '!=': x != y}[o]


def lit(t, v):
    """A constant expression for a value of the type `t`, exact."""
    one, zero = {'f': ('1.0f', '0.0f'), 'd': ('1.0', '0.0'), 'q': ('F(1.0)', 'F(0.0)')}[t]
    if v.nan:
        return '%s/%s' % (zero, zero)
    if v.x is None:
        return '%s%s/%s' % ('-' if v.neg else '', one, zero)
    if v.x == 0:
        s = '0x0p0'
    else:
        m, e = abs(v.x).numerator, -abs(v.x).denominator.bit_length() + 1
        while m % 2 == 0:
            m, e = m // 2, e + 1
        s = '0x%xp%d' % (m, e)
    s = {'f': s + 'f', 'd': s, 'q': 'F(%s)' % s}[t]
    return '-' + s if v.neg else s


def bits(t, v):
    """The encoding of a `float` or `double` that is no NaN."""
    p, emin = FMT[t]
    w = BITS[t]
    if v.x is None:
        n = (2 ** (w - p) - 1) << (p - 1)
    elif v.x == 0:
        n = 0
    else:
        m = abs(v.x) / ulp(t, v.x)
        n = int(m) + ((max(exponent(abs(v.x)), emin) - emin) << (p - 1))
    return n | (int(v.neg) << (w - 1))


class G:
    def __init__(self, r):
        self.r, self.objs, self.checks = r, {t: [] for t in 'fdq'}, {'n': [], 'q': []}

    # Values of a type

    def mant(self, k):
        """An odd number of exactly `k` bits."""
        if k == 1:
            return 1
        return self.r.choice([self.r.getrandbits(k), 0, 2 ** k - 1]) % 2 ** (k - 1) | 2 ** (k - 1) | 1

    def digits(self, k):
        """A number of exactly `k` bits, odd or even: at the middle of it and
        the next one, the result is the even one of the two, so that a digit
        lost behind the middle shows only with the right one of these."""
        return self.mant(k) - self.r.randrange(2)

    def exp(self, t):
        """The exponent of the leading digit: mostly small, or near a limit."""
        emin = FMT[t][1]
        return self.r.choice([self.r.randrange(-20, 20), self.r.randrange(-20, 20), self.r.randrange(emin // 3, -emin // 3),
                              emin + self.r.randrange(4), -emin - self.r.randrange(3)])

    def val(self, t, e=None):
        """A value that uses all the digits of the type."""
        p, emin = FMT[t]
        e = self.exp(t) if e is None else e
        return rnd(t, self.r.choice([1, -1]) * self.digits(p) * Q(2) ** (max(e, emin) - p + 1))

    def odd(self, t):
        """A special value."""
        p, emin = FMT[t]
        big = Q(2) ** (2 - emin) - Q(2) ** (2 - emin - p)
        s = self.r.choice([False, True])
        x = self.r.choice([None, Q(0), Q(1), Q(2) ** emin, Q(2) ** (emin - p + 1), Q(2) ** emin - Q(2) ** (emin - p + 1), big])
        return inf(s) if x is None else V(-x if s else x, s)

    # Checks

    def obj(self, t, v):
        """An object that has the value, so that nothing is computed at
        translation; a NaN has no constant, and is made of two infinities."""
        self.objs[t].append(lit(t, v))
        return '%s_[%d]' % (t, len(self.objs[t]) - 1)

    def check(self, t, e, v, where=None):
        """The expression `e` of the type `t` has the value `v`."""
        if v.nan:
            c = 'n%s(%s)' % (t, e)
        elif t == 'q':
            c = 'eq(%s, %s)' % (e, lit(t, v))
        else:
            c = 'b%s(%s) == 0x%x%s' % (t, e, bits(t, v), 'u' if t == 'f' else 'ull')
        self.checks[where or ('q' if t == 'q' else 'n')].append(c)

    def arith(self, t, o, a, b):
        v = op(t, o, a, b)
        x, y = self.obj(t, a), self.obj(t, b)
        w = self.r.randrange(4)
        if w == 0:  # a compound assignment
            self.check(t, '(%s %s= %s)' % (self.obj(t, a), o, y), v)
        elif w == 1 and not (a.nan or b.nan):  # at translation (6.6p4)
            self.check(t, '(%s %s %s)' % (lit(t, a), o, '(%s)' % lit(t, b)), v)
        else:
            self.check(t, '%s %s %s' % (x, o, y), v)

    def add(self, t):
        """A sum at the middle of two values, or beside it by one of the last
        digits of the smaller operand."""
        p, _ = FMT[t]
        r = self.r
        a = self.val(t, r.randrange(-30, 30) if r.random() < .8 else None)
        if a.x is None or a.x == 0:
            return
        h = ulp(t, a.x) / 2
        # just above the middle: the digit that says so is lost if the sum does
        # not keep note of the digits that it shifts out
        above = 1 + Q(2) ** -r.randrange(3, p)
        b = rnd(t, r.choice([1, -1]) * h * r.choice([Q(1), Q(1), above, above, above, 1 - Q(2) ** -p,
                                                    Q(1, 2), Q(3), 2 ** r.randrange(1, p - 1) + Q(1)]))
        o = r.choice('+-')
        if r.random() < .3:
            a, b = b, a
        self.arith(t, o, a, b)

    def mul(self, t):
        """A product of one digit more than the type has: the middle; or of
        all digits."""
        p, _ = FMT[t]
        r = self.r
        if r.random() < .6:
            k = r.randrange(2, p - 1)
            a, b = [r.choice([1, -1]) * self.mant(j) * Q(2) ** r.randrange(-40, 40) for j in (k, p + 1 - k)]
            self.arith(t, '*', rnd(t, a), rnd(t, b))
        else:
            self.arith(t, '*', self.val(t), self.val(t))

    def small(self, t):
        """A subnormal result, or none: at the middle of two, or beside it."""
        p, emin = FMT[t]
        r = self.r
        n = r.choice([0, 1, 2, r.getrandbits(p - 4), 2 ** (p - 1) - 1])
        x = (n + Q(1, 2)) * Q(2) ** (emin - p + 1)
        x += r.choice([0, 0, 1, -1]) * x * Q(2) ** (1 - p) if n.bit_length() < p - 1 else 0
        s = 2 ** r.randrange(1, p)
        a = rnd(t, x * s)
        if r.random() < .5:
            self.arith(t, '/', a, V(Q(s)))
        else:
            self.arith(t, '*', a, V(Q(1, s)))

    def big(self, t):
        """A sum or a product at the limit of the type."""
        p, emin = FMT[t]
        r = self.r
        m = Q(2) ** (2 - emin) - Q(2) ** (2 - emin - p)
        s = r.choice([1, -1])
        h = Q(2) ** (1 - emin - p) * r.choice([Q(1), 1 - Q(2) ** -p, 1 + Q(2) ** (1 - p)])
        if r.random() < .6:
            self.arith(t, '+', V(s * m), rnd(t, s * h))
        else:
            self.arith(t, '*', V(s * m), rnd(t, 1 + r.choice([Q(2) ** (1 - p), -Q(2) ** -p])))

    def special(self, t):
        r = self.r
        self.arith(t, r.choice('+-*/'), self.odd(t), self.odd(t) if r.random() < .7 else self.val(t))

    def relation(self, t):
        """Every comparison of two values, one of them perhaps a NaN."""
        r = self.r
        a = r.choice([self.odd, self.val])(t)
        w = r.randrange(4)
        b = NAN if w == 0 else self.odd(t) if w == 1 else a if w == 2 else self.val(t)
        if w == 3 and a.x and abs(a.x) < Q(2) ** -FMT[t][1]:
            b = rnd(t, a.x + ulp(t, a.x))
        if r.random() < .5:
            a, b = b, a
        x, y = self.obj(t, a), self.obj(t, b)
        want = sum(2 ** i for i, o in enumerate(['<', '<=', '>', '>=', '==', '!=']) if rel(o, a, b))
        self.checks['q' if t == 'q' else 'n'].append('c%s(%s, %s) == %d' % (t, x, y, want))

    def convert(self, t, u):
        """A value of `t` to the narrower type `u`, at the middle of two."""
        p, emin = FMT[u]
        r = self.r
        e = r.choice([r.randrange(-30, 30), emin - r.randrange(p), emin, -emin])
        x = rnd(u, self.digits(p) * Q(2) ** (max(e, emin - p + 1) - p + 1))
        x = Q(2) ** (2 - emin) if x.x is None else x.x
        g = ulp(u, x) / 2
        a = rnd(t, r.choice([1, -1]) * (x + r.choice([1, -1]) * g * r.choice(
            [Q(1), 1 + Q(2) ** (p + 2 - FMT[t][0]), 1 - Q(2) ** (p + 2 - FMT[t][0])])))
        self.check(u, '(%s)%s' % (NAME[u], self.obj(t, a)), rnd(u, a.x, a.neg), 'q' if t == 'q' else None)

    def widen(self, t, u):
        """A value of `t` to the wider type `u`: exact."""
        a = self.r.choice([self.odd, self.val])(t)
        self.check(u, '(%s)%s' % (NAME[u], self.obj(t, a)), a)

    def of_int(self, t):
        """An integer to `t`: one at the middle of two values."""
        r = self.r
        p, _ = FMT[t]
        i = r.choice(['long long', 'unsigned long long'] if p > 32 else ['int', 'unsigned', 'long long', 'unsigned long long'])
        lo, hi = INTS[i]
        k = hi.bit_length()
        n = r.choice([lo, hi, r.randrange(lo, hi + 1)])
        if k > p:
            e = r.randrange(k - p)
            n = min(hi, ((2 * self.digits(p) + 1) << e) + r.choice([0, 0, 1, -1]))
            if lo and r.random() < .5:
                n = -n
        s = {'int': '%d' % n, 'unsigned': '%du' % n, 'long long': '%dLL' % n, 'unsigned long long': '%dULL' % n}[i]
        if n == lo and lo:
            s = '(%d%s - 1)' % (n + 1, 'LL' if k > 31 else '')
        self.check(t, '(%s)%s(%s)' % (NAME[t], TO[i], s), rnd(t, Q(n)))

    def to_int(self, t):
        """A value of `t` to an integer type that has its integral part:
        between two integers, and at the limits of the type."""
        r = self.r
        i = r.choice(list(INTS))
        lo, hi = INTS[i]
        x = r.choice([Q(hi + 1), Q(lo - 1), Q(r.randrange(lo, hi + 1)), Q(r.randrange(-300, 300)), Q(-1), Q(0)])
        for _ in range(9):  # the next value of the type towards zero, if need be
            v = rnd(t, x)
            n = abs(v.x).numerator // abs(v.x).denominator * (-1 if v.x < 0 else 1)
            if lo <= n <= hi:
                break
            x = v.x - ulp(t, v.x) / 2 * (1 if v.x > 0 else -1)
        else:
            return
        if v.x.denominator == 1 and ulp(t, v.x) < 1 and r.random() < .5 and lo < n < hi:
            v = rnd(t, v.x + ulp(t, v.x) * r.choice([1, -1]))
            n = abs(v.x).numerator // abs(v.x).denominator * (-1 if v.x < 0 else 1)
        c = '%dULL' % n if n >= 0 else '%dLL' % n if n > -2 ** 63 else '(%dLL - 1)' % (n + 1)
        self.checks['q' if t == 'q' else 'n'].append('(%s)%s == (%s)%s' % (i, self.obj(t, v), i, c))

    def decimal(self, t):
        """A decimal constant at the middle of two values of `t`, or beside it
        by a digit far behind."""
        p, _ = FMT[t]
        r = self.r
        v = abs(self.val(t, r.choice([r.randrange(-12, 12), r.randrange(p - 1, p + 9)])).x)
        x = v + ulp(t, v) / 2
        k = x.denominator.bit_length() - 1  # as many digits after the point
        s = str(x.numerator * 5 ** k).rjust(k + 1, '0')
        d = r.choice([0, 0, 1, -1])
        z = r.randrange(1, 9)
        s = str(int(s) * 10 ** z + d).rjust(k + z + 1, '0')
        x += Q(d, 10 ** (k + z))
        s = s[:-(k + z)] + '.' + s[-(k + z):]
        if r.random() < .4:  # the point elsewhere
            s, e = s.replace('.', '').lstrip('0'), -(k + z)
            s = '%s.%se%d' % (s[0], s[1:], e + len(s) - 1)
        self.check(t, {'f': s + 'f', 'd': s, 'q': 'F(%s)' % s}[t], rnd(t, x))

    def near(self, t):
        """A quotient of all digits: never the middle, but near it."""
        p, _ = FMT[t]
        b = self.mant(p)
        # a * 2^p = (2 q + 1) b +- a little, for a quotient q of p digits
        q = self.mant(p)
        a = (2 * q + 1) * b // 2 ** self.r.choice([p, p + 1])
        if a:
            self.arith(t, '/', rnd(t, Q(a)), V(Q(b) * Q(2) ** self.r.randrange(-9, 9)))


PRE = '''/* seed %d */
#include <float.h>
#if LDBL_MANT_DIG == 113
typedef long double quad;
#define F(x) x##L
#define QUAD 1
#elif defined __SIZEOF_FLOAT128__ && !defined __clang__
typedef _Float128 quad;
#define F(x) x##f128
#define QUAD 1
#endif
static unsigned bf(float x) { union { float f; unsigned u; } v; v.f = x; return v.u; }
static unsigned long long bd(double x) { union { double d; unsigned long long u; } v; v.d = x; return v.u; }
static int nf(float x) { return x != x; }
static int nd(double x) { return x != x; }
static int cf(float a, float b) { return (a < b) + 2 * (a <= b) + 4 * (a > b) + 8 * (a >= b) + 16 * (a == b) + 32 * (a != b); }
static int cd(double a, double b) { return (a < b) + 2 * (a <= b) + 4 * (a > b) + 8 * (a >= b) + 16 * (a == b) + 32 * (a != b); }
static int i(int x) { return x; }
static unsigned u(unsigned x) { return x; }
static long long l(long long x) { return x; }
static unsigned long long w(unsigned long long x) { return x; }
'''
PREQ = '''static int nq(quad x) { return x != x; }
static int eq(quad x, quad y) { return x == y && (x != 0 || 1 / x == 1 / y); }
static int cq(quad a, quad b) { return (a < b) + 2 * (a <= b) + 4 * (a > b) + 8 * (a >= b) + 16 * (a == b) + 32 * (a != b); }
'''


def prog(seed):
    r = random.Random(seed)
    g = G(r)
    for t in 'fd':
        for f in (g.add, g.add, g.mul, g.near, g.small, g.special, g.relation, g.of_int, g.to_int, g.decimal):
            f(t)
    r.choice([g.big, g.small])(r.choice('fd'))
    g.relation(r.choice('fd'))
    g.convert('d', 'f')
    g.convert('d', 'f')
    g.widen('f', 'd')
    for f in (g.add, g.add, g.relation) + tuple(r.sample([g.mul, g.near, g.small, g.special, g.big, g.of_int, g.to_int, g.decimal], 4)):
        f('q')
    g.convert('q', r.choice('fd'))
    g.widen(r.choice('fd'), 'q')
    o = [PRE % seed]
    for t in 'fd':
        o.append('static %s %s_[] = {%s};' % (NAME[t], t, ', '.join(g.objs[t])))
    o += ['#ifdef QUAD', PREQ + 'static quad q_[] = {%s};' % ', '.join(g.objs['q']), '#endif', 'int main(void) {']
    k = 0
    for sec in 'nq':
        if sec == 'q':
            o.append('#ifdef QUAD')
        for c in g.checks[sec]:
            k += 1
            o.append('  if (!(%s)) return %d;' % (c, k))
    o += ['#endif', '  return 0;', '}']
    return '\n'.join(o) + '\n'


def main():
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for n in range(a, b):
        with open('%s/r%04d.c' % (d, n), 'w') as f:
            f.write(prog(n))


if __name__ == '__main__':
    main()
