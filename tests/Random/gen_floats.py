# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with defined behaviour, for scripts/difftest-random.sh.

Usage: gen_floats.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Expressions, assignments and initializers of types `float`, `double` and
`long double`, mixed with integers: the arithmetic operators, comparisons,
conversions (C17 6.3.1.4, 6.3.1.5, 6.3.1.8), conditions, `?:`, compound
assignment, `++` and `--` on lvalues of all forms, objects, members, elements,
parameters, results, and constant expressions in initializers.

`float` and `double` are binary32 and binary64 on every host, and their
operations correctly rounded, so any value may occur, infinities and NaNs too;
of a NaN only that it is one is looked at. The host must not contract
expressions (6.5p8: -ffp-contract=off). `long double` has another format on
each host, so its operations are on values for which they are exact in 53 bits,
with bounds that the generator keeps track of, and what is looked at is the
value converted to `double`. A conversion to an integer type is of a value in
its range (6.3.1.4p1). The side effects of operands do not depend on their
order: a function that an operand calls counts its calls, and nothing else. The
programs are short, as each operation is a call that the interpreters run.
main returns a checksum.
"""
import random
import sys

NAME = {'f': 'float', 'd': 'double', 'q': 'long double'}
SUF = {'f': 'f', 'd': '', 'q': 'L'}
INTS = ['signed char', 'unsigned char', 'short', 'int', 'unsigned', 'long long', 'unsigned long long']

PRE = '''static unsigned h, calls; static void mix(unsigned x) { h = h * 31u + x; }
static void mixf(float x) { union { float f; unsigned u; } v; v.f = x; if (x != x) mix(5); else mix(v.u); }
static void mixd(double x) { union { double d; unsigned long long u; } v; v.d = x; if (x != x) mix(6); else { mix((unsigned)v.u); mix((unsigned)(v.u >> 32)); } }
struct s { char c; float f; double d; short n; long double q; int i; };
enum { N = %d, M = %d };
static int at(int i) { calls++; return i; }
static struct s *sp(struct s *p) { calls++; return p; }
static float *lf(float *p) { calls++; return p; }
static double *ld(double *p) { calls++; return p; }
static float ff(float x) { float y = x; calls++; y += 1.5f; y--; return y; }
static double fd(double x, float w) { calls++; x *= w; return x - 1; }
static long double fq(long double x) { long double y = x; calls++; y *= 2; y++; return y; }
static struct s mk(double d) { struct s v = {0}; calls++; v.d = d; v.f = d; return v; }
static int toi(double x) { return x > -2e9 && x < 2e9 ? (int)x : 77; }
static unsigned char toc(float x) { return x > -1 && x < 256 ? (unsigned char)x : 3; }
static unsigned long long toq(double x) { return x > -1 && x < 1.8e19 ? (unsigned long long)x : 9; }
'''


class G:
    def __init__(self, r):
        self.r = r

    def const(self, t):
        r = self.r
        w = r.randrange(8)
        if w < 4:
            s = r.choice(['0.0', '1.0', '0.5', '1.5', '2.25', '3.0', '10.', '.1', '0.3', '1e3', '7.75', '100.25', '1e-3'])
        elif w == 4:
            s = r.choice(['0x1p3', '0x1.8p-2', '0x1.921fb6p1', '0xap-4'])
        elif w == 5:
            s = r.choice(['1e30', '3.4e38', '1.2e-38', '1e-45', '16777216.', '16777217.'] if t == 'f' else
                         ['1e300', '1.7e308', '2.3e-308', '5e-324', '9007199254740992.', '9007199254740993.', '4503599627370497.5'])
        else:
            s = '%d.%d' % (r.randrange(200), r.randrange(100000))
        return s + SUF[t]

    def int(self):
        r = self.r
        return r.choice(['vi', 'vc', 'vu', 'vl', 'vw', 'g.n', 'g.i', 'N', 'M', '(int)sizeof(vd)', str(r.randrange(-9, 300)),
                         '%du' % r.getrandbits(32), '%dLL' % r.getrandbits(62), "'A'"])

    def leaf(self, t):
        r = self.r
        w = r.randrange(10)
        if w < 3:
            return 'v' + t
        if w < 5:
            return 'a%s[%s]' % (t, r.choice(['0', '1', '2', 'at(1)', 'at(2)', 'M & 1']))
        if w == 5:
            return r.choice(['g.', 'gp->', 'sp(&g)->']) + t
        if w == 6:
            return '(%s)%s' % (NAME[t], self.int())
        return self.const(t)

    def e(self, t, d):
        """An expression of type `t`, `float` or `double`."""
        r = self.r
        if d <= 0:
            return self.leaf(t)
        w = r.randrange(14)
        o = 'f' if t == 'd' else 'd'
        if w < 5:
            a, b = self.e(t, d - 1), self.e(t, 0)
            if r.random() < .3:
                b = self.int()
            elif t == 'd' and r.random() < .3:
                b = self.e('f', 0)
            if r.random() < .5:
                a, b = b, a
                if not self.has(t, a) and not self.has(t, b):
                    a = '(%s)%s' % (NAME[t], a)
            return '(%s %s %s)' % (a, r.choice('+-*/'), b)
        if w == 5:
            return '(%s)%s' % (NAME[t], self.e(o, d - 1))
        if w == 6:
            return '(- %s)' % self.e(t, d - 1)
        if w == 7:
            return '(%s ? %s : %s)' % (self.cond(d - 1), self.e(t, d - 1), self.e(t, 0) if r.random() < .6 or t == 'f' else self.int())
        if w == 8:
            return 'ff(%s)' % self.e(r.choice('fd'), d - 1) if t == 'f' else 'fd(%s, %s)' % (self.e('d', d - 1), self.e('f', 0))
        if w == 9:
            return 'mk(%s).%s' % (self.e('d', d - 1), t)
        if w == 10:
            return '(at(0), %s)' % self.e(t, d - 1)
        if w == 11:
            return '(%s)%s' % (NAME[t], self.q(0)[0])
        return self.leaf(t)

    def has(self, t, s):
        """Whether the operand `s` surely has the type `t`, at a glance."""
        return s.startswith(('v' + t, 'a%s[' % t, '(' + NAME[t] + ')', 'g.' + t, 'gp->' + t, 'mk(')) or \
            (s[0].isdigit() or s[0] == '.') and ('.' in s or 'p' in s) and (s.endswith('f') and not s.startswith('0x')) == (t == 'f')

    def cond(self, d):
        r = self.r
        w = r.randrange(8)
        if w < 4:
            t = r.choice('ffddq')
            if t == 'q':
                a = self.q(0)[0]
                b = r.choice([self.q(0)[0], self.e('d', 0), self.int()])
            else:
                a = self.e(t, d)
                b = r.choice([self.e(t, 0), self.e(r.choice('fd'), 0), self.int()])
            return '(%s %s %s)' % (a, r.choice(['<', '>', '<=', '>=', '==', '!=']), b)
        if w == 4:
            return '!%s' % r.choice([self.leaf('f'), self.leaf('d'), self.q(0)[0]])
        if w == 5:
            return '(%s %s %s)' % (self.leaf(r.choice('fd')), r.choice(['&&', '||']), self.cond(0))
        if w == 6:
            return '(_Bool)%s' % self.leaf(r.choice('fd'))
        return self.leaf(r.choice('fd'))

    def q(self, d):
        """A `long double` expression, and bounds for it: the magnitude is below
        2 to the first, and it is a multiple of 2 to the minus second."""
        r = self.r
        if d <= 0:
            w = r.randrange(7)
            if w == 0:
                return 'vq', 10, 6
            if w == 1:
                return 'aq[%s]' % r.choice(['0', '1', 'at(1)']), 10, 6
            if w == 2:
                return r.choice(['g.q', 'gp->q', 'sp(&g)->q']), 10, 6
            if w == 3:
                return '(long double)%s' % r.choice(['N', 'M', '17', '-300', 'at(9)', "'B'", '1.25', '2.5f']), 9, 2
            return r.choice([('1.0L', 1, 0), ('0.5L', 0, 1), ('-2.25L', 2, 2), ('100.0L', 7, 0), ('3L*1.0L', 2, 0), ('0x1.8p3L', 4, 0)])
        while True:
            w = r.randrange(9)
            a, i, m = self.q(d - 1)
            b, j, n = self.q(0)
            if w < 3:
                s = '(%s %s %s)' % (a, r.choice('+-'), b), max(i, j) + 1, max(m, n)
            elif w < 5:
                s = '(%s * %s)' % (a, b), i + j, m + n
            elif w == 5:
                k = r.randrange(1, 4)
                s = '(%s / %s)' % (a, r.choice(['%d', '%d.0f', '%d.0L']) % 2 ** k), i, m + k
            elif w == 6:
                s = 'fq(%s)' % a, i + 2, m
            elif w == 7:
                s = '(%s ? %s : %s)' % (self.cond(0), a, b), max(i, j), max(m, n)
            else:
                s = '(- %s)' % a, i, m
            if s[1] + s[2] <= 50:
                return s

    def lv(self, t):
        """An lvalue of type `t`, whose side effects are on `calls`, or on `k`,
        which nothing else reads."""
        r = self.r
        return r.choice(['v' + t, 'a%s[1]' % t, 'a%s[at(2)]' % t, 'a%s[k++ & 1]' % t, '*(a%s + 2)' % t, 'g.' + t, 'gp->' + t,
                         'sp(&g)->' + t, '*l%s(&v%s)' % (t, t), 'a%s[vv]' % t, '*p%s++' % t, '(v%s)' % t,
                         '*(k++ & 1 ? &a%s[0] : &g.%s)' % (t, t)])

    def look(self, t, s):
        return {'f': 'mixf(%s);', 'd': 'mixd(%s);', 'q': 'mixd((double)(%s));'}[t] % s

    def stmt(self):
        r = self.r
        w = r.randrange(16)
        t = r.choice('ffddd')
        reset = 'p%s = a%s;' % (t, t)
        if w < 3:
            return '%s = %s; %s' % (self.lv(t), self.e(t, 2), reset)
        if w < 6:
            rhs = self.e(r.choice('fd'), 1) if r.random() < .7 else r.choice([self.int(), self.q(0)[0]])
            if t == 'd' and 'q' in rhs or 'L' in rhs:
                rhs = self.e(t, 1)  # the operation would be one of `long double`
            l = self.lv(t)
            if 'a%s[' % t in rhs or 'g' in rhs or 'v' + t in rhs:
                l = l.replace('k++ & 1', '1')
            s = '%s %s= %s' % (l, r.choice('+-*/'), rhs)
            return r.choice(['%s; %s' % (s, reset), '%s %s' % (self.look(t, s), reset)])
        if w == 6:
            l = self.lv(t)
            return '%s %s' % (self.look(t, r.choice(['(%s)++', '(%s)--', '++%s', '--%s']) % l), reset)
        if w == 7:
            return r.choice([
                'vi = toi(%s); mix((unsigned)vi);', 'vc = toc(%s); mix(vc);', 'vw = toq(%s); mix((unsigned)vw);',
                'vb = %s; mix(vb);']) % self.e(r.choice('fd'), 1)
        if w == 8:
            return 'if (vi > -1000 && vi < 1000) { vi %s= %s; mix((unsigned)vi); }' % (
                r.choice(['+', '-', '*']), r.choice(['1.5', '2.75f', '0.1', 'N', '100.5L']))
        if w == 9:
            return 'mix(%s);' % r.choice(['%s ? 3u : 4u', '(unsigned)!%s', '%s && calls++ ? 5u : 6u']) % self.cond(1)
        if w == 10:
            return 'if (%s) { %s } else { %s }' % (self.cond(1), self.stmt(), self.stmt())
        if w == 11:
            return '{ struct s u = mk(%s), z; z = u; g.d = z.d; mixf(u.f); }' % self.e('d', 1)
        # `long double`: a value, an update of it, and a small value again
        a, i, m = self.q(1)
        b, j, n = self.q(0)
        l = r.choice(['vq', 'aq[0]', 'aq[at(1)]', 'g.q', 'gp->q', '*pq', 'aq[vv]'])
        out = '%s = %s; %s ' % (l, a, self.look('q', l))
        l2 = l.replace('at(1)', 'k++ & 0 | 1') if r.random() < .5 else l
        l2 = '*pq++' if l == '*pq' and r.random() < .5 else l2
        u = r.randrange(5)
        if u < 2 and max(i, j) + 1 + max(m, n) <= 50:
            out += self.look('q', '%s %s= %s' % (l2, r.choice('+-'), b.replace('k++', 'k')))
        elif u == 2 and i + j + m + n <= 50:
            out += self.look('q', '%s *= %s' % (l2, b))
        elif u == 3:
            out += self.look('q', r.choice(['(%s)++', '--%s', '++%s', '(%s)--']) % l2)
        elif t == 'd':
            out += 'vd = %s;' % l
        else:
            out += '%s /= 4;' % l2
        return out + ' pq = aq; %s = %s;' % (l, r.choice(['2.25L', '-1.5L', '30.015625L', '7', '-0.5f']))

    def cst(self, d):
        """A constant expression of floating type, exact or in `double`."""
        r = self.r
        if d <= 0:
            return r.choice([self.const('d'), self.const('f'), '(double)%d' % r.randrange(99), 'N * 1.5', '(int)2.9 + .5',
                             'sizeof(int) * .25', '-M * 0.125f', '(!N + 2) / 4.0', '((N && M) || 0) - 0.5', '~N + 1e2'])
        return '(%s %s %s)' % (self.cst(d - 1), r.choice('+-*/'), self.cst(0))


def prog(seed):
    r = random.Random(seed)
    g = G(r)
    o = ['/* seed %d */' % seed, PRE % (r.randrange(1, 9), r.randrange(-5, 40))]
    for t in 'fd':
        o.append('static %s v%s = %s, a%s[4] = {%s, %s, %s};' % (NAME[t], t, g.cst(1), t, g.cst(0), g.cst(1), g.cst(0)))
        o.append('static %s *p%s = a%s;' % (NAME[t], t, t))
    o.append('static long double vq = 1.5L, aq[4] = {N, 2.5f, (long double)3 / 4}, *pq = aq;')
    o.append('static struct s g = {1, %s, %s, (short)2.5, 0x1p-3L + 1, %d}, *gp = &g;' % (g.cst(0), g.cst(1), r.randrange(-50, 50)))
    o.append('static int vi = (int)-7.5f, k; static unsigned char vc = (int)%d.75; static unsigned vu = %du;' % (r.randrange(200), r.getrandbits(32)))
    o.append('static long long vl = %dLL; static unsigned long long vw = %dULL; static _Bool vb; static volatile int vv = 1;'
             % (r.getrandbits(50) - 2 ** 49, r.getrandbits(64)))
    o.append('int main(void) {')
    for _ in range(r.randrange(8, 14)):
        o.append('  ' + g.stmt())
    o.append('  for (int i = 0; i < 3; i++) { mixf(af[i]); mixd(ad[i]); mixd((double)aq[i]); }')
    o.append('  mixf(vf); mixd(vd); mixd((double)vq); mixf(g.f); mixd(g.d); mixd((double)g.q); mix((unsigned)vi); mix(vc); mix(calls); mix((unsigned)k);')
    o.append('  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255u);')
    o.append('}')
    return '\n'.join(o) + '\n'


def main():
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for n in range(a, b):
        with open('%s/r%04d.c' % (d, n), 'w') as f:
            f.write(prog(n))


main()
