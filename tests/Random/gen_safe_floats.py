# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs of the safe profile with floating types, for
scripts/difftest-random.sh.

Usage: gen_safe_floats.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Objects, parameters, results, elements and members of the types float and
double, in arithmetic, comparisons, conditions, conversions, compound
assignment, ++ and --, through names, indices, also with a side effect, members
and pointer parameters (C17 6.3.1.4, 6.3.1.5, 6.3.1.8, 6.5, Annex F). The values are taken
from the whole range: zeros, subnormal numbers, infinities and NaNs come up.
A value is converted to an integer type only where the type has its integral
part (6.3.1.4p1), as a macro checks first, so no check ends a program. The
sign of a NaN is not observed, as IEC 60559 leaves it open. Objects of the type long
double have whole numbers that 53 bits hold, since the type has another format on
each host. main returns a checksum of the encodings.
"""
import random, sys

CONSTS = ['0.0', '1.0', '0.5', '-1.5', '3.0', '0.1', '1e10', '-2.5e-3', '1e300', '1e-300', '4.9e-324',
          '2.2250738585072014e-308', '1.7976931348623157e308', '123456789.125', '-0.0', '9007199254740993.0']
FCONSTS = ['0.0f', '1.0f', '0.5f', '-1.5f', '3.0f', '0.1f', '1e10f', '-2.5e-3f', '1e38f', '1e-38f',
           '1.4e-45f', '3.4028234e38f', '16777217.0f', '-0.0f']
# the integer types, each with the limits that a number's integral part keeps to
INTS = [('int', '-2147483649.0', '2147483648.0'), ('unsigned', '-1.0', '4294967296.0'),
        ('short', '-32769.0', '32768.0'), ('unsigned char', '-1.0', '256.0'),
        ('signed char', '-129.0', '128.0'), ('unsigned short', '-1.0', '65536.0'),
        ('long long', '-9223372036854775809.0 * 1.0000000000000002', '9223372036854775808.0'),
        ('unsigned long long', '-1.0', '18446744073709551616.0')]


def prog(seed):
    r = random.Random(seed)
    o = ['static unsigned h;',
         'static void mix(unsigned x) { h = h * 31u + x; h ^= h >> 15; }',
         'union bd { double d; unsigned long long u; };',
         'union bf { float f; unsigned u; };',
         'static void mixd(double x) { union bd b; b.d = x;',
         '  if ((b.u & 0x7fffffffffffffffu) > 0x7ff0000000000000u) mix(7u);',
         '  else { mix((unsigned)b.u); mix((unsigned)(b.u >> 32)); } }',
         'static void mixf(float x) { union bf b; b.f = x; mix((b.u & 0x7fffffffu) > 0x7f800000u ? 9u : b.u); }',
         'struct s { float f; double d; int n; float v[3]; long double l; };',
         'static struct s st[4]; static double gd[4]; static float gf[4]; static long double gl[4];',
         'static long double twice(long double x) { return x > 1e12L || x < -1e12L ? 1 : x * 2; }']
    for i, (t, lo, hi) in enumerate(INTS):
        lo = '-9223372036854777856.0' if t == 'long long' else lo
        o.append('static %s to%d(double x) { return x > %s && x < %s ? (%s)x : (%s)%d; }'
                 % (t, i, lo, hi, t, t, r.randrange(100)))
        o.append('static %s tf%d(float x) { return x > -100.0f && x < 100.0f && (x > -1.0f || %s < 0.0) ? (%s)x : (%s)%d; }'
                 % (t, i, '-1.0' if lo != '-1.0' else '1.0', t, t, r.randrange(100)))

    def idx(n):
        return r.choice([str(r.randrange(n)), '(k & %d)' % (n - 1), '(unsigned)i %% %du' % n])

    def lv(c, par):
        """An lvalue of the type float (c 'f') or double."""
        e = {'f': ['x', 'gf[%s]' % idx(4), 'st[%s].f' % idx(4), 'st[%s].v[%s]' % (idx(4), str(r.randrange(3)))],
             'd': ['y', 'gd[%s]' % idx(4), 'st[%s].d' % idx(4), 'z']}[c]
        if par:
            e = e + {'f': ['p->f', 'p->v[k % 3u]', '*q'], 'd': ['p->d', '*w']}[c]
        return r.choice(e)

    def to(c, par):
        """An lvalue that is assigned: the index may have a side effect, on an
        object of the function that nothing else reads (one of static storage
        duration might be what a pointer points to, for all the check knows)."""
        if r.random() < .2:
            return {'f': ['gf[e++ & 3]', 'st[--e & 3].f'], 'd': ['gd[e-- & 3]']}[c][0 if r.random() < .5 or c == 'd' else 1]
        return lv(c, par)

    def integer(d, par):
        t = r.randrange(4)
        if d == 0 or t == 0:
            return r.choice(['i', '(int)k', 'st[%s].n' % idx(4), str(r.randrange(-1000, 1000))])
        if t == 1:
            return 'to%d(%s)' % (r.randrange(8), val(d - 1, par))
        if t == 2:
            return 'tf%d(%s)' % (r.randrange(8), val(d - 1, par))
        return '(%s %s %s)' % (val(d - 1, par), r.choice(['<', '<=', '>', '>=', '==', '!=']), val(d - 1, par))

    def val(d, par):
        t = r.randrange(12)
        if d == 0 or t < 2:
            return r.choice([lv('f', par), lv('d', par), lv('d', par), r.choice(CONSTS), r.choice(FCONSTS)])
        if t < 8:
            return '(%s %s %s)' % (val(d - 1, par), r.choice('+-*/+-*'), val(d - 1, par))
        if t == 8:
            return '(%s)%s' % (r.choice(['float', 'double']), val(d - 1, par))
        if t == 9:
            return '(%s)%s' % (r.choice(['float', 'double']), integer(d - 1, par))
        if t == 10:
            return '(%s ? %s : %s)' % (val(d - 1, par), val(d - 1, par), val(d - 1, par))
        return r.choice(['-(%s)', '(%s + 1)', '(2u * %s)', '(double)!(%s)']) % val(d - 1, par)

    def quad(par):
        """An lvalue of the type long double."""
        return r.choice(['gl[%s]' % idx(4), 'st[%s].l' % idx(4), 'l'] + (['p->l', '*m'] if par else []))

    def qval(par):
        """A whole number of the type long double, not large."""
        t = r.randrange(5)
        if t == 0:
            return '(long double)(%s %% 1000)' % integer(1, par)
        if t == 1:
            return r.choice(['3', '-7.0', '100.0L', '2.0f', '(float)(k & 63u)', '(k & 1023u)'])
        return quad(par)

    def qstmt(par):
        t = r.randrange(9)
        a = quad(par)
        if t == 0:
            return '%s = twice(%s);' % (a, qval(par))
        if t == 1:
            return '%s %s= %s;' % (a, r.choice('+-'), r.choice(['3', '(k & 63u)', '5.0', '-9.0L', '(float)(i & 7)']))
        if t == 2:
            return r.choice(['(%s)++;', '--%s;']) % a
        if t == 3:
            return 'mixd((double)%s);' % qval(par)
        if t == 4:
            return 'mix(%s %s %s);' % (qval(par), r.choice(['<', '<=', '>', '>=', '==', '!=']), qval(par))
        if t == 5:
            return 'if (%s > -1000 && %s < 1000) mix((unsigned)(int)%s);' % (a, a, a)
        if t == 6:
            return '%s = %s ? -(%s) : %s;' % (a, qval(par), qval(par), qval(par))
        if t == 7:
            return 'st[%s].n = !%s;' % (idx(4), a)
        return '%s = %s;' % (a, qval(par))

    def stmt(par, d):
        t = r.randrange(13)
        if t > 10:
            return qstmt(par)
        c = r.choice('fd')
        if t < 3:
            return '%s = %s;' % (to(c, par), val(2, par))
        if t < 5:
            return '%s %s= %s;' % (to(c, par), r.choice('+-*/'), val(1, par))
        if t == 5:
            return r.choice(['(%s)++;', '++%s;', '(%s)--;', '--%s;']) % to(c, par)
        if t == 6:
            return 'mix((unsigned)%s);' % integer(2, par)
        if t == 7:
            return 'mix%s(%s);' % (c, r.choice(['%s = %s', '%s += %s', '%s *= %s']) % (to(c, par), val(1, par)))
        if t == 8 and d:
            return 'if (%s) { %s } else { %s }' % (val(1, par), stmt(par, d - 1), stmt(par, d - 1))
        if t == 9:
            return 'st[%s].n = to0(%s);' % (idx(4), val(1, par))
        return 'k = k * 5u + 3u;'

    def body(n, par):
        return '\n  '.join(stmt(par, 1) for _ in range(n))

    o.append('static double fun(struct s *p, float *q, double *w, long double *m, unsigned k, double y, float x) {\n'
             '  int i = (int)(k %% 7u); double z = y; unsigned e = k; long double l = i;\n  %s\n  mix(e); return %s;\n}' % (body(6, True), val(2, True)))
    dump = ('for (int j = 0; j < 4; j++) { mixd(gd[j]); mixf(gf[j]); mixf(st[j].f); mixd(st[j].d); '
            'mix((unsigned)st[j].n); for (int l = 0; l < 3; l++) mixf(st[j].v[l]); mixd((double)gl[j]); mixd((double)st[j].l); }')
    o.append('int main(void) {\n  unsigned e = 0, k = %du; float x = %s; double y = %s, z = %s; long double l = 5;\n'
             '  for (int i = 0; i < 2; i++) {\n  %s\n'
             '  z = fun(&st[%s], &gf[%s], &gd[%s], &gl[1], k, y, x);\n  y -= fun(&st[%s], &st[%s].v[1], &st[%s].d, &st[2].l, k + 1u, z, x);\n'
             '  mixd(z); mixf(x); mixd(y);\n  %s\n  }\n'
             '  mix(e); return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 127u);\n}'
             % (r.randrange(99), r.choice(FCONSTS), r.choice(CONSTS), r.choice(CONSTS), body(8, False),
                idx(4), idx(4), idx(4), idx(4), idx(4), idx(4), dump))
    return '\n'.join(o) + '\n'


a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
for s in range(a, b):
    open('%s/r%04d.c' % (d, s), 'w').write(prog(s))
