# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs of the safe profile that may end at a run-time check, for
scripts/difftest-random.sh.

Usage: gen_safe_traps.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Integers of all kinds, float and double, elements at any index, with operators
and conversions whose behaviour is undefined for some operands (C17 6.5p5,
6.5.5p5, 6.5.7p3, 6.5.7p4, 6.5.2.1p2, 6.3.1.4p1): a program ends with status
134 there, and otherwise returns a checksum below 128, as the program does that
gcc compiles with its sanitizers. No expression has two side effects or calls,
so the order of evaluation does not matter.
"""
import random, sys

KINDS = ['signed char', 'unsigned char', 'short', 'unsigned short', 'int', 'unsigned', 'long long',
         'unsigned long long']
SMALL = ['0', '1', '2', '3', '7', '31', '100', '255', '-1', '-3']
BIG = ['2147483647', '-2147483648', '4294967295u', '32767', '65536', '9223372036854775807',
       '-9223372036854775807', '18446744073709551615u', '1000000007', '65535']
FLT = ['0.5', '1.0', '-2.5', '1e9', '3e9', '1e18', '1e19', '-0.75', '0.0', '2147483647.5', '1.5f', '-1e3f', '1e30f']


def prog(seed):
    r = random.Random(seed)
    wild = r.choice([0.02, 0.05, 0.1])
    vs = [('v%d' % i, r.choice(KINDS)) for i in range(5)] + [('d', 'double'), ('f', 'float')]
    o = ['static unsigned h; static signed char n0, n1 = 7;', 'static void mix(unsigned long long x) { h = h * 31u + (unsigned)(x ^ x >> 32); h ^= h >> 15; }',
         'struct s { %s a; float b; %s c[3]; };' % (r.choice(KINDS), r.choice(KINDS)),
         'static struct s st[3]; static %s arr[5]; static double da[4];' % r.choice(KINDS)]

    def leaf(names):
        t = r.randrange(9)
        if t < 5:
            n, k = r.choice(names)
            return (n, k in ('float', 'double'))
        if t == 5:
            # not a constant expression, of which gcc may drop an overflow
            return ('(%s + n0)' % r.choice(BIG if r.random() < 0.3 else SMALL), False)
        if t == 6:
            return r.choice([('arr[%d]' % r.randrange(5), False), ('st[%d].a' % r.randrange(3), False),
                             ('st[%d].c[%d]' % (r.randrange(3), r.randrange(3)), False)])
        if t == 7:
            return r.choice([('da[%d]' % r.randrange(4), True), ('st[%d].b' % r.randrange(3), True)])
        return (r.choice(FLT), True)

    def idx(names, lim):
        """An integer that is mostly from 0 to lim - 1."""
        if r.random() < wild:
            return '(int)%s' % ex(names, 1, False)[0]
        return '((int)%s & %d)' % (ex(names, 1, False)[0], lim - 1 if lim in (2, 4, 32) else 1)

    def ex(names, d, fl=None):
        """An expression, of an integer type if fl is False."""
        if d == 0:
            e = leaf(names)
            while fl is False and e[1]:
                e = leaf(names)
            return e
        t = r.randrange(13)
        if t < 4:
            a, b = ex(names, d - 1, fl), ex(names, d - 1, fl)
            if r.random() > wild * 4 and not (a[1] or b[1]):
                return ('(%s %s (%s & 1023))' % (a[0], r.choice('+-*'), b[0]) if r.random() < 0.5
                        else '((unsigned)%s %s (unsigned)%s)' % (a[0], r.choice('+-*'), b[0]), False)
            return ('(%s %s %s)' % (a[0], r.choice('+-*'), b[0]), a[1] or b[1])
        if t == 4:
            a, b = ex(names, d - 1, fl), ex(names, d - 1, fl)
            if a[1] or b[1]:
                return ('(%s / %s)' % (a[0], b[0]), True)
            if r.random() < wild:
                return ('(%s %s %s)' % (a[0], r.choice('/%'), b[0]), False)
            return ('(%s %s ((%s & 15) + 1))' % (a[0], r.choice('/%'), b[0]), False)
        if t == 5:
            a = ex(names, d - 1, False)
            if r.random() < wild:
                return ('(%s %s %s)' % (a[0], r.choice(['<<', '>>']), ex(names, 0, False)[0]), False)
            return r.choice([('((unsigned)%s << %s)' % (a[0], idx(names, 32)), False),
                             ('(%s >> %s)' % (a[0], '(%s & 7)' % ex(names, 0, False)[0]), False)])
        if t == 6:
            return ('(%s %s %s)' % (ex(names, d - 1, False)[0], r.choice('&|^'), ex(names, d - 1, False)[0]), False)
        if t == 7:
            return ('(%s %s %s)' % (ex(names, d - 1)[0], r.choice(['<', '<=', '==', '!=', '>', '>=', '&&', '||']),
                                    ex(names, d - 1)[0]), False)
        if t == 8:
            a, b = ex(names, d - 1, fl), ex(names, d - 1, fl)
            return ('(%s ? %s : %s)' % (ex(names, d - 1)[0], a[0], b[0]), a[1] or b[1])
        if t == 9:
            a = ex(names, d - 1)
            if a[1] and r.random() > wild * 3:
                a = ('(%s > -100 && %s < 100 ? %s : 5)' % (a[0], a[0], a[0]), True)
            k = r.choice(KINDS + ['_Bool'])
            if a[1] and r.random() < 0.3:
                a = ('(long double)%s' % a[0], True)
            if k.startswith('u') and a[1] and r.random() > wild:
                a = ('(%s < 0 ? 3 : %s)' % (a[0], a[0]), True)
            return ('(%s)%s' % (k, a[0]), False)
        if t == 10 and fl is not False:
            return ('(%s)%s' % (r.choice(['float', 'double']), ex(names, d - 1)[0]), True)
        if t == 11:
            i = idx(names, 4)
            return ('arr[%s]' % i, False) if fl is False or r.random() < 0.5 else ('da[%s]' % i, True)
        a = ex(names, d - 1, fl)
        if a[1]:
            return ('(-(%s))' % a[0], True)
        return ('(-(%s & 65535))' % a[0] if r.random() > wild else '(-(%s))' % a[0], False)

    def lv(names, simple=False):
        # with an operator, an index that is not a call in the core program
        small = (lambda _, lim: '((int)n%d & %d)' % (r.randrange(2), lim - 1)) if simple else idx
        t = r.randrange(7)
        if t < 3:
            n, k = r.choice(names)
            return n, k in ('float', 'double')
        return [('arr[%s]' % small(names, 4), False), ('da[%s]' % small(names, 4), True),
                ('st[%s].a' % small(names, 2), False), ('st[%s].b' % small(names, 2), True)][t - 3]

    def guard(e, l):
        # an integer takes a floating value that it has, mostly
        if e[1] and not l[1] and r.random() > wild:
            return '(%s >= 0 && %s < 100 ? %s : 9)' % (e[0], e[0], e[0])
        return e[0]

    def stmt(names, d):
        t = r.randrange(8)
        l = lv(names)
        if t < 3:
            return '%s = %s;' % (l[0], guard(ex(names, 2), l))
        if t == 3:
            l = lv(names, True)
            e = ex(names, 1, False if not l[1] else None)
            if l[1] or r.random() < wild:
                return '%s %s= %s;' % (l[0], r.choice('+-*'), e[0])
            return '%s %s= %s;' % (l[0], r.choice('&|^'), e[0])
        if t == 4:
            return 'mix((unsigned long long)(long long)%s);' % ex(names, 2, False)[0]
        if t == 5 and d:
            return 'if (%s) { %s } else { %s }' % (ex(names, 1)[0], stmt(names, d - 1), stmt(names, d - 1))
        if t == 6 and d:
            return 'for (int i = 0; i < %d; i++) { %s }' % (r.randrange(1, 5), stmt(names, d - 1))
        return 'mix((unsigned long long)(%s != 0) + 2u);' % ex(names, 1)[0]

    par = vs[:3] + [('d', 'double')]
    o.append('static %s fun(%s) {\n  %s\n  return %s;\n}' % (
        r.choice(KINDS), ', '.join('%s %s' % (k, n) for n, k in par),
        '\n  '.join(stmt(par, 1) for _ in range(5)), ex(par, 1, False)[0]))
    init = lambda k: r.choice(FLT[:3]) if k in ('float', 'double') else r.choice(SMALL[:8])
    decl = ' '.join('%s %s = %s;' % (k, n, init(k)) for n, k in vs)
    body = [stmt(vs, 1) for _ in range(12)]
    for _ in range(3):
        n, k = r.choice(vs[:5])
        body.insert(r.randrange(len(body)), '%s = fun(%s);' % (n, ', '.join(
            '(%s & 127)' % ex(vs, 1, False)[0] if kk not in ('float', 'double') else ex(vs, 1)[0] for _, kk in par)))
    o.append('int main(void) {\n  %s\n  %s' % (decl, '\n  '.join(body)))
    for n, k in vs:
        o.append('  mix(%s);' % ('%s > 1' % n if k in ('float', 'double') else '(unsigned long long)%s' % n))
    o.append('  for (int j = 0; j < 5; j++) mix((unsigned long long)arr[j]);\n'
             '  for (int j = 0; j < 4; j++) mix((unsigned long long)(da[j] > 0.5) + (da[j] < 1e6));\n'
             '  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 127u);\n}')
    return '\n'.join(o) + '\n'


if __name__ == '__main__':
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for s in range(a, b):
        open('%s/r%04d.c' % (d, s), 'w').write(prog(s))
