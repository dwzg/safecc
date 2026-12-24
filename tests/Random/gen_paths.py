# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with defined behaviour, for scripts/difftest-random.sh.

Usage: gen_paths.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Objects that only some paths assign: integers of all widths, pointers,
structures and unions, nested, passed, returned and copied, under loops,
switches, goto and conditional expressions. A flag beside each object tells
at run time whether it has a value, and guards every use, so the programs
are defined, but no analysis of the paths alone sees it. Functions end
without a value on paths whose callers do not use one (6.9.1p12). main
returns a checksum.
"""
import random, sys

SCALARS = ['signed char', 'unsigned char', 'short', 'unsigned short', 'int', 'unsigned',
           'long long', 'unsigned long long', '_Bool']
# name: members, each with its type and the accesses to its integers
AGGS = {
    'struct A': ('signed char c;', ['.c']),
    'struct B': ('unsigned char b[3];', ['.b[0]', '.b[1]', '.b[2]']),
    'struct C': ('short s; signed char c;', ['.s', '.c']),
    'struct D': ('int a, b;', ['.a', '.b']),
    'struct E': ('long long q; signed char c;', ['.q', '.c']),
    'struct F': ('int v[7];', ['.v[0]', '.v[3]', '.v[6]']),
    'struct G': ('struct C c; struct D d; unsigned short h[3];', ['.c.s', '.c.c', '.d.b', '.h[1]']),
    'union U': ('int i; unsigned char b[6];', ['.i']),
    'struct H': ('union U u; struct E e; signed char t;', ['.u.i', '.e.q', '.e.c', '.t']),
    'struct K': ('unsigned char k[70]; short z;', ['.k[0]', '.k[69]', '.z']),
}
PTRS = ['int *', 'struct D *', 'unsigned char *', 'struct G *']
GLOB = {'int *': ['&gi[%d]' % i for i in range(4)], 'struct D *': ['&gd[0]', '&gd[1]', '&xg.d'],
        'unsigned char *': ['&gc[2]', 'gc', '&xb.b[1]'], 'struct G *': ['&xg']}


class Fun:
    """The body of one function; `funs` are those it may call."""

    def __init__(self, r, funs, ret, params):
        self.r, self.funs, self.ret, self.params = r, funs, ret, params
        self.n = 0
        self.inner = []         # labels in blocks, to jump into (6.8.6.1)
        self.vars = []          # (name, type, flag or None): objects in scope

    def new(self, p):
        self.n += 1
        return '%s%d' % (p, self.n)

    def pick(self, t):
        l = [v for v in self.vars if v[1] == t]
        return self.r.choice(l) if l else None

    def scalar(self, d):
        """An integer expression without side effects."""
        r = self.r
        w = r.randrange(9)
        if d <= 0 or w == 0:
            return str(r.choice([0, 1, 2, 3, 5, 7, 40, 255, 1000]))
        v = r.choice(self.vars) if self.vars else None
        if v is None or w == 1:
            return r.choice(['(int)(h & 15)', 'gi[%d]' % r.randrange(4), 'gd[1].b', 'xg.c.s'])
        if w < 7:
            n, t, f = v
            if t in SCALARS:
                e = n
            elif t in AGGS:
                e = n + r.choice(AGGS[t][1])
            else:
                e = {'int *': '*' + n, 'struct D *': n + '->b', 'unsigned char *': n + '[1]',
                     'struct G *': n + '->h[1]'}[t]
            e = '(int)((unsigned)%s & 0xffff)' % e
            return e if f is None else '(%s ? %s : %d)' % (f, e, r.randrange(9))
        return '(%s %s %s)' % (self.scalar(d - 1), r.choice(['+', '-', '&', '|', '^', '<', '==']),
                               self.scalar(d - 1))

    def agg(self, t):
        """An expression of the structure or union type `t`, or None."""
        r = self.r
        l = [v for v in self.vars if v[1] == t]
        sure = ['x%s' % t.split()[1].lower()] if t != 'struct D' else ['gd[0]', 'gd[1]', 'xg.d']
        if t == 'struct D' and self.pick('struct D *') and r.random() < .5:
            n, _, f = self.pick('struct D *')
            sure.append('*%s' % n if f is None else '*(%s ? %s : &gd[0])' % (f, n))
        e = r.choice(sure)
        if l and r.random() < .75:
            n, _, f = r.choice(l)
            if f is None:
                return n
            return '(%s ? %s : %s)' % (f, n, e)
        w = r.random()
        fs = [f for f in self.funs if f[1] == t and not f[3]]
        if fs and w < .6:
            return self.call(r.choice(fs))
        if w < .7:
            return '(%s ? %s : %s)' % (self.scalar(1), r.choice(sure), r.choice(sure))
        return e

    def value(self, t, d=2):
        r = self.r
        if t in AGGS:
            return self.agg(t)
        if t in PTRS:
            v = self.pick(t)
            e = r.choice(GLOB[t])
            fs = [f for f in self.funs if f[1] == t and not f[3]]
            if fs and r.random() < .3:
                return self.call(r.choice(fs))
            if v and r.random() < .6:
                return v[0] if v[2] is None else '(%s ? %s : %s)' % (v[2], v[0], e)
            return e
        fs = [f for f in self.funs if f[1] == t and not f[3]]
        if fs and r.random() < .3:
            return self.call(r.choice(fs))
        fs = [f for f in self.funs if f[1] in AGGS and not f[3]]
        if fs and r.random() < .2:
            f = r.choice(fs)
            return '(%s)%s%s' % (t, self.call(f), r.choice(AGGS[f[1]][1]))
        return self.scalar(d)

    def call(self, f):
        return '%s(%s)' % (f[0], ', '.join(self.arg(t) for t in f[2]))

    def arg(self, t):
        # arguments call nothing: the order of the calls would matter
        funs, self.funs = self.funs, []
        e = self.value(t, 1)
        self.funs = funs
        return e

    def assign(self):
        r = self.r
        n, t, f = r.choice(self.vars)
        s = '%s = %s;' % (n, self.value(t))
        if t in AGGS and r.random() < .3:
            m = r.choice(AGGS[t][1])
            u = '%s%s = (signed char)%s;' % (n, m, self.scalar(1))
            s = u if f is None else 'if (%s) %s else { %s %s }' % (f, u, s, '%s = 1;' % f)
            return s
        w = [v for v in self.vars if v[1] == t and v[0] != n]
        if w and t in AGGS and r.random() < .3:
            n2, _, f2 = r.choice(w)
            s = '%s = %s %s' % (n2, s, '' if f2 is None else '%s = 1;' % f2)
        return s if f is None else '%s %s = 1;' % (s, f)

    def use(self):
        r = self.r
        v = r.choice(self.vars)
        n, t, f = v
        g = '' if f is None else 'if (%s) ' % f
        if t in SCALARS:
            return g + 'mix((unsigned)%s);' % n
        if t in AGGS:
            return g + '{ %s }' % ' '.join('mix((unsigned)%s%s);' % (n, m) for m in AGGS[t][1])
        return g + 'mix((unsigned)%s);' % {'int *': '*' + n, 'struct D *': n + '->a',
                                           'unsigned char *': '*' + n, 'struct G *': n + '->d.b'}[t]

    def ret_stmt(self):
        if self.ret is None:
            return 'return;'
        funs, self.funs = self.funs, []
        e = self.value(self.ret)
        self.funs = funs
        return 'return %s;' % e

    def local(self):
        """Declare an object, perhaps without a value."""
        r = self.r
        t = r.choice(SCALARS + PTRS + PTRS + list(AGGS))
        n = self.new('v')
        w = r.random()
        if w < .25:
            s = '%s %s = %s;' % (t, n, self.value(t))
            self.vars.append((n, t, None))
            return s
        f = self.new('f')
        self.vars.append((n, t, f))
        return '%s %s; int %s = 0;' % (t, n, f)

    def stmt(self, d, loop):
        r = self.r
        w = r.randrange(16 if d > 0 else 7)
        if w < 3:
            return self.assign()
        if w < 5:
            return self.use()
        if w == 5:
            if r.random() < .2:
                # a conditional expression whose value nothing uses (6.5.15p5)
                a, b = r.choice(self.vars), r.choice(self.vars)
                return '%s ? (void)%s : (void)%s;' % (self.scalar(1), *(
                    n if f is None else '(%s ? %s : %s)' % (
                        f, n, 'x%s' % t.split()[1].lower() if t in AGGS and t != 'struct D'
                        else 'gd[0]' if t in AGGS else GLOB[t][0] if t in PTRS else '7')
                    for n, t, f in (a, b)))
            if self.funs:
                f = r.choice(self.funs)
                return ('(void)' if r.random() < .5 else '') + self.call(f) + ';'
            return self.use()
        if w == 6:
            if loop and r.random() < .7:
                return 'if (%s) %s;' % (self.scalar(1), r.choice(['break', 'continue']))
            return 'if ((h & %d) == %d) %s' % (r.choice([7, 15, 31]), r.randrange(8), self.ret_stmt())
        if w < 10:
            return 'if (%s) { %s } else { %s }' % (self.scalar(2), self.block(d - 1, loop),
                                                   self.block(d - 1, loop))
        if w < 12:
            i = self.new('i')
            k = r.randrange(1, 5)
            return r.choice([
                'for (int %s = 0; %s < %d; %s++) { %%s }' % (i, i, k, i),
                '{ int %s = %d; while (%s-- > 0) { %%s } }' % (i, k, i),
                '{ int %s = %d; do { %%s } while (--%s > 0); }' % (i, k, i),
                '{ int %s = 0; for (;;) { if (%s++ >= %d) break; %%s } }' % (i, i, k),
            ]) % self.block(d - 1, True)
        if w < 14:
            return self.switch(d, loop)
        if d == 3:
            # nothing is declared between the function's block and the label: the
            # flags have values; objects declared in the block
            # come after it
            l = self.new('M')
            self.inner.append(l)
            return 'if (%s) { %s %s: ; %s }' % (self.scalar(1), self.stmt(d - 1, loop), l,
                                               self.block(d - 1, loop))
        return '{ %s }' % self.block(d - 1, loop)

    def switch(self, d, loop):
        r = self.r
        mark = len(self.vars)
        # an object in the body, past whose declaration the switch jumps (6.8.4.2p7)
        decl = ''
        if r.random() < .5:
            t = r.choice(['int', 'long long', 'struct D', 'int *', 'struct E'])
            n = self.new('v')
            decl = '%s %s; ' % (t, n)
        else:
            n = None
        out = []
        for c in r.sample(range(6), r.randrange(1, 5)):
            self.vars = self.vars[:mark]
            s = ''
            if n and r.random() < .8:
                s = '%s = %s; ' % (n, self.value(t))
                self.vars.append((n, t, None))
            s += self.stmt(d - 1, False) + ' ' + self.stmt(d - 1, False)
            out.append('case %d: %s break;' % (c, s) if n or r.random() < .6 else 'case %d: %s' % (c, s))
        self.vars = self.vars[:mark]
        if r.random() < .5:
            out.append('default: %s' % self.stmt(d - 1, False))
        return 'switch (%s & 7) { %s%s }' % (self.scalar(1), decl, ' '.join(out))

    def block(self, d, loop):
        mark = len(self.vars)
        s = [self.local() for _ in range(self.r.randrange(2))]
        s += [self.stmt(d, loop) for _ in range(self.r.randrange(1, 4))]
        self.vars = self.vars[:mark]
        return ' '.join(s)

    def body(self, noret):
        r = self.r
        s = [self.local() for _ in range(r.randrange(2, 6))]
        k = r.randrange(3)
        lab = [self.new('L') for _ in range(k)]
        for i in range(r.randrange(3, 7)):
            if lab and i < k:
                s.append('%s: ;' % lab[i])
            s.append(self.stmt(3, False))
            if self.inner and r.random() < .3:
                s.append('if (%s && fuel > 0) { fuel--; goto %s; }' % (
                    self.scalar(1), r.choice(self.inner)))
            if lab and r.random() < .5:
                # forward or back: every loop of gotos takes from `fuel`
                s.append('if (%s && fuel > 0) { fuel--; goto %s; }' % (self.scalar(1), r.choice(lab)))
        used = ' '.join(s)
        for l in lab:
            if l + ':' not in used:
                used += ' %s: ;' % l
        if noret:
            return used + r.choice(['', ' if (h & 1) ' + self.ret_stmt()])
        if self.ret is not None:
            w = r.random()
            if w < .7:
                used += ' ' + self.ret_stmt()
            elif w < .85:
                used += ' for (;;) { h += 3; if (h & 4) %s }' % self.ret_stmt()
            else:
                used += ' if (h & 1) { %s } else { %s }' % (self.ret_stmt(), self.ret_stmt())
        return used


def prog(seed):
    r = random.Random(seed)
    o = []
    for t, (m, _) in AGGS.items():
        o.append('%s { %s };' % (t, m))
    o.append('static unsigned h; static int fuel, calls;')
    o.append('static void mix(unsigned x) { h = h * 31u + x; h ^= h >> 13; }')
    o.append('static int gi[4] = {3, -1, 70000, 12}; static struct D gd[2] = {{1, 2}, {-3, 400}};')
    o.append('static unsigned char gc[5] = {9, 8, 7, 6, 250};')
    for t, (_, acc) in AGGS.items():
        if t != 'struct D':
            o.append('static %s x%s;' % (t, t.split()[1].lower()))
    funs = []
    for i in range(r.randrange(2, 6)):
        ret = r.choice(SCALARS + PTRS + 3 * list(AGGS) + [None])
        ps = [r.choice(SCALARS + PTRS + list(AGGS)) for _ in range(r.choice([0, 1, 2, 3, 4, 8]))]
        # a function that may end without a value; its callers use none
        noret = ret is not None and r.random() < .3
        f = Fun(r, list(funs), ret, ps)
        f.vars = [('p%d' % j, t, None) for j, t in enumerate(ps)]
        # the calls take from `calls`, which bounds the run
        body = 'if (calls-- <= 0) %s ' % ('return;' if ret is None else 'return %s;' % (
            'x%s' % ret.split()[1].lower() if ret in AGGS and ret != 'struct D' else 'gd[0]'
            if ret in AGGS else GLOB[ret][0] if ret in PTRS else '7'))
        body += f.body(noret)
        o.append('static %s fn%d(%s) {\n %s\n}' % (
            ret or 'void', i, ', '.join('%s p%d' % (t, j) for j, t in enumerate(ps)) or 'void', body))
        funs.append(('fn%d' % i, ret, ps, noret))
    f = Fun(r, funs, None, [])
    f.ret = None
    init = ' '.join('x%s%s = %d;' % (t.split()[1].lower(), a, r.randrange(1, 100))
                    for t, (_, acc) in AGGS.items() if t != 'struct D' for a in acc)
    o.append('static void run(void) {\n %s\n}' % f.body(False))
    o.append('int main(void) {\n %s\n for (int t = 0; t < 3; t++) { fuel = 20; calls = 20; run(); }' % init)
    o.append(' ' + ' '.join('mix((unsigned)x%s%s);' % (t.split()[1].lower(), a)
                            for t, (_, acc) in AGGS.items() if t != 'struct D' for a in acc))
    o.append(' return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255u);\n}')
    return '\n'.join(o) + '\n'


a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
for n in range(a, b):
    with open('%s/r%04d.c' % (d, n), 'w') as f:
        f.write(prog(n))
