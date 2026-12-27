# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs of the safe profile that read objects before they are assigned, for
scripts/difftest-random.sh.

Usage: gen_safe_zero.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Arrays, structures and scalars of automatic storage duration without an initializer, whose address is
taken: assigned in part, on some paths, or by a function that may not assign them, in blocks that are entered
again and again after the stack held other values. Their unassigned parts have an unspecified value
(C17 3.19.2, 6.3.2.1p2), which the safe profile makes 0. With `HOST` defined, `ZERO` initializes each of them,
so the program for the host compiler says what is right. The program returns a checksum below 128.

In the programs of odd seeds a function assigns every such object before it is read. So they have a meaning in the
surface semantics too, though the safe profile, which looks at one function at a time, sets their objects to 0 all
the same.
"""
import random, sys

HEAD = '''#include <safecc.h>
#ifdef HOST
#define ZERO = {0}
#else
#define ZERO
#endif
static unsigned h = 1;
static void mix(unsigned x) { h = h * 31u + x; h ^= h >> 15; }
static void dirty(unsigned x) { unsigned a[40]; for (int i = 0; i < 40; i++) a[i] = x + 0x01010101u * (unsigned)i; mix(a[x % 40u]); }
struct in { char c; long long x; };
struct s { _Bool b; short v[3]; struct in in[2]; double d; };
'''
INTS = ['int', 'unsigned', 'short', 'unsigned char', 'signed char', 'long long', '_Bool']
FLOATS = ['float', 'double', 'long double']


def prog(seed):
    r = random.Random(seed)
    o = [HEAD]
    fills = {}

    def fill(t, n, a):
        """The call that assigns the `n` objects of type `t` from `a` on, in the programs of odd seeds."""
        if seed % 2 == 0:
            return ''
        name = 'fill_' + t.replace(' ', '_')
        fills[name] = t
        return '%s(%s, %d, x); ' % (name, a, n)

    # an operation on a floating type is a call that the interpreter runs, so few programs have them
    real = seed % 4 == 0

    def value(t, x='x'):
        """A value of the type `t`, not 0."""
        if t == '_Bool':
            return '1'
        if t in FLOATS:
            return '(%s)(%s %% 50u) + 0.5f' % (t, x)
        return '(%s)(%s %% 100u + %du)' % (t, x, r.randrange(1, 20))

    def see(e, t):
        return 'mix((unsigned)(%s * 4));' % e if t in FLOATS else 'mix((unsigned)%s);' % e

    funs = []
    for f in range(r.randrange(2, 5)):
        t, n = r.choice(INTS + FLOATS if real else INTS), r.randrange(1, 7)
        k = r.randrange(4)
        if k == 0:
            body = 'if (x & %du) return 0;\n  for (int i = 0; i < %d; i++) p[i] = %s;\n  return 1;' % (r.randrange(1, 4), n, value(t))
        elif k == 1:
            body = 'int n = 0;\n  for (int i = 0; i < %d; i++) if ((x >> i) & 1u) p[n++] = %s;\n  return n;' % (n, value(t))
        elif k == 2:
            body = 'if (x & 1u) { %s }\n  p[x %% %du] = %s;\n  return %d;' % (see('p[%d]' % r.randrange(n), t), n, value(t), n)
        else:
            body = 'int s = 0;\n  for (int i = 0; i < %d; i++) if (p[i] == 0) s++;\n  return s;' % n
        o.append('static int f%d(%s p[static %d], unsigned x) {\n  %s\n}\n' % (f, t, n, body))
        funs.append((f, t, n))
    o[0] = HEAD if real else HEAD.replace('double d', 'unsigned long long d')
    o.append('''static void g(struct s *p, unsigned x) {
  if (x & 1u) p->b = 1;
  if (x & 2u) p->v[x % 3u] = 7;
  if (x & 4u) p->in[x % 2u].x = -3;
  if (x & 8u) p->d = 25;
  if (p->in[1].c == 0) mix(5u);
}
static void one(int *p, unsigned x) { if (x % 3u == 0) *p = %d; }
''' .replace('%d', str(r.randrange(1, 99))).replace('x % 3u', 'x % 3u'))

    def block():
        """The body of a block that declares objects and reads them."""
        k = r.randrange(6)
        if k <= 1:
            f, t, n = r.choice(funs)
            i = r.randrange(n)
            return 'dirty(x); %s a[%d] ZERO; %smix((unsigned)f%d(a, x)); %s for (int i = 0; i < %d; i++) { %s } a[%d] = %s;' % (
                t, n, fill(t, n, 'a'), f, see('a[%d]' % i, t), n, see('a[i]', t), i, value(t))
        if k == 2:
            return 'dirty(x); struct s s ZERO; %sg(&s, x); mix(s.b + (unsigned)s.v[x %% 3u] + (unsigned)s.in[x %% 2u].x + (unsigned)(s.d * 2)); s.v[1] = 9; g(&s, x + %du);' % ('fills(&s, x); ' if seed % 2 else '', r.randrange(9))
        if k == 3:
            return 'int v ZERO; %sone(&v, x); mix((unsigned)v); v = 77; one(&v, x + 1u); mix((unsigned)v);' % fill('int', 1, '&v')
        if k == 4:
            t, a, b = r.choice(INTS), r.randrange(1, 4), r.randrange(1, 4)
            return '%s m[%d][%d] ZERO; %sm[x %% %du][%d] = %s; for (int i = 0; i < %d; i++) for (int j = 0; j < %d; j++) mix((unsigned)m[i][j] + (unsigned)j);' % (
                t, a, b, ''.join(fill(t, b, 'm[%d]' % i) for i in range(a)), a, r.randrange(b), value(t), a, b)
        t, n = r.choice(INTS), r.randrange(2, 9)
        return '%s q[%d] ZERO; %sfor (unsigned i = x %% %du; i < %du; i += %du) q[i] = %s; for (int i = %d; i-- > 0;) mix((unsigned)q[i]);' % (
            t, n, fill(t, n, 'q'), n, n, r.randrange(1, 4), value(t, 'i'), n)

    at = len(o)
    o.append('static void run(unsigned x) {\n')
    for _ in range(r.randrange(1, 4)):
        o.append('  { %s }\n' % block())
    o.append('}\nint main(void) {\n  for (unsigned x = 0; x < %du; x++) {\n    run(x * %du + %du);\n    { %s }\n  }\n' % (
        r.randrange(2, 9), r.randrange(1, 9), r.randrange(9), block()))
    if r.random() < 0.5:
        o.append('  unsigned x = h; %s\n' % block())
    o.append('  return (int)(h % 128u);\n}\n')
    if seed % 2:
        o[at:at] = ['''static void fills(struct s *p, unsigned x) {
  p->b = x & 1u;
  for (int i = 0; i < 3; i++) p->v[i] = (short)(x + 3u);
  for (int i = 0; i < 2; i++) { p->in[i].c = (char)(x % 9u); p->in[i].x = 0; }
  p->d = x % 5u;
}
'''] + ['static void %s(%s *__counted_by(n) p, int n, unsigned x) { for (int i = 0; i < n; i++) p[i] = %s; }\n' % (f, t, 'x % 3u != 0' if t == '_Bool' else '(%s)(x %% 5u)' % t)
             for f, t in sorted(fills.items())]
    return ''.join(o)


def main():
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for seed in range(a, b):
        with open('%s/r%04d.c' % (d, seed), 'w') as f:
            f.write(prog(seed))


if __name__ == '__main__':
    main()
