# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs of the safe profile with pointers that move, for
scripts/difftest-random.sh.

Usage: gen_safe_moves.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Pointers over arrays that a function names and over the elements of a parameter
declared with `__counted_by`: to the end, for a count, by several elements,
backwards, two at once, and the rest of an array as an argument; how far a pointer has
come (`q - p`), a range made smaller from both ends, and arrays filled through a pointer;
and functions that index an array without a count, which every call passes with one size, or
which is declared with `static`.
Some take a step or a count too many, which is undefined (C17 6.5.6p8, 6.5.3.2p4). No sanitizer reports a
pointer that is only formed outside its array, so the program says itself where that
is: with `HOST` defined, `M` checks the index of each pointer and ends the program with
status 134; without it, `M` is nothing. The program returns a checksum below
128 otherwise.
"""
import random, sys

HEAD = '''#include <safecc.h>
#ifdef HOST
#include <stdlib.h>
#define M(...) __VA_ARGS__
#define OK(c) do { if (!(c)) exit(134); } while (0)
#else
#define M(...)
#define OK(c)
#endif
static unsigned h;
static int one = 1;
static void mix(unsigned x) { h = h * 31u + x; h ^= h >> 15; }
struct s { TYPE a; int b; };
'''


def prog(seed):
    r = random.Random(seed)
    wild = r.choice([0.0, 0.03, 0.08])
    ty = r.choice(['int', 'unsigned char', 'short', 'long long', 'unsigned'])
    o = [HEAD.replace('TYPE', ty)]
    kind = lambda: r.choice(['int', 'int', 'unsigned', 'unsigned long'])

    def off():
        return r.random() < wild

    def use(p, i, n, const):
        """Statements that use the element of `p`, whose index is `i` of `n`."""
        ok = 'M(OK(%s < %s);) ' % (i, n)
        t = r.randrange(5)
        if t == 0 and not const:
            if ty in ('unsigned char', 'unsigned'):
                return ok + '*%s = (%s)(*%s * %d + x);' % (p, ty, p, r.randrange(1, 9))
            return ok + '*%s = (%s)(x + %d);' % (p, ty, r.randrange(9))
        if t == 1:
            return ok + 'if (*%s > %d) mix(%du);' % (p, r.randrange(40), r.randrange(9))
        if t == 2 and not const:
            # on RV32 the profile has no compound assignment of a 64-bit integer that a pointer points to
            if ty == 'long long':
                return ok + '*%s = *%s ^ %d;' % (p, p, r.randrange(1, 30))
            return ok + '*%s ^= %d;' % (p, r.randrange(1, 30))
        return ok + 'mix((unsigned)*%s);' % p

    def early(p, i, n):
        if r.random() < 0.2:
            return ' M(OK(%s < %s);) if (*%s == %d) %s;' % (i, n, p, r.randrange(30), r.choice(['break', 'return 3']))
        return ''

    # functions over the elements of a parameter
    funs = []
    for f in range(4):
        k, const = kind(), r.random() < 0.5
        q = 'const ' if const else ''
        t = r.randrange(9)
        if t == 0:
            body = '''M(int i = 0;)
  while (n > 0) { %s%s %sp++; M(i++;) n--; }''' % (use('p', 'i', 'N', const), early('p', 'i', 'N'),
                                                     'M(OK(i < N);) ')
        elif t == 1:
            lim = 'i <= n' if off() else 'i < n'
            k = 'int'
            body = '''M(int j = 0;)
  for (int i = 0; %s; i++) { %s M(OK(j < N); j++;) p++; }''' % (lim, use('p', 'j', 'N', const))
        elif t == 2:
            body = '''M(int i = 0;) %s%s *e = p + n;
  while (p < e) { %s%s M(OK(i < N); i++;) p++; }''' % (q, ty, use('p', 'i', 'N', const), early('p', 'i', 'N'))
        elif t == 3:
            step = r.randrange(1, 4) if r.random() < 0.7 else 1
            if step == 1:
                body = '''M(int i = 0;)
  for (%s%s *q = p; q != p + n; ) { %s M(OK(i < N); i++;) q++; }''' % (q, ty, use('q', 'i', 'N', const))
            else:
                body = '''M(int i = 0;) %s%s *q = p;
  while (n >= %d) { %s M(OK(i + %d <= N); i += %d;) q += %d; n -= %d; }''' % (
                    q, ty, step, use('q', 'i', 'N', const), step, step, step, step)
        elif t == 4:
            body = '''M(int i = N;) %s%s *q = p + n;
  while (q > p) { M(OK(i > 0); i--;) q--; %s }''' % (q, ty, use('q', 'i', 'N', const))
        elif t == 6:
            # the length up to an element, with a count that goes down or an index that goes up
            v = r.randrange(40)
            if r.random() < 0.5:
                body = '''M(int i = 0;) %s%s *q = p;
  while (n && *q != %d) { M(OK(i < N); i++;) q++; n--; }
  M(OK(p != 0);) mix((unsigned)(q - p));''' % (q, ty, v)
            else:
                body = '''%s%s *q; %s i = 0;
  for (q = p; i < n && *q != %d; i++) q++;
  M(OK(p != 0);) mix((unsigned)(q - p) + (unsigned)i);''' % (q, ty, k, v)
        elif t == 7:
            # a range made smaller from both ends
            v, w = r.randrange(40), r.randrange(40)
            last = r.choice(['e[-1] < %d) e--;' % w, 'e[-1] != %d) { e--; %s }' % (w, use('e', '0', '1', const))])
            body = '''%s%s *e = p + n;
  while (p < e && *p < %d) p++;
  while (p < e && %s
  M(OK(e != 0);) mix((unsigned)(e - p));''' % (q, ty, v, last)
        elif t == 8:
            # moved on once before the loop
            body = '''M(int i = 0;) %s%s *e = p + n;
  if (n < 1) return 5;
  %s M(i++;) p++;
  while (p != e) { %s M(i++;) p++; }''' % (q, ty, use('p', 'i', 'N', const), use('p', 'i', 'N', const))
        else:
            body = 'M(int i = 0;)\n  while (n--) { M(OK(i < N); i++;) h = h * 31u + (unsigned)*p++; }'
        o.append('static int f%d(%s%s *__counted_by(n) p, %s n, int x) {\n  M(int N = (int)n;) (void)x;\n  %s\n  return x & 7;\n}' % (
            f, q, ty, k, body))
        funs.append(('f%d' % f, k, const))

    # the rest of an array as an argument
    ints = [f for f in funs if f[1] == 'int']
    for w in range(2):
        g, k, const = r.choice(funs)
        q = 'const ' if const else ''
        t = r.randrange(3)
        if t == 0 and ints:
            g, k, const = r.choice(ints)
            q = 'const ' if const else ''
            c = '' if off() else 'if (i < 0 || i > n) return 1; '
            o.append('static int w%d(%s%s *__counted_by(n) p, int n, int i) {\n  %sM(OK(0 <= i && i <= n);)\n  return %s(p + i, n - i, i);\n}' % (
                w, q, ty, c, g))
        elif t == 1:
            d = r.randrange(1, 4)
            o.append('static int w%d(%s%s *__counted_by(n) p, int n, int i) {\n  int s = 0; M(int j = 0;)\n  while (n >= %d) { s += %s(p, %d, i) & 3; M(OK(j + %d <= N); j += %d;) p += %d; n -= %d; }\n  return s & 7;\n}' .replace(
                'int s = 0;', 'int s = 0; M(int N = n;)') % (w, q, ty, d, g, d, d, d, d, d))
        else:
            c = '' if off() else 'if (n < 1) return 0; '
            g1 = r.choice(ints) if ints else None
            if g1:
                g, k, const = g1
                q = 'const ' if const else ''
                o.append('static int w%d(%s%s *__counted_by(n) p, int n, int i) {\n  %sM(OK(n >= 1);)\n  return %s(p + 1, n - 1, i);\n}' % (
                    w, q, ty, c, g))
            else:
                o.append('static int w%d(%s%s *__counted_by(n) p, int n, int i) { return n + i + (p == 0); }' % (w, q, ty))

    # arrays that a function names
    n1, n2, n3 = r.randrange(2, 9), r.randrange(2, 9), r.randrange(2, 5)
    vals = lambda n: ', '.join(str(r.randrange(40)) for _ in range(n))
    o.append('static %s ga[%d] = {%s};\nstatic struct s gs[%d];' % (ty, n1, vals(n1), n3))
    # functions that index an array of a size that only their calls show, and one that passes it on
    sized = []
    for f in range(3):
        a, n = r.choice([('ga', n1), ('la', n2)])
        decl = r.choice(['*p', 'p[]', 'p[static %d]' % n])
        t = r.randrange(5)
        if t == 0:
            lim = '<=' if off() else '<'
            body = 'for (int j = 0; j %s %d; j++) { M(OK(j < %d);) p[j] = (%s)(p[j] / 2 + i); }' % (lim, n, n, ty)
        elif t == 1:
            g = '' if off() else 'if (i < 0 || i >= %d) return 9; ' % n
            body = '%sM(OK(0 <= i && i < %d);) p[i] = (%s)(x + %d); mix((unsigned)p[i]);' % (g, n, ty, r.randrange(9))
        elif t == 2:
            body = 'int k = 0; while (k < %d) { if (p[k++] > %d) break; } M(OK(k >= 1);) mix((unsigned)p[k - 1]);' % (n, r.randrange(40))
        elif t == 3:
            body = 'p[%d] = p[0]; mix((unsigned)p[%d]);' % (r.randrange(n), r.randrange(n))
        else:
            # an index that is read from the array
            body = 'int k = (int)(p[%d] & %d); M(OK(k < %d);) mix((unsigned)p[k]);' % (r.randrange(n), 7 if off() else 1, n)
        o.append('static int s%d(%s %s, int i, int x) {\n  %s\n  return x & 7;\n}' % (f, ty, decl, body))
        o.append('static int t%d(%s *p, int i) { return s%d(p, i, i + 1); }' % (f, ty, f))
        sized.append((f, a, n))
    main = ['int x = %d; %s la[%d] = {%s}; struct s ls[%d] = {{%s}};' % (r.randrange(9), ty, n2, vals(n2), n3, vals(2))]
    for f, b, _ in sized:
        main.append('x = t%d(%s, x & 1);' % (f, b))
    for v in range(8):
        a, n = r.choice([('ga', n1), ('la', n2)])
        t = r.randrange(13)
        i, p = 'i%d' % v, 'p%d' % v
        if t == 0:
            main.append('for (%s *%s = %s M(, *z%d = 0); %s != %s + %d; ) { M(int %s = (int)(%s - %s);) %s M(OK(%s < %d);) %s++; }' % (
                ty, p, a, v, p, a, n, i, p, a, use(p, i, n, False), i, n, p))
        elif t == 1:
            step = r.choice([1, 1, 2])
            c = '%s + %d' % (a, n)
            if n % step and not off():
                step = 1
            main.append('{ M(int %s = 0;) for (const %s *%s = %s; %s < %s; ) { %s M(OK(%s + %d <= %d); %s += %d;) %s += %d; } }' % (
                i, ty, p, a, p, c, use(p, i, n, True), i, step, n, i, step, p, step))
        elif t == 2:
            main.append('{ M(int %s = %d;) %s *%s = %s + %d; while (%s > %s) { M(%s--;) %s--; %s } }' % (
                i, n, ty, p, a, n, p, a, i, p, use(p, i, n, False)))
        elif t == 3:
            s, m = r.choice([('gs', n3), ('ls', n3)])
            main.append('for (struct s *%s = %s; %s < %s + %d; %s++) { %s->a = (%s)(%s->b & 15); %s->b += x & 3; mix((unsigned)%s->a); }' % (
                p, s, p, s, m, p, p, ty, p, p, p))
        elif t == 4:
            m = r.randrange(n + 1)
            if off():
                m = '%d + one' % n
            main.append('%s x = %s(%s, %s, x);' % ('M(OK(%s <= %d);)' % (m, n), r.choice(funs)[0], a, m))
        elif t == 5:
            m = r.randrange(n + 1)
            main.append('x = %s(%s + %d, %d, x);' % (r.choice(funs)[0], a, m, r.randrange(n - m + 1)))
        elif t == 6:
            m = '%d + one' % n if off() else r.randrange(1, n + 1)
            j = r.randrange(n + 1)
            main.append('M(OK(%s <= %d);) x = w%d(%s, %s, %s);' % (m, n, r.randrange(2), a, m, j if r.random() < 0.7 else 'x & 3'))
        elif t == 7:
            j = 1 if off() else 0
            main.append('{ M(int %s = 0;) %s *%s = %s; for (int j = 0; j %s %d; j++) { %s M(OK(%s < %d); %s++;) %s++; } mix((unsigned)(%s - %s)); }' % (
                i, ty, p, a, '<=' if j else '<', n, use(p, i, n, False), i, n, i, p, p, a))
        elif t == 8:
            # an array of its own that only a pointer fills
            m = r.randrange(1, 7)
            c, w = r.choice([('%s < b%d + %d', 0), ('%s != b%d + %d', 0)]) if not off() else ('%s <= b%d + %d', 1)
            e = '%s = (%s)(x + %d);' % (p, ty, r.randrange(20))
            c = c % (p, v, m)
            loop = r.choice(['for (%s = b%d; %s; %s++) { M(OK(%s < %d); %s++;) *%s }' % (p, v, c, p, i, m, i, e),
                             '%s = b%d; while (%s) { M(OK(%s < %d); %s++;) *%s++ %s }' % (p, v, c, i, m, i, p, e.split(' ', 1)[1])])
            main.append('{ M(int %s = 0;) %s b%d[%d]%s; %s *%s; %s for (int j = 0; j < %d; j++) mix((unsigned)b%d[j]); }' % (
                i, ty, v, m, ' = {0}' if w else '', ty, p, loop, m, v))
        elif t == 9:
            # from its last element down to the first
            m = r.randrange(1, 7)
            main.append('{ %s b%d[%d]; %s *%s = b%d + %d; while (%s > b%d) *--%s = (%s)(x + %d); mix((unsigned)b%d[%d]); }' % (
                ty, v, m, ty, p, v, m, p, v, p, ty, r.randrange(20), v, r.randrange(m)))
        elif t >= 11:
            f, b, m = r.choice(sized)
            i = r.choice(['x', '%d' % r.randrange(m), 'x & 1'])
            main.append(r.choice(['x = s%d(%s, %s, x);' % (f, b, i), 'x = t%d(%s, %s);' % (f, b, i)]))
        else:
            main.append('{ %s *%s = %s, *e%d = %s + %d; M(int %s = 0, k%d = %d;) while (%s < e%d) { M(k%d--;) e%d--; %s t = *%s; M(OK(k%d >= 0 && %s < %d);) *%s = *e%d; *e%d = t; %s++; M(%s++;) } }' % (
                ty, p, a, v, a, n, i, v, n, p, v, v, v, ty, p, v, i, n, p, v, v, p, i))
    o.append('int main(void) {\n  %s' % '\n  '.join(main))
    o.append('  for (int j = 0; j < %d; j++) mix((unsigned)ga[j]);\n  for (int j = 0; j < %d; j++) mix((unsigned)la[j]);' % (n1, n2))
    o.append('  for (int j = 0; j < %d; j++) mix((unsigned)gs[j].b + (unsigned)ls[j].a);' % n3)
    o.append('  mix((unsigned)x);\n  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 127u);\n}')
    return '\n'.join(o) + '\n'


if __name__ == '__main__':
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for s in range(a, b):
        open('%s/r%04d.c' % (d, s), 'w').write(prog(s))
