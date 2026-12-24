# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with defined behaviour, for scripts/difftest-random.sh.

Usage: gen_bytes.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Copies through objects of character type (C17 6.2.6.1p4, 6.5p7): random
structures with pointers, padding, unions, arrays and structures are copied,
moved, exchanged and sorted, whole, in pieces and member by member, forwards
and backwards, by functions that take each byte through an object of one of
the three character types, a parameter, a result, a static object, a buffer
or a structure. In between, members are stored to, and pointers compared and
dereferenced. Most of the padding, and the rest of the unions, never has a
value: it is copied, and nothing else is done with it.

The programs do not compute with bytes, and print no address and no size, so
the result is the same for every size of a pointer. A plain `char` holds a
byte in transit only, as its signedness differs between hosts. main returns a
checksum.
"""
import random
import sys

TRANSIT = {  # what happens to the byte `S` on its way to the object `D`
    'plain': 'D = S;',
    'char': '{ char c = (char)S; D = (unsigned char)c; }',
    'schar': '{ signed char c = (signed char)S, e; e = c; D = (unsigned char)e; }',
    'param': 'D = same(S);',
    'sparam': 'D = (unsigned char)ssame((signed char)S);',
    'static': '{ kept = S; D = kept; }',
    'buffer': '{ unsigned char w[3]; w[1] = S; w[2] = w[1]; D = w[2]; }',
    'member': '{ struct { int i; unsigned char c; } v, u; v.i = 1; v.c = S; u = v; D = u.c; }',
    'comma': '{ unsigned char c; D = ((void)0, c = S); }',
    'through': '{ unsigned char c, *q = &c; *q = S; D = *q; }',
}
SCALARS = ['int', 'short', 'unsigned char', 'signed char', 'long long', 'unsigned']


def prog(seed):
    r = random.Random(seed)
    o = ['#include <stddef.h>',
         'static unsigned h; static void mix(unsigned x) { h = h * 31u + x; }',
         'static unsigned char kept;',
         'static unsigned char same(unsigned char c) { return c; }',
         'static signed char ssame(signed char c) { signed char d = c; return d; }',
         'static int g[16];']

    # The members: name, declaration, how to give the member of `X` a value
    # that depends on `N` (an unsigned), and how to look at it.
    def members(prefix, depth):
        out = []
        for i in range(r.randrange(2, 6)):
            n = f'{prefix}{i}'
            k = r.randrange(9 if depth else 7)
            if k < 2:
                t = r.choice(SCALARS)
                out.append((n, f'{t} {n};', f'X.{n} = ({t})(N % 100u);', f'mix((unsigned)X.{n});'))
            elif k < 4:
                out.append((n, f'int *{n};', f'X.{n} = &g[N % 16u];', f'mix((unsigned)*X.{n}); mix(X.{n} == &g[N % 16u]);'))
            elif k == 4:
                c = r.randrange(2, 4)
                out.append((n, f'int *{n}[{c}];', f'for (unsigned z = 0; z < {c}u; z++) X.{n}[z] = &g[(N + z) % 16u];',
                            f'for (unsigned z = 0; z < {c}u; z++) mix((unsigned)*X.{n}[z]);'))
            elif k == 5:  # a union, of which one member is used
                if r.random() < .5:
                    u, v, w = '&g[(N + 3u) % 16u]', 'p', f'mix((unsigned)*X.{n}.p);'
                else:
                    u, v, w = '(short)(N % 1000u)', 's', f'mix((unsigned)X.{n}.s);'
                out.append((n, f'union {{ int *p; short s; unsigned char b[sizeof(int *) + 3]; }} {n};', f'X.{n}.{v} = {u};', w))
            elif k == 6:
                c = r.randrange(1, 6)
                out.append((n, f'signed char {n}[{c}];', f'for (unsigned z = 0; z < {c}u; z++) X.{n}[z] = (signed char)(N % 50u + z);',
                            f'for (unsigned z = 0; z < {c}u; z++) mix((unsigned)X.{n}[z]);'))
            else:
                inner = members(n + '_', depth - 1)
                decl = 'struct { ' + ' '.join(m[1] for m in inner) + f' }} {n};'
                out.append((n, decl, ' '.join(m[2].replace('X.', f'X.{n}.') for m in inner),
                            ' '.join(m[3].replace('X.', f'X.{n}.') for m in inner)))
        return out

    mem = [('key', 'int key;', 'X.key = (int)(N * 7u % 23u);', 'mix((unsigned)X.key);'),
           ('ptr', 'int *ptr;', 'X.ptr = &g[N % 16u];', 'mix((unsigned)*X.ptr);')] + members('m', 1)
    r.shuffle(mem)
    o.append('struct s { ' + ' '.join(m[1] for m in mem) + ' };')
    o.append('static void set(struct s *x, unsigned n) { ' + ' '.join(m[2].replace('X.', 'x->').replace('N', 'n') for m in mem) + ' }')
    o.append('static void look(const struct s *x, unsigned n) { (void)n; ' +
             ' '.join(m[3].replace('X.', 'x->').replace('N', 'n') for m in mem) + ' }')

    def step(d, s):
        return r.choice(list(TRANSIT.values())).replace('D', d).replace('S', s)

    copies, swaps = [], []
    for i in range(4):
        body = r.choice([
            lambda: f'for (size_t i = 0; i < n; i++) {step("a[i]", "b[i]")}',
            lambda: f'while (n-- > 0) {step("a[n]", "b[n]")}',
            lambda: f'while (n--) {{ {step("*a", "*b")} a++; b++; }}',
            lambda: f'size_t k = n / {r.randrange(2, 5)}u; for (size_t i = k; i < n; i++) {step("a[i]", "b[i]")} '
                    f'for (size_t i = 0; i < k; i++) {step("a[i]", "b[i]")}',
            lambda: f'unsigned char t[sizeof(struct s) * 6]; for (size_t i = 0; i < n; i++) {step("t[i]", "b[i]")} '
                    f'for (size_t i = 0; i < n; i++) {step("a[i]", "t[i]")}'])()
        o.append(f'static void copy{i}(void *d, const void *s, size_t n) {{ unsigned char *a = d; const unsigned char *b = s; {body} }}')
        copies.append(f'copy{i}')
    for i in range(3):
        t = r.choice(['unsigned char', 'signed char', 'char'])
        back = r.random() < .5
        x = 'a[n]' if back else 'a[i]'
        y = x.replace('a', 'b')
        loop = 'while (n-- > 0)' if back else 'for (size_t i = 0; i < n; i++)'
        o.append(f'static void swap{i}(void *p, void *q, size_t n) {{ {t} *a = p, *b = q; {loop} {{ {t} c = {x}; {x} = {y}; {y} = c; }} }}')
        swaps.append(f'swap{i}')
    c0 = r.choice(list(TRANSIT.values()))
    o.append('static void move(void *d, const void *s, size_t n) { unsigned char *a = d; const unsigned char *b = s; '
             'if (a < b) for (size_t i = 0; i < n; i++) ' + c0.replace('D', 'a[i]').replace('S', 'b[i]') +
             ' else while (n-- > 0) ' + c0.replace('D', 'a[n]').replace('S', 'b[n]') + ' }')
    o.append(f'static void sort(struct s *a, unsigned n) {{ for (unsigned i = 1; i < n; i++) '
             f'for (unsigned j = i; j > 0 && a[j - 1].key > a[j].key; j--) {r.choice(swaps)}(&a[j - 1], &a[j], sizeof *a); }}')

    fam = [m[0] for m in mem]
    S = []
    at = lambda: f'a[{r.randrange(6)}]'
    for _ in range(18):
        w = r.randrange(11)
        i, j = r.sample(range(6), 2)
        if w < 2:
            S.append(f'{r.choice(copies)}(&a[{i}], &a[{j}], sizeof a[0]);')
        elif w < 4:
            S.append(f'{r.choice(swaps)}(&a[{i}], &a[{j}], sizeof a[0]);')
        elif w == 4:  # up to a member, or from one on
            m = r.choice(fam)
            if r.random() < .5:
                S.append(f'{r.choice(copies)}(&a[{i}], &a[{j}], offsetof(struct s, {m}));')
            else:
                S.append(f'{r.choice(copies)}(&a[{i}].{m}, &a[{j}].{m}, sizeof a[0] - offsetof(struct s, {m}));'
                         if m == fam[-1] else
                         f'{r.choice(copies)}((unsigned char *)&a[{i}] + offsetof(struct s, {m}), '
                         f'(unsigned char *)&a[{j}] + offsetof(struct s, {m}), sizeof a[0] - offsetof(struct s, {m}));')
        elif w == 5:  # one member
            m = r.choice(fam)
            S.append(f'{r.choice(swaps + copies)}(&a[{i}].{m}, &a[{j}].{m}, sizeof a[0].{m});')
        elif w == 6:
            n = r.randrange(1, 4)
            i, j = r.randrange(7 - n), r.randrange(7 - n)
            S.append(f'move(&a[{i}], &a[{j}], {n} * sizeof a[0]);')
        elif w == 7:
            S.append(f'a[{i}] = a[{j}];' if r.random() < .5 else f'{{ struct s t; {r.choice(copies)}(&t, &a[{i}], sizeof t); a[{j}] = t; }}')
        elif w == 8:
            S.append(f'set(&a[{i}], {r.randrange(1000)}u + k);' if r.random() < .5 else f'*a[{i}].ptr += {r.randrange(1, 9)};')
        elif w == 9:
            S.append('sort(a, 6);')
        else:  # a pointer on its own, by way of another object
            S.append(f'{{ int *p, *q = a[{i}].ptr; {r.choice(copies)}(&p, &q, sizeof p); mix(p == a[{i}].ptr); mix((unsigned)*p); '
                     f'{r.choice(copies)}(&a[{j}].ptr, &p, sizeof p); }}')
        if r.random() < .4:
            S.append(f'look(&{at()}, k);')
    o.append('int main(void) {\n struct s a[6];\n for (int i = 0; i < 16; i++) g[i] = i * i + 1;\n'
             f' for (unsigned i = 0; i < 6; i++) set(&a[i], i * {r.randrange(1, 40)}u + {r.randrange(9)}u);\n'
             ' for (unsigned k = 0; k < 2; k++) {\n  ' + '\n  '.join(S) + '\n }\n'
             ' for (unsigned i = 0; i < 6; i++) look(&a[i], i);\n'
             ' return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255u);\n}')
    return '\n'.join(o) + '\n'


first, last, where = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
for n in range(first, last):
    with open('%s/r%04d.c' % (where, n), 'w') as f:
        f.write(prog(n))
