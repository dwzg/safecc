# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs of the safe profile that store pointers, for scripts/difftest-random.sh.

Usage: gen_safe_stored.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

A pool of nodes of static storage duration (C17 6.2.4p3) with links that are members and elements
(6.7.2.1p3), objects of static storage duration of pointer type, and tables of pointers with initializers
(6.6p9), and pointers to the links (6.7.6.1). A constant table and a member that is assigned point to functions. The
programs of odd seeds call them (6.5.2.2p1): their first line is the comment CALLS, since they have no bound on their
memory. Random operations change the links and read through them: every link is null or
points to a node of the pool, and is checked before it is followed, so the behaviour is defined. The program returns a checksum below 128.
"""
import random, sys

INTS = ['int', 'unsigned', 'short', 'unsigned char', 'signed char', 'long long', '_Bool']


CALLS = '/* calls through stored pointers */\n'


def prog(seed):
    r = random.Random(seed)
    calls = seed % 2 == 1
    size, links = r.randrange(3, 9), r.randrange(1, 4)
    types = [r.choice(INTS) for _ in range(r.randrange(1, 4))]
    real = seed % 5 == 0
    fields = ['%s v%d%s;' % (t, i, ' : 3' if t in ('unsigned', '_Bool') and t == 'unsigned' and r.random() < 0.5 else '')
              for i, t in enumerate(types)]
    if real:
        fields.append('float f;')
    fields += ['struct node *to[%d];' % links, 'struct node *up;', 'struct { short a[3]; struct node *peer; } in;']
    r.shuffle(fields)
    o = [CALLS if calls else '', 'static unsigned h = 1;\n', 'static void mix(unsigned x) { h = h * 31u + x; h ^= h >> 15; }\n',
         'struct node { %s };\n' % ' '.join(fields),
         'static struct node pool[%d], extra;\n' % size,
         'static struct node *head, *spare = &pool[%d], *const fixed = &pool[%d];\n' % (r.randrange(size), r.randrange(size)),
         'static struct node *table[%d] = {%s};\n' % (
             size, ', '.join(r.choice(['&pool[%d]' % r.randrange(size), '0', '&extra']) for _ in range(r.randrange(1, size + 1)))),
         'static const struct node *view = &extra;\n',
         'struct pair { struct node *a, *b; int n; };\nstatic struct pair kept;\n']

    def num(p):
        """An integer object of the node `p` points to."""
        i = r.randrange(len(types) + 1)
        return '%s->v%d' % (p, i) if i < len(types) else '%s->in.a[x %% 3u]' % p

    def link(p):
        return r.choice(['%s->to[%d]' % (p, r.randrange(links)), '%s->to[x %% %du]' % (p, links), '%s->up' % p,
                         '%s->in.peer' % p])

    o.append('static struct node *pick(unsigned x) { return x %% %du == 0 ? 0 : x & 1u ? &pool[x %% %du] : table[x %% %du]; }\n'
             % (r.randrange(3, 7), size, size))
    o.append('static struct node *next(struct node *n, unsigned x) { if (!n) return %s; return %s; }\n' % (
        r.choice(['0', 'head', 'fixed', '&extra']), link('n')))
    o.append('static struct node *hang(struct node *n, struct node *m, unsigned x) { if (n) { %s = m; if (m) %s = n; } return m ? m : n; }\n'
             % (link('n'), link('m')))
    o.append('static void see(const struct node *n, unsigned x) { for (int i = 0; n && i < %d; i++, n = %s) mix((unsigned)%s%s); }\n' % (
        r.randrange(1, 6), link('n'), num('n'), ' + (unsigned)(n->f * 2)' if real else ''))
    o.append('static struct pair both(struct node *a, struct node *b) { struct pair p = {a, b}; p.n = a == b; return p; }\n')

    o.append('static int pop(struct node **from, struct node **out) { *out = *from; if (!*from) return 0; *from = (*out)->%s; return 1; }\n'
             % r.choice(['up', 'in.peer', 'to[0]']))
    o.append('static void swap(struct node **a, struct node **b) { struct node *t = *a; *a = *b; *b = t; }\n')

    # functions of one type, in a constant table with null pointers in it and in a member
    acts = r.randrange(1, 4)
    o.append('typedef unsigned (*act)(struct node *, unsigned);\n')
    for i in range(acts):
        o.append('static unsigned act%d(struct node *n, unsigned x) { if (!n) return x + %du; %s return (unsigned)%s; }\n' % (
            i, i, r.choice(['', '%s = 0;' % link('n'), '%s = x %% 7u;' % num('n')]), num('n')))
    slots = r.randrange(acts, 6)
    o.append('static const act acts[%d] = {%s};\n' % (
        slots, ', '.join(['act%d' % i if r.random() < 0.8 else '0' for i in range(acts)])))
    o.append('static struct { int uses; act run; } unit = {0, %s};\n' % r.choice(['0', '&act0']))

    def spot(p=None):
        """The address of an object of pointer type, of static storage duration or `p`."""
        return r.choice((['&' + p] if p else []) + ['&head', '&spare', '&table[x %% %du]' % size, '&kept.b', '&pool[x %% %du].up' % size])

    def stmt(p, q):
        k = r.randrange(21 if calls else 19)
        if k == 19:
            return 'if (acts[x %% %du]) mix(acts[x %% %du](%s, x));' % (slots, slots, p)
        if k == 18:
            return 'unit.run = %s; mix(unit.run == acts[%d]);' % (
                r.choice(['act%d' % r.randrange(acts), 'acts[x %% %du]' % slots, '0']), r.randrange(slots))
        if k == 20:
            return 'if (unit.run) { mix(unit.run(%s, x)); unit.uses++; }' % r.choice([p, 'pick(x)', '&pool[x %% %du]' % size])
        if k == 14:
            return '{ struct node *t; mix((unsigned)pop(%s, &t)); if (t) mix((unsigned)%s); }' % (spot(p), num('t'))
        if k == 15:
            return 'swap(%s, %s);' % (spot(p), spot(q))
        if k == 16:
            l = r.choice(['up', 'in.peer', 'to[%d]' % r.randrange(links)])
            return ('{ struct node **w = %s; for (int i = 0; *w && i < %d; i++) { mix((unsigned)%s); w = &(*w)->%s; } *w = %s; }'
                    % (spot(), r.randrange(1, 5), num('(*w)'), l, r.choice(['0', p, q])))
        if k == 17:
            return '{ struct node **w = %s; if (*w && (*w)->up) *w = (*w)->up; mix(*w == %s); }' % (spot(), p)
        if k == 0:
            return '%s = %s;' % (p, r.choice(['pick(x)', 'next(%s, x)' % q, 'head', 'spare', 'table[x %% %du]' % size, 'fixed']))
        if k == 1:
            return 'if (%s) %s = %s;' % (p, link(p), r.choice([q, '0', 'pick(x + 1u)', '&pool[x %% %du]' % size, 'head']))
        if k == 2:
            n = num(p)
            # on RV32 a compound assignment to a `long long` member through a pointer is not in the profile
            wide = '->v' in n and types[int(n[-1])] == 'long long'
            return 'if (%s) { %s %s= (x + %du) %% 8u; mix((unsigned)%s); }' % (
                p, n, '' if wide else r.choice(['', '+', '^']), r.randrange(8), num(p))
        if k == 3:
            return 'if (%s && %s) mix((unsigned)%s);' % (p, link(p).replace('x %', '1u %'), num(p))
        if k == 4:
            l = link(p)
            return 'if (%s && %s) %s = %s;' % (p, l, num(l), 'x % 5u')
        if k == 5:
            return r.choice(['head', 'spare', 'table[x %% %du]' % size]) + ' = %s;' % p
        if k == 6:
            return 'mix(%s == %s); mix(%s != 0 && %s == head);' % (p, q, p, p)
        if k == 7:
            return 'hang(%s, %s, x);' % (p, r.choice([q, 'spare', 'pick(x)']))
        if k == 8:
            return 'see(%s, x);' % p
        if k == 9:
            return 'view = %s; see(view, x);' % r.choice([p, 'head', '&pool[%d]' % r.randrange(size)])
        if k == 10:
            return 'kept = both(%s, %s); mix((unsigned)kept.n); if (kept.b) mix((unsigned)%s);' % (p, q, num('kept.b'))
        if k == 11:
            return 'if (%s && %s) { *%s = *%s; %s = 0; }' % (p, q, p, q, link(p))
        if k == 12:
            # two objects: the assignments of one would be unsequenced (6.5p2)
            l1, l2 = r.sample(['%s->to[%d]' % (p, r.randrange(links)), '%s->up' % p, '%s->in.peer' % p], 2)
            return 'if (%s) %s = %s = %s;' % (p, l1, l2, q)
        return 'if (%s) { %s++; mix((unsigned)%s);%s }' % (
            p, '%s->in.a[%d]' % (p, r.randrange(3)), num(p), ' %s->f += 0.5f;' % p if real else '')

    for f in range(r.randrange(1, 4)):
        o.append('static void f%d(struct node *n, unsigned x) {\n  struct node *m = %s;\n' % (f, r.choice(['n', 'pick(x)', 'head', '0'])))
        for _ in range(r.randrange(2, 6)):
            a, b = r.sample(['n', 'm'], 2)
            o.append('  %s\n' % stmt(a, b))
        o.append('  if (n) head = n;\n  if (m) spare = m;\n}\n')
        last = f
    o.append('int main(void) {\n  for (int i = 0; i < %d; i++) { pool[i].in.a[1] = (short)(i * 3); pool[i].up = i > 0 ? &pool[i - 1] : head; }\n' % size)
    o.append('  for (unsigned x = 0; x < %du; x++) {\n' % r.randrange(3, 12))
    for _ in range(r.randrange(1, 4)):
        o.append('    f%d(%s, x * %du + %du);\n' % (r.randrange(last + 1), r.choice(['head', 'spare', 'pick(x)', 'fixed', '&extra', 'view == 0 ? 0 : head']),
                                                r.randrange(1, 9), r.randrange(9)))
    o.append('  }\n  for (int i = 0; i < %d; i++) see(&pool[i], (unsigned)i);\n  see(head, 1u); see(spare, 2u); see(&extra, 3u);\n' % size)
    if calls:
        o.append('  if (acts[0]) mix(acts[0](head, 1u));\n')
    o.append('  return (int)(h % 128u);\n}\n')
    return ''.join(o)


def main():
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for seed in range(a, b):
        with open('%s/r%04d.c' % (d, seed), 'w') as f:
            f.write(prog(seed))


if __name__ == '__main__':
    main()
