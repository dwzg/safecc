# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Large C programs with defined behaviour, for scripts/compile-time.sh.

Usage: gen-large.py KIND LINES   (writes the program to standard output)

KIND is `funs` (many functions of some twenty lines, with loops, an array, a
list and calls), `one` (one function), `data` (arrays with initialisers) or
`globals` (objects and strings at file scope).
"""
import sys,random
kind,n=sys.argv[1],int(sys.argv[2]); r=random.Random(1); o=[]
p=o.append
p('struct node { int key; struct node *next; unsigned char tag[4]; };')
p('static unsigned h = 1; static int tab[64]; static struct node pool[16];')
p('static void mix(unsigned x) { h = h * 31u + x; h ^= h >> 13; }')
if kind=='funs':
    k=0
    while len(o)<n-20:
        a,b,c=r.randrange(1,99),r.randrange(1,99),r.randrange(64)
        p('/* function %d: some arithmetic, a loop, an array and a list */'%k)
        p('static int f%d(int x, unsigned n) {'%k)
        p('  int s = x * %d + %d;'%(a%7,b))
        p('  struct node *q = 0;')
        p('  for (unsigned i = 0; i < n; i++) {')
        p('    int d = tab[(i + %du) %% 64u];'%c)
        p('    if (d > %d) {'%a)
        p('      s += d - %d;'%b)
        p('    } else if (d & 1) {')
        p('      s ^= %d;'%(a*b))
        p('      continue;')
        p('    }')
        p('    pool[i %% 16u].key = s %% %d;'%(b+3))
        p('    pool[i % 16u].next = q;')
        p('    q = &pool[i % 16u];')
        p('  }')
        p('  while (q && q->key != %d) { s = (s ^ q->key) & 0xffff; q = q->next; }'%c)
        p('  mix((unsigned)s);')
        p('  return %s;'%('s' if k==0 else 'n > 2u ? f%d(s & 0xff, n - 2u) : s'%r.randrange(max(0,k-9),k)))
        p('}'); k+=1
    p('int main(void) {')
    p('  for (int i = 0; i < 64; i++) tab[i] = i * 7 % 128;')
    for j in range(max(0,k-10),k): p('  mix((unsigned)f%d(%d, 5u));'%(j,j%100))
    p('  return (int)(h % 200u);'); p('}')
elif kind=='one':
    p('int main(void) {'); p('  unsigned a = 1, b = 2, c = 3; int i = 0;')
    while len(o)<n-3:
        x=r.randrange(1,1000)
        p(r.choice(['  a = a * 5u + (b >> 3) + %du;'%x,'  if (a %% 7u == 3u) b ^= %du; else c += a;'%x,'  tab[%d] = (int)(c & 255u);'%(x%64),'  for (i = 0; i < 3; i++) c = c * 3u + (unsigned)tab[i + %d];'%(x%60),'  mix(a ^ b); /* %d */'%x,'  { unsigned t = b; b = c; c = t + %du; }'%x]))
    p('  return (int)((h ^ a ^ b ^ c) % 200u);'); p('}')
elif kind=='data':
    k=0
    while len(o)<n-3:
        p('static const unsigned short d%d[] = {'%k)
        for _ in range(min(500,n-len(o)-3)): p('  '+', '.join(str(r.randrange(65536)) for _ in range(12))+',')
        p('};'); k+=1
    p('int main(void) {'); p('  return (int)((%s) %% 200u);'%' + '.join('(unsigned)d%d[7]'%i for i in range(k))); p('}')
else:
    k=0
    while len(o)<n-3:
        p('int g%d = %d; static const char *p%d = "s%d";'%(k,k,k,k)); k+=1
    p('int main(void) {'); p('  return (g%d + p7[1]) %% 200;'%(k-1)); p('}')
print('\n'.join(o))
