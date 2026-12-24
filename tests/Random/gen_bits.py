# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with defined behaviour, for scripts/difftest-random.sh.

Usage: gen_bits.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Assignments, compound assignments, ++ and -- to bit-fields of random
layouts, where the structure is often found through the very bit-fields that
the assignment changes, as in `a[a[0].f & 7].f = 257` (C17 6.5.16p3: the left
operand is evaluated once). Written after a miscompilation of just that had
gone unnoticed (28aa17c): the compiler before it fails for 25 of the seeds 0
to 199. All arithmetic is on unsigned types, the side effects of
operands do not depend on their order, and no member is a plain `char`, whose
signedness differs between hosts. main returns a checksum.
"""
import random,sys
def prog(seed):
    r=random.Random(seed); o=['#include <stdint.h>','static unsigned h; static void mix(unsigned long long x) { h = h * 31u + (unsigned)x; h = h * 31u + (unsigned)(x >> 32); }']
    F=[]; mem=[]
    for i in range(r.randrange(4,9)):
        t,mx=r.choice([('unsigned',32),('int',32),('unsigned char',8),('unsigned short',16),('unsigned long long',50),('long long',44),('_Bool',1),('signed char',8)])
        if r.random()<.15: mem.append('%s : %d;'%(t,r.choice([0,min(3,mx)]) if t!='_Bool' else 0))
        w=1 if t=='_Bool' else r.randrange(2 if t[0] in 'isl' and 'unsigned' not in t else 1,mx+1)
        if r.random()<.2: mem.append('%s p%d;'%(t if t!='_Bool' else 'unsigned char',i)); F.append(('p%d'%i,None,t)); 
        else: mem.append('%s f%d : %d;'%(t,i,w)); F.append(('f%d'%i,w,t))
    if not any(w for _,w,_ in F): mem.append('unsigned f99 : 11;'); F.append(('f99',11,'unsigned'))
    o.append('struct s { %s };'%' '.join(mem)); o.append('static struct s a[8], *pa = a; struct o { char c; struct s in; struct o *up; union { struct s us; unsigned char raw[sizeof(struct s)]; } u; }; static struct o ob[4];')
    fs=[f for f,_,_ in F]; bf=[f for f,w,_ in F if w]
    pure=lambda: r.choice(['a[%d].%s'%(r.randrange(8),r.choice(fs)),'pa->%s'%r.choice(fs),'ob[%d].in.%s'%(r.randrange(4),r.choice(fs)),'ob[%d].up->in.%s'%(r.randrange(4),r.choice(fs)),'k'])
    idx=lambda n: '((unsigned)%s & %d)'%(pure(),n-1)
    def lv():
        f=r.choice(bf if r.random()<.85 else fs)
        return r.choice(['a[%s].%s'%(idx(8),f),'a[%s].%s'%(idx(8),f),'(pa + %s)->%s'%(idx(8),f),'ob[%s].in.%s'%(idx(4),f),'ob[%s].up->in.%s'%(idx(4),f),'ob[%s].up->u.us.%s'%(idx(4),f),'sel(%s)->%s'%(idx(8),f),'(*sel(%d)).%s'%(r.randrange(8),f)])
    def val(d=2):
        if d==0: return r.choice([pure(),str(r.choice([0,1,2,3,7,255,257,4095,65535,1<<20])),'%dULL'%r.getrandbits(48)])
        return '((unsigned long long)%s %s %s)'%(val(d-1),r.choice('+-*^&|'),val(d-1))
    o.append('static struct s *sel(unsigned i) { h += 7u; return &a[i & 7]; }')
    S=[]
    for _ in range(26):
        w=r.randrange(8)
        if w<3: S.append('%s = %s;'%(lv(),val()))
        elif w<5: S.append('%s %s= %s;'%(lv(),r.choice('+-*&|^'),val(1)))
        elif w==5: S.append(r.choice(['%s++;','++%s;','%s--;','--%s;'])%lv())
        elif w==6: S.append('mix((unsigned long long)(%s));'%r.choice(['%s = %s'%(lv(),val(1)),'%s++'%lv(),'--%s'%lv(),'%s |= %s'%(lv(),val(1))]))
        else: S.append('%s = (%s = %s);'%('a[%d].%s'%(r.randrange(8),r.choice(bf)),lv() if False else 'ob[%s].in.%s'%(idx(4),r.choice(bf)),'%d'%r.randrange(4096)))
        if r.random()<.3: S.append('k = k * 5u + 3u;')
    dump=' '.join('mix((unsigned long long)a[i].%s);'%f for f in fs); d2=' '.join('mix((unsigned long long)ob[i].in.%s); mix((unsigned long long)ob[i].u.us.%s);'%(f,f) for f in fs)
    o.append('int main(void) { unsigned k = %d; mix(sizeof(struct s)); for (int i = 0; i < 4; i++) ob[i].up = &ob[(i + 1) & 3];\n for (int t = 0; t < 4; t++) {\n  %s\n  for (int i = 0; i < 8; i++) { %s } for (int i = 0; i < 4; i++) { %s for (unsigned j = 0; j < sizeof(struct s); j++) mix(ob[i].u.raw[j]); } }\n return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255u); }'%(r.randrange(99),'\n  '.join(S),dump,d2))
    return '\n'.join(o)+'\n'
a,b,d=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
for n in range(a,b): open('%s/r%04d.c'%(d,n),'w').write(prog(n))
