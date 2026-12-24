# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs of the safe profile, for scripts/difftest-random.sh.

Usage: gen_safe.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

As gen_bits.py: assignments to bit-fields whose structure is found through
the bit-fields and members that they change (C17 6.5.16p3, 6.5.16.2p3), but
only with what the safe profile takes: elements of arrays, parts of
structures, parameters that point to structures, and a union with an index in
the bytes of a bit-field; also where the index has a side effect, which is done
once. No arithmetic is on 64-bit integers, which the
profile has on RV64 only, and none is undefined, so no check ends a program.
main returns a checksum.
"""
import random,sys
def prog(seed):
    r=random.Random(seed); o=['static unsigned h; static void mix(unsigned x) { h = h * 31u + x; h ^= h >> 15; }']
    types=[('unsigned',32),('int',31),('unsigned char',8),('unsigned short',16),('signed char',8),('short',16),('_Bool',1)]
    F=[]; mem=[]
    for i in range(r.randrange(3,8)):
        t,mx=r.choice(types)
        if i and r.random()<.2: t='unsigned' if r.random()<.5 else 'unsigned char'; mem.append('%s p%d;'%(t,i)); F.append(('p%d'%i,None)); continue
        w=1 if t=='_Bool' else r.randrange(2,mx+1)
        if i and r.random()<.15: mem.append('unsigned : 0;')
        mem.append('%s f%d : %d;'%(t,i,w)); F.append(('f%d'%i,w))
    fs=[f for f,_ in F]; bf=[f for f,w in F if w]
    o.append('struct s { %s };'%' '.join(mem))
    o.append('struct o { struct s in[4]; unsigned char at; struct s one; }; static struct s a[8]; static struct o ob[4];')
    un=r.random()<.6
    if un: o.append('static union u { unsigned char at; struct s v[4]; } x;')
    def read(par):
        c=['a[%d].%s'%(r.randrange(8),r.choice(fs)),'ob[%d].at'%r.randrange(4),'ob[%d].in[%d].%s'%(r.randrange(4),r.randrange(4),r.choice(fs)),'ob[%d].one.%s'%(r.randrange(4),r.choice(fs)),'k']
        if par: c+=['p->%s'%r.choice(fs),'q->at','q->in[%d].%s'%(r.randrange(4),r.choice(fs)),'q->one.%s'%r.choice(fs)]
        if un: c+=['x.at']
        return r.choice(c)
    def idx(par,n):
        e='((unsigned)%s & %d)'%(read(par),n-1)
        if r.random()<.1: e='(%s ? %s : %d)'%(read(par),e,r.randrange(n))
        if r.random()<.1: e='((unsigned)a[%s].%s & %d)'%(e if n<=8 else '0',r.choice(fs),n-1)
        return e
    def lv(par,fl):
        f=r.choice(fl)
        c=['a[%s].%s'%(idx(par,8),f)]*2+['ob[%s].in[%s].%s'%(idx(par,4),idx(par,4),f),'ob[%s].one.%s'%(idx(par,4),f)]
        if par: c+=['p->%s'%f,'q->in[%s].%s'%(idx(par,4),f),'q->in[q->at & 3].%s'%f,'q->one.%s'%f]
        if un: c+=['x.v[x.at & 3].%s'%f,'x.v[%s].%s'%(idx(par,4),f)]
        # an index with a side effect, on an object of the function: one of static
        # storage duration might be what p or q points to, for all the check knows
        if r.random()<.2: c=['a[n++ & 7].%s'%f,'ob[%s].in[--n & 3].%s'%(idx(par,4),f)]
        return r.choice(c)
    def val(par,d=2):
        if d==0: return r.choice([read(par),str(r.choice([0,1,2,3,7,255,257,4095,65535,1<<20])),'%du'%r.getrandbits(32)])
        return '((unsigned)%s %s %s)'%(val(par,d-1),r.choice('+-*^&|'),val(par,d-1))
    def body(par,n):
        S=[]
        for _ in range(n):
            w=r.randrange(9)
            if w<3: S.append('%s = %s;'%(lv(par,bf),val(par)))
            elif w<5: S.append('%s %s= %s;'%(lv(par,bf),r.choice('+-*&|^'),val(par,1)))
            elif w==5: S.append(r.choice(['%s++;','++%s;','%s--;','--%s;'])%lv(par,bf))
            elif w==6: S.append('mix((unsigned)(%s));'%r.choice(['%s = %s'%(lv(par,bf),val(par,1)),'%s++'%lv(par,bf),'--%s'%lv(par,bf),'%s |= %s'%(lv(par,bf),val(par,1))]))
            elif w==7: S.append('%s = (%s = %d);'%('a[%d].%s'%(r.randrange(8),r.choice(bf)),'ob[%s].one.%s'%(idx(par,4),r.choice(bf)),r.randrange(4096)))
            else: S.append('%s = %s;'%(r.choice(['ob[%s].at'%idx(par,4)]+(['x.at'] if un else [])),val(par,1)))
            if r.random()<.3: S.append('k = k * 5u + 3u;')
        return '\n  '.join(S)
    o.append('static void par(struct s *p, struct o *q, unsigned k) {\n  unsigned n = k;\n  %s\n  mix(n);\n}'%body(True,14))
    dump=lambda e: ' '.join('mix((unsigned)%s.%s);'%(e,f) for f in fs)
    o.append('int main(void) { unsigned n = 0, k = %du;\n for (int t = 0; t < 4; t++) {\n  %s\n  par(&a[%s], &ob[%s], k);\n  par(&ob[%s].one, &ob[%s], k + 1u);\n  for (int i = 0; i < 8; i++) { %s }\n  for (int i = 0; i < 4; i++) { %s mix(ob[i].at); for (int j = 0; j < 4; j++) { %s } }%s\n }\n mix(n); return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 127u); }'%(r.randrange(99),body(False,14),idx(False,8),idx(False,4),idx(False,4),idx(False,4),dump('a[i]'),dump('ob[i].one'),dump('ob[i].in[j]'),('\n  for (int i = 0; i < 4; i++) { %s }'%dump('x.v[i]') if un else '')))
    return '\n'.join(o)+'\n'
a,b,d=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
for s in range(a,b): open('%s/r%04d.c'%(d,s),'w').write(prog(s))
