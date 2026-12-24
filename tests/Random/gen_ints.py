# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs with defined behaviour, for scripts/difftest-random.sh.

Usage: gen_ints.py FROM TO DIR   (one program per seed, DIR/rNNNN.c)

Expressions, assignments and control flow on integers of all widths, 64-bit
ones above all, which RV32 computes in pairs of words (safecc.Front.Wide):
conversions between them, compound assignments of mixed types, shifts,
divisions, comparisons, switches. Arithmetic that could overflow is on
unsigned types, and the side effects of operands do not depend on their
order. main returns a checksum.
"""
import random,sys
T={'c':('signed char',1),'C':('unsigned char',1),'s':('short',1),'S':('unsigned short',1),'i':('int',0),'I':('unsigned',0),'q':('long long',0),'Q':('unsigned long long',0),'b':('_Bool',1)}
def lit(r):
    v=r.choice([0,1,2,3,7,31,32,33,63,127,128,255,256,0x7fff,0x8000,0xffff,0x7fffffff,0x80000000,0xffffffff,0x100000000,0x100000001,0x7fffffffffffffff,0x8000000000000000,0xffffffffffffffff,r.getrandbits(64),r.getrandbits(40)])
    return '%dULL'%v if v>0x7fffffff or r.random()<.4 else '%d'%v
class G:
    def __init__(s,r): s.r=r
    def var(s):
        k=s.r.choice(list(T)); w=s.r.random()
        if w<.5: return 'v%s'%k
        if w<.8: return 'a%s[%d]'%(k,s.r.randrange(4))
        return 'g.%s'%k
    def lv(s):  # lvalue, perhaps with a side effect in the index
        k=s.r.choice(list(T)); w=s.r.random()
        if w<.35: return 'v%s'%k
        if w<.6: return 'a%s[idx() & 3]'%k
        if w<.8: return '*p%s(%d)'%(k,s.r.randrange(4))
        return 'g.%s'%k
    def u(s,d): return '(unsigned long long)(%s)'%s.e(d) if s.r.random()<.6 else '(unsigned)(%s)'%s.e(d)
    def e(s,d):
        r=s.r
        if d<=0: return s.var() if r.random()<.7 else lit(r)
        w=r.randrange(12); a=lambda:s.e(d-1)
        if w<3: return '(%s %s %s)'%(s.u(d-1),r.choice('+-*'),s.u(d-1))
        if w==3: return '(%s %s %s)'%(a(),r.choice('&|^'),a())
        if w==4: return '(%s %s ((%s) | 1))'%(s.u(d-1),r.choice('/%'),s.u(d-1))
        if w==5: return '(%s %s ((%s) & 31))'%(s.u(d-1),r.choice(['<<','>>']),a())
        if w==6: return '((%s)(%s) >> ((%s) & 31))'%(r.choice(['long long','int']),a(),a())
        if w==7: return '(%s %s %s)'%(a(),r.choice(['<','<=','>','>=','==','!=']),a())
        if w==8: return '(%s ? %s : %s)'%(a(),a(),a())
        if w==9: return '(%s(%s) %s (%s))'%(r.choice(['!','~','(short)','(signed char)','(long long)','(_Bool)']),a(),r.choice(['&&','||','&','|','^']),a())
        if w==10: return '((long long)(%s) %s ((%s) %% 1000 | 0x400LL))'%(a(),r.choice('/%'),'(long long)(%s)'%a()) if False else 'dv(%s, %s)'%(a(),a())
        return 'f%s(%s)'%(r.choice('cCsSiIqQ'),a())
    def st(s,d):
        r=s.r; w=r.randrange(10)
        if w<3: return '%s = %s;'%(s.lv(),s.e(2))
        if w<6: # compound; unsigned right operand of 64 bits avoids signed overflow
            op=r.choice(['+','-','*','&','|','^','/','%','<<','>>'])
            if op in '/%': return '%s %s= (unsigned long long)(%s) | 1;'%(s.lv(),op,s.e(1))
            if op=='>>': return '%s >>= %s;'%(s.lv(),r.choice(['3LL','1','6ULL','0']))
            if op=='<<': return '%s <<= %s;'%(r.choice(['vQ','aQ[idx() & 3]','g.Q','vI','*pQ(2)','aI[idx() & 3]']),r.choice(['3LL','31','17ULL','0']))
            if op in '&|^': return '%s = (%s %s= %s);'%(s.lv(),s.lv(),op,s.e(1)) if False else '%s %s= %s;'%(s.lv(),op,s.e(2))
            return '%s %s= (unsigned long long)(%s);'%(s.lv(),op,s.e(1))
        if w==6: return 'vQ += %s;'%r.choice(['vI++','vQ2--','--aQ[idx() & 3]','aI[1]++','g.Q++','vC++','(*pQ(1))--'])
        if d<=0: return 'mix(%s);'%s.e(1)
        if w==7: return 'if (%s) { %s %s } else { %s }'%(s.e(2),s.st(d-1),s.st(d-1),s.st(d-1))
        if w==8: return 'for (unsigned long long n = %d; n%s; n--) { %s if (%s) %s; %s }'%(r.randrange(1,4),r.choice(['',' > 0LL']),s.st(d-1),s.e(1),r.choice(['continue','break']),s.st(d-1))
        cs=sorted(set(r.choice([0,1,2,3,-1,0x100000000,0x100000001,0x7fffffffffffffff]) for _ in range(4)))
        return 'switch (%s(%s) %s) { %s default: %s }'%(r.choice(['(long long)','(unsigned long long)']),s.e(1),r.choice(['','& 3','& 0x100000003LL']),' '.join('case %dLL: %s %s'%(c,s.st(d-1),r.choice(['break;',''])) for c in cs),s.st(d-1))
def prog(seed):
    r=random.Random(seed); g=G(r); o=[]
    o.append('static unsigned h, ix; static void mix(unsigned long long x) { h = h * 31u + (unsigned)x; h = h * 31u + (unsigned)(x >> 32); }')
    o.append('static int idx(void) { h += 5; return (int)(ix++ & 3); }')
    o.append('static long long dv(long long a, long long b) { if (b == 0 || b == -1) b = 7; return a / b ^ a % b; }')
    o.append('static struct { %s } g;'%' '.join('%s %s;'%(T[k][0],k) for k in T))
    o.append('static unsigned long long vQ2 = 9;')
    for k in T:
        o.append('static %s v%s = %s, a%s[4] = {%s};'%(T[k][0],k,lit(r) if k!='b' else 1,k,', '.join(lit(r) for _ in range(4))))
        o.append('static %s *p%s(int i) { h += %du; return &a%s[i]; }'%(T[k][0],k,r.getrandbits(20),k))
        if k!='b': o.append('static %s f%s(%s x) { h += 1u; return x; }'%(T[k][0],k,T[k][0]))
    o.append('static void run(void) { %s }'%'\n '.join(g.st(2) for _ in range(14)))
    o.append('int main(void) { for (int t = 0; t < 3; t++) { run(); %s } mix(vQ2); mix(ix); %s return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255u); }'%(' '.join('mix(v%s); mix(g.%s); for (int j = 0; j < 4; j++) mix(a%s[j]);'%(k,k,k) for k in T),'/*H*/'))
    return '\n'.join(o)+'\n'
a,b,d=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
for n in range(a,b): open('%s/r%04d.c'%(d,n),'w').write(prog(n))
