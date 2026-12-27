# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs whose meaning depends on the data model, for
scripts/difftest-gcc-riscv.sh.

Usage: gen_model.py FROM TO DIR ilp32|lp64   (one program per seed, DIR/rNNNNNN.c)

Expressions of all integer types with the usual arithmetic conversions, shifts and
conversions (C17 6.3.1, 6.5), float, double and long double and their conversions from and to
integers, objects of structures with bit-fields and arrays, their sizes and offsets, functions
with up to ten parameters, structures by value, and calls with variable arguments. The
generator follows the types for the data model, so that no signed operator overflows, no
shift is too long, and no value is converted to an integer type that does not have it. main
returns a checksum.
"""
import random,sys,os
I={'_Bool':(1,0,0),'char':(8,0,1),'signed char':(8,1,1),'unsigned char':(8,0,1),'short':(16,1,2),'unsigned short':(16,0,2),
 'int':(32,1,3),'unsigned':(32,0,3),'long':(32,1,4),'unsigned long':(32,0,4),'long long':(64,1,5),'unsigned long long':(64,0,5)}
F=['float','double','long double']
def model(m):
    """The widths of the data model."""
    w=32 if m=='ilp32' else 64
    I['long']=(w,1,4); I['unsigned long']=(w,0,4)
def prom(t): return t if I[t][2]>=3 else 'int'
def common(a,b):
    a,b=prom(a),prom(b)
    if a==b: return a
    (wa,sa,ra),(wb,sb,rb)=I[a],I[b]
    if sa==sb: return a if ra>=rb else b
    u,s=(a,b) if not sa else (b,a)
    if I[u][2]>=I[s][2]: return u
    if I[s][0]>I[u][0]: return s
    return 'unsigned long' if s=='long' else 'unsigned long long'
class G:
    def __init__(s,seed): s.r=random.Random(seed); s.vars=[]; s.fv=[]; s.funs=[]; s.d=0
    def ty(s): return s.r.choice(list(I)) if s.r.random()<.55 else s.r.choice(['long','unsigned long','long long','unsigned long long','int','unsigned'])
    def const(s):
        r=s.r; k=r.randrange(6)
        v=[r.randrange(10),r.randrange(256),r.getrandbits(31),r.getrandbits(32),r.getrandbits(63),(1<<r.randrange(63))-r.randrange(2)][k]
        suf=r.choice(['','u','l','ul','ll','ull']); c={'':['int','long','long long'],'u':['unsigned','unsigned long','unsigned long long'],'l':['long','long long'],'ul':['unsigned long','unsigned long long'],'ll':['long long'],'ull':['unsigned long long']}[suf]
        hx=r.random()<.5
        if hx: c={'':['int','unsigned','long','unsigned long','long long','unsigned long long'],'l':['long','unsigned long','long long','unsigned long long'],'ll':['long long','unsigned long long']}.get(suf,c)
        for t in c:
            w,sg,_=I[t]
            if v<(1<<(w-1 if sg else w)): return ((hex(v) if hx else str(v))+suf,t)
        return ('1','int')
    def e(s,d):
        r=s.r
        if d<=0 or r.random()<.12:
            if s.vars and r.random()<.75: return r.choice(s.vars)
            return s.const()
        k=r.randrange(15)
        a,ta=s.e(d-1)
        if k==0: t=s.ty(); return ('(%s)(%s)'%(t,a),t)
        if k==1: return ('(~(%s))'%a,prom(ta))
        if k==2: return ('(!(%s))'%a,'int')
        b,tb=s.e(d-1); t=common(ta,tb)
        if k==3: return ('((%s) %s (%s))'%(a,r.choice(['<','<=','>','>=','==','!=']),b),'int')
        if k==4: return ('((%s) %s (%s))'%(a,r.choice('&|^'),b),t)
        if k==5: return ('((%s) %s (%s))'%(a,r.choice(['&&','||']),b),'int')
        if k==6:
            c,_=s.e(d-2); return ('((%s) ? (%s) : (%s))'%(c,a,b),t)
        if k in (7,8,9):
            op=r.choice('+-*')
            if not I[t][1]: return ('((%s) %s (%s))'%(a,op,b),t)
            t2=common(common(ta,'int'),common(tb,'int'))
            m=r.choice(['0x7f','0x3ff','0x3fff'])
            return ('(((%s) & %s) %s ((%s) & %s))'%(a,m,op,b,m),t2)
        if k==10:
            t2=common(ta,common(tb,'int'))
            x='(%s)'%a
            return ('(%s %s (((%s) & 0x7f) | 1))'%(x,r.choice('/%'),b),t2)
        if k==11:
            p=prom(ta); w=I[p][0]
            return ('((%s) >> ((%s) & %d))'%(a,b,w-1),p)
        if k==12:
            p=prom(ta); w=I[p][0]
            if not I[p][1]: return ('((%s) << ((%s) & %d))'%(a,b,w-1),p)
            return ('((((%s) & 0xff)) << ((%s) & 15))'%(a,b),p)
        if k==13 and s.fv:
            x,_=s.f(d-1); t=r.choice(['int','unsigned','long','unsigned long','long long','unsigned long long'])
            return ('TO_%s(%s)'%(t.replace(' ','_'),x),t)
        if k==14 and s.funs and s.d<2:
            n,rt,ps=r.choice(s.funs); s.d+=1; z=[s.e(1)[0] if p in I else s.f(1)[0] for p in ps]; s.d-=1
            return ('%s(%s)'%(n,', '.join(z)),rt) if rt in I else ('(%s(%s) < %s)'%(n,', '.join(z),s.f(0)[0]),'int')
        return ('(-(unsigned long long)(%s))'%a,'unsigned long long')
    def f(s,d):
        r=s.r
        if d<=0 or r.random()<.15:
            if s.fv and r.random()<.8: return r.choice(s.fv)
            return r.choice([('1.5','double'),('0.1f','float'),('1e10','double'),('-3.0L','long double'),('0x1.fffffep0f','float'),('1e-3L','long double'),('4294967296.0','double')])
        rk=lambda a,b: F[max(F.index(a),F.index(b))]
        k=r.randrange(8)
        if k==0: a,_=s.e(d-1); t=r.choice(F); return ('(%s)(%s)'%(t,a),t)
        a,ta=s.f(d-1)
        if k==1: t=r.choice(F); return ('(%s)(%s)'%(t,a),t)
        if k==2: return ('(-(%s))'%a,ta)
        if k==3: b,tb=s.e(d-1); return ('((%s) %s (%s))'%(a,r.choice('+-*'),b),ta)
        b,tb=s.f(d-1)
        if k==4:
            c,_=s.e(d-1); return ('((%s) ? (%s) : (%s))'%(c,a,b),rk(ta,tb))
        if k==5: return ('((%s) / ((%s) * (%s) + 1))'%(a,b,b),rk(ta,tb))
        return ('((%s) %s (%s))'%(a,r.choice('+-*'),b),rk(ta,tb))
    def prog(s):
        r=s.r; o=['typedef unsigned long long ull;','static unsigned h = 2166136261u;',
         'static void mix(ull v) { int i; for (i = 0; i < 8; i++) { h ^= (unsigned)(v & 255); h *= 16777619u; v >>= 8; } }',
         'static void mixf(long double x) { if (x != x) mix(1); else if (x > 1e18L || x < -1e18L) mix(x > 0 ? 2 : 3); else { mix((ull)(long long)x); mix((ull)(long long)((x - (long double)(long long)x) * 1e15L)); } }']
        W=I['long'][0]==64
        for t,lo,hi in (('int','-2147483000.0L','2147483000.0L'),('unsigned','0.0L','4294967000.0L'),('long',)+(('-9e18L','9e18L') if W else ('-2147483000.0L','2147483000.0L')),('unsigned long','0.0L','1.8e19L' if W else '4294967000.0L'),('long long','-9e18L','9e18L'),('unsigned long long','0.0L','1.8e19L')):
            o.append('#define TO_%s(x) ((x) > %s && (x) < %s ? (%s)(x) : (%s)7)'%(t.replace(' ','_'),lo,hi,t,t))
        # structures
        S=[]
        for i in range(r.randrange(1,4)):
            fs=[]
            for j in range(r.randrange(2,7)):
                k=r.random()
                if k<.25: t=r.choice(['int','unsigned','_Bool','unsigned','int']); w=1 if t=='_Bool' else r.randrange(1,33); fs.append(('b%d'%j,t,':%d'%w,None if w<32 else t))
                elif k<.35: t=s.ty(); fs.append(('m%d'%j,t,'[%d]'%r.randrange(1,4),t))
                elif k<.45 and S: n=r.choice(S)[0]; fs.append(('n%d'%j,'struct '+n,'',None))
                elif k<.6: fs.append(('f%d'%j,r.choice(F),'','F'))
                else: t=s.ty(); fs.append(('m%d'%j,t,'',t))
            n='S%d'%i
            o.append('struct %s { %s };'%(n,' '.join('%s %s%s;'%(t,x,x2) for x,t,x2,_ in fs))); S.append((n,fs))
        # globals
        for i in range(r.randrange(2,6)):
            t=s.ty(); c=s.const()[0]; o.append('static %s g%d = (%s)%s;'%(t,i,t,c)); s.vars.append(('g%d'%i,t))
        for i in range(2):
            t=r.choice(F); o.append('static %s q%d = %s;'%(t,i,r.choice(['1.25f','-7.5','1e9','0.3L','123456789.0']))); s.fv.append(('q%d'%i,t))
        base=list(s.vars); bf=list(s.fv)
        # functions, with parameters in registers and on the stack, structures by value
        for i in range(r.randrange(1,4)):
            ps=[s.ty() if r.random()<.7 else r.choice(F) for _ in range(r.randrange(1,11))]; rt=s.ty() if r.random()<.75 else r.choice(F)
            s.vars=base+[('p%d'%j,p) for j,p in enumerate(ps) if p in I]; s.fv=bf+[('p%d'%j,p) for j,p in enumerate(ps) if p in F]
            x=s.e(3)[0] if rt in I else s.f(2)[0]
            o.append('static %s f%d(%s) { return (%s)(%s); }'%(rt,i,', '.join('%s p%d'%(p,j) for j,p in enumerate(ps)),rt,x) if rt in I else 'static %s f%d(%s) { return %s; }'%(rt,i,', '.join('%s p%d'%(p,j) for j,p in enumerate(ps)),x))
            s.vars=base; s.fv=bf; s.funs.append(('f%d'%i,rt,ps))
        n,fs=r.choice(S)
        o.append('static struct %s sf(int a, struct %s x, long long b) { %s return x; }'%(n,n,' '.join('x.%s = %s;'%(f,'(%s)(a + b)'%t) for f,t,x2,k in fs if not x2 and k in I)))
        o.append('#include <stdarg.h>\nstatic ull va(const char *f, ...) { va_list ap; ull r = 0; va_start(ap, f); for (; *f; f++) { switch (*f) { case \'i\': r = r * 31 + (ull)va_arg(ap, int); break; case \'l\': r = r * 31 + (ull)va_arg(ap, long); break; case \'L\': r = r * 31 + (ull)va_arg(ap, long long); break; case \'d\': { double d = va_arg(ap, double); r = r * 31 + (ull)TO_long_long(d); break; } case \'D\': { long double d = va_arg(ap, long double); r = r * 31 + (ull)TO_long_long(d); break; } } } va_end(ap); return r; }')
        o.append('int main(void) {')
        L=[]
        for i in range(r.randrange(3,8)):
            t=s.ty(); L.append('  %s v%d = (%s)(%s);'%(t,i,t,s.e(2)[0])); s.vars.append(('v%d'%i,t))
        for i in range(2):
            t=r.choice(F); L.append('  %s w%d = %s;'%(t,i,s.f(1)[0])); s.fv.append(('w%d'%i,t))
        for n2,fs2 in S:
            L.append('  static struct %s z%s;'%(n2,n2)); L.append('  mix(sizeof(struct %s));'%n2)
            for f,t,x2,k in fs2:
                if not x2.startswith(':'): L.append('  mix((ull)((char *)&z%s.%s - (char *)&z%s));'%(n2,f,n2))
        k=0
        for i in range(r.randrange(8,22)):
            c=r.randrange(12); lv=[v for v in s.vars]
            if c<3: L.append('  mix((ull)(%s));'%s.e(4)[0])
            elif c==3: L.append('  mixf(%s);'%s.f(3)[0])
            elif c==4: v,t=r.choice(lv); L.append('  %s = (%s)(%s);'%(v,t,s.e(3)[0]))
            elif c==5:
                v,t=r.choice(lv); e,te=s.e(2); ct=common(t,te); op=r.choice(['+','-','*','&','|','^'])
                if op in '+-*' and (I[ct][1]): op=r.choice('&|^')
                L.append('  %s %s= %s;'%(v,op,e)); L.append('  mix((ull)%s);'%v)
            elif c==6:
                v,t=r.choice(lv); e,te=s.e(2); p=prom(t); w=I[p][0]
                if r.random()<.5 or I[p][1]: L.append('  %s >>= (%s) & %d;'%(v,e,w-1))
                else: L.append('  %s <<= (%s) & %d;'%(v,e,w-1))
                L.append('  mix((ull)%s);'%v)
            elif c==7: v,t=r.choice(s.fv); L.append('  %s %s= %s; mixf(%s);'%(v,r.choice('+-*'),s.f(2)[0] if r.random()<.5 else s.e(2)[0],v))
            elif c==8:
                n2,fs2=r.choice(S); f,t,x2,kk=r.choice(fs2); a='z%s.%s'%(n2,f)+('[0]' if x2.startswith('[') else '')
                if t.startswith('struct'): L.append('  { struct %s y = z%s; z%s = y; }'%(n2,n2,n2))
                elif t in F: L.append('  %s = %s; mixf(%s);'%(a,s.f(2)[0],a))
                else: L.append('  %s = (%s)(%s); mix((ull)%s); mix((ull)(%s < %s));'%(a,t,s.e(2)[0],a,a,s.e(1)[0]))
            elif c==9:
                fm='';A=[]
                for _ in range(r.randrange(1,8)):
                    q=r.choice('ilLdD'); fm+=q; A.append({'i':'(int)(%s)','l':'(long)(%s)','L':'(long long)(%s)','d':'(double)(%s)','D':'(long double)(%s)'}[q]%(s.e(1)[0] if q in 'ilL' else s.f(1)[0]))
                L.append('  mix(va("%s", %s));'%(fm,', '.join(A)))
            elif c==10:
                e,t=s.e(2); cs=sorted({r.randrange(-3,6) if I[prom(t)][1] else r.randrange(0,6) for _ in range(3)})
                L.append('  switch ((%s) & 7) { %s default: mix(99); }'%(e,' '.join('case %d: mix(%d); %s'%(x,x+50,r.choice(['break;',''])) for x in cs if x>=0)))
            else:
                L.append('  z%s = sf((int)(%s & 0xffff), z%s, (long long)(%s & 0xffff));'%(n,s.e(1)[0],n,s.e(1)[0]))
                for f,t,x2,kk in fs:
                    if t in I: L.append('  mix((ull)z%s.%s);'%(n,f+('[0]' if x2.startswith('[') else '')))
        for v,t in s.vars: L.append('  mix((ull)%s);'%v)
        for v,t in s.fv: L.append('  mixf(%s);'%v)
        L.append('  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255);\n}')
        return '\n'.join(o+L)+'\n'
if __name__=='__main__':
    a,b,d=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; model(sys.argv[4]); os.makedirs(d,exist_ok=True)
    for i in range(a,b): open('%s/r%06d.c'%(d,i),'w').write(G(i).prog())
