# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Random C programs about types and layout, for scripts/difftest-gcc-riscv.sh.

Usage: gen_layout.py FROM TO DIR ilp32|lp64   (one program per seed, DIR/bNNNNNN.c)

The type of each expression, as `_Generic` sees it (C17 6.5.1.1), and its size; structures and
unions with bit-fields, arrays, anonymous and nested members: size, alignment, offsets, and all
bytes of objects with static storage duration, initialized and assigned (6.7.2.1, 6.7.9); indices of
all integer types, differences and comparisons of pointers (6.5.6, 6.5.8). The expressions are
those of gen_model.py. main returns a checksum.

Left out, since the choice is that of the implementation, and gcc makes another one: the type
of an enumerated type (6.7.2.2p4) and of a constant `U'a'` (`char32_t`).
"""
import random,sys,os
sys.dont_write_bytecode=True
from gen_model import G,I,F,prom,model
class B(G):
    def prog(s):
        r=s.r; s.d=9
        o=['typedef unsigned long long ull;','static unsigned h = 2166136261u;',
         'static void mix(ull v) { int i; for (i = 0; i < 8; i++) { h ^= (unsigned)(v & 255); h *= 16777619u; v >>= 8; } }',
         '#define TY(e) _Generic((e), _Bool: 1, char: 2, signed char: 3, unsigned char: 4, short: 5, unsigned short: 6, int: 7, unsigned: 8, long: 9, unsigned long: 10, long long: 11, unsigned long long: 12, float: 13, double: 14, long double: 15, char *: 16, int *: 17, default: 99)',
         'static void bytes(const void *p, unsigned n) { const unsigned char *q = p; while (n--) mix(*q++); }']
        for t in I: o.append('#define TO_%s(x) ((x) > 0 && (x) < 1 ? (%s)(x) : (%s)7)'%(t.replace(' ','_'),t,t))
        en=[]; v=0
        for i in range(r.randrange(2,6)):
            if r.random()<.5: v=r.choice([0,-1,5,2147483647-9,-2147483647-1,300,'\'a\''])
            en.append('E%d = %s'%(i,v) if v!='x' else 'E%d'%i)
        o.append('enum en { %s, E9 };'%', '.join(en)); 
        s.vars=[]
        for i in range(r.randrange(3,7)):
            t=s.ty(); o.append('static %s g%d = (%s)%s;'%(t,i,t,s.const()[0])); s.vars.append(('g%d'%i,t))
        for i in range(2): t=r.choice(F); o.append('static %s q%d = %s;'%(t,i,r.choice(['1.25f','-7.5','0.3L']))); s.fv.append(('q%d'%i,t))
        # structures of bit-fields and members; their bytes
        S=[]
        for i in range(r.randrange(2,5)):
            fs=[]
            for j in range(r.randrange(2,9)):
                k=r.random()
                if k<.55:
                    t=r.choice(['int','unsigned','unsigned','signed','_Bool']); w=1 if t=='_Bool' else r.randrange(1,33)
                    fs.append(('b%d'%j,t,w))
                    if r.random()<.12: fs.append(('', 'unsigned',0))
                    elif r.random()<.1: fs.append(('', 'int',r.randrange(1,20)))
                elif k<.7: fs.append(('m%d'%j,s.ty()+' ',-r.randrange(1,4)))
                elif k<.8 and S: fs.append(('n%d'%j,'%s'%('struct '+S[-1][0] if S[-1][2]=='struct' else 'union '+S[-1][0]),None))
                elif k<.88: fs.append(('f%d'%j,r.choice(F),None))
                else: fs.append(('m%d'%j,s.ty(),None))
            if not any(f[0] for f in fs): fs.append(('mm','char',None))
            n='S%d'%i; kw='union' if r.random()<.2 else 'struct'
            if r.random()<.2 and kw=='struct': fs.append(('an','ANON',s.ty()))
            def dcl(f):
                x,t,w=f
                if t=='ANON': return 'union { %s an; char an2[3]; };'%w
                if w is None: return '%s %s;'%(t,x)
                if w<0: return '%s %s[%d];'%(t,x,-w)
                return '%s %s:%d;'%(t,x,w)
            o.append('%s %s { %s };'%(kw,n,' '.join(map(dcl,fs))))
            o.append('static %s %s z%d;'%(kw,n,i))
            # one with an initializer
            ini=[]
            for x,t,w in fs:
                if not x or t=='ANON' or t.startswith(('struct','union')): continue
                if r.random()<.6:
                    c=s.const()[0]
                    if t in F: ini.append('.%s = %s'%(x,r.choice(['1.5','-0.25f','3','1e3L'])))
                    elif w is not None and w<0: ini.append('.%s = { [%d] = (%s)%s }'%(x,r.randrange(-w),t.strip(),c))
                    elif w: ini.append('.%s = %d'%(x,r.randrange(1<<min(w-(t in('int','signed') and w>1),30))) if t!='_Bool' else '.%s = 1'%x)
                    else: ini.append('.%s = (%s)%s'%(x,t,c))
                if kw=='union' and ini: break
            o.append('static %s %s y%d = { %s };'%(kw,n,i,', '.join(ini) or '0'))
            S.append((n,fs,kw))
        arr=s.ty(); ln=r.randrange(4,12)
        o.append('static %s ar[%d] = { %s };'%(arr,ln,', '.join('(%s)%s'%(arr,s.const()[0]) for _ in range(r.randrange(1,ln+1)))))
        o.append('static %s *const pp[3] = { ar + 1, &ar[3], (ar + 2) - 1 };'%arr)
        o.append('static struct { char c; long long x; char d; long double q; char e; double f; short g; ull *p; } la;')
        L=['int main(void) {']
        for i,(n,fs,kw) in enumerate(S):
            L.append('  mix(sizeof z%d); mix(_Alignof(%s %s)); bytes(&y%d, sizeof y%d);'%(i,kw,n,i,i))
            for x,t,w in fs:
                if not x: continue
                if t=='ANON': L.append('  z%d.an = (%s)%s; mix((ull)z%d.an2[1]); mix((ull)((char *)z%d.an2 - (char *)&z%d));'%(i,w,s.const()[0],i,i,i)); continue
                if w is not None and w>0:
                    e=s.e(2)[0]
                    if t=='_Bool': e='(%s) != 0'%e
                    L.append('  z%d.%s = %s; mix((ull)z%d.%s); bytes(&z%d, sizeof z%d); mix(TY(z%d.%s + 0)); mix(TY(+z%d.%s)); mix((ull)(z%d.%s %s %s));'%(i,x,e,i,x,i,i,i,x,i,x,i,x,r.choice(['<','>','==','^','&']),s.e(1)[0]))
                    # below 31 bits the sum fits the int that the member is promoted to (6.3.1.1p2)
                    if t=='unsigned' and w!=31: L.append('  z%d.%s += %d; mix(z%d.%s); z%d.%s ^= %s; mix(z%d.%s); mix((ull)z%d.%s++); mix((ull)(z%d.%s >> 1));'%(i,x,r.randrange(1000),i,x,i,x,s.const()[0],i,x,i,x,i,x))
                elif t in F: L.append('  z%d.%s = 0.5f; mix((ull)((char *)&z%d.%s - (char *)&z%d));'%(i,x,i,x,i))
                elif not t.startswith(('struct','union')):
                    a='z%d.%s'%(i,x)+('[0]' if w else ''); L.append('  %s = (%s)(%s); mix((ull)%s); mix((ull)((char *)&%s - (char *)&z%d)); mix(TY(%s)); mix(TY(%s + 0));'%(a,t.strip(),s.e(2)[0],a,a,i,a,a))
        for i in range(r.randrange(10,24)):
            c=r.randrange(9)
            if c<4: e=s.e(3)[0]; L.append('  mix(TY(%s)); mix(sizeof(%s)); mix((ull)(%s));'%(e,e,e))
            elif c==4: L.append('  mix(TY(%s));'%s.f(3)[0])
            elif c==5: L.append('  mix(TY(sizeof(int))); mix(TY(&ar[2] - ar)); mix(TY(E%d)); mix((ull)E0); mix((ull)(E9 - 1)); mix(TY(L\'a\')); mix(TY(u\'a\')); mix(TY(\'a\')); mix(_Alignof(long long)); mix(_Alignof(long double)); mix(sizeof(la)); mix((ull)((char *)&la.q - (char *)&la)); mix((ull)((char *)&la.p - (char *)&la));'%0)
            elif c==6:
                j=r.randrange(ln); k=r.choice(['%dLL','%dULL','(short)%d','(unsigned char)%d','%dUL','(long)%d'])%j
                L.append('  mix((ull)ar[%s]); mix((ull)*(ar + %s)); mix((ull)%s[ar]); mix((ull)(&ar[%s] - pp[%d])); mix((ull)((char *)&ar[%s] - (char *)ar)); mix(&ar[%s] < pp[1]);'%(k,k,k,k,r.randrange(3),k,k))
            elif c==7:
                t=s.ty(); L.append('  { union { %s a; unsigned char c[8]; } w = { 0 }; w.a = (%s)(%s); bytes(w.c, sizeof(%s)); }'%(t,t,s.e(2)[0],t))
            else: L.append('  { const char *p = (const char *)&(long long){%s}; mix((ull)p[%d]); mix((ull)(unsigned long)((unsigned long)p %% 8)); }'%(s.e(2)[0],r.randrange(8)))
        L.append('  return (int)((h ^ h >> 8 ^ h >> 16 ^ h >> 24) & 255);\n}')
        return '\n'.join(o+L)+'\n'
if __name__=='__main__':
    a,b,d=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; model(sys.argv[4]); os.makedirs(d,exist_ok=True)
    for i in range(a,b): open('%s/b%06d.c'%(d,i),'w').write(B(i).prog())
