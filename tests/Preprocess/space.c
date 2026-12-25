/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* White space around what is replaced by nothing stays (C17 6.10.3.2p2: `#`
   shows it). Only cases on which gcc and clang agree. */
#define E
#define E0()
#define s(x) #x
#define xs(x) s(x)
#define id(x) x
xs(a E b) xs(a E0()b) xs(a E0() b) xs((a) E(b)) xs((a)E(b)) xs(- E-) xs(-E -) xs(-E-)
xs(a id( b)c) xs(a id(b )c) xs(aa id()c) xs((a)id( )(c)) xs((a) id()(c))
#define f(x) [x]
#define g(x) [ x ]
#define h(x) [ x]
#define k(x) [x ]
xs(f()) xs(g()) xs(h()) xs(k()) xs(f( a )) xs(g(a)) xs(h(a)) xs(k(a))
#define p(x,y) [ x##y]
#define q(x,y) [x ## y ]
#define r(x,y,z) [ x##y z]
xs(p(,)) xs(p(,a)) xs(p(a,)) xs(q(,b)) xs(q(,)) xs(p( c , d )) xs(r(,,)) xs(r(,,c)) xs(r(a,,c))
#define t(x) a x
#define u(x) a E
#define v(x) x E x
#define w(x,y) [x y]
xs(t()b) xs(t(c)b) xs(t(c )b) xs(u()b) xs(+v()+) xs(w(,)) xs(w(a,)) xs(w(,b)) xs(w(E,b)) xs(w(a,E))
#define plus +
xs(+plus) xs(+id(+)) xs(id(+)+) xs(id(a)id(b)) xs(id(a) id(b)) xs(-id(-id(-)))
s(a
b) s( a /* c */ b ) xs(a
b) s('"') s("\\") s('\'') s("a\n") s(@\n) s("\"") s('\\')
/* also where the argument begins right after the end of a replacement */
#define lead f(
#define w1 lead a)
#define two(x,y) <x|y>
#define lead2 two(a,
#define w2 lead2 b )
xs(w1) xs(w2)
