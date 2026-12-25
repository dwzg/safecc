/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Example 4 of C17 6.10.3.5, and more of 6.10.3.1 to 6.10.3.4: which arguments
   are replaced, nested and self-referential macros, and invocations whose
   arguments come from the text after the replacement. */
#define str(s) # s
#define xstr(s) str(s)
#define debug(s, t) printf("x" # s "= %d, x" # t "= %s", \
 x ## s, x ## t)
#define INCFILE(n) vers ## n
#define glue(a, b) a ## b
#define xglue(a, b) glue(a, b)
#define HIGHLOW "hello"
#define LOW LOW ", world"
debug(1, 2);
fputs(str(strncmp("abc\0d", "abc", '\4') // this goes away
== 0) str(: @\n), s);
xstr(INCFILE(2).h)
glue(HIGH, LOW);
xglue(HIGH, LOW)

/* an argument that is not used, or next to # or ## only, is not replaced, so
   the wrong invocations in it are none */
#define two(x, y) x y
#define unused(x) none
#define both(x) # x x ## 1
unused(two(1)) str(two(1)) unused(glue(+, x)) unused(xstr) both(two)

/* the name at the end of a replacement, and the text after it */
#define NIL(xxx) xxx
#define G_0(arg) NIL(G_1)(arg)
#define G_1(arg) NIL(arg)
G_0(42)
#define end(x) x end
end(1)(2)(3)
#define open(x) other(x
#define other(x) <x>
open(1)) open(NIL(2)))
#define f1() f2
#define f2() f3
#define f3() f1
f1()()() f1()()()() f1
()
#define m1 m2(
#define m2(x) x m1
m1 1) 2) 3)
NIL(NIL)(1) NIL(NIL(NIL))(1) NIL(NIL)(NIL)(1) NIL

/* a name once left alone stays so */
#define foo(x) bar x
foo(foo)(2) NIL(foo(foo) (2))
#define P1 P2 P1
#define P2 P1 P2
P1|P2 NIL(P1|P2) NIL(NIL(P1))
#define z z[0]
NIL(z) NIL(NIL(z)) str(z) xstr(z)

/* ## makes names of macros, but not of the macro itself */
#define AB(x) <x>
#define CD glue(C, D)
glue(A, B)(3) CD
#define obj_one 1
glue(obj_, one) glue(obj, _one) glue(,obj_one) glue(obj_one,) xglue(obj_one, 2)
#define hash_hash # ## #
#define join(c, d) xstr(c hash_hash d)
two(1 ## 2, #) hash_hash join(x, y) str(%:) str(##)
#define dg(x, y) %: x %:%: y
#define dg2(x, y) x %:%: y
dg2(1, 2)

/* variable arguments */
#define va(a, ...) [a|__VA_ARGS__] # __VA_ARGS__
#define vp(...) x ## __VA_ARGS__ ## y
va(1,) va(1,2, 3) va((1,2),3) va(,) va(1, (2,3) , 4 ) vp() vp(a) vp(a,b)
#define only(...) # __VA_ARGS__
only() only( ) only(a , b,c) only(,)

/* a replacement is over once the argument it is in is replaced completely, so
   the names in it are replaced again when the result is rescanned: macros that
   recur by delaying a name */
#define pair(x, y) x y
#define again(x) pair(x)
#define N g, (2)
#define g(a) N a
again(N)
#define EMPTY()
#define DEFER(id) id EMPTY()
#define OBSTRUCT(...) __VA_ARGS__ DEFER(EMPTY)()
#define EVAL(...) EVAL1(EVAL1(__VA_ARGS__))
#define EVAL1(...) EVAL2(EVAL2(EVAL2(__VA_ARGS__)))
#define EVAL2(...) __VA_ARGS__
#define TIMES_0(f)
#define TIMES_1(f) f(1) OBSTRUCT(TIMES)()(0, f)
#define TIMES_2(f) f(2) OBSTRUCT(TIMES)()(1, f)
#define TIMES_3(f) f(3) OBSTRUCT(TIMES)()(2, f)
#define TIMES() STEP
#define STEP(n, f) TIMES_ ## n(f)
#define show(x) <x>
EVAL(STEP(3, show)) STEP(3, show)

/* invocations that reach over the ends of several replacements */
#define into f_(into
#define f_(x) {x}
into 1) into 2)
#define A1 B1(
#define B1(x) x A1
A1 1)2)3)
#define LP (
#define RP )
#define sq(x) [x]
sq LP 1 RP NIL(sq LP 1 RP)
#define comma ,
#define alt(x,y) <x|y>
#define app(f,...) f(__VA_ARGS__)
app(alt,1 comma 2) app(app,alt,a,b) NIL(app)(alt,a,b)
