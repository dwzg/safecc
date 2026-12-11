/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Macro replacement (C17 6.10.3): stringizing, pasting, rescanning. */
#define str(x) #x
#define xstr(x) str(x)
#define cat(a, b) a ## b
#define xcat(a, b) cat(a, b)
str( a  +  b ) str("a\n" 'b' "\\") str(  ) str(a
b) str(@) str(L"x" u8"y")
cat(x, y) cat(+, =) cat(-, >) cat(<, <=) cat(1, e) cat(., 5) cat(%:, %:) cat(L, 'a') cat(u8, "s")
xcat(xcat(1, 2), 3) xstr(__STDC_VERSION__) xstr(cat(a,b))
#define foo foo bar
foo
#define self(x) self(x) x
self(self(1))
#define obj fn
#define fn(x) [x]
obj(1) obj (2) obj
(3) obj
#define lparen (
fn lparen 4) fn(fn(5))
#define AA BB
#define BB AA
AA BB
#define V(...) [__VA_ARGS__] #__VA_ARGS__
V() V(a) V(a,b,  c) V((a,b),c) V( , )
#define W(x, ...) x: __VA_ARGS__
W(1, 2) W(1, ) W(1,2,3)
#define nested(x) (x)
nested((a, b)) nested(((c))) nested([d e])
#define EMPTY
#define DEFER(x) x EMPTY
DEFER(fn)(6)
#define comma ,
fn(comma) str(comma)
