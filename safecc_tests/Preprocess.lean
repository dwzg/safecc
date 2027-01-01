-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Preprocess

/-!
# Preprocessing

Translation phase 4 (`safecc.Front.preprocess`): the built-in freestanding
headers agree with each target's data model, and the constraint
violations and undefined behaviour of §6.10 that the preprocessor can see
are reported. `scripts/difftest-run.sh` compares the output with clang's
on `tests/Preprocess`.
-/

namespace PreprocessTests

open safecc safecc.Front

/-- The spellings of a preprocessed text, with one file `inc.h`. -/
def pp (t : Target) (src : String) : Option (List String) :=
  let read : String → Id (Option String) := fun p => if p = "inc.h" then some "#define I 7\n" else none
  match Id.run (preprocess t read "main.c" src) with
  | .ok ts => some (ts.toList.map (·.s))
  | .error _ => none

/-- The last `k` spellings. -/
def lastN (k : Nat) (o : Option (List String)) : Option (List String) :=
  o.map fun l => l.drop (l.length - k)

def rv64 := Target.rv64
def rv32 := Target.rv32

-- the headers' limits and types
#guard lastN 1 (pp rv64 "#include <limits.h>\n#include <stdint.h>\n#include <stddef.h>\n\
  #if INT_MAX == 2147483647 && LONG_MAX == 9223372036854775807 && CHAR_MIN == 0 && \
  SIZE_MAX == 18446744073709551615u && INTPTR_MAX == LONG_MAX && UINT32_MAX == 4294967295\n\
  ok\n#endif\n") = some ["ok"]
#guard lastN 1 (pp rv32 "#include <limits.h>\n#include <stdint.h>\n\
  #if LONG_MAX == 2147483647 && SIZE_MAX == 4294967295 && INTMAX_MAX == LLONG_MAX && \
  INT64_MIN == -9223372036854775807 - 1\nok\n#endif\n") = some ["ok"]
#guard lastN 4 (pp rv64 "#include <stdint.h>\nINT64_C(5) UINT64_C(6) UINT32_C(7) INT8_C(8)\n") =
  some ["5L", "6UL", "7U", "8"]
#guard lastN 2 (pp rv32 "#include <stdint.h>\nINT64_C(5) UINTMAX_C(6)\n") = some ["5LL", "6ULL"]
#guard pp rv64 "#include <stdbool.h>\n#include <iso646.h>\nbool true false and not_eq\n" =
  some ["_Bool", "1", "0", "&&", "!="]
#guard pp rv64 "#include <float.h>\nFLT_MAX DBL_MANT_DIG\n" = some ["0x1.fffffep+127F", "53"]
#guard (pp rv64 "#include <stdarg.h>\n#include <stdalign.h>\n#include <stdnoreturn.h>\n").isSome
-- a quoted include, and the predefined macros
#guard pp rv64 "#include \"inc.h\"\nI __riscv_xlen\n" = some ["7", "64"]
#guard pp rv32 "__riscv_xlen __STDC_HOSTED__ __STDC__\n" = some ["32", "0", "1"]
-- what gcc and clang define, for the data model
#guard pp rv64 "__LP64__ _LP64 __SIZEOF_POINTER__ __SIZEOF_LONG__ __BYTE_ORDER__\n" = some ["1", "1", "8", "8", "1234"]
#guard pp rv32 "__LP64__ _LP64 __SIZEOF_POINTER__ __SIZEOF_LONG__\n" = some ["__LP64__", "_LP64", "4", "4"]
#guard pp rv32 "#include <stdio.h>\n" = none
#guard pp rv64 "#include <stdio.h>\n" = none
-- constraint violations (§6.10.3p2–p6, §6.10.3.2p1, §6.10.3.3p1, §6.10.8p2)
#guard pp rv64 "#define A 1\n#define A 2\n" = none
#guard pp rv64 "#define A 1\n#define A  1\nA\n" = some ["1"]
#guard pp rv64 "#define F(x) # y\n" = none
#guard pp rv64 "#define F(x) ## x\n" = none
#guard pp rv64 "#define F(x, x) x\n" = none
#guard pp rv64 "#define A __VA_ARGS__\n" = none
#guard pp rv64 "#define defined 1\n" = none
#guard pp rv64 "#undef __FILE__\n" = none
#guard pp rv64 "#define A+1\n" = none
-- arguments (§6.10.3p4)
#guard pp rv64 "#define F(x) x\nF(1, 2)\n" = none
#guard pp rv64 "#define F(x, ...) x\nF(1)\n" = none
#guard pp rv64 "#define F(x) x\nF(1\n" = none
#guard pp rv64 "#define F() 1\nF() F( )\n" = some ["1", "1"]
-- undefined behaviour (§6.10.3.2p2, §6.10.3.3p3, §6.10.1p4) and #if errors
#guard pp rv64 "#define C(a, b) a ## b\nC(/, /)\n" = none
#guard pp rv64 "#define S(x) #x\nS(\\)\n" = none
#guard pp rv64 "#define D defined\n#if D(X)\n#endif\n" = none
#guard pp rv64 "#if 1 / 0\n#endif\n" = none
#guard pp rv64 "#if 9223372036854775807 + 1\n#endif\n" = none
#guard pp rv64 "#if 1 << 64\n#endif\n" = none
-- a character constant out of the range of its type (§6.4.4.4p9)
#guard pp rv64 "#if u'\\xfffff'\n#endif\n" = none
#guard pp rv64 "#if L'\\xfffffffff'\n#endif\n" = none
#guard pp rv64 "#if u'\\xffff' == 65535 && L'\\xffffffff' == -1\nx\n#endif\n" = some ["x"]
-- parentheses in parentheses: the evaluation of a condition has as many steps as its length asks for
#guard pp rv64 ("#if " ++ String.ofList (List.replicate 25 '(') ++ "1" ++ String.ofList (List.replicate 25 ')') ++
  "\nx\n#endif\n") = some ["x"]
#guard pp rv64 "#if 18446744073709551616\n#endif\n" = none
#guard pp rv64 "#if\n#endif\n" = none
#guard pp rv64 "#if 1 +\n#endif\n" = none
/-- Whether the text is rejected with a message that has the words `w`. -/
def says (w src : String) : Bool :=
  match Id.run (preprocess rv64 (fun p => if p = "a//b.h" then some "" else none) "main.c" src) with
  | .ok _ => false
  | .error e => e.contains w

-- §6.10p5: white space between the tokens of a directive; not in a text line, in a
-- comment, before the `#` or in a skipped group
#guard says "6.10p5" "#define\x0bA 1\n"
#guard says "6.10p5" "#if 1 \x0c\n#endif\n"
#guard says "6.10p5" "#\x0b\n"
#guard says "6.10p5" "#if 0\n#else\x0b\n#endif\n"
#guard pp rv64 "\x0c#define A /* \x0b */ 1\n\x0bA\x0c+\n#if 0\n#else_\x0b\n#if\x0bx\n#endif\x0b\n#endif\n" = some ["1", "+"]
-- §6.10.6p2, §6.10.9p1: the forms after STDC
#guard says "6.10.6p2" "#pragma STDC FP_CONTRACT\n"
#guard says "6.10.6p2" "#pragma STDC FENV_ACCESS on\n"
#guard says "6.10.6p2" "_Pragma(\"STDC X ON\")\n"
#guard pp rv64 "#pragma STDC CX_LIMITED_RANGE DEFAULT\n#pragma stdc\n#pragma\nx\n" = some ["x"]
#guard pp rv64 "#define P(x) _Pragma(#x)\nP(STDC FP_CONTRACT OFF) P(a \"b\\n\") x\n" = some ["x"]
-- §6.4.7p3: the characters of a header name
#guard says "6.4.7p3" "#include \"a//b.h\"\n"
#guard says "6.4.7p3" "#include <a/*b*/c.h>\n"
#guard says "6.4.7p3" "#include <it's's.h>\n"
#guard says "6.4.7p3" "#include \"a\\b.h\"\n"
#guard says "6.4.7p3" "#include <>\n"
-- §6.4p3: a quote without its partner, only where it is skipped
#guard pp rv64 "#if 0\ndon't \" #\n#error can't\n#if it's\n#endif won't\n#else\na\n#endif\n" = some ["a"]
#guard pp rv64 "#if 1\na\n#elif don't\n#else\n\"\n#endif\n" = some ["a"]
#guard says "6.4p3" "don't\n"
#guard says "6.4p3" "#if 0\n#elif don't\n#endif\n"
#guard says "6.4p3" "#define A don't\n"
#guard says "6.4p3" "#pragma don't\n"
#guard says "6.4p3" "#include <stdint.h> '\n"
#guard says "6.4p3" "#define f(x)\nf(\ndon't)\n"
#guard says "6.4p3" "_Pragma(\"don't\")\n"
-- the limits on nesting are above those of §5.2.4.1p1, and a message
#guard pp rv64 (String.join (List.replicate 1000 "#if 1\n") ++ "x\n" ++ String.join (List.replicate 1000 "#endif\n")) =
  some ["x"]
#guard says "5.2.4.1p1" (String.join (List.replicate 4001 "#if 1\n") ++ String.join (List.replicate 4001 "#endif\n"))
#guard match Id.run (preprocess rv64 (fun _ => some "#include \"self.h\"\n") "self.h" "#include \"self.h\"\n") with
  | .ok _ => false
  | .error e => e.contains "5.2.4.1p1"
-- there is no `__COUNTER__`
#guard pp rv64 "__COUNTER__ __INCLUDE_LEVEL__\n" = some ["__COUNTER__", "__INCLUDE_LEVEL__"]
-- unbalanced conditionals and other directives
#guard pp rv64 "#if 1\n" = none
#guard pp rv64 "#endif\n" = none
#guard pp rv64 "#if 1\n#else\n#else\n#endif\n" = none
#guard pp rv64 "#error stop\n" = none
#guard pp rv64 "#pragma STDC FP_CONTRACT ON\n#\nx\n" = some ["x"]
#guard pp rv64 "#unknown\n" = none
-- §6.10.9: the _Pragma operator, also from a macro's replacement (as in
-- the example of §6.10.9p2), and over lines
#guard pp rv64 "a _Pragma(\"STDC FP_CONTRACT OFF\") b\n" = some ["a", "b"]
#guard pp rv64 "#define LISTING(x) PRAGMA(listing on #x)\n#define PRAGMA(x) _Pragma(#x)\nLISTING(../listing.dir) x\n" = some ["x"]
#guard pp rv64 "_Pragma\n(\n\"once\"\n)\ny _Pragma(L\"wide\")\n" = some ["y"]
#guard pp rv64 "_Pragma(once)\n" = none
#guard pp rv64 "_Pragma \"once\"\n" = none
#guard pp rv64 "x _Pragma(\"once\"\n" = none
#guard pp rv64 "#if 0\n#unknown\n#error no\n#endif\n" = some []

-- `<safecc.h>`: `__counted_by` is a keyword of safecc, which says so with
-- `__safecc__`; the header leaves it alone here
#guard pp rv64 "__safecc__\n" = some ["1"]
#guard pp rv32 "#include <safecc.h>\nint *__counted_by(n) p\n" =
  some ["int", "*", "__counted_by", "(", "n", ")", "p"]
#guard pp rv64 "#undef __safecc__\n#include <safecc.h>\nint *__counted_by(n) p\n" =
  some ["int", "*", "p"]

/-! ## Line numbers (§6.10.4) -/

-- the digits are decimal after a 0 too, and nothing but digits
#guard pp rv64 "#line 010\n__LINE__\n" = some ["10"]
#guard pp rv64 "#line 0x10\n" = none
#guard pp rv64 "#line 10u\n" = none
-- not zero, and at most 2147483647
#guard pp rv64 "#line 0\n" = none
#guard pp rv64 "#line 2147483648\n" = none
#guard pp rv64 "#line 2147483647\n__LINE__\n" = some ["2147483647"]
-- the number is that of the line after the directive, which may take several
-- lines itself (gcc agrees, clang counts from the first)
#guard pp rv64 "#line 5\\\n0\n__LINE__\n" = some ["50"]
#guard pp rv64 "#line 50 /* a\nb */ \"x.c\" /*\n*/\n__LINE__ __FILE__\n" = some ["50", "\"x.c\""]
#guard pp rv64 "#line 5 \"a\\\\b\\\"c\"\n__FILE__\n" = some ["\"a\\\\b\\\"c\""]
#guard pp rv64 "#line 5 L\"a\"\n" = none
#guard pp rv64 "#line 5 \"a\" 6\n" = none
-- a line is a physical one, spliced or not (§5.1.1.2p1(2))
#guard pp rv64 "__LINE__ \\\n__LINE__ /*\n*/ __LINE__\n__LINE__\n" = some ["1", "2", "3", "4"]
-- a file is searched for beside the one that has the directive, not beside
-- the name that `#line` gave it
#guard pp rv64 "#line 3 \"sub/other.c\"\n#include \"inc.h\"\nI\n" = some ["7"]

/-! ## More constraint violations and undefined behaviour -/

-- §6.10.3p5: `__VA_ARGS__` occurs only in a variadic macro
#guard pp rv64 "int __VA_ARGS__;\n" = none
#guard pp rv64 "#ifdef __VA_ARGS__\n#endif\n" = none
#guard pp rv64 "#define F(...) __VA_ARGS__\nF(__VA_ARGS__)\n" = none
#guard pp rv64 "#if 0\n__VA_ARGS__\n#endif\n" = some []
#guard pp rv64 "#pragma x __VA_ARGS__\n" = none
#guard pp rv64 "_Pragma(\"__VA_ARGS__\")\n" = none
#guard pp rv64 "#define c(a, b) a ## b\nc(__VA_, ARGS__)\n" = none
#guard pp rv64 "#if 0\n#pragma __VA_ARGS__\n#endif\n" = some []
-- §6.10.2p4, §6.4.7p3: between the delimiters a character that leaves it undefined, whatever is behind them.
-- `F` would make a header name of the line.
#guard pp rv64 "#define F(x) stddef.h\n#include <F(\"a\")>\n" = none
#guard pp rv64 "#define F(x) stddef.h\n#include <F(\"b>c\")>\n" = none
#guard pp rv64 "#define F(x) stddef.h\n#include <F(\"b>/*c\")>\n" = none
#guard pp rv64 "#define a stddef.h>\n#include <a//b>\n" = none
#guard pp rv64 "#define a stddef.h>\n#include <a/*b>*/\n" = none
#guard pp rv64 "#define E\n#include <stdnoreturn.h> E\nnoreturn\n" = some ["_Noreturn"]
-- §6.10.1: nothing follows `#else` and `#endif`, whichever group is taken,
-- unless the whole if-section is skipped
#guard pp rv64 "#if 0\n#else x\n#endif\n" = none
#guard pp rv64 "#if 1\n#else x\n#endif\n" = none
#guard pp rv64 "#if 0\n#endif x\n" = none
#guard pp rv64 "#if 0\n#if 1\n#else x\n#endif x\n#endif\n" = some []
-- §6.10.8p2: also the names that safecc defines under conditions, or not
#guard pp rv64 "#undef __STDC_NO_VLA__\n" = none
#guard pp rv64 "#define __STDC_IEC_559__ 1\n" = none
-- §5.1.1.2p1(4): `##` forms no universal character name
#guard pp rv64 "#define P(a, b) a ## b\nP(\\, u00c1)\n" = none
#guard pp rv64 "#define P(a, b) a ## b\nP(\\u00c1, x)\n" = some ["\\u00c1x"]
-- §6.10.2: only white space follows the header name
#guard pp rv64 "#include <stddef.h> /* c */ // d\n#ifdef NULL\nok\n#endif\n" |>.any (·.contains "ok")
#guard pp rv64 "#include <stddef.h> /* c */ x\n" = none
#guard (pp rv64 "#define H <stdbool.h>\n#include H\ntrue\n") = some ["1"]
-- a space is a part of a name that replacement makes, as for gcc
#guard (pp rv64 "#define H < stdbool.h>\n#include H\ntrue\n") = none
-- §6.10.3p11: a directive in the arguments
#guard pp rv64 "#define F(x) x\nF(1\n#undef G\n)\n" = none
-- a macro's name does not reach over a directive to a `(`
#guard pp rv64 "#define F(x) [x]\nF\n#undef G\n(1)\n" = some ["F", "(", "1", ")"]
#guard pp rv64 "#define F(x) [x]\nF\n\n(1)\n" = some ["[", "1", "]"]
-- §6.6p3: a comma operator only where it is not evaluated
#guard pp rv64 "#if (1, 2)\n#endif\n" = none
#guard pp rv64 "#if 1, 2\n#endif\n" = none
#guard pp rv64 "#if 0 && (1, 2)\n#else\nok\n#endif\n" = some ["ok"]
-- §6.10.1p4 and §6.4.4.4p11: a plain character constant is an `int`
#guard pp rv64 "#if 'a' - 98 < 0 && L'a' - 98 < 0 && u'a' - 98 > 0 && U'a' - 98 > 0\nok\n#endif\n" =
  some ["ok"]

/-! ## Arguments that are not replaced (§6.10.3.1p1) -/

-- an invocation with a wrong number of arguments, or a wrong paste, in an
-- argument that is stringized, pasted or not used is no error
#guard pp rv64 "#define T(x, y) x y\n#define S(x) #x\nS(T(1))\n" = some ["\"T(1)\""]
#guard pp rv64 "#define T(x, y) x ## y\n#define U(x) none\nU(T(1)) U(T(+, z))\n" = some ["none", "none"]
#guard pp rv64 "#define T(x, y) x y\n#define S(x) #x x\nS(T(1))\n" = none

/-! ## What is being replaced (§6.10.3.4p2) -/

-- the replacement of `N` in the argument is over when `g(2)` is replaced
#guard pp rv64 "#define P(x, y) x y\n#define Q(x) P(x)\n#define N g, (2)\n#define g(a) N a\nQ(N)\n" =
  some ["g", ",", "(", "2", ")", "2"]
-- the example of §6.10.3.4p4: of the two results it allows, that of gcc and clang
#guard pp rv64 "#define f(a) a*g\n#define g(a) f(a)\nf(2)(9)\n" = some ["2", "*", "9", "*", "g"]

/-- The text that `safecc -E` prints. -/
def printed (src : String) : Option String :=
  match Id.run (preprocess rv64 (fun _ => (none : Option String)) "main.c" src) with
  | .ok ts => some (render ts)
  | .error _ => none

-- three periods next to each other are not printed as one token
#guard printed "#define E\n.E.E. ...\n" = some ". . . ...\n"

end PreprocessTests
