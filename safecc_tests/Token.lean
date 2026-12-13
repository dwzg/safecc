-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Token
import safecc.Front.Preprocess

/-!
# Tokens

Translation phases 5 to 7 (`safecc.Front.tokens`): keywords (C17 §6.4.1),
the types of integer constants (§6.4.4.1p5), the values of character
constants (§6.4.4.4) and string literals (§6.4.5) with their
concatenation, digraphs (§6.4.6p3), and the errors of §6.4p2, §6.4.3p2,
§6.4.4p2 and §6.4.4.4p9.
-/

namespace TokenTests

open safecc safecc.Front safecc.C

/-- The tokens of a source text, for a target. -/
def toksOn (t : Target) (src : String) : Option (List Token) :=
  match Id.run (preprocess t (fun _ => (none : Option String)) "main.c" (src ++ "\n")) with
  | .ok ts =>
    match tokens t.dataModel ts.toList with
    | .ok r => some (r.toList.map (·.tok))
    | .error _ => none
  | .error _ => none

def toks := toksOn Target.rv64
def toks32 := toksOn Target.rv32

-- keywords and identifiers (§6.4.1, §6.4.2)
#guard toks "int x; _Bool while_ while" =
  some [.kw "int", .ident "x", .punct ";", .kw "_Bool", .ident "while_", .kw "while"]
#guard keywords.length = 44

-- the type of an integer constant (§6.4.4.1p5)
#guard toks "1 2147483647 2147483648 9223372036854775807" =
  some [.int 1 .int, .int 2147483647 .int, .int 2147483648 .long, .int 9223372036854775807 .long]
#guard toks "0x7fffffff 0x80000000 0xffffffff 0x100000000 0x8000000000000000 0777" =
  some [.int 0x7fffffff .int, .int 0x80000000 .uint, .int 0xffffffff .uint,
    .int 0x100000000 .long, .int 0x8000000000000000 .ulong, .int 511 .int]
#guard toks "1u 4294967296U 1l 1UL 1lu 1ll 1LLU 0xffffffffffffffffLL" =
  some [.int 1 .uint, .int 4294967296 .ulong, .int 1 .long, .int 1 .ulong, .int 1 .ulong,
    .int 1 .llong, .int 1 .ullong, .int 0xffffffffffffffff .ullong]
-- on RV32, `long` is 32 bits wide
#guard toks32 "2147483648 0x80000000 0x100000000 4294967296u 1l 2147483648l" =
  some [.int 2147483648 .llong, .int 0x80000000 .uint, .int 0x100000000 .llong,
    .int 4294967296 .ullong, .int 1 .long, .int 2147483648 .llong]
-- a decimal constant without `u` never takes an unsigned type, so this has none (§6.4.4p2)
#guard toks "9223372036854775808" = none
#guard toks "9223372036854775808u" = some [.int 9223372036854775808 .ulong]
#guard toks "18446744073709551616u" = none
#guard toks "0" = some [.int 0 .int]
-- pp-numbers that are no constants (§6.4p2)
#guard toks "1x" = none
#guard toks "08" = none
#guard toks "1uu" = none
#guard toks "0x" = none
#guard toks "1lL" = none

-- floating constants (§6.4.4.2)
#guard toks "1.0 .5e+3 1e10f 0x1.8p3 0x1p-2L 1. 1.e2" =
  some [.float "1.0", .float ".5e+3", .float "1e10f", .float "0x1.8p3", .float "0x1p-2L",
    .float "1.", .float "1.e2"]
#guard toks "1e" = none
#guard toks "0x1.8" = none
#guard toks "1.2.3" = none
#guard toks "1e+" = none

-- character constants (§6.4.4.4): type `int`, the value of the `char`
#guard toks "'a' '\\n' '\\0' '\\377' '\\x41' '\\''" =
  some [.char 97 .int, .char 10 .int, .char 0 .int, .char 255 .int, .char 65 .int, .char 39 .int]
#guard toks "L'a' u'\\u00e9' U'\\U0001F600' L'\\xffffffff'" =
  some [.char 97 .int, .char 233 .ushort, .char 0x1F600 .uint, .char (-1) .int]
-- §6.4.4.4p10, implementation-defined: several characters are the digits
-- of a number in base 256, in the 32 bits of an int
#guard toks "'ab' 'abcd' '\\1\\0' '\\377\\377\\377\\377' 'abcde'" =
  some [.char 0x6162 .int, .char 0x61626364 .int, .char 256 .int, .char (-1) .int,
        .char 0x62636465 .int]
-- §6.4.4.4p11: a wide one has the value of its last character
#guard toks "L'ab' u'xy'" = some [.char 98 .int, .char 121 .ushort]
#guard toks "'\\400'" = none
#guard toks "'\\x100'" = none
-- a character of two bytes in UTF-8 is those two bytes
#guard toks "'é'" = some [.char 0xC3A9 .int]
#guard toks "u'\\U0001F600'" = none
-- §6.4.3p2: universal character names that are not allowed
#guard toks "'\\u0041'" = none
#guard toks "L'\\uD800'" = none
#guard toks "L'\\u0024'" = some [.char 0x24 .int]

-- string literals (§6.4.5): escapes, UTF-8, concatenation (phase 6 follows phase 5,
-- so `"\x12" "3"` has two elements)
#guard toks "\"a\\tb\"" = some [.str .char [97, 9, 98]]
#guard toks "\"\"" = some [.str .char []]
#guard toks "\"\\x12\" \"3\"" = some [.str .char [0x12, 51]]
#guard toks "\"a\" \"b\" x \"c\"" = some [.str .char [97, 98], .ident "x", .str .char [99]]
#guard toks "\"é\" u8\"\\u20ac\" \"\\U0001F600\"" =
  some [.str .char [0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80]]
#guard toks "L\"a\\x12345678\" \"b\"" = some [.str .int [97, 0x12345678, 98]]
#guard toks "\"a\" u\"\\U0001F600\"" = some [.str .ushort [97, 0xD83D, 0xDE00]]
#guard toks "U\"\\U0001F600\"" = some [.str .uint [0x1F600]]
#guard toks "\"\\xff\\377\"" = some [.str .char [255, 255]]
#guard toks "\"\\x100\"" = none
#guard toks "u\"\\x10000\"" = none
#guard toks "L\"a\" u\"b\"" = none
#guard toks "u8\"a\" L\"b\"" = none
#guard toks "\"\\q\"" = none

-- punctuators and digraphs (§6.4.6)
#guard toks "a<:1:> <% %> %: %:%: ->" = some [.ident "a", .punct "[", .int 1 .int, .punct "]",
  .punct "{", .punct "}", .punct "#", .punct "##", .punct "->"]
-- a stray character (§6.4p2)
#guard toks "a @ b" = none
#guard toks "a ` b" = none

-- macro replacement comes first: the tokens of the replacement are converted
#guard toks "#define N 10\n#define S \"x\"\nint a[N]; S \"y\"" =
  some [.kw "int", .ident "a", .punct "[", .int 10 .int, .punct "]", .punct ";",
    .str .char [120, 121]]

end TokenTests
