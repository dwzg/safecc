/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Preprocessing tokens that scripts/difftest-run.sh lexes with safecc and
   with clang, which must agree. No directives: clang's token dump is taken
   after preprocessing. */
x+++++y a-->b .... ..
0x3<1/a.h>1e2 1Ex 1E+x 0x1p-3 .5e+3 1.2.3 08 0b101 1u 1ULL 0.e-1x
a/**/b // a line comment ??/
continues here
c /*/ */ d /* a
   multi-line comment */ e
L'ab' u'\n' U'\x4f' '\0' '\777' '\'' '"'
u8"s" u8 L"" "\"" "a//b" "/*" u"x" U"y" "??/"" "\\"
\u00e9t _x9 \U000000E9 ab\
cd
<: :> <% %> %:%: %: # ## ... -> << >> <<= >>= && || &= ^= |= != == <= >=
x ??= ??( ??) ??< ??> ??' ??! ??- ???=
@
