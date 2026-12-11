-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Lex

/-!
# Lexing

Translation phases 1 to 3 (`safecc.Front.lexFile`) on the examples of
C17 §6.4p5–p6 and §6.4.9p3, trigraphs and splices (§5.2.1.1, §5.1.1.2),
and the errors of §5.1.1.2p2, §6.4p3 and §6.4.9.
-/

namespace LexTests

open safecc.Front

/-- The preprocessing tokens of a source file, with their classes. -/
def toks (s : String) : Option (List (Kind × String)) :=
  match lexFile s.toList with
  | .ok is => some (is.filterMap fun | .tok k t => some (k, String.ofList t) | _ => none)
  | .error _ => none

/-- The spellings only. -/
def spell (s : String) : Option (List String) := (toks s).map (·.map (·.2))

-- §6.4p5: `1Ex` is one pp-number; `1E+x`, too
#guard toks "0x3<1/a.h>1e2\n" = some [(.ppNumber, "0x3"), (.punct, "<"), (.ppNumber, "1"),
  (.punct, "/"), (.ident, "a"), (.punct, "."), (.ident, "h"), (.punct, ">"), (.ppNumber, "1e2")]
#guard spell "1Ex 1E+x 0x1p-3 .5e+3 1.2.3\n" = some ["1Ex", "1E+x", "0x1p-3", ".5e+3", "1.2.3"]
-- §6.4p6: `x+++++y` is x ++ ++ + y
#guard spell "x+++++y\n" = some ["x", "++", "++", "+", "y"]
#guard spell "a-->b ....\n" = some ["a", "--", ">", "b", "...", "."]
-- §6.4.9p3: comments
#guard spell "a/**/b //c\nd /*/ */ e\n" = some ["a", "b", "d", "e"]
#guard spell "\"a//b\" '/*'\n" = some ["\"a//b\"", "'/*'"]
-- character constants and string literals, with prefixes and escapes
#guard toks "L'ab' u'\\n' U'\\x4f' '\\0' '\\777'\n" = some [(.charConst, "L'ab'"),
  (.charConst, "u'\\n'"), (.charConst, "U'\\x4f'"), (.charConst, "'\\0'"), (.charConst, "'\\777'")]
#guard toks "u8\"s\" u8 L\"\" \"\\\"\"\n" = some [(.stringLit, "u8\"s\""), (.ident, "u8"),
  (.stringLit, "L\"\""), (.stringLit, "\"\\\"\"")]
-- identifiers with universal character names
#guard toks "\\u00e9t _x9\n" = some [(.ident, "\\u00e9t"), (.ident, "_x9")]
-- digraphs (§6.4.6p3)
#guard spell "<: :> <% %> %:%: %:\n" = some ["<:", ":>", "<%", "%>", "%:%:", "%:"]
-- trigraphs (§5.2.1.1) and line splices (§5.1.1.2p1(2))
#guard spell "??=x ??( ??) ??< ??> ??' ??! ??- ???=\n" =
  some ["#", "x", "[", "]", "{", "}", "^", "|", "~", "?", "#"]
#guard spell "ab\\\ncd ??/\nef\r\n" = some ["abcd", "ef"]
-- other characters
#guard toks "@ $\n" = some [(.other, "@"), (.other, "$")]
-- errors: unmatched quotes (§6.4p3), unterminated comments (§6.4.9),
-- and a file that does not end in a new-line (§5.1.1.2p2)
#guard toks "'a\n" = none
#guard toks "\"a\n" = none
#guard toks "/* a\n" = none
#guard toks "a" = none
#guard toks "a\\\n" = none
#guard toks "" = some []

end LexTests
