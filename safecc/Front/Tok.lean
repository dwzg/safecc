-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Literal

/-!
# Preprocessing tokens in context

`Tok` is a preprocessing token as the preprocessor sees it: its class and
spelling, whether white space precedes it, whether it starts a line, and
whether it is a macro's name that must stay as it is (§6.10.3.4p2).
-/

namespace safecc.Front

/-- A preprocessing token in context. -/
structure Tok where
  kind : Kind
  s : String
  /-- White space (or a new-line) precedes it. -/
  sp : Bool := false
  /-- It is the first token of a source line. -/
  bol : Bool := false
  /-- The physical line it is on. -/
  line : Nat := 0
  /-- It is a macro's name that was found while that macro was being replaced,
  and is no longer available for replacement (§6.10.3.4p2). -/
  fixed : Bool := false
  deriving Repr, Inhabited, DecidableEq

namespace Tok

def isPunct (t : Tok) (p : String) : Bool := t.kind == .punct && t.s == p

/-- `#`, or its digraph `%:` (§6.4.6p3). -/
def isHash (t : Tok) : Bool := t.isPunct "#" || t.isPunct "%:"

/-- `##`, or its digraph `%:%:`. -/
def isHashHash (t : Tok) : Bool := t.isPunct "##" || t.isPunct "%:%:"

def isIdent (t : Tok) (name : String) : Bool := t.kind == .ident && t.s == name

end Tok

end safecc.Front
