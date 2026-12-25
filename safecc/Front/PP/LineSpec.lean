-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.PP.Spec

/-!
# The lines of a source file (C17 §5.1.1.2p1(1) to (3), §6.10.4p2)

`FileIs` relates the characters of a source file to its lines after translation
phase 3, each with its preprocessing tokens and white space, and with the line
numbers that `__LINE__` and `#line` show.

"The *line number* of the current source line is one greater than the number of
new-line characters read or introduced in translation phase 1 while processing
the source file to the current token" (§6.10.4p2). Phase 2 deletes new-line
characters and phase 3 makes white space of others, so the number has to be
taken from the text after phase 1: `number` gives each character the number of
its line there, and phase 2 (`splice2`) keeps the numbers of the characters that
it leaves.

* **A token has the number of its first character.** The standard speaks of the
  line of a token and does not say what this is where a line splice cuts the
  token in two; "to the current token" is read as to its beginning. So
  `__LI\⏎NE__` on lines 4 and 5 is 4. A token after a splice or after a comment
  over several lines is on the line where it stands.
* **The number of the line after a line** (`next`), from which `#line` counts
  (§6.10.4p3: "the following sequence of source lines"), is one more than that of
  the new-line character that ends it.

What phases 1 and 2 do with the characters themselves is `trigraphs` and `splice2`,
a few lines each, and phase 3 is `Lexes`.
-/

namespace safecc.Front.PP

open safecc.Front (Item Lexes trigraphs)

/-- Each character with the number of its line, where the first one is on line
`n`. -/
def number : Nat → List Char → List (Char × Nat)
  | _, [] => []
  | n, c :: r => (c, n) :: number (if c = '\n' then n + 1 else n) r

/-- Phase 2: "each instance of a backslash character immediately followed by a
new-line character is deleted" (§5.1.1.2p1(2)). -/
def splice2 : List (Char × Nat) → List (Char × Nat)
  | [] => []
  | [c] => [c]
  | c :: d :: r => if c.1 = '\\' ∧ d.1 = '\n' then splice2 r else c :: splice2 (d :: r)

/-- The items of phase 3 with the numbers of their first characters: the
characters `cs` are the spellings of the items, one after the other. -/
inductive Placed : List (Char × Nat) → List Item → List (Item × Nat) → Prop
  | nil : Placed [] [] []
  | cons {c : Char} {n : Nat} {a cs : List (Char × Nat)} {i : Item} {is : List Item}
      {ps : List (Item × Nat)} : i.spelling = c :: a.map Prod.fst → Placed cs is ps →
      Placed ((c, n) :: a ++ cs) (i :: is) ((i, n) :: ps)

/-- A source line after phase 3: its items, and the number of the line after it. -/
structure SLine where
  items : List (Item × Nat)
  next : Nat

/-- The items as lines: each ends in the first new-line character that follows
(§6.10p2). A new-line in a comment is none, as the comment has become white
space (§6.10p2, §5.1.1.2p1(3)). -/
inductive Lines : List (Item × Nat) → List SLine → Prop
  | nil : Lines [] []
  | cons {its rest : List (Item × Nat)} {n : Nat} {ls : List SLine} : (∀ i ∈ its, i.1 ≠ .nl) →
      Lines rest ls → Lines (its ++ (.nl, n) :: rest) ({ items := its, next := n + 1 } :: ls)

/-- White space at a place counts once, and at the end of the text not at all. -/
def squeeze : Text → Text
  | [] => []
  | .ws :: r =>
    match squeeze r with
    | [] => []
    | .ws :: r' => .ws :: r'
    | e :: r' => .ws :: e :: r'
  | e :: r => e :: squeeze r

/-- The text without the white space at its beginning. -/
def noLead : Text → Text
  | .ws :: r => r
  | r => r

/-- The preprocessing tokens of a line and the white space between them. A comment
is white space (§5.1.1.2p1(3)). Whether "each nonempty sequence of white-space
characters other than new-line is retained or replaced by one space character is
implementation-defined" there; here it is replaced. The white space around the
line is left to the new-lines. -/
def SLine.text (l : SLine) : Text :=
  noLead (squeeze (l.items.filterMap fun
    | (.tok k s, n) => some (.tok { kind := k, s := String.ofList s, line := n })
    | (.ws _, _) => some .ws
    | (.nl, _) => none))

/-- A file that is not empty ends in a new-line character that no backslash
stands before (§5.1.1.2p1(2)). -/
def EndsWell (cs : List Char) : Prop :=
  cs = [] ∨ cs = ['\n'] ∨ ∃ a c, cs = a ++ [c, '\n'] ∧ c ≠ '\\'

/-- **Phases 1 to 3**: the characters `src` of a source file are the lines `ls`. -/
inductive FileIs : List Char → List SLine → Prop
  | mk {src : List Char} {is : List Item} {ps : List (Item × Nat)} {ls : List SLine} :
      EndsWell (trigraphs src) →
      Lexes ((splice2 (number 1 (trigraphs src))).map Prod.fst) is →
      Placed (splice2 (number 1 (trigraphs src))) is ps → Lines ps ls → FileIs src ls

end safecc.Front.PP
