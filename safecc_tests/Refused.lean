-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Complete
import safecc_tests.Scopes

/-!
# What the parser takes and refuses

`parse` succeeds if and only if there is a derivation that the standard means and that is taken (`parse_iff`). Here, by
evaluation in the kernel: for each clause of `Scoping.refused` a program with it, and programs beside it that
are taken. gcc 14 (`-std=c17 -pedantic-errors`) rejects those of the third, fourth and fifth clause, as
`tests/Run/reject` checks with a program for each. As in `Scopes.lean`, `with "a" => "b"` puts a token in the tree that the
parser does not take there.
-/

namespace RefusedTests

open safecc.Front safecc.Front.Ast safecc.Front.Scoping ScopeTests

/-- The tokens of a program that has them. -/
def tk (src : String) : List LTok := match toksOf src with
  | .ok ts => ts
  | .error _ => []

/-- What `parse_iff` says of a program: that it is parsed, if its tree is taken. -/
theorem parsed {src : String} {t : Tree} (hm : Means src t) (ht : taken t = true) :
    ∃ tu, parse (tk src) = .ok tu ∧ TransUnit.tree tu = t := by
  obtain ⟨ts, h1, h2⟩ := hm
  unfold tk; rw [h1]
  exact parse_complete h2 ht

/-- And that it is not, if its tree, of which there is only one, is not. -/
theorem notParsed {src : String} {t : Tree} (hm : Means src t) (ht : taken t = false) (tu : TransUnit) :
    parse (tk src) ≠ .ok tu := by
  obtain ⟨ts, h1, h2⟩ := hm
  unfold tk; rw [h1]
  intro hp
  cases right_unique (parse_sound hp) h2
  rw [parse_taken hp] at ht; cases ht

def p (s : String) : Tree := .leaf (.punct s)
def k (s : String) : Tree := .leaf (.kw s)

-- §6.7.2.4: an atomic type specifier. The tree of `int` in its parentheses has no part in it
example (T : Tree) : taken (.node .atomicTypeSpecifier [k "_Atomic", p "(", T, p ")"]) = false := by rfl
example : taken (tree% "int *_Atomic x;") = true := by by_kernel

-- §6.7.6.2p4: `[*]`, with and without qualifiers and a name
example (d q : Tree) : taken (.node .directDeclarator [d, p "[", p "*", p "]"]) = false ∧
    taken (.node .directDeclarator [d, p "[", .node .typeQualifierList [q], p "*", p "]"]) = false ∧
    taken (.node .directAbstractDeclarator [p "[", p "*", p "]"]) = false ∧
    taken (.node .directAbstractDeclarator [.node .directAbstractDeclarator [d], p "[", p "*", p "]"]) = false :=
  ⟨rfl, rfl, rfl, rfl⟩
example : taken (tree% "int *p, f(int a[*p]);") = true := by by_kernel

-- §6.7.3p2: `restrict` on a type that is no pointer type, in each of the places with specifiers
example : taken (tree% "int const x;" with "const" => "restrict") = false := by rfl
example : taken (tree% "const struct s { int a; } *x;" with "const" => "restrict") = false := by rfl
example : taken (tree% "struct s { int const x; };" with "const" => "restrict") = false := by rfl
example : taken (tree% "int f(int const);" with "const" => "restrict") = false := by rfl
example : taken (tree% "int f(void) { return sizeof(int const); }" with "const" => "restrict") = false := by rfl
example : taken (tree% "int const f(void) { return 0; }" with "const" => "restrict") = false := by rfl
-- behind the `*`, or beside a typedef name, whose type the elaborator looks at
example : taken (tree% "int *restrict p;") = true := by by_kernel
example : taken (tree% "typedef int *P; restrict P p; P restrict q; int f(P restrict);") = true := by by_kernel

-- §7.1.3p2: a declaration of `__func__`; its use is another matter
example : taken (tree% "int x;" with "x" => "__func__") = false := by rfl
example : taken (tree% "enum { x };" with "x" => "__func__") = false := by rfl
example : taken (tree% "int f(int x);" with "x" => "__func__") = false := by rfl
example : taken (tree% "int f(x) int y; { return 0; }" with "x" => "__func__") = false := by rfl
example : taken (tree% "void f(void) { __func__; }") = true := by by_kernel

-- §6.9.1p5, p6: declarations before the body of a function without an identifier list. The tree of the
-- declarator is one with an identifier, in place of a parameter or of nothing
section
variable (ss q b : Tree)
/-- `f(...)`, or a name. -/
def f (ts : List Tree) : Tree := .node .declarator [.node .directDeclarator (.node .directDeclarator [.leaf (.ident "f")] :: ts)]
example : hasIdents (f [p "(", .node .identifierList [.leaf (.ident "a")], p ")"]) = true := by rfl
example : hasIdents (f [p "(", .node .parameterTypeList [q], p ")"]) = false := by rfl
example : hasIdents (f [p "(", p ")"]) = false := by rfl
example : hasIdents (.node .declarator [.node .directDeclarator [.leaf (.ident "f")]]) = false := by rfl
example (h : hasIdents q = false) : taken (.node .functionDefinition [ss, q, .node .declarationList [b], b]) = false := by
  simp [taken, refused, h]
end
example : taken (tree% "int f(a) int a; { return a; }") = true := by by_kernel
-- the list next to the name counts, and not another one
example : taken (tree% "int (*f(a))(int) int a; { return 0; }") = true := by by_kernel

-- an extension: `__counted_by` is for the qualifiers of a pointer
example : taken (tree% "int f(int n, int *__counted_by(n) p);") = true := by by_kernel
example (q : Tree) : taken (.node .declarationSpecifiers [.node .typeQualifier [k "__counted_by", p "(", q, p ")"]]) =
    false := by rfl

/-! ## `parse_iff` on programs -/

example : ∃ tu, parse (tk "int (((f)))(int a) { return a; }") = .ok tu ∧
    TransUnit.tree tu = (tree% "int (((f)))(int a) { return a; }") :=
  parsed (means (by by_kernel) (by by_rules)) (by by_kernel)
example (tu : TransUnit) : parse (tk "int restrict x;") ≠ .ok tu :=
  notParsed (means (t := tree% "int const x;" with "const" => "restrict") (by by_kernel) (by by_rules))
    (by rfl) tu
example (tu : TransUnit) : parse (tk "int __func__;") ≠ .ok tu :=
  notParsed (means (t := tree% "int x;" with "x" => "__func__") (by by_kernel) (by by_rules)) (by rfl) tu

-- §6.2.1p4: a parameter has the scope of the block of the body, so a typedef name `a` there breaks §6.7p3, and the
-- elaborator says so (`tests/Run/reject/param_redeclared.c`). It has a derivation, the one in which `a` is a typedef name
-- from there on, and the parser gives it. Before that `a` is the parameter
example : Means "int b; int f(int a) { a * b; typedef int a; a * b; return 0; }"
      (tree% "int b; int f(int a) { a * b; typedef int a; a * b; return 0; }") ∧
    NotMeant "int b; int f(int a) { a * b; typedef int a; a * b; return 0; }"
      (tree% "int b; int f(int a) { a * b; typedef int a; U * b; return 0; }" with "U" => "a") ∧
    NotMeant "int b; int f(int a) { a * b; typedef int a; a * b; return 0; }"
      (tree% "int b; int f(int a) { VA * b; typedef int a; a * b; return 0; }" with "VA" => "a") :=
  ⟨means (by by_kernel) (by by_rules), notMeant (by by_kernel) (by no_rule), notMeant (by by_kernel) (by no_rule)⟩
example : ∃ tu, parse (tk "int b; int f(int a) { a * b; typedef int a; a * b; return 0; }") = .ok tu ∧
    TransUnit.tree tu = (tree% "int b; int f(int a) { a * b; typedef int a; a * b; return 0; }") :=
  parsed (means (by by_kernel) (by by_rules)) (by by_kernel)

end RefusedTests
