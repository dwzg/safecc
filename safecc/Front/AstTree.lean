-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Ast

/-!
# What a part of a program names and declares

By the derivation trees of the syntax (`Ast.Expr.tree`, `Ast.Decl.tree`): which
identifiers a part of a program names, which types it defines, and which
identifiers and tags it declares. The rewritings of a translation unit
(`safecc.Front.Rewrite`, `safecc.Front.NameLits`) ask before they move a
declaration.
-/

namespace safecc.Front.Ast

/-- Fuel for the depth of the derivation trees that `namesTree` and
`definesTree` walk: more than their depth. -/
def treeFuel : Nat := 100000

/-- Whether an identifier of the tree `t`, not the name of a member after
`.` or `->` (§6.5.2.3, §6.7.9), is `x`; `true` when the fuel runs out. -/
def namesTree (x : String) : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf (.ident y) => y == x
  | _ + 1, .leaf _ => false
  | n + 1, .node _ kids =>
    ((none :: kids.map some).zip kids).any fun (prev, k) =>
      !(match prev with
        | some (.leaf (.punct ".")) | some (.leaf (.punct "->")) => true
        | _ => false) && namesTree x n k

/-- Whether the tree `t` defines a structure, union or enumeration type
(§6.7.2.1, §6.7.2.2); `true` when the fuel runs out. -/
def definesTree : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf _ => false
  | n + 1, .node x kids =>
    x == .structDeclarationList || x == .enumeratorList || kids.any (definesTree n)

/-- Whether the tree `t` declares the tag `x` (`tag` true), as that of a type
it defines (§6.7.2.1, §6.7.2.2) or by a declaration that is only a specifier
(§6.7.2.3p7); or the ordinary identifier `x`, which has a name space of its
own (§6.2.3p1), as that of a declarator (§6.7.6) or an enumerator
(§6.7.2.2); `true` when the fuel runs out. -/
def redeclares (tag : Bool) (x : String) : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf _ => false
  | n + 1, .node y kids =>
    let named := kids.any fun
      | .leaf (.ident z) => z == x
      | _ => false
    let braces := kids.any fun
      | .leaf (.punct "{") => true
      | _ => false
    (if tag then named && braces && (y == .structOrUnionSpecifier || y == .enumSpecifier) ||
        y == .declaration && kids.length == 2 && kids.any (namesTree x n)
      else named && (y == .directDeclarator || y == .enumerator || y == .enumerationConstant)) ||
    kids.any (redeclares tag x n)

/-- The tags that the tree names as those of structure, union or enumeration
types (§6.7.2.3), with `d` only those of the types that it defines, and with `s`
not those in a parameter type list, which has a scope of its own (§6.2.1p4). -/
def tagsTree (d s : Bool) : Nat → Tree → List String
  | 0, _ => []
  | _ + 1, .leaf _ => []
  | n + 1, .node x kids =>
    let braces := kids.any fun
      | .leaf (.punct "{") => true
      | _ => false
    (if (x == .structOrUnionSpecifier || x == .enumSpecifier) && (braces || !d) then kids.filterMap fun
      | .leaf (.ident y) => some y
      | _ => none
    else []) ++ if s && x == .parameterTypeList then [] else kids.flatMap (tagsTree d s n)

/-- The identifiers that are leaves of a tree, those of members too. -/
def identsTree : Nat → Tree → List String
  | 0, _ => []
  | _ + 1, .leaf (.ident x) => [x]
  | _ + 1, .leaf _ => []
  | n + 1, .node _ kids => kids.flatMap (identsTree n)

/-- Whether the keyword `k` is in the tree; `true` when the fuel runs out. -/
def kwTree (k : String) : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf (.kw y) => y == k
  | _ + 1, .leaf _ => false
  | n + 1, .node _ kids => kids.any (kwTree k n)

mutual
/-- The abstract declarator `d` with the identifier `x` where a
declarator has one (§6.7.7p2: the type name names the type of `x` in the
declaration that is the type name with `x` there). -/
def Declarator.fill (x : String) : Declarator → Declarator
  | .mk ptrs d => .mk ptrs (d.fill x)

def DirectDecl.fill (x : String) : DirectDecl → DirectDecl
  | .none | .ident _ => .ident x
  | .paren d => .paren (d.fill x)
  | .array d q s => .array (d.fill x) q s
  | .func d ps v => .func (d.fill x) ps v
end

/-- The trees of the parameters of the function a definition with the
declarator declares (§6.9.1p5); of a declarator of another form, its own. -/
def Declarator.paramTrees : Declarator → List Tree
  | .mk _ (.func (.ident _) ps _) => Param.trees ps
  | d => [d.tree]

end safecc.Front.Ast
