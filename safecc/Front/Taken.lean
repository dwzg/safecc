-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Scoping

/-!
# What the parser refuses

`taken t`: the parser takes the derivation tree `t` of a translation unit. `safecc.Front.Parse.parse` succeeds
if and only if there is a tree that the standard means (`Scoping.Right`) and that is taken (`parse_iff`), so
the clauses of `refused` are all that a program with a derivation can fail on before it is elaborated.

Two of them are valid C that safecc does not support: an implementation may leave out atomic types and
variable length arrays, and says so (§6.10.8.3p1). One is an extension of safecc where it means nothing.
The other three are programs that are not valid.
-/

namespace safecc.Front.Scoping

open safecc.Front

/-- Whether a specifier is the type qualifier `restrict`. -/
def isRestrict : Tree → Bool
  | .node .typeQualifier [.leaf (.kw "restrict")] => true
  | _ => false

/-- Whether a specifier is a typedef name. -/
def isTypedefName : Tree → Bool
  | .node .typeSpecifier [.node .typedefName _] => true
  | _ => false

/-- Not valid (§6.7.3p2, a constraint): `restrict` in the specifiers `ss` qualifies the type that they name.
That is a pointer type only if a typedef name names it. -/
def badRestrict (ss : Tree) : Bool := (specs ss).any isRestrict && !(specs ss).any isTypedefName

mutual
/-- Whether the declarator of a function definition has an identifier list next to the identifier, with at
least one identifier (§6.9.1p6). -/
def hasIdents : Tree → Bool
  | .leaf _ => false
  | .node .declarator ts => hasIdentsLast ts
  | .node .directDeclarator [d, .leaf (.punct "("), .node .identifierList _, _] => isName d || hasIdents d
  | .node .directDeclarator (.leaf _ :: d :: _) => hasIdents d
  | .node .directDeclarator (d :: _) => hasIdents d
  | .node _ _ => false

/-- The same for the last of the trees; what stands before it is a `pointer`. -/
def hasIdentsLast : List Tree → Bool
  | [] => false
  | [d] => hasIdents d
  | _ :: ts => hasIdentsLast ts
end

/-- Whether the parser refuses the node of `x` with the parts `ts` for what it is, whatever the parts are. -/
def refused : NT → List Tree → Bool
  /- Valid C (§6.7.2.4) that is not supported: `_Atomic ( type-name )`. With `__STDC_NO_ATOMICS__`, which
  safecc defines, a program shall not use it (§6.7.2.4p2, a constraint). -/
  | .atomicTypeSpecifier, _ => true
  /- Valid C (§6.7.6.2p4) that is not supported: `*` as the size of an array. It is a variable length array, which
  an implementation with `__STDC_NO_VLA__` need not have. -/
  | .directDeclarator, [_, _, .leaf (.punct "*"), _] | .directDeclarator, [_, _, _, .leaf (.punct "*"), _]
  | .directAbstractDeclarator, [_, .leaf (.punct "*"), _]
  | .directAbstractDeclarator, [_, _, .leaf (.punct "*"), _] => true
  /- Not valid: undefined behaviour (§7.1.3p2). A program declares `__func__`: as an object, a function, a typedef
  name, a parameter, an enumeration constant or a member. The name is reserved for any use (§7.1.3p1), so for
  members too, and each function declares it already (§6.4.2.2p1). -/
  | .directDeclarator, [.leaf (.ident x)] | .enumerationConstant, [.leaf (.ident x)] => x == "__func__"
  | .identifierList, ts => ts.any fun
    | .leaf (.ident x) => x == "__func__"
    | _ => false
  /- Not valid: `restrict` on a type that is no pointer type (`badRestrict`). -/
  | .declaration, ss :: _ | .structDeclaration, ss :: _ | .typeName, ss :: _ | .parameterDeclaration, ss :: _ =>
    badRestrict ss
  /- Not valid: declarations of parameters before the body of a function whose declarator has a parameter type
  list (§6.9.1p5, a constraint), or identifiers that they do not declare (p6, a constraint) as it has none. -/
  | .functionDefinition, [ss, d, _, _] => badRestrict ss || !hasIdents d
  | .functionDefinition, ss :: _ => badRestrict ss
  /- No C: `__counted_by ( n )` among the specifiers. It is an extension of safecc, for a pointer, whose
  qualifiers stand behind the `*`. -/
  | .declarationSpecifiers, .node .typeQualifier (_ :: _ :: _) :: _
  | .specifierQualifierList, .node .typeQualifier (_ :: _ :: _) :: _ => true
  | _, _ => false

mutual
/-- Whether the parser refuses no node of a tree (`refused`). -/
def taken : Tree → Bool
  | .leaf _ => true
  | .node x ts => !refused x ts && takenList ts

/-- The same for trees from left to right. -/
def takenList : List Tree → Bool
  | [] => true
  | t :: ts => taken t && takenList ts
end

end safecc.Front.Scoping
