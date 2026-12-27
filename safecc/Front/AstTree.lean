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

/-- Whether a walk of the tree with this fuel comes to all of its leaves. One that does not misses what lies deeper:
`tagsTree` and `identsTree` then give too few names. -/
def fitsTree : Nat → Tree → Bool
  | 0, _ => false
  | _ + 1, .leaf _ => true
  | n + 1, .node _ kids => kids.all (fitsTree n)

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

/-! ## The expressions and the specifiers in a function -/

mutual
/-- Whether `p` holds of an expression or of one of the expressions in it,
those in type names among them, or `q` of a declaration specifier in it. -/
def someE (p : Expr → Bool) (q : Spec → Bool) (e : Expr) : Bool := p e || match e with
  | .ident _ | .const _ | .string _ => false
  | .paren e | .member e _ _ | .postfix _ e | .prefix _ e | .unary _ e | .sizeofE e => someE p q e
  | .index a b | .binary _ a b | .comma a b | .assign _ a b => someE p q a || someE p q b
  | .cond c a b => someE p q c || someE p q a || someE p q b
  | .call f as => someE p q f || someL p q as
  | .trailing _ as => someL p q as
  | .generic c as => someE p q c || someG p q as
  | .sizeofT t | .alignofT t => someT p q t
  | .cast t e => someT p q t || someE p q e
  | .compound t items _ => someT p q t || someIs p q items

/-- `someE` for one of the expressions of a list. -/
def someL (p : Expr → Bool) (q : Spec → Bool) : List Expr → Bool
  | [] => false
  | e :: es => someE p q e || someL p q es

/-- `someE` for an expression that may be left out. -/
def someO (p : Expr → Bool) (q : Spec → Bool) : Option Expr → Bool
  | none => false
  | some e => someE p q e

/-- `someE` for one of the expressions of generic associations. -/
def someG (p : Expr → Bool) (q : Spec → Bool) : List GenericAssoc → Bool
  | [] => false
  | .mk (some t) e :: as => someT p q t || someE p q e || someG p q as
  | .mk none e :: as => someE p q e || someG p q as

/-- `someE` for one of the expressions of a type name. -/
def someT (p : Expr → Bool) (q : Spec → Bool) : TypeName → Bool
  | .mk specs d => someSs p q specs || someDr p q d

/-- `someE` for one of the expressions of declaration specifiers. -/
def someSs (p : Expr → Bool) (q : Spec → Bool) : List Spec → Bool
  | [] => false
  | s :: ss => someSp p q s || someSs p q ss

/-- `someE` for one of the expressions of a declaration specifier. -/
def someSp (p : Expr → Bool) (q : Spec → Bool) (s : Spec) : Bool := q s || match s with
  | .su _ _ ms => someMs p q ms
  | .enum _ items _ => someEn p q items
  | .alignasT t => someT p q t
  | .alignasE e => someE p q e
  | _ => false

/-- `someE` for one of the expressions of member declarations. -/
def someMs (p : Expr → Bool) (q : Spec → Bool) : List StructDecl → Bool
  | [] => false
  | .field specs ds :: ms => someSs p q specs || someW p q ds || someMs p q ms
  | .assert e _ :: ms => someE p q e || someMs p q ms

/-- `someE` for one of the expressions of member declarators. -/
def someW (p : Expr → Bool) (q : Spec → Bool) : List StructDeclarator → Bool
  | [] => false
  | .mk d w :: ds => someDr p q d || someO p q w || someW p q ds

/-- `someE` for one of the values of enumerators. -/
def someEn (p : Expr → Bool) (q : Spec → Bool) : List Enumerator → Bool
  | [] => false
  | .mk _ v :: es => someO p q v || someEn p q es

/-- `someE` for one of the expressions of a declarator. -/
def someDr (p : Expr → Bool) (q : Spec → Bool) : Declarator → Bool
  | .mk _ d => someDd p q d

/-- `someE` for one of the expressions of a direct declarator. -/
def someDd (p : Expr → Bool) (q : Spec → Bool) : DirectDecl → Bool
  | .none | .ident _ => false
  | .paren d => someDr p q d
  | .array d _ n => someDd p q d || someO p q n
  | .func d ps _ => someDd p q d || somePs p q ps

/-- `someE` for one of the expressions of parameters. -/
def somePs (p : Expr → Bool) (q : Spec → Bool) : List Param → Bool
  | [] => false
  | .mk specs d :: ps => someSs p q specs || someDr p q d || somePs p q ps

/-- `someE` for one of the expressions of an initializer. -/
def someI (p : Expr → Bool) (q : Spec → Bool) : Init → Bool
  | .expr e => someE p q e
  | .list items _ => someIs p q items

/-- `someE` for one of the expressions of the initializers of a list. -/
def someIs (p : Expr → Bool) (q : Spec → Bool) : List InitItem → Bool
  | [] => false
  | .mk ds i :: rest => someDs p q ds || someI p q i || someIs p q rest

/-- `someE` for one of the expressions of designators. -/
def someDs (p : Expr → Bool) (q : Spec → Bool) : List Designator → Bool
  | [] => false
  | .index e :: ds => someE p q e || someDs p q ds
  | .field _ :: ds => someDs p q ds
end

/-- `someE` for one of the expressions of a declaration. -/
def someD (p : Expr → Bool) (q : Spec → Bool) : Decl → Bool
  | .decl specs ds => someSs p q specs || ds.any fun d => someDr p q d.d || d.init.any (someI p q)
  | .assert e _ => someE p q e

mutual
/-- `someE` for one of the expressions of a statement. -/
def someS (p : Expr → Bool) (q : Spec → Bool) : Stmt → Bool
  | .labeled _ s | .default s => someS p q s
  | .case e s => someE p q e || someS p q s
  | .compound items => someB p q items
  | .expr e | .return e => e.any (someE p q)
  | .ifThen c s | .switch c s | .while c s | .doWhile s c => someE p q c || someS p q s
  | .ifElse c t e => someE p q c || someS p q t || someS p q e
  | .for i c st s => i.any (someE p q) || c.any (someE p q) || st.any (someE p q) || someS p q s
  | .forDecl d c st s => someD p q d || c.any (someE p q) || st.any (someE p q) || someS p q s
  | .goto _ | .continue | .break => false

/-- `someS` for block items. -/
def someB (p : Expr → Bool) (q : Spec → Bool) : List BlockItem → Bool
  | [] => false
  | .decl _ d :: rest => someD p q d || someB p q rest
  | .stmt _ s :: rest => someS p q s || someB p q rest
end

/-- `someE` for one of the expressions of an external declaration. -/
def someX (p : Expr → Bool) (q : Spec → Bool) : ExtDecl → Bool
  | .fn _ specs d kr body => someSs p q specs || someDr p q d || kr.any (someD p q) || someB p q body
  | .decl _ d => someD p q d

end safecc.Front.Ast
