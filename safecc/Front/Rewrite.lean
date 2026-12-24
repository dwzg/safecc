-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Split
import safecc.Front.Elab.Basic
import safecc.Front.AstTree

/-!
# Declarations that are written in another way

Before a translation unit is elaborated, and before the surface semantics gives
it a meaning, some of its declarations are written in another way that the
standard gives the same meaning, so that neither has to know the first
(`Ast.unitDecls`). Each rewriting is done only where conditions on the syntax
hold, under which it changes neither what the program does nor whether it
violates a constraint; where they do not hold, the unit stays as it is, and the
elaborator compiles it as it is written.

* `hoistUnit`: declarations with linkage in a block (§6.2.2p4, p5).
* `storeUnit`: storage-class specifiers that say nothing (§6.7.1), and types
  that a typedef in a block defines (§6.7.8).
* `packUnit`: the parameters of a function after the seventh (§6.9.1p9).
* `protoUnit`: the types of the parameters of a prototype (§6.7.8p3).
-/

namespace safecc.Front.Ast

/-! ## Expressions in a syntax tree -/

mutual
/-- The expression `e` with `f` applied to each expression in it, from the
inside out: those of type names, declarators, initializers and designators
too. -/
def Expr.mapE (f : Expr → Expr) : Expr → Expr
  | .ident x => f (.ident x)
  | .const t => f (.const t)
  | .string t => f (.string t)
  | .paren e => f (.paren (e.mapE f))
  | .index a i => f (.index (a.mapE f) (i.mapE f))
  | .call g as => f (.call (g.mapE f) (Expr.mapL f as))
  | .member e a x => f (.member (e.mapE f) a x)
  | .postfix d e => f (.postfix d (e.mapE f))
  | .prefix d e => f (.prefix d (e.mapE f))
  | .generic c as => f (.generic (c.mapE f) (GenericAssoc.mapL f as))
  | .compound t items c => f (.compound (t.mapE f) (InitItem.mapL f items) c)
  | .unary op e => f (.unary op (e.mapE f))
  | .sizeofE e => f (.sizeofE (e.mapE f))
  | .sizeofT t => f (.sizeofT (t.mapE f))
  | .alignofT t => f (.alignofT (t.mapE f))
  | .cast t e => f (.cast (t.mapE f) (e.mapE f))
  | .binary op a b => f (.binary op (a.mapE f) (b.mapE f))
  | .cond c a b => f (.cond (c.mapE f) (a.mapE f) (b.mapE f))
  | .assign op l r => f (.assign op (l.mapE f) (r.mapE f))
  | .comma a b => f (.comma (a.mapE f) (b.mapE f))
  | .trailing x as => f (.trailing x (Expr.mapL f as))

def Expr.mapL (f : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => e.mapE f :: Expr.mapL f es

def Expr.mapO (f : Expr → Expr) : Option Expr → Option Expr
  | some e => some (e.mapE f)
  | none => none

def GenericAssoc.mapL (f : Expr → Expr) : List GenericAssoc → List GenericAssoc
  | [] => []
  | .mk (some t) e :: as => .mk (some (t.mapE f)) (e.mapE f) :: GenericAssoc.mapL f as
  | .mk none e :: as => .mk none (e.mapE f) :: GenericAssoc.mapL f as

def TypeName.mapE (f : Expr → Expr) : TypeName → TypeName
  | .mk ss d => .mk (Spec.mapL f ss) (d.mapE f)

def Spec.mapL (f : Expr → Expr) : List Spec → List Spec
  | [] => []
  | s :: ss => s.mapE f :: Spec.mapL f ss

def Spec.mapE (f : Expr → Expr) : Spec → Spec
  | .su u t ms => .su u t (StructDecl.mapL f ms)
  | .enum t items c => .enum t (Enumerator.mapL f items) c
  | .alignasT t => .alignasT (t.mapE f)
  | .alignasE e => .alignasE (e.mapE f)
  | .storage k => .storage k
  | .prim k => .prim k
  | .qual k => .qual k
  | .func k => .func k
  | .suRef u t => .suRef u t
  | .enumRef t => .enumRef t
  | .typedefName x => .typedefName x

def StructDecl.mapL (f : Expr → Expr) : List StructDecl → List StructDecl
  | [] => []
  | .field ss ds :: ms => .field (Spec.mapL f ss) (StructDeclarator.mapL f ds) :: StructDecl.mapL f ms
  | .assert e m :: ms => .assert (e.mapE f) m :: StructDecl.mapL f ms

def StructDeclarator.mapL (f : Expr → Expr) : List StructDeclarator → List StructDeclarator
  | [] => []
  | .mk d w :: ds => .mk (d.mapE f) (Expr.mapO f w) :: StructDeclarator.mapL f ds

def Enumerator.mapL (f : Expr → Expr) : List Enumerator → List Enumerator
  | [] => []
  | .mk x v :: es => .mk x (Expr.mapO f v) :: Enumerator.mapL f es

def Declarator.mapE (f : Expr → Expr) : Declarator → Declarator
  | .mk ptrs d => .mk ptrs (d.mapE f)

def DirectDecl.mapE (f : Expr → Expr) : DirectDecl → DirectDecl
  | .none => .none
  | .ident x => .ident x
  | .paren d => .paren (d.mapE f)
  | .array d q s => .array (d.mapE f) q (Expr.mapO f s)
  | .func d ps v => .func (d.mapE f) (Param.mapL f ps) v

def Param.mapL (f : Expr → Expr) : List Param → List Param
  | [] => []
  | .mk ss d :: ps => .mk (Spec.mapL f ss) (d.mapE f) :: Param.mapL f ps

def Init.mapE (f : Expr → Expr) : Init → Init
  | .expr e => .expr (e.mapE f)
  | .list items c => .list (InitItem.mapL f items) c

def InitItem.mapL (f : Expr → Expr) : List InitItem → List InitItem
  | [] => []
  | .mk ds i :: is => .mk (Designator.mapL f ds) (i.mapE f) :: InitItem.mapL f is

def Designator.mapL (f : Expr → Expr) : List Designator → List Designator
  | [] => []
  | .index e :: ds => .index (e.mapE f) :: Designator.mapL f ds
  | .field x :: ds => .field x :: Designator.mapL f ds
end

/-- `Expr.mapE` on the expressions of a declaration. -/
def Decl.mapE (f : Expr → Expr) : Decl → Decl
  | .decl ss ds => .decl (Spec.mapL f ss) (ds.map fun d => ⟨d.d.mapE f, d.init.map (·.mapE f)⟩)
  | .assert e m => .assert (e.mapE f) m

mutual
/-- `Expr.mapE` on the expressions of a statement. -/
def Stmt.mapE (f : Expr → Expr) : Stmt → Stmt
  | .labeled l s => .labeled l (s.mapE f)
  | .case e s => .case (e.mapE f) (s.mapE f)
  | .default s => .default (s.mapE f)
  | .compound items => .compound (BlockItem.mapL f items)
  | .expr e => .expr (Expr.mapO f e)
  | .ifThen c t => .ifThen (c.mapE f) (t.mapE f)
  | .ifElse c t e => .ifElse (c.mapE f) (t.mapE f) (e.mapE f)
  | .switch c s => .switch (c.mapE f) (s.mapE f)
  | .while c s => .while (c.mapE f) (s.mapE f)
  | .doWhile s c => .doWhile (s.mapE f) (c.mapE f)
  | .for i c st s => .for (Expr.mapO f i) (Expr.mapO f c) (Expr.mapO f st) (s.mapE f)
  | .forDecl d c st s => .forDecl (d.mapE f) (Expr.mapO f c) (Expr.mapO f st) (s.mapE f)
  | .goto l => .goto l
  | .continue => .continue
  | .break => .break
  | .return e => .return (Expr.mapO f e)

def BlockItem.mapL (f : Expr → Expr) : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is => .decl l (d.mapE f) :: BlockItem.mapL f is
  | .stmt l s :: is => .stmt l (s.mapE f) :: BlockItem.mapL f is
end

/-- `Expr.mapE` on the expressions of an external declaration. -/
def ExtDecl.mapE (f : Expr → Expr) : ExtDecl → ExtDecl
  | .fn l ss d kr body => .fn l (Spec.mapL f ss) (d.mapE f) (kr.map (·.mapE f)) (BlockItem.mapL f body)
  | .decl l d => .decl l (d.mapE f)

/-! ## Declarations with linkage in a block

A function that is declared in a block, and an object that is declared there
with `extern`, have linkage (§6.2.2p4, p5): they are the function or the object
that a declaration of the same identifier at file scope would declare. So such a
declaration may as well be at file scope, before the function that has it, if
the identifier means nothing else there, as `hoistUnit` puts it.
* The function declares neither the identifier nor one that the declaration
  names as anything else (`redeclares`, §6.2.1p4).
* The larger scope makes no use of the identifier valid that has no declaration
  of it in scope: where it is not declared at file scope before, the
  declaration is one of the outermost block, nothing before it in the function
  names the identifier, and the first external declaration after the function
  that does declares it, but for functions with such a declaration of their
  own. -/

/-- Whether a declaration in a block declares an identifier with linkage
(§6.2.2p4, p5): an object with `extern`, or a function without a storage-class
specifier or with `extern` (§6.7.1p7), without an initializer (§6.7.9p5) and no
type of its own; and which. -/
def linkDecl : Decl → Option String
  | .decl ss [⟨d, none⟩] =>
    let st := ss.filterMap fun
      | .storage k => some k
      | _ => none
    let fn := match d with
      | .mk _ (.func (.ident _) (_ :: _) _) => true
      | _ => false
    if (st == ["extern"] || st.isEmpty && fn) &&
        !(definesTree treeFuel (Decl.decl ss [⟨d, none⟩]).tree) then d.name? else none
  | _ => none

mutual
/-- The declarations with linkage in the blocks of a statement. -/
def Stmt.linkDecls : Stmt → List (Nat × Decl × String)
  | .labeled _ s | .case _ s | .default s | .ifThen _ s | .switch _ s | .while _ s | .doWhile s _
  | .for _ _ _ s | .forDecl _ _ _ s => s.linkDecls
  | .ifElse _ t e => t.linkDecls ++ e.linkDecls
  | .compound items => BlockItem.linkDecls items
  | .expr _ | .goto _ | .continue | .break | .return _ => []

def BlockItem.linkDecls : List BlockItem → List (Nat × Decl × String)
  | [] => []
  | .decl l d :: is =>
    (match linkDecl d with
      | some x => [(l, d, x)]
      | none => []) ++ BlockItem.linkDecls is
  | .stmt _ s :: is => s.linkDecls ++ BlockItem.linkDecls is
end

mutual
/-- The statement without the declarations with linkage of the identifiers `xs`
in its blocks. -/
def Stmt.dropLinks (xs : List String) : Stmt → Stmt
  | .labeled l s => .labeled l (s.dropLinks xs)
  | .case e s => .case e (s.dropLinks xs)
  | .default s => .default (s.dropLinks xs)
  | .compound items => .compound (BlockItem.dropLinks xs items)
  | .ifThen c t => .ifThen c (t.dropLinks xs)
  | .ifElse c t e => .ifElse c (t.dropLinks xs) (e.dropLinks xs)
  | .switch c s => .switch c (s.dropLinks xs)
  | .while c s => .while c (s.dropLinks xs)
  | .doWhile s c => .doWhile (s.dropLinks xs) c
  | .for i c st s => .for i c st (s.dropLinks xs)
  | .forDecl d c st s => .forDecl d c st (s.dropLinks xs)
  | s => s

def BlockItem.dropLinks (xs : List String) : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is =>
    if (linkDecl d).any xs.contains then BlockItem.dropLinks xs is
    else .decl l d :: BlockItem.dropLinks xs is
  | .stmt l s :: is => .stmt l (s.dropLinks xs) :: BlockItem.dropLinks xs is
end

/-- The identifiers that are leaves of a tree, those of members too. -/
def identsTree : Nat → Tree → List String
  | 0, _ => []
  | _ + 1, .leaf (.ident x) => [x]
  | _ + 1, .leaf _ => []
  | n + 1, .node _ kids => kids.flatMap (identsTree n)

/-- The identifier that an external declaration with one declarator declares
(§6.7.6), but for the constants of an enumeration. -/
def ExtDecl.name? : ExtDecl → Option String
  | .fn _ _ d _ _ | .decl _ (.decl _ [⟨d, _⟩]) => d.name?
  | _ => none

/-- Whether nothing in a function with the parameters `ps` and the body `body`
names `x` before a declaration in its outermost block that declares it with
linkage. -/
def linkFirst (x : String) (ps : List Tree) (body : List BlockItem) : Bool :=
  match body.findIdx? (fun it => match it with
      | .decl _ d => linkDecl d == some x
      | .stmt .. => false) with
  | some i => !(ps ++ BlockItem.trees (body.take i)).any (namesTree x treeFuel)
  | none => false

/-- The declarations of `ds`, those with linkage in the blocks of the function
definition with the parameters `ps` and the body `body`, that may be at file
scope, where the identifiers `seen` are declared before the function, and `rest`
follows it. -/
def hoistable (seen : List String) (ps : List Tree) (body : List BlockItem) (rest : TransUnit)
    (ds : List (Nat × Decl × String)) : List (Nat × Decl × String) :=
  -- the function without any of them, in which no other declaration declares
  -- an identifier that one of them names
  let xs := ds.map (·.2.2)
  let ts := ps ++ BlockItem.trees (BlockItem.dropLinks xs body)
  let ok := ds.filter fun (_, d, x) =>
    (identsTree treeFuel d.tree).all (fun y =>
      -- a parameter has the scope of the prototype (§6.2.1p4)
      (y != x && redeclares false y treeFuel d.tree ||
        !ts.any (redeclares false y treeFuel)) && !ts.any (redeclares true y treeFuel)) &&
    -- its scope
    (seen.contains x ||
      linkFirst x ps body &&
      (match rest.find? (fun e => namesTree x treeFuel e.tree && (match e with
          | .fn _ _ d _ body => d.name? == some x || !linkFirst x [d.tree] body
          | .decl .. => true)) with
        | some e => e.name? == some x
        | none => true))
  -- all declarations of an identifier, or none
  ok.filter fun (_, _, x) => (ds.filter (·.2.2 == x)).length == (ok.filter (·.2.2 == x)).length

/-- The external declarations with those with linkage in the blocks of the
functions at file scope before the function (`hoistable`), after declarations of
the identifiers `seen`. -/
def hoistExts : List String → TransUnit → TransUnit
  | _, [] => []
  | seen, .fn l ss d kr body :: rest =>
    let ps := match d with
      | .mk _ (.func _ ps _) => Param.trees ps
      | d => [d.tree]
    let hs := match BlockItem.linkDecls body with
      | [] => []
      | ds => hoistable (d.name?.toList ++ seen) ps body rest ds
    let xs := hs.map (·.2.2)
    hs.map (fun (l, d, _) => .decl l d) ++
      .fn l ss d kr (if xs.isEmpty then body else BlockItem.dropLinks xs body) ::
        hoistExts (xs ++ d.name?.toList ++ seen) rest
  | seen, .decl l d :: rest => .decl l d :: hoistExts ((ExtDecl.decl l d).name?.toList ++ seen) rest

/-- The translation unit with its declarations with linkage at file scope
(`hoistExts`), if it has one declarator in each declaration (`extSingle`). -/
def hoistUnit (tu : TransUnit) : TransUnit := if tu.all extSingle then hoistExts [] tu else tu

/-! ## Storage-class specifiers that say nothing

An object that a block declares with `auto` has automatic storage duration, as
it has without a storage-class specifier (§6.2.4p5, §6.2.2p6). A function that
is declared with `extern` has the linkage that it has without (§6.2.2p5), which
makes a difference only for one that a declaration has `inline` for
(§6.7.4p7).

"A declaration of an identifier for an object with storage-class specifier
register suggests that access to the object be as fast as possible. The extent
to which such suggestions are effective is implementation-defined" (§6.7.1p6):
safecc takes no notice of them. All that is left is a constraint: the address of
such an object is not taken by `&` (§6.5.3.2p1, footnote 124 of §6.7.1), nor by
the conversion of an array, which is undefined (§6.3.2.1p3). So for an object of
scalar type in a function in which no operand of `&` names it, the specifier says
nothing; elsewhere the elaborator checks the
constraint.

So `storeUnit` leaves them out. -/

/-- Whether the specifier is `register`. -/
def Spec.isReg : Spec → Bool
  | .storage k => k == "register"
  | _ => false

/-- The operands of `&` in a syntax tree (§6.5.3p1). -/
def addrTrees : Nat → Tree → List Tree
  | 0, _ => []
  | _ + 1, .leaf _ => []
  | n + 1, .node x kids =>
    (if x == .unaryExpression && kids.head?.any (fun k => match k with
        | .node .unaryOperator [.leaf (.punct "&")] => true
        | _ => false) then kids.drop 1 else []) ++ kids.flatMap (addrTrees n)

/-- Whether the declaration specifiers `ss` and the declarator, that of a
parameter with `par`, declare an object of scalar type (§6.2.5p21), where the
typedef names `tds` name scalar types; a parameter of array type is a pointer
(§6.7.6.3p7). -/
def scalarDecl (tds : List String) (par : Bool) (ss : List Spec) : Declarator → Bool
  | .mk _ (.func (.paren (.mk (_ :: _) (.ident _))) _ _) | .mk _ (.array (.paren (.mk (_ :: _) (.ident _))) _ _)
  | .mk (_ :: _) (.ident _) => true
  | .mk [] (.ident _) => ss.all fun
    | .prim _ | .qual _ | .storage _ | .enumRef _ => true
    | .typedefName x => tds.contains x
    | _ => false
  | .mk _ (.array (.ident _) _ _) => par
  | _ => false

/-- The typedef names at file scope that name scalar types (`scalarDecl`). -/
def scalarNames (tu : TransUnit) : List String :=
  tu.foldl (fun tds e => match e with
    | .decl _ (.decl (.storage "typedef" :: ss) [⟨d, none⟩]) =>
      if scalarDecl tds false ss d then d.name?.toList ++ tds else tds
    | _ => tds) []

/-- The declaration specifiers `ss` of the declarator `d` without `register`,
where `p` says that it may be left out. -/
def dropReg (p : List Spec → Declarator → Bool) (ss : List Spec) (d : Declarator) : List Spec :=
  if ss.any Spec.isReg && p ss d then ss.filter (!·.isReg) else ss

/-- `dropReg` on a declaration in a block, and without `auto`. -/
def Decl.dropReg (p : List Spec → Declarator → Bool) : Decl → Decl
  | .decl ss [⟨d, i⟩] =>
    .decl (Ast.dropReg p (ss.filter fun
      | .storage k => k != "auto"
      | _ => true) d) [⟨d, i⟩]
  | d => d

/-- The declaration `d` in a block of a typedef name `T` for a structure or union
type that it defines, `typedef struct { ... } T;`, as two: of the type, with a
tag that is no identifier of the source (§6.4.2.1p1) where it has none
(§6.7.2.3p6), and of the name. No other declaration of the block has that tag, as
none declares `T` for another type (§6.7p3). -/
def tdefItems (l : Nat) (d : Decl) : List BlockItem :=
  match d with
  | .decl [.storage "typedef", .su u o ms] [⟨dr, none⟩] =>
    match dr.name? with
    | some x =>
      let tag := o.getD (x ++ ":type")
      [.decl l (.decl [.su u (some tag) ms] []), .decl l (.decl [.storage "typedef", .suRef u tag] [⟨dr, none⟩])]
    | none => [.decl l d]
  | d => [.decl l d]

mutual
/-- `dropReg` and `tdefItems` on the declarations of a statement. -/
def Stmt.dropReg (p : List Spec → Declarator → Bool) : Stmt → Stmt
  | .labeled l s => .labeled l (s.dropReg p)
  | .case e s => .case e (s.dropReg p)
  | .default s => .default (s.dropReg p)
  | .compound items => .compound (BlockItem.dropReg p items)
  | .ifThen c t => .ifThen c (t.dropReg p)
  | .ifElse c t e => .ifElse c (t.dropReg p) (e.dropReg p)
  | .switch c s => .switch c (s.dropReg p)
  | .while c s => .while c (s.dropReg p)
  | .doWhile s c => .doWhile (s.dropReg p) c
  | .for i c st s => .for i c st (s.dropReg p)
  | .forDecl d c st s => .forDecl (d.dropReg p) c st (s.dropReg p)
  | s => s

def BlockItem.dropReg (p : List Spec → Declarator → Bool) : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is => tdefItems l (d.dropReg p) ++ BlockItem.dropReg p is
  | .stmt l s :: is => .stmt l (s.dropReg p) :: BlockItem.dropReg p is
end

/-- The declarator of a function with `dropReg` on its parameters
(§6.7.6.3p2). -/
def Declarator.dropReg (q : List Spec → Declarator → Bool) : Declarator → Declarator
  | .mk ptrs (.func d ps v) =>
    .mk ptrs (.func d (ps.map fun
      | .mk ss pd => .mk (Ast.dropReg q ss pd) pd) v)
  | d => d

/-- The declaration `e` at file scope of a function, which no definition is,
without `extern`, where the unit has no `inline` (`inl`). -/
def ExtDecl.dropExtern (inl : Bool) : ExtDecl → ExtDecl
  | .decl l (.decl ss [⟨.mk ptrs (.func (.ident f) ps v), none⟩]) =>
    .decl l (.decl (if inl then ss else ss.filter fun
      | .storage k => k != "extern"
      | _ => true) [⟨.mk ptrs (.func (.ident f) ps v), none⟩])
  | e => e

/-- The translation unit without the storage-class specifiers that say nothing,
and with the types that a typedef defines in a block declared before it
(`tdefItems`), if it has one declarator in each declaration (`extSingle`). -/
def storeUnit (tu : TransUnit) : TransUnit :=
  if !tu.all extSingle then tu else
  let inl := tu.any fun e => kwTree "inline" treeFuel e.tree
  tu.map fun
  | .fn l ss d kr body =>
    let ts := d.paramTrees ++ BlockItem.trees body
    let p : Bool → List Spec → Declarator → Bool :=
      if ts.any (kwTree "register" treeFuel) then
        let as := ts.flatMap (addrTrees treeFuel)
        let tds := (scalarNames tu).filter fun x => !ts.any (redeclares false x treeFuel)
        fun par ss d => scalarDecl tds par ss d && !as.any (namesTree (d.name?.getD "") treeFuel)
      else fun _ _ _ => false
    .fn l ss (d.dropReg (p true)) kr (BlockItem.dropReg (p false) body)
  | e => e.dropExtern inl

/-! ## Functions with more than eight parameters

The core language passes at most eight arguments (`Elab.regParams`). A function
with internal linkage and more parameters that is only called, by its name, is
written as one whose last parameter is a structure of the parameters after the
seventh: for

    static int f(int a, ..., int g, char *h, short i);

the unit has

    struct f:args { char *h.par; short i.par; };
    static int f(int a, ..., int g, struct f:args .rest);

where no name with a `.` or a `:` is one of the source (§6.4.2.1p1), `h` is
`(.rest).h.par` in the body, and a call `f(a, ..., g, h, i)` is
`f(a, ..., g, (struct f:args){ h, i })`.
* Each parameter is still an object of its own, which the function can change
  and whose address it can take (§6.9.1p9), and which lives until the call ends
  (§6.2.4p6).
* The initializer list converts each argument as by assignment to the type of
  its parameter (§6.7.9p11), as a call does (§6.5.2.2p7). It evaluates them in an
  order (§6.7.9p23) where a call does not (§6.5.2.2p10), so that it is done only
  where none of them has a side effect but by a call. That they are unsequenced
  with the others, and with the pointer to the function, stays.
* No type of the program has the type of the function: a function whose name is
  used otherwise is left as it is, as is one that another unit can call. -/

mutual
/-- A declarator without the parentheses around a declarator that has no
pointer, which say nothing (§6.7.6p6). -/
def Declarator.bare : Declarator → Declarator
  | .mk ptrs d => .mk ptrs d.bare

def DirectDecl.bare : DirectDecl → DirectDecl
  | .paren (.mk [] d) => d.bare
  | .paren (.mk ptrs d) => .paren (.mk ptrs d.bare)
  | .array d q s => .array d.bare q s
  | .func d ps v => .func d.bare ps v
  | .none => .none
  | .ident x => .ident x
end

mutual
/-- A declarator with the identifier `x` for the member that is the parameter of
the declarator (`Declarator.bare`): a parameter of array type has a pointer
type, with the qualifiers in the brackets (§6.7.6.3p7), and one of function type
the type of a pointer to the function (§6.7.6.3p8). -/
def Declarator.toMember (x : String) : Declarator → Declarator
  | .mk ptrs d => .mk ptrs (d.toMember x)

def DirectDecl.toMember (x : String) : DirectDecl → DirectDecl
  | .none | .ident _ => .ident x
  | .array .none qs _ | .array (.ident _) qs _ => .paren (.mk [qs.filter (· != "static")] (.ident x))
  | .func .none ps v | .func (.ident _) ps v => .func (.paren (.mk [[]] (.ident x))) ps v
  | .array d qs s => .array (d.toMember x) qs s
  | .func d ps v => .func (d.toMember x) ps v
  | .paren d => .paren (d.toMember x)
end

/-- The parameters of the function `f` in an external declaration that declares
it with a prototype. -/
def ExtDecl.paramsOf (f : String) : ExtDecl → Option (List Param)
  | .fn _ _ (.mk _ (.func (.ident g) ps false)) [] _
  | .decl _ (.decl _ [⟨.mk _ (.func (.ident g) ps false), none⟩]) => if g == f then some ps else none
  | _ => none

/-- Whether an expression has an assignment, an increment or a decrement in it
(§6.5.16, §6.5.2.4, §6.5.3.1). -/
def storeTree (e : Expr) : Bool := kinds treeFuel e.raw
where
  kinds : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf _ => false
  | n + 1, .node x kids =>
    x == .assignmentOperator || kids.any (fun k => match k with
      | .leaf (.punct p) => p == "++" || p == "--"
      | _ => false) || kids.any (kinds n)

/-- The tag of the structure of the parameters of `f`. -/
def packTag (f : String) : String := f ++ ":args"

/-- The name of the parameter `x` as a member. -/
def packName (x : String) : String := x ++ ".par"

/-- The call `e` of `f`, of `k` parameters, with the arguments after the seventh
in the structure; other expressions as they are. -/
def packCall (f : String) (k : Nat) : Expr → Expr
  | .call (.ident g) as =>
    if g == f && as.length == k then
      .call (.ident f) (as.take 7 ++ [.compound (.mk [.suRef false (packTag f)] default)
        ((as.drop 7).map fun a => .mk [] (.expr a)) false])
    else .call (.ident g) as
  | e => e

/-- The external declaration `e` with the parameters of `f` after the seventh
in the structure. -/
def packExt (f : String) (k : Nat) (e : ExtDecl) : ExtDecl :=
  let pack (ps : List Param) : List Param :=
    ps.take 7 ++ [.mk [.suRef false (packTag f)] (.mk [] (.ident Elab.packVar))]
  match e.mapE (packCall f k) with
  | .fn l ss (.mk q (.func (.ident g) ps v)) kr body =>
    if g == f then
      let xs := (ps.drop 7).filterMap fun
        | .mk _ d => d.name?
      let sub : Expr → Expr
        | .ident x => if xs.contains x then .member (.ident Elab.packVar) false (packName x) else .ident x
        | e => e
      .fn l ss (.mk q (.func (.ident g) (pack ps) v)) kr (BlockItem.mapL sub body)
    else .fn l ss (.mk q (.func (.ident g) ps v)) kr body
  | .decl l (.decl ss [⟨.mk q (.func (.ident g) ps v), none⟩]) =>
    .decl l (.decl ss [⟨.mk q (.func (.ident g) (if g == f then pack ps else ps) v), none⟩])
  | e => e

/-- Whether the parameters of the function `f` of the unit `tu` may be put in a
structure, and those of its definition, where they may. -/
def packable (tu : TransUnit) (f : String) : Option (List Param) := do
  let ps ← tu.findSome? fun
    | .fn l ss d kr body =>
      -- the function has internal linkage by its definition
      if ss.any (fun | .storage "static" => true | _ => false) then (ExtDecl.fn l ss d kr body).paramsOf f else none
    | .decl .. => none
  let k := ps.length
  let first ← tu.findSome? (ExtDecl.paramsOf f)
  let rest := ps.drop 7
  let names := rest.map fun
    | .mk _ d => d.name?
  -- the types of the parameters are those that the first declaration names,
  -- and are defined before it; no size is one that a parameter has
  let simple := rest.all fun
    | .mk ss d =>
      let t := (Param.mk ss d).tree
      !definesTree treeFuel t &&
      ss.all (fun
        | .storage _ | .func _ | .alignasT _ | .alignasE _ => false
        | .typedefName x | .suRef _ x | .enumRef x => (first.drop 7).any fun p => namesTree x treeFuel p.tree
        | _ => true) &&
      names.all (fun x => (identsTree treeFuel t).count (x.getD "") ≤ (if d.name? == x then 1 else 0))
  let calls := tu.map (·.mapE fun
    | .call (.ident g) as =>
      if g == f && as.length == k && !(as.drop 7).any storeTree then .call (.paren (.const (.int 0 .int))) as
      else .call (.ident g) as
    | e => e)
  if k > 8 && names.all (·.isSome) && names.Nodup && simple &&
      -- `__counted_by` names a parameter of the function (`Elab.stripCount`)
      !tu.any (fun e => e.name? == some f && kwTree "__counted_by" treeFuel e.tree) &&
      -- each declaration has a prototype with as many parameters
      tu.all (fun e => if e.name? == some f then (e.paramsOf f).any (·.length == k) else true) &&
      -- the identifiers mean the same in each function
      tu.all (fun
        | .fn _ _ d _ body =>
          let ts := d.paramTrees ++ BlockItem.trees body
          !ts.any (redeclares false f treeFuel) &&
          (d.name? != some f || !(BlockItem.trees body).any fun t => names.any fun x => redeclares false (x.getD "") treeFuel t)
        | .decl .. => true) &&
      -- the function is only called
      calls.all (fun e => !(usesOf f e))
  then some ps else none
where
  /-- Whether an expression of the external declaration is the identifier. -/
  usesOf (f : String) (e : ExtDecl) : Bool :=
    let t := match e with
      | .fn _ ss d _ body => Spec.list .declarationSpecifiers ss :: d.paramTrees ++ BlockItem.trees body
      | .decl _ (.decl _ [⟨.mk _ (.func (.ident _) ps _), none⟩]) => Param.trees ps
      | .decl _ d => [d.tree]
    t.any (namesTree f treeFuel)

/-- The translation unit with the parameters after the seventh of the functions
`fs` in structures, which are defined before the first declaration of each. -/
def packFuns : List String → TransUnit → TransUnit
  | [], tu => tu
  | f :: fs, tu =>
    match packable tu f with
    | none => packFuns fs tu
    | some ps =>
      let ms := (ps.drop 7).map fun
        | .mk ss d => StructDecl.field ss [.mk (d.bare.toMember (packName (d.name?.getD ""))) none]
      let i := (tu.findIdx? fun e => e.name? == some f).getD 0
      let l := match tu[i]? with
        | some (.fn l ..) | some (.decl l _) => l
        | none => 0
      let tu' := tu.map (packExt f ps.length)
      packFuns fs (tu'.take i ++ .decl l (.decl [.su false (some (packTag f)) ms] []) :: tu'.drop i)

/-- The translation unit with the parameters after the seventh of its functions
in structures (`packFuns`), if it has one declarator in each declaration
(`extSingle`). -/
def packUnit (tu : TransUnit) : TransUnit :=
  if tu.all extSingle then
    packFuns ((tu.filterMap fun
      | .fn l ss d kr body =>
        let e := ExtDecl.fn l ss d kr body
        if (e.name?.bind e.paramsOf).any (·.length > 8) then e.name? else none
      | .decl .. => none)) tu
  else tu

/-! ## The parameters of a prototype

A declaration of a function that is no definition has a parameter of a type that
takes more than an identifier with pointer declarators or one array declarator,
as `int (*cmp)(const void *, const void *)`. Its type may have a name
(§6.7.8p3), so that the declaration is `typedef int (*f:0)(const void *, const
void *); int f(f:0 cmp);`: a typedef declares no new type. The type that the
name gets is the one that the parameter has: a pointer where the declarator is
one of an array or a function (§6.7.6.3p7, p8), without the qualifiers in the
brackets, which the type of the function does not have (§6.7.6.3p15). -/

/-- Whether the declarator of a parameter is an identifier or nothing, with
pointer declarators, or one array of those without qualifiers. -/
def Declarator.plainPar : Declarator → Bool
  | .mk _ .none | .mk _ (.ident _) | .mk _ (.array .none [] _) | .mk _ (.array (.ident _) [] _) => true
  | _ => false

mutual
/-- The declarator without the qualifiers of the outermost pointer or array type
derivation, the one next to the identifier (§6.7.6p3). -/
def Declarator.noQuals : Declarator → Declarator
  | .mk ptrs .none => .mk (ptrs.dropLast ++ (ptrs.drop (ptrs.length - 1)).map fun _ => []) .none
  | .mk ptrs (.ident x) => .mk (ptrs.dropLast ++ (ptrs.drop (ptrs.length - 1)).map fun _ => []) (.ident x)
  | .mk ptrs d => .mk ptrs d.noQuals

def DirectDecl.noQuals : DirectDecl → DirectDecl
  | .none => .none
  | .ident x => .ident x
  | .paren d => .paren d.noQuals
  | .array .none _ s => .array .none [] s
  | .array (.ident x) _ s => .array (.ident x) [] s
  | .array d q s => .array d.noQuals q s
  | .func d ps v => .func d.noQuals ps v
end

/-- The parameter number `i` of a declaration of the function `f` with a name
for its type, and the declaration of the name, from line `l`; where the
declarations before it have the tags that it names, whose scope would otherwise
be the prototype (§6.2.1p4), and no size is that of a parameter. -/
def nameParam (before : List Tree) (names : List String) (l : Nat) (f : String) (i : Nat) :
    Param → List ExtDecl × Param
  | .mk ss d =>
    let t := (Param.mk ss d).tree
    if d.plainPar || definesTree treeFuel t ||
        !ss.all (fun
          | .storage _ | .func _ | .alignasT _ | .alignasE _ => false
          | .suRef _ x | .enumRef x => before.any (namesTree x treeFuel)
          | _ => true) ||
        names.any (fun x => (identsTree treeFuel t).count x > (if d.name? == some x then 1 else 0)) then ([], .mk ss d)
    else
      let x := f ++ ":" ++ toString i
      ([.decl l (.decl (.storage "typedef" :: ss) [⟨d.bare.noQuals.toMember x, none⟩])],
        .mk [.typedefName x] (.mk [] (match d.name? with
          | some y => .ident y
          | none => .none)))

/-- The external declarations with names for the types of parameters
(`nameParam`), after the declarations with the trees `before`: for those of a
function, and of one that returns a pointer to a function,
`int (*f(params))(int)`. -/
def protoExts : List Tree → TransUnit → TransUnit
  | _, [] => []
  | before, e :: rest =>
    let named (l : Nat) (f : String) (ps : List Param) : List ExtDecl × List Param :=
      let r := ps.mapIdx fun i p => nameParam before (ps.filterMap fun | .mk _ d => d.name?) l f i p
      (r.flatMap (·.1), r.map (·.2))
    (match e with
      | .decl l (.decl ss [⟨.mk q (.func (.ident f) ps v), none⟩]) =>
        let r := named l f ps
        r.1 ++ [.decl l (.decl ss [⟨.mk q (.func (.ident f) r.2 v), none⟩])]
      | .decl l (.decl ss [⟨.mk q (.func (.paren (.mk q' (.func (.ident f) ps v))) ps' v'), none⟩]) =>
        let r := named l f ps
        r.1 ++ [.decl l (.decl ss [⟨.mk q (.func (.paren (.mk q' (.func (.ident f) r.2 v))) ps' v'), none⟩])]
      | e => [e]) ++ protoExts (e.tree :: before) rest

/-- The translation unit with names for the types of the parameters of its
prototypes (`protoExts`), if it has one declarator in each declaration
(`extSingle`). -/
def protoUnit (tu : TransUnit) : TransUnit := if tu.all extSingle then protoExts [] tu else tu

end safecc.Front.Ast
