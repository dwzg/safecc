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
hold, which are there so that it changes neither what the program does nor
whether it violates a constraint; where they do not hold, the declaration stays
as it is, and the elaborator compiles it as it is written.

No theorem says that a rewriting is right: like the rest of `unitDecls`, these
steps are part of what the surface semantics says a unit means. But a unit that
has none of the constructs is its own rewriting (`hoistUnit_same`,
`storeUnit_same`, `packUnit_same`, `protoUnit_same`, and all of them together,
`unitDecls_plain`), so the meaning of such a unit does not depend on them.

* `orderUnit`: storage-class specifiers behind other specifiers (§6.7.2p2, §6.11.5).
* `parenUnit`: declarators in parentheses (§6.7.6p6).
* `threadUnit`: `_Thread_local` (§6.7.1, §6.2.4p4).
* `hoistUnit`: declarations with linkage in a block (§6.2.2p4, p5).
* `idleUnit`: functions that are declared and neither defined nor used (§6.9p5).
* `laterUnit`: pointers to a structure that is completed after them (§6.7.2.3p4).
* `dimUnit`: arrays at file scope that are completed after a declaration without a size (§6.2.5p22).
* `defUnit`: functions that are defined with an identifier list after a prototype (§6.7.6.3p15).
* `typeUnit`: type names with function and array declarators in expressions (§6.7.7).
* `oldUnit`: functions that are defined with an identifier list (§6.9.1p6).
* `storeUnit`: storage-class specifiers that say nothing (§6.7.1), and types
  that a typedef (§6.7.8) or the declaration of a qualified object (§6.7.3) in a block defines.
* `packUnit`: the parameters of a function after the seventh, or the sixth before an ellipsis (§6.9.1p9).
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

/-- Whether the walks through the trees of the unit with the fuel `n` come to all leaves (`fitsTree`). The conditions of
the steps below rest on what is *not* in a unit, so a step leaves a unit alone if a walk could have missed something. -/
def fitsUnit (tu : TransUnit) (n : Nat := treeFuel) : Bool := tu.all fun e => fitsTree n e.tree

/-- The function whose declarator has an empty list, with `false`, or `(void)`, with `true` (§6.7.6.3p10, p14). -/
def Declarator.noPars : Declarator → Option (String × Bool)
  | .mk _ (.func (.ident f) [] false) => some (f, false)
  | .mk _ (.func (.ident f) [.mk [.prim "void"] (.mk [] .none)] false) => some (f, true)
  | _ => none

/-! ## Objects of thread storage duration

An object that is declared with `_Thread_local` has thread storage duration: each
thread has its own, whose lifetime is the execution of the thread (§6.2.4p4). A
program of safecc has the one thread that runs `main`, so such an object is one
of static storage duration (§6.2.4p3), and the declarations say the same without
the specifier. All that is left are constraints, which hold of the unit if
`threadUnit` drops it:
* it stands alone or with `static` or `extern`, in a block with one of these, in
  the declaration of an object, no parameter (§6.7.1p2 to p4, §6.7.6.3p2);
* all declarations of an object with linkage have it (§6.7.1p3; for those of other
  units see `threadMixed`);
* the address of such an object is no address constant (§6.6p9), so no
  initializer of an object with static or thread storage duration names it
  (§6.7.9p4).
The elaborator checks them where a unit stays as it is. -/

/-- Whether declaration specifiers have `_Thread_local` (§6.7.1). -/
def threadSpecs (ss : List Spec) : Bool := ss.any fun
  | .storage k => k == "_Thread_local"
  | _ => false

/-- The storage-class specifiers other than `_Thread_local`, and whether that is
there once. -/
def threadRest (ss : List Spec) : List String × Bool :=
  let st := ss.filterMap fun
    | .storage k => some k
    | _ => none
  (st.filter (· != "_Thread_local"), st.count "_Thread_local" == 1)

/-- The identifier of a declaration with `_Thread_local`, at file scope if `file`,
that meets the constraints on it alone (§6.7.1p2, p3), but that it is of an
object. -/
def threadDecl (file : Bool) : Decl → Option String
  | .decl ss [⟨d, _⟩] =>
    let (st, once) := threadRest ss
    if once && (st == ["static"] || st == ["extern"] || file && st.isEmpty) then d.name? else none
  | _ => none

/-- The declaration without `_Thread_local`, if it is one of `threadDecl`. -/
def Decl.dropThread (file : Bool) (d : Decl) : Decl :=
  match threadDecl file d, d with
  | some _, .decl ss ds => .decl (ss.filter fun
      | .storage k => k != "_Thread_local"
      | _ => true) ds
  | _, _ => d

mutual
/-- `f` on the declarations in the blocks of a statement, but for that of a `for`
statement. -/
def Stmt.mapD (f : Decl → Decl) : Stmt → Stmt
  | .labeled l s => .labeled l (s.mapD f)
  | .case e s => .case e (s.mapD f)
  | .default s => .default (s.mapD f)
  | .compound items => .compound (BlockItem.mapD f items)
  | .ifThen c t => .ifThen c (t.mapD f)
  | .ifElse c t e => .ifElse c (t.mapD f) (e.mapD f)
  | .switch c s => .switch c (s.mapD f)
  | .while c s => .while c (s.mapD f)
  | .doWhile s c => .doWhile (s.mapD f) c
  | .for i c st s => .for i c st (s.mapD f)
  | .forDecl d c st s => .forDecl d c st (s.mapD f)
  | s => s

def BlockItem.mapD (f : Decl → Decl) : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is => .decl l (f d) :: BlockItem.mapD f is
  | .stmt l s :: is => .stmt l (s.mapD f) :: BlockItem.mapD f is
end

mutual
/-- The declarations in the blocks of a statement, but for that of a `for`
statement. -/
def Stmt.blockDecls : Stmt → List Decl
  | .labeled _ s | .case _ s | .default s | .ifThen _ s | .switch _ s | .while _ s | .doWhile s _
  | .for _ _ _ s | .forDecl _ _ _ s => s.blockDecls
  | .ifElse _ t e => t.blockDecls ++ e.blockDecls
  | .compound items => BlockItem.blockDecls items
  | .expr _ | .goto _ | .continue | .break | .return _ => []

def BlockItem.blockDecls : List BlockItem → List Decl
  | [] => []
  | .decl _ d :: is => d :: BlockItem.blockDecls is
  | .stmt _ s :: is => s.blockDecls ++ BlockItem.blockDecls is
end

/-- The declarations of an external declaration: itself, with `true`, or those in
the blocks of the function. -/
def ExtDecl.allDecls : ExtDecl → List (Bool × Decl)
  | .fn _ _ _ _ body => (BlockItem.blockDecls body).map (false, ·)
  | .decl _ d => [(true, d)]

/-- Whether the declaration, at file scope if `file`, is one of an identifier that
may have linkage and be an object (§6.2.2p3 to p6), with or without
`_Thread_local`, and of which. -/
def linkedObj (file : Bool) : Decl → Option String
  | .decl ss [⟨d, _⟩] =>
    let st := (threadRest ss).1
    if file && !st.contains "typedef" || st.contains "extern" then d.name? else none
  | _ => none

/-- Whether the initializer of the declaration, at file scope if `file`, is that
of an object with static or thread storage duration and names one of `xs`, but for
the operands of `sizeof`, which are not evaluated (§6.5.3.4p2). -/
def initNames (xs : List String) (file : Bool) : Decl → Bool
  | .decl ss [⟨_, some i⟩] =>
    (file || ss.any fun
      | .storage k => k == "static"
      | _ => false) &&
    let t := (i.mapE fun
      | .sizeofE _ => .const (.int 1 .int)
      | e => e).tree
    xs.any fun x => namesTree x treeFuel t
  | _ => false

/-! ## Declarations with linkage in a block

A function that is declared in a block, and an object that is declared there
with `extern`, have linkage (§6.2.2p4, p5): they are the function or the object
that a declaration of the same identifier at file scope would declare. So such a
declaration may as well be at file scope, before the function that has it, if
the identifier means nothing else there, as `hoistUnit` puts it.
* The function declares neither the identifier nor one that the declaration
  names as anything else (`redeclares`, §6.2.1p4).
* The larger scope makes no use of the identifier valid that has no declaration
  of it in scope: where it is not declared at file scope before, everything in
  the function that names it is in the scope of such a declaration, and the first
  external declaration after the function that does declares it, but for functions
  with such declarations of their own. -/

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

/-- The identifier that an external declaration with one declarator declares
(§6.7.6), but for the constants of an enumeration. -/
def ExtDecl.name? : ExtDecl → Option String
  | .fn _ _ d _ _ | .decl _ (.decl _ [⟨d, _⟩]) => d.name?
  | _ => none

/-- The declaration specifiers of an external declaration (§6.7). -/
def ExtDecl.specs : ExtDecl → List Spec
  | .fn _ ss _ _ _ | .decl _ (.decl ss _) => ss
  | .decl _ (.assert ..) => []

mutual
/-- The declarator without the identifiers that it and its parameters declare,
and without `register`, on which no type depends (§6.7.6.3p15). -/
def Declarator.unname : Declarator → Declarator
  | .mk ptrs d => .mk ptrs d.unname

def DirectDecl.unname : DirectDecl → DirectDecl
  | .none | .ident _ => .none
  | .paren d => .paren d.unname
  | .array d q s => .array d.unname q s
  | .func d ps v => .func d.unname (Param.unnames ps) v

def Param.unnames : List Param → List Param
  | [] => []
  | .mk ss d :: ps => .mk (ss.filter fun | .storage k => k != "register" | _ => true) d.unname :: Param.unnames ps
end

/-- How the source writes the type that the specifiers `ss` and the declarator
`d` give, without the storage-class specifiers `extern` and `static` and the
alignment specifiers, which are no part of a type (§6.7.5p6): where two are the
same, and the identifiers in them mean the same, the types are. -/
def typeText (ss : List Spec) (d : Declarator) : String :=
  (Spec.list .declarationSpecifiers (ss.filter fun
    | .storage k => k != "extern" && k != "static"
    | .alignasT _ | .alignasE _ => false
    | _ => true)).render ++ d.unname.tree.render

/-- `typeText` of an external declaration with one declarator. -/
def ExtDecl.typeText : ExtDecl → Option String
  | .fn _ ss d [] _ | .decl _ (.decl ss [⟨d, _⟩]) => some (Ast.typeText ss d)
  | _ => none

mutual
/-- The statement without what is in the scope of a declaration for which `p` holds in one of its blocks: from the declaration to the end of the
block, or of the `for` statement (§6.2.1p4, p7, §6.8.5p5). -/
def Stmt.beyond (p : Decl → Bool) : Stmt → Stmt
  | .labeled l s => .labeled l (s.beyond p)
  | .case e s => .case e (s.beyond p)
  | .default s => .default (s.beyond p)
  | .compound items => .compound (BlockItem.beyond p items)
  | .ifThen c t => .ifThen c (t.beyond p)
  | .ifElse c t e => .ifElse c (t.beyond p) (e.beyond p)
  | .switch c s => .switch c (s.beyond p)
  | .while c s => .while c (s.beyond p)
  | .doWhile s c => .doWhile (s.beyond p) c
  | .for i c st s => .for i c st (s.beyond p)
  | .forDecl d c st s => if p d then .compound [] else .forDecl d c st (s.beyond p)
  | s => s

def BlockItem.beyond (p : Decl → Bool) : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is => if p d then [] else .decl l d :: BlockItem.beyond p is
  | .stmt l s :: is => .stmt l (s.beyond p) :: BlockItem.beyond p is
end

/-- Whether all that names `x` in a function with the specifiers and parameters
`ps` and the body `body` is in the scope of a declaration of it with linkage in a
block (`BlockItem.beyond`). -/
def linkScope (x : String) (ps : List Tree) (body : List BlockItem) : Bool :=
  !(ps ++ BlockItem.trees (BlockItem.beyond (linkDecl · == some x) body)).any (namesTree x treeFuel)

/-- The declarations with linkage in the blocks of the functions of a unit: the
number of the function, the line, the declaration and the identifier. -/
def unitLinks (tu : TransUnit) : List (Nat × Nat × Decl × String) :=
  tu.zipIdx.flatMap fun
    | (.fn _ _ _ _ body, i) => (BlockItem.linkDecls body).map (i, ·)
    | (.decl .., _) => []

/-- Whether the declarations `ds` of the identifier `x` (`unitLinks`) may go from
the blocks of the unit `tu`, and which has to be at file scope then, and before
which external declaration.
* All declarations of `x` with linkage write the same type (`typeText`), so that
  none changes the type that another gives it (§6.2.7p4), in whatever scope.
* The identifiers in it, and `x`, mean the same in the functions as at file
  scope, and the tags are those of declarations at file scope before
  (§6.2.1p4, §6.7.2.3p8).
* The scope of `x` is no larger to any effect: up to the declaration of `x` at
  file scope, all that names `x` are functions where it is in the scope of such a
  declaration (`linkScope`). -/
def hoistable (tu : TransUnit) (x : String) (ds : List (Nat × Nat × Decl × String)) :
    Option (Option (Nat × ExtDecl)) :=
  match ds with
  | (i, l, .decl ss [⟨d, none⟩], _) :: _ =>
    let t := (Decl.decl ss [⟨d, none⟩]).tree
    let file := tu.zipIdx.filter fun (e, _) => e.name? == some x
    let p := (file.head?.map (·.2)).getD tu.length
    let tags := (tu.take i).flatMap fun e => tagsTree false true treeFuel (Spec.list .declarationSpecifiers e.specs)
    if ds.all (fun
          | (_, _, .decl ss' [⟨d', none⟩], _) => typeText ss' d' == typeText ss d &&
            -- no function specifier, whose meaning the scope decides (§6.7.4p7),
            -- and no alignment specifier
            ss'.all (fun
              | .func _ | .alignasT _ | .alignasE _ => false
              | _ => true)
          | _ => false) &&
        file.all (fun (e, _) => e.typeText == some (typeText ss d)) &&
        -- `x` is no constant of an enumeration at file scope
        tu.all (fun e => e.name? == some x ||
          !redeclares false x treeFuel (Spec.list .declarationSpecifiers e.specs)) &&
        (tagsTree false false treeFuel t).all tags.contains &&
        ds.all (fun (j, _) => match tu[j]? with
          | some (.fn _ _ fd _ body) =>
            let ts := fd.paramTrees ++ BlockItem.trees (BlockItem.dropLinks [x] body)
            (identsTree treeFuel t).all fun y =>
              -- a parameter has the scope of the prototype (§6.2.1p4)
              (y != x && (identsTree treeFuel t).count y == 1 && redeclares false y treeFuel d.tree ||
                !ts.any (redeclares false y treeFuel)) && !ts.any (redeclares true y treeFuel)
          | _ => false) &&
        (tu.take p).all (fun
          | .fn _ fs fd _ body =>
            linkScope x [Spec.list .declarationSpecifiers fs, fd.tree] body
          | e => !namesTree x treeFuel e.tree) then
      some (if i < p then some (i, .decl l (.decl ss [⟨d, none⟩])) else none)
    else none
  | _ => none

/-- The translation unit with the declarations with linkage in the blocks of its
functions at file scope (`hoistable`). -/
def hoistExts (tu : TransUnit) (ls : List (Nat × Nat × Decl × String)) : TransUnit :=
  let hs := ((ls.map (·.2.2.2)).eraseDups.filterMap fun x =>
    (hoistable tu x (ls.filter (·.2.2.2 == x))).map (x, ·))
  let xs := hs.map (·.1)
  tu.zipIdx.flatMap fun (e, j) =>
    hs.filterMap (fun (_, h) => h.bind fun (i, d) => if i == j then some d else none) ++ [match e with
      | .fn l ss d kr body => .fn l ss d kr (BlockItem.dropLinks xs body)
      | e => e]

/-- The translation unit with its declarations with linkage at file scope
(`hoistExts`), if it has one declarator in each declaration (`extSingle`). -/
def hoistUnit (tu : TransUnit) : TransUnit :=
  match unitLinks tu with
  | [] => tu
  | ls => if tu.all extSingle && fitsUnit tu then hoistExts tu ls else tu

/-- A unit without a declaration with linkage in a block is its own
`hoistUnit`. -/
theorem hoistUnit_same {tu : TransUnit} (h : unitLinks tu = []) : hoistUnit tu = tu := by
  rw [hoistUnit, h]

theorem hoistUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : hoistUnit tu = tu := by
  unfold hoistUnit; split <;> simp [h]

/-! ## Functions that are only declared

A header declares many functions that a program does not use. A declaration of a function that the unit neither defines nor uses in an expression
(§6.9p5) does nothing but to give the identifier a type, so no execution depends on it (§6.7p5). What such a declaration has to meet are constraints on its type,
and a typedef of the same declarator has to meet the same ones (§6.7.6.3p2 to p4, §6.7p3): `int f(const char *s);` becomes
`typedef int f:idle(const char *s);`, by a name that no source has.
* The unit declares the identifier as nothing else at file scope, and does not refer to the function (`ExtDecl.harmless`): a member, a tag, a parameter or an
  object of a block may have the same identifier (§6.2.3p1, §6.2.1p4).
* All declarations of the function write the same type (`typeText`), and all or none have `static` (§6.2.2p7): a typedef name may be declared again only
  with the same type (§6.7p3), a function with a compatible one (§6.7p4).
* `_Noreturn` says something of the function and nothing of its type (§6.7.4p8), so it is left out. A declaration with `inline` stays as it is, for such a
  function has to be defined in the unit (§6.7.4p7), and so does one with an alignment specifier (§6.7.5p2) or an empty list (§6.7.6.3p14).
* For the ellipsis stands a parameter of type `int`: there has to be another parameter before both (§6.7.6p1, §6.7.6.3p10). `f(void, ...)` stays, for the message.
A program of several units may define the function in another. That the types agree there (§6.2.7p2) is then not checked where this unit does not use it. -/

/-- The function that an external declaration declares with a parameter type list (§6.7.6.3), where `idleUnit` may write the declaration as a typedef. -/
def ExtDecl.idleProto : ExtDecl → Option String
  | .decl _ (.decl ss [⟨.mk _ (.func (.ident f) ps@(_ :: _) v), none⟩]) =>
    if f != "main" && !(v && ps.any fun
        | .mk [.prim "void"] (.mk [] .none) => true
        | _ => false) && ss.all (fun
        | .storage k => k == "extern" || k == "static"
        | .func k => k == "_Noreturn"
        | .alignasT _ | .alignasE _ => false
        | _ => true) && ss.countP (fun
        | .storage _ => true
        | _ => false) ≤ 1 then some f else none
  | _ => none

/-- The parameter without `register`, if that is its only storage-class specifier (§6.7.6.3p2): no type depends on it (§6.7.6.3p15). -/
def Param.unregister : Param → Param
  | .mk ss d =>
    if ss.countP (fun
      | .storage _ => true
      | _ => false) == 1 then .mk (ss.filter fun
      | .storage k => k != "register"
      | _ => true) d else .mk ss d

/-- The declaration of the function `f` as a typedef. -/
def ExtDecl.idle (f : String) : ExtDecl → ExtDecl
  | .decl l (.decl ss [⟨.mk q (.func (.ident _) ps v), i⟩]) =>
    .decl l (.decl (.storage "typedef" :: ss.filter fun
      | .storage _ | .func _ => false
      | _ => true) [⟨.mk q (.func (.ident (f ++ ":idle")) (ps.map Param.unregister ++ (if v then [.mk [.prim "int"] (.mk [] .none)] else [])) false), i⟩])
  | e => e

/-- Whether the tree refers to an ordinary identifier `x` or may do so: not where a declarator declares it (§6.7.6), nor as a tag, nor as a
member after `.` or `->` (§6.2.3p1). -/
def refersTree (x : String) : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf (.ident y) => y == x
  | _ + 1, .leaf _ => false
  | n + 1, .node y kids =>
    let name := y == .directDeclarator || y == .structOrUnionSpecifier || y == .enumSpecifier
    ((none :: kids.map some).zip kids).any fun (prev, k) =>
      !(match prev, k with
        | some (.leaf (.punct ".")), _ | some (.leaf (.punct "->")), _ => true
        | _, .leaf (.ident _) => name
        | _, _ => false) && refersTree x n k

/-- Whether an external declaration leaves the function `f` of file scope alone: it declares another identifier, and what it names `f` is
a parameter, or in the scope of a declaration of a block (§6.2.1p4). If it is not, the function is used and not defined, so that the program is
rejected in any case (§6.9p5). -/
def ExtDecl.harmless (f : String) : ExtDecl → Bool
  | .fn _ ss d _ body =>
    d.name? != some f && !refersTree f treeFuel (Spec.list .declarationSpecifiers ss) &&
      (d.paramTrees.any (redeclares false f treeFuel) || !(d.tree :: BlockItem.trees (BlockItem.beyond (fun
        | .decl _ [⟨d, _⟩] => d.name? == some f
        | _ => false) body)).any (refersTree f treeFuel))
  | e => e.name? != some f && !refersTree f treeFuel e.tree

/-- The functions that the unit only declares, all with the same type, and does not refer to elsewhere. -/
def idleFns (tu : TransUnit) : List String :=
  let defined := tu.filterMap fun
    | .fn _ _ d _ _ => d.name?
    | _ => none
  match (tu.filterMap ExtDecl.idleProto).filter (!defined.contains ·) with
  | [] => []
  | fs =>
    -- the identifiers of the unit, but for those that these declarations declare
    let xs := Std.HashSet.ofList (tu.flatMap fun e =>
      let ys := identsTree treeFuel e.tree
      match e.idleProto with
      | some f => ys.erase f
      | none => ys)
    let ts := tu.filterMap fun e => e.idleProto.map fun f => (f, e.typeText, e.specs.any fun
      | .storage k => k == "static"
      | _ => false)
    -- those of two types or linkages
    let bad := ((Std.HashSet.ofList ts).toList.foldl (fun (seen, bad) (f, _) =>
      if seen.contains f then (seen, bad.insert f) else (seen.insert f, bad)) (({} : Std.HashSet String), ({} : Std.HashSet String))).2
    let links := (unitLinks tu).map (·.2.2.2)
    fs.filter fun f => !bad.contains f && (!xs.contains f || !links.contains f && tu.all fun e => e.idleProto == some f || e.harmless f)

/-- The translation unit with typedefs for the declarations of its functions `idleFns`, if it has one declarator in each
declaration (`extSingle`) and is not too deep (`fitsUnit`). -/
def idleUnit (tu : TransUnit) : TransUnit :=
  match idleFns tu with
  | [] => tu
  | fs =>
    if tu.all extSingle && fitsUnit tu then
      let xs := Std.HashSet.ofList fs
      tu.map fun e => match e.idleProto with
        | some f => if xs.contains f then e.idle f else e
        | none => e
    else tu

/-- A unit without functions that it only declares is its own `idleUnit`. -/
theorem idleUnit_same {tu : TransUnit} (h : idleFns tu = []) : idleUnit tu = tu := by
  rw [idleUnit, h]

theorem idleUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : idleUnit tu = tu := by
  unfold idleUnit; split <;> simp [h]

/-! ## Pointers to a structure that is completed later

`static struct node *head; struct node { ... };` declares a pointer to a type that is incomplete there (§6.2.5p22), which is allowed (§6.7.2.3p4, p5).
The type is the same one after its definition (§6.7.2.3p4), so the declaration may stand behind that as well, where the type is complete, if nothing in
between names the identifier: its scope only begins later (§6.2.1p7), and the object lives throughout the execution in any case (§6.2.4p3). In its place stays a
declaration of the tag, `struct node;`, whose scope has to begin there (§6.7.2.3p8).
* The object is a pointer or an array of pointers, by the declarator: an object of the structure type itself stays, as the
  behaviour is undefined if it has internal linkage and its type is incomplete there (§6.9.2p3).
* An initializer names nothing, as `0` and the expansion of `NULL`. -/

/-- The declarator without its arrays: whether it declares an identifier or an array, by no parentheses and no function declarator. -/
def DirectDecl.arrays : DirectDecl → Bool
  | .ident _ => true
  | .array d _ _ => d.arrays
  | _ => false

/-- The tags of the structures and unions that the declaration specifiers name, by themselves or by the typedef names `al` (§6.7.8p3). -/
def specsNamed (al : List (String × List String)) (ss : List Spec) : List String :=
  ss.flatMap fun
    | .suRef _ x => [x]
    | .typedefName y => (al.lookup y).getD []
    | _ => []

/-- The tags whose types an external declaration defines in its specifiers (§6.7.2.1p8). -/
def ExtDecl.defTags (e : ExtDecl) : List String :=
  tagsTree true true treeFuel (Spec.list .declarationSpecifiers e.specs)

/-- The identifier of an object that `laterUnit` may declare later, and the tags that the declaration names. -/
def ExtDecl.pointsTo (al : List (String × List String)) : ExtDecl → Option (String × List String)
  | .decl _ (.decl ss [⟨.mk (p :: ps) d, i⟩]) =>
    if d.arrays && ss.all (fun
        | .storage k => k == "extern" || k == "static"
        | .qual _ | .suRef .. | .typedefName _ => true
        | _ => false) && (tagsTree false false treeFuel (Declarator.mk (p :: ps) d).tree).isEmpty &&
        i.all fun i => (identsTree treeFuel i.tree).isEmpty then
      (Declarator.mk (p :: ps) d).name?.map (·, specsNamed al ss) else none
  | _ => none

/-- The typedef names of `al`, with that of an external declaration. -/
def ExtDecl.alias (al : List (String × List String)) : ExtDecl → List (String × List String)
  | .decl _ (.decl (.storage "typedef" :: ss) [⟨d, none⟩]) =>
    match d.name? with
    | some x => (x, specsNamed al ss) :: al
    | none => al
  | _ => al

/-- Which external declarations go behind which others: those that declare a pointer to a type that is defined behind them. The first of the unit has the
number `i`; the tags `defs` are defined before it, and `al` are the typedef names. -/
def laterMoves (i : Nat) (defs : List String) (al : List (String × List String)) : TransUnit → List (Nat × Nat)
  | [] => []
  | e :: rest =>
    (match e.pointsTo al with
      | some (x, tags) =>
        match tags.filter (!defs.contains ·) with
        | [] => []
        | ts =>
          let js := ts.map fun t => rest.findIdx? fun e => e.defTags.contains t
          let j := js.foldl (fun n j => max n (j.getD 0)) 0
          if js.all (·.isSome) && !(rest.take (j + 1)).any fun e => (identsTree treeFuel e.tree).contains x then [(i, i + 1 + j)] else []
      | none => []) ++ laterMoves (i + 1) (e.defTags ++ defs) (e.alias al) rest

/-- The declarations of the tags that the specifiers of an external declaration name (§6.7.2.3p7). -/
def ExtDecl.tagDecls : ExtDecl → TransUnit
  | .decl l (.decl ss _) => ss.filterMap fun
    | .suRef u x => some (.decl l (.decl [.suRef u x] []))
    | _ => none
  | _ => []

/-- The translation unit with its pointers to a type that is completed later declared after that (`laterMoves`), if it has one declarator in each
declaration (`extSingle`) and is not too deep (`fitsUnit`). -/
def laterUnit (tu : TransUnit) : TransUnit :=
  match laterMoves 0 [] [] tu with
  | [] => tu
  | ms =>
    if tu.all extSingle && fitsUnit tu then
      tu.zipIdx.flatMap fun (e, k) =>
        (if ms.any (·.1 == k) then e.tagDecls else [e]) ++ (ms.filter (·.2 == k)).filterMap fun m => tu[m.1]?
    else tu

/-- A unit without such a pointer is its own `laterUnit`. -/
theorem laterUnit_same {tu : TransUnit} (h : laterMoves 0 [] [] tu = []) : laterUnit tu = tu := by
  rw [laterUnit, h]

theorem laterUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : laterUnit tu = tu := by
  unfold laterUnit; split <;> simp [h]

/-! ## What the declarations at file scope say of types -/

/-- What the external declarations up to one say of types. -/
structure Known where
  /-- The tags of structures, unions and enumerations (§6.7.2.3). -/
  tags : List String := []
  /-- The tags of those that are defined, so complete. -/
  defs : List String := []
  /-- The typedef names of scalar types (§6.2.5p21). -/
  scal : List String := []
  /-- The typedef names of complete object types (§6.2.5p1). -/
  compl : List String := []

mutual
/-- The type derivation next to the identifier of a declarator (§6.7.6p3), or
`k`: 1 for a pointer, 2 for an array, 3 for a function. -/
def Declarator.near (k : Nat) : Declarator → Nat
  | .mk ptrs d => d.near (if ptrs.isEmpty then k else 1)

def DirectDecl.near (k : Nat) : DirectDecl → Nat
  | .none | .ident _ => k
  | .paren d => d.near k
  | .array d _ _ => d.near 2
  | .func d _ _ => d.near 3
end

/-- Whether the declaration specifiers `ss` and the declarator, that of a
parameter with `par`, declare an object of scalar type (§6.2.5p21): a parameter
of array or function type is a pointer (§6.7.6.3p7, p8). -/
def Known.scalar (k : Known) (par : Bool) (ss : List Spec) (d : Declarator) : Bool :=
  ss.all (fun
    | .func _ | .alignasT _ | .alignasE _ => false
    | _ => true) &&
  match d.near 0 with
  | 0 => ss.all fun
    | .prim p => p != "void"
    | .qual _ | .storage _ | .enumRef _ => true
    | .typedefName x => k.scal.contains x
    | _ => false
  | 1 => true
  | _ => par

/-- Whether the specifiers `ss` name a complete object type (§6.2.5p1). -/
def Known.base (k : Known) (ss : List Spec) : Bool := ss.all fun
  | .prim p => p != "void"
  | .qual _ | .storage _ | .su .. | .enum .. => true
  | .suRef _ x | .enumRef x => k.defs.contains x
  | .typedefName x => k.compl.contains x
  | _ => false

mutual
/-- Whether the declarator applies its derivations to types that they may be
applied to, where the type of the specifiers is complete if `c`, a function type
if `f` and an array type if `a`: an array has elements of a complete object type
(§6.7.6.2p1), a function returns neither a function nor an array (§6.7.6.3p1),
and `restrict` is for a pointer to an object type (§6.7.3p2). -/
def Declarator.wf (c f a : Bool) : Declarator → Bool
  | .mk [] d => d.wf c f a
  | .mk (q :: _) d => !(f && q.contains "restrict") && d.wf true false false

def DirectDecl.wf (c f a : Bool) : DirectDecl → Bool
  | .none | .ident _ => true
  | .paren d => d.wf c f a
  | .array d _ s => c && !f && d.wf s.isSome false true
  | .func d _ _ => !f && !a && d.wf false true false
end

/-- What is known after the external declaration `e` too. -/
def Known.add (k : Known) (e : ExtDecl) : Known :=
  let t := Spec.list .declarationSpecifiers e.specs
  let k := { k with tags := tagsTree false true treeFuel t ++ k.tags, defs := tagsTree true true treeFuel t ++ k.defs }
  match e with
  | .decl _ (.decl ss [⟨d, none⟩]) =>
    if ss.any (fun | .storage "typedef" => true | _ => false) then
      let x := d.name?.toList
      let full := match d with
        | .mk _ (.ident _) | .mk _ (.array (.ident _) _ (some _)) => true
        | _ => false
      { k with
        scal := if k.scalar false ss d then x ++ k.scal else k.scal
        compl := if k.scalar false ss d || full && k.base ss && d.near 0 != 1 then x ++ k.compl else k.compl }
    else k
  | _ => k

/-- What the declarations `tu` say of types. -/
def Known.of (tu : TransUnit) : Known := tu.foldl Known.add {}

/-! ## Arrays that are completed later

`extern int t[]; ... t[1] ... int t[2] = {1, 2};` declares an array of unknown size, uses it, and completes its type with a later declaration
(§6.2.5p22, §6.2.7p4). `int t[];` alone, a tentative definition, has the composite type at the end of the unit, and with that one element (§6.9.2p2, p5).
Where an expression names the array, it is converted to a pointer to its first element (§6.3.2.1p3), which does not depend on the size. So the first
declaration may give the size as well: that is `dimUnit`. The later declarations have to be compatible with it as before (§6.7p4, §6.7.6.2p6).
* The array is not converted as the operand of `sizeof` and `&` (§6.3.2.1p3). `sizeof` of the incomplete type violates a constraint (§6.5.3.4p1), and so
  does arithmetic on a pointer to it (§6.5.6p2). So no such operand names the array up to the declaration that completes it, with its initializer
  (`ExtDecl.measures`).
* The size that a later declaration writes names nothing, so it means the same earlier. If an initializer determines it (§6.7.9p22), the size is
  the number of the items in the list, where each is certainly for one element (`Init.count?`).
* No block declares the array with linkage: the type there may be another one (§6.2.7p4).
* No declaration without a size has `static`: the type of a tentative definition with internal linkage has to be complete (§6.9.2p3), or the
  behaviour is undefined. The compiler takes such a declaration, but the semantics gives it no meaning. -/

/-- The identifier of an array next to it in a declarator, and the size in that array declarator (§6.7.6.2). -/
def DirectDecl.firstDim : DirectDecl → Option (String × Option Expr)
  | .array (.ident x) _ n => some (x, n)
  | .array d _ _ => d.firstDim
  | _ => Option.none

/-- The declarator with the size `n` there. -/
def DirectDecl.withDim (n : Expr) : DirectDecl → DirectDecl
  | .array (.ident x) q _ => .array (.ident x) q (some n)
  | .array d q m => .array (d.withDim n) q m
  | d => d

/-- The array that an external declaration declares, its first size and its initializer. -/
def ExtDecl.array : ExtDecl → Option (String × Option Expr × Option Init)
  | .decl _ (.decl ss [⟨.mk _ d, i⟩]) =>
    if ss.any (fun
      | .storage k => k != "extern" && k != "static"
      | _ => false) then none else d.firstDim.map fun (x, n) => (x, n, i)
  | _ => none

/-- An expression without parentheses around it (§6.5.1p5). -/
def Expr.bare : Expr → Expr
  | .paren e => e.bare
  | e => e

/-- Whether an operand of `sizeof` or `&` in the external declaration is `x`, in parentheses or not (§6.3.2.1p3). -/
def ExtDecl.measures (x : String) : ExtDecl → Bool :=
  someX (fun
    | .sizeofE e | .unary "&" e => match e.bare with
      | .ident y => y == x
      | _ => false
    | _ => false) fun _ => false

/-- The number of elements that an initializer gives an array of unknown size (§6.7.9p22), if the items of the list are certainly for one element each:
none has a designator, and each has braces of its own (§6.7.9p20), or the elements, with the declaration specifiers `ss` and the pointers `q`, are
scalars and the item is no string literal, which could be for the whole array (§6.7.9p14), unless they are pointers. -/
def Init.count? (k : Known) (ss : List Spec) (q : List (List String)) (one : Bool) : Init → Option Nat
  | .list items _ =>
    if !items.isEmpty && items.all (fun
        | .mk [] (.list ..) => true
        | .mk [] (.expr e) => one && k.scalar false ss (.mk q (.ident "")) && (!q.isEmpty || match e.bare with
          | .string _ => false
          | _ => true)
        | _ => false) then some items.length else none
  | .expr _ => none

/-- The size that an external declaration gives the array it declares, if `dimUnit` may write it in another declaration. -/
def ExtDecl.dim? (k : Known) : ExtDecl → Option Expr
  | .decl l (.decl ss [⟨.mk q d, i⟩]) =>
    match (ExtDecl.decl l (.decl ss [⟨.mk q d, i⟩])).array with
    | some (_, some n, _) => if (identsTree treeFuel n.raw).isEmpty then some n else none
    | some (_, none, some i) =>
      (i.count? k ss q (match d with
        | .array (.ident _) _ _ => true
        | _ => false)).map fun n => .const (.int n .int)
    | _ => none
  | _ => none

/-- Whether an external declaration declares an array without a size and an initializer. -/
def ExtDecl.openArray (e : ExtDecl) : Option String :=
  match e.array with
  | some (x, none, none) => some x
  | _ => none

/-- Whether the declaration specifiers of an external declaration have `static`. -/
def ExtDecl.isStatic (e : ExtDecl) : Bool := e.specs.any fun
  | .storage k => k == "static"
  | _ => false

/-- The arrays that the unit declares first without a size, and the size that they get. -/
def openArrays (tu : TransUnit) : List (String × Expr) :=
  match (tu.filterMap ExtDecl.openArray).eraseDups with
  | [] => []
  | xs =>
    let k := Known.of tu
    let links := (unitLinks tu).map (·.2.2.2)
    xs.filterMap fun x =>
      let ds := tu.zipIdx.filter fun (e, _) => e.name? == some x
      match ds with
      | [] => none
      | (e, i) :: _ =>
        let size := match ds.findSome? fun (e, j) => (e.dim? k).map (·, j) with
          | some r => some r
          | none =>
            -- a tentative definition that nothing completes
            if ds.all (fun (e, _) => e.openArray == some x) && ds.any fun (e, _) => e.specs.all fun
                | .storage _ => false
                | _ => true then some (.const (.int 1 .int), tu.length) else none
        match size with
        | some (n, j) =>
          if e.openArray == some x && ds.all (fun (e, _) => e.openArray != some x || !e.isStatic) && !links.contains x && !((tu.drop i).take (j + 1 - i)).any (·.measures x) then some (x, n) else none
        | none => none

/-- The external declaration with the sizes `xs` for the arrays that it declares without one. -/
def ExtDecl.withDim (xs : List (String × Expr)) (e : ExtDecl) : ExtDecl :=
  match e.openArray.bind (xs.lookup ·), e with
  | some n, .decl l (.decl ss [⟨.mk q d, i⟩]) => .decl l (.decl ss [⟨.mk q (d.withDim n), i⟩])
  | _, _ => e

/-- The translation unit with sizes for its `openArrays`, if it has one declarator in each declaration (`extSingle`) and is not too deep (`fitsUnit`). -/
def dimUnit (tu : TransUnit) : TransUnit :=
  match openArrays tu with
  | [] => tu
  | xs => if tu.all extSingle && fitsUnit tu then tu.map (·.withDim xs) else tu

/-- A unit without such an array is its own `dimUnit`. -/
theorem dimUnit_same {tu : TransUnit} (h : openArrays tu = []) : dimUnit tu = tu := by
  rw [dimUnit, h]

theorem dimUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : dimUnit tu = tu := by
  unfold dimUnit; split <;> simp [h]

/-! ## Functions defined with an identifier list

`int f(a, b) int a; char *b; {...}` defines a function whose type has no prototype (§6.7.6.3p14, §6.9.1p6). `oldUnit`
writes it with one, `int f(int a, char *b) {...}`, and marks its calls (`oldCallee`):
* *The function* is the same: its parameters are the objects that the declarations declare, each of which gets the
  value of its argument converted as by assignment (§6.9.1p10), with a prototype or without.
* *A call* without a prototype in scope is undefined if the number of its arguments is another one than that of the
  parameters, or the promoted type of one is not that of its parameter (§6.5.2.2p6). With a prototype the first is a
  constraint, and the second a conversion (§6.5.2.2p2, p7). So all calls of `f` in the unit have to have the right
  number of arguments, and the mark has the semantics ask for the types (`Elab.oldFits`) and the elaborator make
  a call undefined where they are not right. A call converts the promoted argument to the type of the parameter, which
  is the argument converted to it, as a promotion keeps the value (§6.3.1.1p3, §6.3.1.5p1).
* *Another declaration of `f`* has to be `T f();` at file scope, and gets the same prototype. So all identifiers and
  tags in the types of the parameters have to be declared before the first one, and mean there what they mean in the
  definition (at file scope an identifier has one meaning, §6.7p3).
* *`f` as a value or an operand* has the type, so `f` occurs nowhere but in these calls and declarations.
Other translation units may call `f` without a prototype, with promoted arguments, and their declarations of it have to
be compatible with the promoted types (§6.7.6.3p15). So the parameters of a function that is not `static` have to have
types that are their own promotions, unless the program has no other unit (`solo`). -/

/-- The parameters that the declarations `kr` declare for the identifier list `ids`, in the order of the list, if they
declare these and nothing else, with no storage-class specifier but `register` and no type of their own (§6.9.1p6),
and no type of one names another. -/
def krParams (ids : List String) (kr : List Decl) : Option (List Param) :=
  let ds := kr.flatMap fun
    | .decl ss ds => if ds.isEmpty then [none] else ds.map fun
      | ⟨d, none⟩ => some (ss, d)
      | _ => none
    | _ => [none]
  let ok := ds.all fun
    | some (ss, d) =>
      let ys := identsTree treeFuel (Param.mk ss d).tree
      d.name?.any ids.contains && !definesTree treeFuel (Param.mk ss d).tree &&
      (ys.filter ids.contains).length == 1 &&
      ss.all fun
        | .storage k => k == "register"
        | .func _ | .alignasT _ | .alignasE _ => false
        | _ => true
    | none => false
  if ok && ds.length == ids.length && ids.eraseDups.length == ids.length then
    ids.mapM fun x => (ds.findSome? fun
      | some (ss, d) => if d.name? == some x then some (Param.mk ss d) else none
      | none => none)
  else none

/-- The function that an external declaration defines with an identifier list that is not empty, and its parameters
(`krParams`). -/
def ExtDecl.oldDef : ExtDecl → Option (String × List Param)
  | .fn _ _ (.mk _ (.func (.ident f) ps false)) kr _ =>
    (identList? ps).bind fun ids => (krParams ids kr).map (f, ·)
  | _ => none

/-- Whether an external declaration declares `f` as `T f();` or defines it with an identifier list. -/
def ExtDecl.declsOld (f : String) (e : ExtDecl) : Bool :=
  (e.oldDef.map (·.1)) == some f || match e with
    | .decl _ (.decl _ [⟨d, none⟩]) => d.noPars == some (f, false)
    | _ => false

/-- The external declaration without its declarator. -/
def ExtDecl.noDeclr : ExtDecl → ExtDecl
  | .fn l ss _ kr body => .fn l ss (.mk [] .none) kr body
  | .decl l (.decl ss _) => .decl l (.decl ss [])
  | e => e

/-- Whether the type of a parameter is certainly its own default argument promotion (§6.5.2.2p6): that of a pointer, an
array or a function, a structure or union type, or an arithmetic type of the rank of `int` or a higher one or `double`.
The typedef names `tds` are names of such types. -/
def Param.selfPromoted (tds : List String := []) : Param → Bool
  | .mk ss d => d.near 0 != 0 || ss.all fun
    | .prim p => !["char", "short", "_Bool", "float"].contains p
    | .qual _ | .storage _ | .su .. | .suRef .. | .enum .. | .enumRef _ => true
    | .typedefName x => tds.contains x
    | _ => false

/-- The typedef names that the external declarations declare for types that are certainly their own default argument
promotions (`Param.selfPromoted`, §6.7.8p3). -/
def promotedNames (tu : TransUnit) : List String :=
  tu.foldl (fun tds e => match e with
    | .decl _ (.decl (.storage "typedef" :: ss) [⟨d, _⟩]) =>
      if (Param.mk ss d).selfPromoted tds then d.name?.toList ++ tds else tds
    | _ => tds) []

/-- The functions that `oldUnit` writes with a prototype, and their parameters. `solo` says that the unit is the whole
program. -/
def oldFns (solo : Bool) (tu : TransUnit) : List (String × List Param) :=
  match tu.filterMap ExtDecl.oldDef with
  | [] => []
  | fs =>
    -- the identifiers of the unit without the declarators of these functions and their calls
    let xs := tu.flatMap fun e =>
      let e := if fs.any fun (f, _) => e.declsOld f then e.noDeclr else e
      identsTree treeFuel (e.mapE fun
        | .call (.ident f) as =>
          if fs.any fun (g, ps) => g == f && ps.length == as.length then .call (.const (.int 0 .int)) as
          else .call (.ident f) as
        | e => e).tree
    fs.filter fun (f, ps) =>
      let before := tu.takeWhile fun e => !e.declsOld f
      let k := Known.of before
      !xs.contains f && (tu.filterMap ExtDecl.oldDef).countP (·.1 == f) == 1 &&
      (solo || tu.any (fun e => e.declsOld f && e.isStatic) || ps.all (Param.selfPromoted (promotedNames before))) &&
      ps.all fun p =>
        let t := p.tree
        let tags := tagsTree false false treeFuel t
        tags.all k.tags.contains && (identsTree treeFuel t).all fun y =>
          (match p with | .mk _ d => d.name? == some y) || tags.contains y ||
            before.any fun e => redeclares false y treeFuel e.tree

/-- A parameter without `register`, which in a prototype that is no definition says nothing (§6.7.6.3p2). -/
def Param.noReg : Param → Param
  | .mk ss d => .mk (ss.filter fun
    | .storage _ => false
    | _ => true) d

/-- The declarator of a function with the parameters `ps`. -/
def Declarator.withPars (ps : List Param) : Declarator → Declarator
  | .mk ptrs (.func d _ v) => .mk ptrs (.func d ps v)
  | d => d

/-- The translation unit with prototypes for its functions `oldFns`, and marks at their calls, if it has one declarator
in each declaration (`extSingle`) and is not too deep (`fitsUnit`). -/
def oldUnit (solo : Bool) (tu : TransUnit) : TransUnit :=
  match oldFns solo tu with
  | [] => tu
  | fs =>
    if tu.all extSingle && fitsUnit tu then tu.map fun e =>
      let e : ExtDecl := match (fs.find? fun (f, _) => e.declsOld f), e with
        | some (_, ps), .fn l ss d _ body => .fn l ss (d.withPars ps) [] body
        | some (_, ps), .decl l (.decl ss [⟨d, i⟩]) => .decl l (.decl ss [⟨d.withPars (ps.map Param.noReg), i⟩])
        | _, e => e
      e.mapE fun
        | .call (.ident f) as => if fs.any (·.1 == f) then .call (oldCallee (.ident f)) as else .call (.ident f) as
        | e => e
    else tu

/-- A unit without such a function is its own `oldUnit`. -/
theorem oldUnit_same {solo : Bool} {tu : TransUnit} (h : oldFns solo tu = []) : oldUnit solo tu = tu := by
  rw [oldUnit, h]

theorem oldUnit_multi {solo : Bool} {tu : TransUnit} (h : tu.all extSingle = false) : oldUnit solo tu = tu := by
  unfold oldUnit; split <;> simp [h]

/-- Whether declaration specifiers have `typedef`. -/
def hasTypedef (ss : List Spec) : Bool := ss.any fun
  | .storage k => k == "typedef"
  | _ => false

/-! ## Functions that are defined with an identifier list after a prototype

`void f(short *); ... void f(p) short *p; {...}` declares a function with a prototype and defines it with an identifier
list (§6.9.1p6). `defUnit` writes the definition with the parameters, `void f(short *p) {...}`. The function is the same
(as for `oldUnit`), and its type has the prototype from the first declaration on (§6.2.7p3, p4), so that the calls say
what they said. The two are compatible if the types of the parameters in the prototype are compatible with the promoted
types of those in the definition (§6.7.6.3p15): with the types themselves, as `defUnit` asks that they are their own
promotions. Another definition stays as it is. -/

/-- The function that an external declaration, which is no definition, declares with a prototype that has parameters. -/
def ExtDecl.protoFn : ExtDecl → Option String
  | .decl _ (.decl ss [⟨.mk _ (.func (.ident f) (_ :: _) _), none⟩]) => if hasTypedef ss then none else some f
  | _ => none

/-- The functions whose definitions `defUnit` writes with a prototype. -/
def defFns (tu : TransUnit) : List String :=
  (tu.filterMap ExtDecl.oldDef).filterMap fun (f, ps) =>
    let before := tu.takeWhile fun e => e.oldDef.map (·.1) != some f
    if (tu.filterMap ExtDecl.oldDef).countP (·.1 == f) == 1 && before.any (·.protoFn == some f) &&
      ps.all (Param.selfPromoted (promotedNames before)) then some f else none

/-- The translation unit with prototypes in the definitions of its `defFns`, if it has one declarator in each declaration
(`extSingle`) and is not too deep (`fitsUnit`). -/
def defUnit (tu : TransUnit) : TransUnit :=
  match defFns tu with
  | [] => tu
  | fs =>
    if tu.all extSingle && fitsUnit tu then tu.map fun e =>
      match e.oldDef, e with
      | some (f, ps), .fn l ss d kr body => if fs.contains f then .fn l ss (d.withPars ps) [] body else .fn l ss d kr body
      | _, e => e
    else tu

/-- A unit without such a function is its own `defUnit`. -/
theorem defUnit_same {tu : TransUnit} (h : defFns tu = []) : defUnit tu = tu := by
  rw [defUnit, h]

theorem defUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : defUnit tu = tu := by
  unfold defUnit; split <;> simp [h]

/-! ## Functions that get a prototype later

`int f(); ... f(40, 2) ... int f(int a, int b) {...}` declares a function without a prototype, calls it, and gives it a
prototype later (§6.7.6.3p14). `lateUnit` writes the prototype in the first declaration too, `int f(int a, int b);`, and
has the calls before the later one go through the type that `f` has there, `((int (*)())f)(40, 2)`:
* *The type.* Up to the declaration with a prototype, `f` has the type of its declaration without one (§6.2.7p4), and a
  call is undefined where the promoted arguments do not fit the definition (§6.5.2.2p6). A pointer to the function
  converted to a pointer to that type points to the function still (§6.3.2.3p8), so the call through it is the same.
* *The other declarations of `f`* before are `T f();` at file scope, and `f` occurs nowhere else there: as a value it would
  have the type of the later declaration. From that on its type has the prototype, also after another `T f();`
  (§6.2.7p3, p4).
* *The prototype* says the same where the first declaration stands: the identifiers and tags in the types of its
  parameters are declared before that, and have one meaning at file scope (§6.7p3). The types of the parameters are
  their own promotions, as the two declarations would not be compatible else (§6.7.6.3p15), which is an error.
* *The type name* says the same in the functions with the calls: they declare nothing that it names (§6.2.1p4). -/

/-- The function that an external declaration declares or defines with a parameter type list that has parameters and no
`...` (§6.7.6.3p14), and its parameters. -/
def ExtDecl.typedPars : ExtDecl → Option (String × List Param)
  | .fn _ ss (.mk _ (.func (.ident f) ps false)) [] _ | .decl _ (.decl ss [⟨.mk _ (.func (.ident f) ps false), none⟩]) =>
    if hasTypedef ss || ps.isEmpty || (identList? ps).isSome ||
      (Declarator.mk [] (.func (.ident f) ps false)).noPars.isSome then none else some (f, ps)
  | _ => none

/-- The type of a pointer to the function that an external declaration declares as `T f();`, as a type name. -/
def ExtDecl.barePtr (f : String) : ExtDecl → Option TypeName
  | .decl _ (.decl ss [⟨.mk q (.func (.ident g) [] false), none⟩]) =>
    if f == g && !hasTypedef ss then
      some (.mk (ss.filter fun
        | .storage _ | .func _ => false
        | _ => true) (.mk q (.func (.paren (.mk [[]] .none)) [] false)))
    else none
  | _ => none

/-- The functions that `lateUnit` writes with a prototype, their parameters, and their type before. -/
def lateFns (tu : TransUnit) : List (String × List Param × TypeName) :=
  (tu.filterMap ExtDecl.typedPars).filterMap fun (f, ps) =>
    -- the external declarations before the first one with a prototype, and before the first one of `f`
    let early := tu.takeWhile fun e => (e.typedPars.map (·.1)) != some f
    let before := early.takeWhile fun e => (e.barePtr f).isNone
    (early.findSome? (ExtDecl.barePtr f)).bind fun tn =>
      let k := Known.of before
      let calls := early.filter fun e => !(gatherX (fun
        | .call (.ident g) _ => if g == f then [()] else []
        | _ => []) e).isEmpty
      -- the identifiers up to the prototype without the declarators of `f` and its calls
      let xs := early.flatMap fun e =>
        identsTree treeFuel ((if (e.barePtr f).isSome then e.noDeclr else e).mapE fun
          | .call (.ident g) as => .call (if g == f then .const (.int 0 .int) else .ident g) as
          | e => e).tree
      let t := tn.tree
      if !xs.contains f && (tu.filterMap ExtDecl.oldDef).all (·.1 != f) && ps.all (Param.selfPromoted (promotedNames before)) &&
        (ps.all fun p =>
          let t := p.tree
          let tags := tagsTree false false treeFuel t
          !definesTree treeFuel t && tags.all k.tags.contains && (identsTree treeFuel t).all fun y =>
            (match p with | .mk _ d => d.name? == some y) || tags.contains y ||
              before.any fun e => redeclares false y treeFuel e.tree) &&
        !definesTree treeFuel t &&
        calls.all (fun e =>
          (tagsTree false false treeFuel t).all (fun x => !redeclares true x treeFuel e.tree) &&
          (identsTree treeFuel t).all fun x => !redeclares false x treeFuel e.tree)
      then some (f, ps, tn) else none

/-- The external declarations with prototypes for the functions `fs`, and with the types that these have before at their
calls, up to the first declaration of each with a prototype. -/
def lateExts (fs : List (String × List Param × TypeName)) : TransUnit → List (String × List Param × TypeName) → TransUnit
  | [], _ => []
  | e :: rest, open_ =>
    let open' := match e.typedPars with
      | some (f, _) => open_.filter (·.1 != f)
      | none => open_
    let e' : ExtDecl := match (fs.find? fun (f, _) => (e.barePtr f).isSome), e with
      | some (_, ps, _), .decl l (.decl ss [⟨d, i⟩]) => .decl l (.decl ss [⟨d.withPars (ps.map Param.noReg), i⟩])
      | _, e => e
    (e'.mapE fun
      | .call (.ident f) as => match open'.find? (·.1 == f) with
        | some (_, _, tn) => .call (.paren (.cast tn (.ident f))) as
        | none => .call (.ident f) as
      | e => e) :: lateExts fs rest open'

/-- The translation unit with a prototype in all declarations of its functions `lateFns`, if it has one declarator in each
declaration (`extSingle`) and is not too deep (`fitsUnit`). -/
def lateUnit (tu : TransUnit) : TransUnit :=
  match lateFns tu with
  | [] => tu
  | fs => if tu.all extSingle && fitsUnit tu then lateExts fs tu fs else tu

/-- A unit without such a function is its own `lateUnit`. -/
theorem lateUnit_same {tu : TransUnit} (h : lateFns tu = []) : lateUnit tu = tu := by
  rw [lateUnit, h]

theorem lateUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : lateUnit tu = tu := by
  unfold lateUnit; split <;> simp [h]

/-! ## Leaving out `_Thread_local` -/

/-- Whether the declaration is of an object: its declarator derives no function
type, and its specifiers name none by a typedef (§6.7.1p4). -/
def objDecl (k : List String) : Decl → Bool
  | .decl ss [⟨d, _⟩] => match d.near 0 with
    | 0 => ss.all fun
      | .typedefName x => k.contains x
      | .func _ => false
      | _ => true
    | n => n != 3
  | _ => false

/-- Whether a unit has `_Thread_local` somewhere. -/
def threadAny (tu : TransUnit) : Bool := tu.any (someX (fun _ => false) fun
  | .storage k => k == "_Thread_local"
  | _ => false)

/-- The translation unit without `_Thread_local`, if it has one declarator in each
declaration (`extSingle`) and the constraints on that specifier hold (§6.7.1p2 to
p4, §6.7.9p4): each is in a declaration of `threadDecl`, of an object
(`objDecl`), all declarations of an object with linkage have it, and no
initializer that has to be constant names such an object. -/
def threadUnit (tu : TransUnit) : TransUnit :=
  if threadAny tu && tu.all extSingle then
    let ds := tu.flatMap ExtDecl.allDecls
    let own := ds.filterMap fun (f, d) => threadDecl f d
    let linked := ds.filterMap fun (f, d) => (threadDecl f d).bind fun _ => linkedObj f d
    let bodies := tu.flatMap fun
      | .fn _ _ d _ body => d.paramTrees ++ BlockItem.trees body
      | .decl .. => []
    let k := Known.of tu
    let objs := (k.scal ++ k.compl).filter fun x => !bodies.any (redeclares false x treeFuel)
    let r := tu.map fun
      | .fn l ss d kr body => .fn l ss d kr (BlockItem.mapD (Decl.dropThread false) body)
      | .decl l d => .decl l (d.dropThread true)
    if !threadAny r &&
        ds.all (fun (f, d) => match threadDecl f d with
          | some _ => objDecl objs d
          | none => !(linkedObj f d).any linked.contains) &&
        !ds.any (fun (f, d) => initNames own f d) then r else tu
  else tu

/-- A unit without `_Thread_local` is its own `threadUnit`. -/
theorem threadUnit_same {tu : TransUnit} (h : threadAny tu = false) : threadUnit tu = tu := by
  simp [threadUnit, h]

theorem threadUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : threadUnit tu = tu := by
  simp [threadUnit, h]

/-! ## The order of declaration specifiers

Declaration specifiers may stand in any order (§6.7p1, §6.7.2p2): `const static int k;` and
`struct s { int a; } static g;` declare what they declare with `static` first, which the standard only calls
obsolescent to place elsewhere (§6.11.5). `orderUnit` puts the storage-class specifiers first, in the order they
have, and keeps that of the others: what a specifier defines, a structure or an enumeration, does
not depend on a storage-class specifier before or after it. -/

/-- Whether a specifier is a storage-class specifier (§6.7.1). -/
def Spec.isStorage : Spec → Bool
  | .storage _ => true
  | _ => false

/-- The declaration specifiers with the storage-class specifiers first. -/
def storageFirst (ss : List Spec) : List Spec :=
  ss.filter Spec.isStorage ++ ss.filter (!Spec.isStorage ·)

/-- Whether a storage-class specifier of the declaration stands behind another specifier. -/
def Decl.lateStorage : Decl → Bool
  | .decl ss _ => (ss.dropWhile Spec.isStorage).any Spec.isStorage
  | _ => false

/-- The declaration with its storage-class specifiers first. -/
def Decl.order (d : Decl) : Decl :=
  match d with
  | .decl ss ds => if d.lateStorage then .decl (storageFirst ss) ds else d
  | d => d

/-- `Decl.order` on the declaration, or on those in the blocks of the function. -/
def ExtDecl.order : ExtDecl → ExtDecl
  | .decl l d => .decl l d.order
  | .fn l ss d kr body => .fn l ss d kr (BlockItem.mapD Decl.order body)

/-- Whether a declaration of the unit has a storage-class specifier behind another specifier. -/
def orderAny (tu : TransUnit) : Bool := tu.any fun e => e.allDecls.any (·.2.lateStorage)

/-- The translation unit with the storage-class specifiers of its declarations first, if it has one
declarator in each declaration (`extSingle`). -/
def orderUnit (tu : TransUnit) : TransUnit :=
  if orderAny tu && tu.all extSingle then tu.map ExtDecl.order else tu

/-- A unit that has them first is its own `orderUnit`. -/
theorem orderUnit_same {tu : TransUnit} (h : orderAny tu = false) : orderUnit tu = tu := by
  simp [orderUnit, h]

theorem orderUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : orderUnit tu = tu := by
  simp [orderUnit, h]

/-- An identifier with external linkage that one of the units declares with
`_Thread_local` and another without it (§6.7.1p3), if there is one: the elaborator
does not see the specifier where `threadUnit` left it out. -/
def threadMixed (tus : List TransUnit) : Option String :=
  let units := tus.map fun tu =>
    let ds := tu.flatMap ExtDecl.allDecls
    -- with internal linkage in this unit (§6.2.2p3, p4)
    let own := ds.filterMap fun
      | (true, .decl ss [⟨d, _⟩]) => if (threadRest ss).1.contains "static" then d.name? else none
      | _ => none
    let ext := ds.filterMap fun (f, d) => (linkedObj f d).bind fun x =>
      if own.contains x then none else match d with
        | .decl ss _ => some (x, threadSpecs ss)
        | .assert .. => none
    ext
  let all := units.flatten
  (all.find? fun (x, t) => t && all.contains (x, false)).map (·.1)

/-! ## Declarators in parentheses

"In the declaration `T D1` where D1 has the form `( D )` then *ident* has the type specified by the declaration
`T D`. Thus, a declarator in parentheses is identical to the unparenthesized declarator, but the binding of complicated
declarators may be altered by parentheses" (§6.7.6p6). So `int (max)(int a, int b)` declares what
`int max(int a, int b)` does, and `int (*p)` what `int *p` does. The parentheses in `int (*p)[3]` and
`int (*f)(int)` stay, as what follows them would bind to the identifier without them. -/

mutual
/-- The declarator without the parentheses that may be left out, in the parameters of its function declarators too. -/
def Declarator.unparen : Declarator → Declarator
  | .mk ptrs d =>
    match d.unparen with
    | .paren (.mk qs e) => .mk (ptrs ++ qs) e
    | e => .mk ptrs e

@[inherit_doc Declarator.unparen] def DirectDecl.unparen : DirectDecl → DirectDecl
  | .paren d =>
    match d.unparen with
    | .mk [] e => e
    | d => .paren d
  | .array d q s => .array d.unparen q s
  | .func d ps v => .func d.unparen (Param.unparen ps) v
  | d => d

@[inherit_doc Declarator.unparen] def Param.unparen : List Param → List Param
  | [] => []
  | .mk ss d :: ps => .mk ss d.unparen :: Param.unparen ps
end

mutual
/-- Whether a declarator has parentheses that may be left out (`Declarator.unparen`). -/
def Declarator.hasParen : Declarator → Bool
  | .mk _ (.paren _) => true
  | .mk _ d => d.hasParen

@[inherit_doc Declarator.hasParen] def DirectDecl.hasParen : DirectDecl → Bool
  | .paren (.mk [] _) => true
  | .paren d => d.hasParen
  | .array d _ _ => d.hasParen
  | .func d ps _ => d.hasParen || Param.hasParen ps
  | _ => false

@[inherit_doc Declarator.hasParen] def Param.hasParen : List Param → Bool
  | [] => false
  | .mk _ d :: ps => d.hasParen || Param.hasParen ps
end

/-- The declaration with its declarators without parentheses that may be left out. -/
def Decl.unparen : Decl → Decl
  | .decl ss ds => .decl ss (ds.map fun d => { d with d := d.d.unparen })
  | d => d

/-- Whether a declaration has a declarator that `Decl.unparen` changes. -/
def Decl.hasParen : Decl → Bool
  | .decl _ ds => ds.any (·.d.hasParen)
  | .assert .. => false

/-- Whether the unit has such a declarator, at file scope, in the declarator of a function definition, or in a
declaration of a block. -/
def parenAny (tu : TransUnit) : Bool := tu.any fun
  | .fn _ _ d _ body => d.hasParen || (BlockItem.blockDecls body).any Decl.hasParen
  | .decl _ d => d.hasParen

/-- The translation unit without the parentheses in declarators that may be left out (`Declarator.unparen`), if it has one
declarator in each declaration (`extSingle`). -/
def parenUnit (tu : TransUnit) : TransUnit :=
  if parenAny tu && tu.all extSingle then
    tu.map fun
    | .fn l ss d kr body => .fn l ss d.unparen kr (BlockItem.mapD Decl.unparen body)
    | .decl l d => .decl l d.unparen
  else tu

/-- A unit without such declarators is its own `parenUnit`. -/
theorem parenUnit_same {tu : TransUnit} (h : parenAny tu = false) : parenUnit tu = tu := by
  simp [parenUnit, h]

theorem parenUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : parenUnit tu = tu := by
  simp [parenUnit, h]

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
scalar type in a function in which no operand of `&` names it, but for those that
designate a part of an object or what a pointer points to (`withinTree`), the specifier says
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

/-- Whether the operand of a `&` with the tree `t`, in parentheses or not, is
`E1[E2]`, `E->m`, `E.m` or `*E` (§6.5.2.1, §6.5.2.3, §6.5.3.2). It designates an
element, a member or what a pointer points to, so its address is not that of an
object of scalar type that a declaration declares, although `E` may name one:
`&p->m` does not take the address of the pointer `p` (§6.5.3.2p3). -/
def withinTree : Nat → Tree → Bool
  | 0, _ => false
  | _ + 1, .leaf _ => false
  | n + 1, .node _ [k] => withinTree n k
  | n + 1, .node _ [.leaf (.punct "("), k, .leaf (.punct ")")] => withinTree n k
  | _ + 1, .node .postfixExpression (_ :: .leaf (.punct p) :: _) => p == "[" || p == "." || p == "->"
  | _ + 1, .node .unaryExpression [.node .unaryOperator [.leaf (.punct "*")], _] => true
  | _ + 1, .node .. => false

/-- Whether `k` is the only storage-class specifier among the specifiers
(§6.7.1p2: there is at most one). -/
def onlyStorage (k : String) (ss : List Spec) : Bool :=
  (ss.filterMap fun
    | .storage k => some k
    | _ => none) == [k]

/-- The specifiers without storage-class specifiers. -/
def noStorage (ss : List Spec) : List Spec := ss.filter fun
  | .storage _ => false
  | _ => true

/-- The declaration specifiers `ss` of the declarator `d` without `register`,
where `p` says that it may be left out. -/
def dropReg (p : List Spec → Declarator → Bool) (ss : List Spec) (d : Declarator) : List Spec :=
  if onlyStorage "register" ss && p ss d then noStorage ss else ss

/-- `dropReg` on a declaration in a block, and without `auto` where it declares
an object: `k` says which types are scalar, and a structure or union is one. -/
def Decl.dropReg (k : Known) (p : List Spec → Declarator → Bool) : Decl → Decl
  | .decl ss [⟨d, i⟩] =>
    let obj := k.scalar false ss d || (d.near 0 == 0 || d.near 0 == 2) && ss.any fun
      | .prim _ | .su .. | .suRef .. | .enum .. | .enumRef _ => true
      | _ => false
    .decl (if onlyStorage "auto" ss && obj then noStorage ss else Ast.dropReg p ss d) [⟨d, i⟩]
  | d => d

/-- The structure or union type that the declaration specifiers `ss` define
(§6.7.2.1), where they have `typedef` or qualifiers (§6.7.3) besides and nothing
else: whether it is a union, its tag, if any, and its members. -/
def suWith (ss : List Spec) : Option (Bool × Option String × List StructDecl) :=
  match ss.filter fun
    | .qual _ => false
    | .storage k => k != "typedef"
    | _ => true with
  | [.su u o ms] => if ss.length == 1 then none else some (u, o, ms)
  | _ => none

/-- The declaration `d` in a block of a typedef name `x` for a structure or union
type that it defines, `typedef struct { ... } x;`, or of an object `x` of a
qualified one, `const struct { ... } x = ...;`, as two: of the type, with a
tag that is no identifier of the source (§6.4.2.1p1) where it has none
(§6.7.2.3p6), and of `x`, with the tag in place of the definition (§6.7.2.3p9). The
qualifiers are of the type of `x` and not of the one defined (§6.7.3p5). No other
declaration of the block has that tag, as none declares `x` for another type
(§6.7p3). -/
def tdefItems (l : Nat) (d : Decl) : List BlockItem :=
  match d with
  | .decl ss [⟨dr, i⟩] =>
    match suWith ss, dr.name? with
    | some (u, o, ms), some x =>
      let tag := o.getD (x ++ ":type")
      [.decl l (.decl [.su u (some tag) ms] []),
        .decl l (.decl (ss.map fun | .su .. => .suRef u tag | s => s) [⟨dr, i⟩])]
    | _, _ => [.decl l d]
  | d => [.decl l d]

/-- The tag that `tdefItems` gives a structure or union type without one that the declaration
`d` defines, if it does. -/
def tdefTag (d : Decl) : Option String :=
  match d with
  | .decl ss [⟨dr, _⟩] =>
    match suWith ss, dr.name? with
    | some (_, none, _), some x => some (x ++ ":type")
    | _, _ => none
  | _ => none

/-- Whether the declaration defines a structure or union type without a tag. -/
def Decl.untagged : Decl → Bool
  | .decl ss _ => ss.any fun
    | .su _ none _ => true
    | _ => false
  | _ => false

/-- The items after a declaration whose type without a tag now has the tag `tag`
(`tdefItems`): the declarations after it that name the type by `Elab.anonTag`, as those
of the other declarators do (`splitDecl`, §6.7.2.3p6), name it by its tag, up to
the next definition of a type without one, of which `Elab.anonTag` is the name then. -/
def anonAs (tag : String) : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is =>
    if d.untagged then .decl l d :: is
    else
      .decl l (match d with
        | .decl ss ds => .decl (ss.map fun
          | .suRef u y => .suRef u (if y == Elab.anonTag then tag else y)
          | s => s) ds
        | d => d) :: anonAs tag is
  | i :: is => i :: anonAs tag is

mutual
/-- `dropReg` and `tdefItems` on the declarations of a statement. -/
def Stmt.dropReg (k : Known) (p : List Spec → Declarator → Bool) : Stmt → Stmt
  | .labeled l s => .labeled l (s.dropReg k p)
  | .case e s => .case e (s.dropReg k p)
  | .default s => .default (s.dropReg k p)
  | .compound items => .compound (BlockItem.dropReg k p items)
  | .ifThen c t => .ifThen c (t.dropReg k p)
  | .ifElse c t e => .ifElse c (t.dropReg k p) (e.dropReg k p)
  | .switch c s => .switch c (s.dropReg k p)
  | .while c s => .while c (s.dropReg k p)
  | .doWhile s c => .doWhile (s.dropReg k p) c
  | .for i c st s => .for i c st (s.dropReg k p)
  | .forDecl d c st s => .forDecl (d.dropReg k p) c st (s.dropReg k p)
  | s => s

def BlockItem.dropReg (k : Known) (p : List Spec → Declarator → Bool) : List BlockItem → List BlockItem
  | [] => []
  | .decl l d :: is =>
    let is' := BlockItem.dropReg k p is
    tdefItems l (d.dropReg k p) ++ (match tdefTag (d.dropReg k p) with
      | some tag => anonAs tag is'
      | none => is')
  | .stmt l s :: is => .stmt l (s.dropReg k p) :: BlockItem.dropReg k p is
end

/-- The declarator of a function with `dropReg` on its parameters
(§6.7.6.3p2). -/
def Declarator.dropReg (q : List Spec → Declarator → Bool) : Declarator → Declarator
  | .mk ptrs (.func d ps v) =>
    .mk ptrs (.func d (ps.map fun
      | .mk ss pd => .mk (Ast.dropReg q ss pd) pd) v)
  | d => d

/-- Whether an external declaration declares a function that it does not
define, with `extern`. -/
def ExtDecl.externFn : ExtDecl → Bool
  | .decl _ (.decl ss [⟨.mk _ (.func (.ident _) _ _), none⟩]) => onlyStorage "extern" ss
  | _ => false

/-- The external declaration, of a function that is no definition, without
`extern`. -/
def ExtDecl.dropExtern (e : ExtDecl) : ExtDecl :=
  match e with
  | .decl l (.decl ss ds) => if e.externFn then .decl l (.decl (noStorage ss) ds) else e
  | e => e

/-- Whether a unit has what `storeUnit` leaves out or writes in another way:
`register` or `auto` in a function, a typedef or the definition of a structure or
union type in a function, or a function that is declared with `extern`. -/
def storeAny (tu : TransUnit) : Bool := tu.any fun
  | .fn l ss d kr body => someX (fun _ => false) (fun
    | .storage k => k == "register" || k == "auto" || k == "typedef"
    | .su .. => true
    | _ => false) (.fn l ss d kr body)
  | e => e.externFn

/-- The translation unit without the storage-class specifiers that say nothing,
and with the types that a typedef defines in a block declared before it
(`tdefItems`), if it has one declarator in each declaration (`extSingle`). -/
def storeUnit (tu : TransUnit) : TransUnit :=
  if storeAny tu && tu.all extSingle && fitsUnit tu then
    let inl := tu.any fun e => kwTree "inline" treeFuel e.tree
    let k := Known.of tu
    tu.map fun
    | .fn l ss d kr body =>
      let ts := d.paramTrees ++ BlockItem.trees body
      -- the typedef names that the function does not declare again
      let k := { k with scal := k.scal.filter fun x => !ts.any (redeclares false x treeFuel) }
      let as := if ts.any (kwTree "register" treeFuel) then (ts.flatMap (addrTrees treeFuel)).filter (!withinTree treeFuel ·) else []
      let p : Bool → List Spec → Declarator → Bool := fun par ss d =>
        k.scalar par ss d && !as.any (namesTree (d.name?.getD "") treeFuel)
      .fn l ss (d.dropReg (p true)) kr (BlockItem.dropReg k (p false) body)
    | e => if inl then e else e.dropExtern
  else tu

/-- A unit that has none of that is its own `storeUnit`. -/
theorem storeUnit_same {tu : TransUnit} (h : storeAny tu = false) : storeUnit tu = tu := by
  simp [storeUnit, h]

theorem storeUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : storeUnit tu = tu := by
  simp [storeUnit, h]

/-! ## Functions with more than eight parameters

The core language passes at most eight arguments (`Elab.regParams`). A function
that no other unit can call, as it has internal linkage or the program has no
other unit (`solo`), with more parameters that is only called, by its name, is
written as one whose last parameter is a structure of all parameters but seven,
the last ones of scalar type whose address the function does not take: for

    static int f(int a, ..., int g, char *h, short i);

the unit has

    struct f:args { char *h:par; short i:par; };
    static int f(int a, ..., int g, struct f:args .rest);

where no name with a `.` or a `:` is one of the source (§6.4.2.1p1), `h` is
`(.rest).h:par` in the body, and a call `f(a, ..., g, h, i)` is
`f(a, ..., g, (struct f:args){ h, i })`.
* Each parameter is an object of its own (§6.9.1p9), where a member is a part of
  one: a pointer to a member may go on to the next one, and two such pointers may
  be compared, which is undefined for two objects (§6.5.6p8, §6.5.8p5). So a
  parameter that an operand of `&` names is not in the structure
  (`addrTrees`). A pointer to one of scalar type comes from `&` only
  (§6.3.2.1p3), so that no part of the program sees that the others are beside
  each other. The function can change each, and it lives until the call ends
  (§6.2.4p6), as before.
* The initializer list converts each argument as by assignment to the type of
  its parameter (§6.7.9p11), as a call does (§6.5.2.2p7). A parameter of
  structure or union type is not in the structure, as the list would take an
  argument of another type for its first member (§6.7.9p20). The list evaluates them in an
  order (§6.7.9p23) where a call does not (§6.5.2.2p10), so that it is done only
  where none of them has a side effect but by a call. That they are unsequenced
  with the others, and with the pointer to the function, stays.
* No type of the program has the type of the function: a function whose name is
  used otherwise is left as it is, as is one that another unit can call.
* All declarations of the function write the types of these parameters in the
  same way (`paramText`), which so are compatible, as they must be (§6.7p4). -/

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

/-- `typeText` of a parameter: with a pointer for an array or a function
(§6.7.6.3p7, p8) and without the qualifiers of the parameter itself, which the
type of the function does not have (§6.7.6.3p15). -/
def paramText : Param → String
  | .mk ss d =>
    let ss := if d.near 0 == 0 then ss.filter fun
      | .qual _ => false
      | _ => true else ss
    typeText ss (match d.bare.noQuals.toMember "" with
      | .mk p (.paren (.mk q (.ident x))) => .mk (p ++ q) (.ident x)
      | d => d)

/-- The parameters of the function `f` in an external declaration that declares
it with a prototype, and whether an ellipsis follows them (§6.7.6.3p9). -/
def ExtDecl.paramsOf (f : String) : ExtDecl → Option (List Param × Bool)
  | .fn _ _ (.mk _ (.func (.ident g) ps v)) [] _
  | .decl _ (.decl _ [⟨.mk _ (.func (.ident g) ps v), none⟩]) => if g == f then some (ps, v) else none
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
def packName (x : String) : String := x ++ ":par"

/-- The elements of `l` whose numbers are in `is`, or with `r` the others. -/
def pickIdx {α : Type} (is : List Nat) (r : Bool) (l : List α) : List α :=
  l.zipIdx.filterMap fun (a, i) => if is.contains i != r then some a else none

/-- Whether a call with `n` arguments has one for each of the `k` parameters,
and more only for an ellipsis, `v` (§6.5.2.2p2, p6). -/
def argsFit (k : Nat) (v : Bool) (n : Nat) : Bool := n == k || v && k < n

/-- The call `e` of `f`, of `k` parameters and with an ellipsis if `v`, with the arguments for those with
the numbers `is` in the structure, which stands before the arguments for the ellipsis; other expressions as they are. -/
def packCall (f : String) (k : Nat) (v : Bool) (is : List Nat) : Expr → Expr
  | .call (.ident g) as =>
    if g == f && argsFit k v as.length then
      .call (.ident f) (pickIdx is true (as.take k) ++ .compound (.mk [.suRef false (packTag f)] default)
        ((pickIdx is false as).map fun a => .mk [] (.expr a)) false :: as.drop k)
    else .call (.ident g) as
  | e => e

/-- The external declaration `e` with the parameters of `f`, which has `k`, and an ellipsis if `v`, with
the numbers `is` in the structure. -/
def packExt (f : String) (k : Nat) (v : Bool) (is : List Nat) (e : ExtDecl) : ExtDecl :=
  let pack (ps : List Param) : List Param :=
    pickIdx is true ps ++ [.mk [.suRef false (packTag f)] (.mk [] (.ident Elab.packVar))]
  match e.mapE (packCall f k v is) with
  | .fn l ss (.mk q (.func (.ident g) ps v)) kr body =>
    if g == f then
      let xs := (pickIdx is false ps).filterMap fun
        | .mk _ d => d.name?
      let sub : Expr → Expr
        | .ident x => if xs.contains x then .member (.ident Elab.packVar) false (packName x) else .ident x
        | e => e
      .fn l ss (.mk q (.func (.ident g) (pack ps) v)) kr (BlockItem.mapL sub body)
    else .fn l ss (.mk q (.func (.ident g) ps v)) kr body
  | .decl l (.decl ss [⟨.mk q (.func (.ident g) ps v), none⟩]) =>
    .decl l (.decl ss [⟨.mk q (.func (.ident g) (if g == f then pack ps else ps) v), none⟩])
  | e => e

/-- The number of parameters that a function may have in the core language, which passes eight
arguments: with an ellipsis, `v`, one of them is the pointer to the arguments for it (`Elab.argsTy`). -/
def parMax (v : Bool) : Nat := if v then 7 else 8

/-- Whether the parameters of the function `f` of the unit `tu` may be put in a
structure: those of its definition, whether an ellipsis follows them, and the numbers of the ones that are. `solo`
says that the unit is the whole program. The parameters of `main` stay as they
are (§5.1.2.2.1p1). -/
def packable (solo : Bool) (tu : TransUnit) (f : String) : Option (List Param × Bool × List Nat) := do
  let (ps, v) ← tu.findSome? fun
    | .fn l ss d kr body =>
      -- no other unit calls it: it has internal linkage by its definition, or
      -- there is none
      if f != "main" && (solo || ss.any (fun | .storage "static" => true | _ => false)) then (ExtDecl.fn l ss d kr body).paramsOf f else none
    | .decl .. => none
  let k := ps.length
  let known := Known.of (tu.takeWhile fun e => e.name? != some f)
  let names := ps.map fun
    | .mk _ d => d.name?
  -- the operands of `&` in the function
  let as := tu.flatMap fun
    | .fn _ _ d _ body => if d.name? == some f then
        (d.paramTrees ++ BlockItem.trees body).flatMap (addrTrees treeFuel) else []
    | .decl .. => []
  -- the last parameters of scalar type, one more than there are too many, whose address is not taken
  let scal := (ps.zipIdx.filterMap fun
    | (.mk ss d, i) =>
      if known.scalar true ss d && !as.any (namesTree (d.name?.getD "") treeFuel) then some i else none)
  let is := scal.drop (scal.length - (k + 1 - parMax v))
  let simple := (pickIdx is false ps).all fun
    | .mk ss d =>
      let t := (Param.mk ss d).tree
      !definesTree treeFuel t &&
      ss.all (fun
        | .storage _ => false
        | _ => true) &&
      d.bare.wf (known.base ss) false false &&
      (tagsTree false false treeFuel t).all known.tags.contains &&
      -- no size is one that a parameter has
      names.all (fun x => (identsTree treeFuel t).count (x.getD "") ≤ (if d.name? == x then 1 else 0))
  let text (qs : List Param) : List String := (pickIdx is false qs).map paramText
  let calls := tu.map (·.mapE fun
    | .call (.ident g) as =>
      if g == f && argsFit k v as.length && !(pickIdx is false as).any storeTree then .call (.paren (.const (.int 0 .int))) as
      else .call (.ident g) as
    | e => e)
  if k > parMax v && is.length == k + 1 - parMax v && names.all (·.isSome) && names.Nodup && simple &&
      -- `__counted_by` names a parameter of the function (`Elab.stripCount`)
      !tu.any (fun e => e.name? == some f && kwTree "__counted_by" treeFuel e.tree) &&
      -- each declaration has a prototype with parameters of the same types
      tu.all (fun e => if e.name? == some f then
        (e.paramsOf f).any fun (qs, w) => w == v && qs.length == k && text qs == text ps && qs.all fun
          | .mk ss d => d.bare.wf (known.base ss) false false else true) &&
      -- the identifiers mean the same in each function
      tu.all (fun
        | .fn _ _ d _ body =>
          let ts := d.paramTrees ++ BlockItem.trees body
          !ts.any (redeclares false f treeFuel) &&
          (d.name? != some f || !(BlockItem.trees body).any fun t => names.any fun x => redeclares false (x.getD "") treeFuel t)
        | .decl .. => true) &&
      -- the function is only called
      calls.all (fun e => !(usesOf f e))
  then some (ps, v, is) else none
where
  /-- Whether an expression of the external declaration is the identifier. -/
  usesOf (f : String) (e : ExtDecl) : Bool :=
    let t := match e with
      | .fn _ ss d _ body => Spec.list .declarationSpecifiers ss :: d.paramTrees ++ BlockItem.trees body
      | .decl _ (.decl _ [⟨.mk _ (.func (.ident _) ps _), none⟩]) => Param.trees ps
      | .decl _ d => [d.tree]
    t.any (namesTree f treeFuel)

/-- The translation unit with the parameters of the functions `fs` in structures
(`packable`), which are defined before the first declaration of each. -/
def packFuns (solo : Bool) : List String → TransUnit → TransUnit
  | [], tu => tu
  | f :: fs, tu =>
    match packable solo tu f with
    | none => packFuns solo fs tu
    | some (ps, v, is) =>
      let ms := (pickIdx is false ps).map fun
        | .mk ss d => StructDecl.field ss [.mk (d.bare.toMember (packName (d.name?.getD ""))) none]
      let i := (tu.findIdx? fun e => e.name? == some f).getD 0
      let l := match tu[i]? with
        | some (.fn l ..) | some (.decl l _) => l
        | none => 0
      let tu' := tu.map (packExt f ps.length v is)
      packFuns solo fs (tu'.take i ++ .decl l (.decl [.su false (some (packTag f)) ms] []) :: tu'.drop i)

/-- The functions that the unit defines with more than eight parameters, or seven before an ellipsis (`parMax`). -/
def manyParams (tu : TransUnit) : List String := tu.filterMap fun
  | .fn l ss d kr body =>
    let e := ExtDecl.fn l ss d kr body
    if (e.name?.bind e.paramsOf).any (fun (ps, v) => ps.length > parMax v) then e.name? else none
  | .decl .. => none

/-- The translation unit with the parameters after the seventh of its functions, or the sixth before an ellipsis,
in structures (`packFuns`), if it has one declarator in each declaration
(`extSingle`). -/
def packUnit (solo : Bool) (tu : TransUnit) : TransUnit :=
  match manyParams tu with
  | [] => tu
  | fs => if tu.all extSingle && fitsUnit tu then packFuns solo fs tu else tu

/-- A unit without a function with too many parameters (`manyParams`) is its own
`packUnit`. -/
theorem packUnit_same {solo : Bool} {tu : TransUnit} (h : manyParams tu = []) : packUnit solo tu = tu := by
  rw [packUnit, h]

theorem packUnit_multi {solo : Bool} {tu : TransUnit} (h : tu.all extSingle = false) : packUnit solo tu = tu := by
  unfold packUnit; split <;> simp [h]

/-! ## Type names with function and array declarators

`((void (*)(void))p)()` converts to a type that takes more than pointer declarators to write (§6.7.7). The type may have a name (§6.7.8p3), so that the
expression is `((T)p)()` after `typedef void (*T)(void);`: a typedef declares no new type. The declaration stands before the external declaration
with the expression, by a name that no source has: the text of the type (`typeText`), so that a unit has one for each.
* The operand of a cast, of `sizeof` or of `_Alignof`, or the type of a generic association: the type of a compound literal may be an array of
  unknown size, which the literal completes (§6.5.2.5p4).
* The type name defines no type, and what it names means the same there: a typedef name or a tag that an external declaration before declares
  (§6.2.1p7), and that the external declaration with the expression does not declare again (§6.2.1p4). So does an enumeration constant
  (§6.7.2.2p3), which the size of an array may name (§6.7.6.2p1). It names nothing else but its own
  parameters, once each (§6.2.1p4), so no size is that of a variable length array (§6.7.6.2p4).
* The declarator says nothing that it may not say (`Declarator.wf`), so that the messages on others stay. -/

/-- The type names of the operands and associations that `typeUnit` looks at, if they have a function or array declarator (§6.7.7p1). -/
def Expr.typeNames : Expr → List TypeName
  | .cast t _ | .sizeofT t | .alignofT t => pick t
  | .generic _ as => as.flatMap fun | .mk t _ => t.toList.flatMap pick
  | _ => []
where
  /-- The type name, if it has more than pointer declarators. -/
  pick : TypeName → List TypeName
    | .mk _ (.mk _ .none) => []
    | t => [t]

/-- The identifier that an external declaration declares as a typedef name (§6.7.8p3). -/
def ExtDecl.typedef? : ExtDecl → Option String
  | .decl _ (.decl (.storage "typedef" :: _) [⟨d, _⟩]) => d.name?
  | _ => none

/-- The enumeration constants that the specifiers of an external declaration declare at file scope (§6.7.2.2p3). -/
def ExtDecl.constants (e : ExtDecl) : List String :=
  e.specs.flatMap fun
    | .enum _ items _ => items.map fun | .mk x _ => x
    | _ => []

/-- The name that `typeUnit` gives a type. -/
def TypeName.typeId : TypeName → String
  | .mk ss d => typeText ss d ++ ":type"

/-- Whether `typeUnit` may give the type name in the external declaration `e` a name, where the declarations before say `k` of types and declare
the typedef names and enumeration constants `tds`. -/
def TypeName.nameable (k : Known) (tds : List String) (e : ExtDecl) : TypeName → Bool
  | .mk ss d =>
    let t := (TypeName.mk ss d).tree
    let xs := identsTree treeFuel t
    let tags := tagsTree false false treeFuel t
    !definesTree treeFuel t && d.bare.wf (k.base ss) false false &&
      tags.all (fun x => k.tags.contains x && !redeclares true x treeFuel e.tree) &&
      xs.all fun x => xs.count x == tags.count x || (if tds.contains x then !redeclares false x treeFuel e.tree
        else xs.count x == 1 && redeclares false x treeFuel t)

/-- The type name `t` as a typedef name, if it is one of `names`. -/
def TypeName.named (names : List String) (t : TypeName) : TypeName :=
  match Expr.typeNames.pick t with
  | [] => t
  | _ => if names.contains t.typeId then .mk [.typedefName t.typeId] (.mk [] .none) else t

/-- The expression `e` with typedef names for the types of its operand or its associations (`Expr.typeNames`). -/
def Expr.nameTypes (names : List String) : Expr → Expr
  | .cast t e => .cast (t.named names) e
  | .sizeofT t => .sizeofT (t.named names)
  | .alignofT t => .alignofT (t.named names)
  | .generic c as => .generic c (as.map fun | .mk t e => .mk (t.map (·.named names)) e)
  | e => e

/-- The line of an external declaration. -/
def ExtDecl.line : ExtDecl → Nat
  | .fn l .. | .decl l _ => l

/-- The external declarations with typedef names for the type names in their expressions, after declarations that say `k` of types and declare the
typedef names and enumeration constants `tds`; those for `seen` are declared. -/
def typeExts (k : Known) (tds seen : List String) : TransUnit → TransUnit
  | [] => []
  | e :: rest =>
    let ts := ((gatherX Expr.typeNames e).map fun t => (t.typeId, t)).filter fun (_, t) => t.nameable k tds e
    let new := (ts.map (·.1)).eraseDups.filter (!seen.contains ·)
    new.filterMap (fun x => (ts.lookup x).map fun
      | .mk ss d => .decl e.line (.decl (.storage "typedef" :: ss) [⟨d.fill x, none⟩])) ++
      (if ts.isEmpty then e else e.mapE (Expr.nameTypes (ts.map (·.1)))) :: typeExts (k.add e) (e.typedef?.toList ++ e.constants ++ tds) (new ++ seen) rest

/-- Whether an expression of the unit has such a type name. -/
def typeAny (tu : TransUnit) : Bool := tu.any fun e => !(gatherX Expr.typeNames e).isEmpty

/-- The translation unit with typedef names for the types that its expressions write with function and array declarators (`typeExts`), if it has one
declarator in each declaration (`extSingle`) and is not too deep (`fitsUnit`). -/
def typeUnit (tu : TransUnit) : TransUnit :=
  if typeAny tu && tu.all extSingle && fitsUnit tu then typeExts {} [] [] tu else tu

/-- A unit without such a type name is its own `typeUnit`. -/
theorem typeUnit_same {tu : TransUnit} (h : typeAny tu = false) : typeUnit tu = tu := by
  simp [typeUnit, h]

theorem typeUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : typeUnit tu = tu := by
  simp [typeUnit, h]

/-! ## The parameters of a prototype

A declaration of a function that is no definition has a parameter of a type that
takes more than an identifier with pointer declarators or one array declarator,
as `int (*cmp)(const void *, const void *)`. Its type may have a name
(§6.7.8p3), so that the declaration is `typedef int (*f:0:7)(const void *, const
void *); int f(f:0:7 cmp);`, for parameter 0 of external declaration 7: a typedef declares no new type. The type that the
name gets is the one that the parameter has: a pointer where the declarator is
one of an array or a function (§6.7.6.3p7, p8), without the qualifiers in the
brackets, which the type of the function does not have (§6.7.6.3p15). -/

/-- Whether the declarator of a parameter is an identifier or nothing, with
pointer declarators, or one array of those without qualifiers. -/
def Declarator.plainPar : Declarator → Bool
  | .mk _ .none | .mk _ (.ident _) | .mk _ (.array .none [] _) | .mk _ (.array (.ident _) [] _) => true
  | _ => false

/-- The parameter number `i` of a declaration of the function `f` with a name
for its type, and the declaration of the name, from line `l`, where the external
declarations before it, `n` of them, say `k` of types: they declare the tags
that it names, whose scope would otherwise be the prototype (§6.2.1p4), the
declarator says nothing that may not be said (`Declarator.wf`) but of a pointer
instead, and no size is that of a parameter. -/
def nameParam (k : Known) (n : Nat) (names : List String) (l : Nat) (f : String) (i : Nat) :
    Param → List ExtDecl × Param
  | .mk ss d =>
    let t := (Param.mk ss d).tree
    if d.plainPar || definesTree treeFuel t ||
        ss.any (fun
          | .storage _ | .func _ | .alignasT _ | .alignasE _ => true
          | _ => false) ||
        !(tagsTree false false treeFuel t).all k.tags.contains || !d.bare.wf (k.base ss) false false ||
        names.any (fun x => (identsTree treeFuel t).count x > (if d.name? == some x then 1 else 0)) then ([], .mk ss d)
    else
      let x := f ++ ":" ++ toString i ++ ":" ++ toString n
      ([.decl l (.decl (.storage "typedef" :: ss) [⟨d.bare.noQuals.toMember x, none⟩])],
        .mk [.typedefName x] (.mk [] (match d.name? with
          | some y => .ident y
          | none => .none)))

/-- The parameters of the function that an external declaration declares and does
not define, its name, and the declaration with others: of a function, or of one
that returns a pointer to a function, `int (*f(params))(int)`. -/
def ExtDecl.proto : ExtDecl → Option (Nat × String × List Param × (List Param → ExtDecl))
  | .decl l (.decl ss [⟨.mk q (.func (.ident f) ps v), none⟩]) =>
    some (l, f, ps, fun ps => .decl l (.decl ss [⟨.mk q (.func (.ident f) ps v), none⟩]))
  | .decl l (.decl ss [⟨.mk q (.func (.paren (.mk q' (.func (.ident f) ps v))) ps' v'), none⟩]) =>
    some (l, f, ps, fun ps =>
      .decl l (.decl ss [⟨.mk q (.func (.paren (.mk q' (.func (.ident f) ps v))) ps' v'), none⟩]))
  | _ => none

/-- Whether a prototype has a parameter that is more than plain
(`Declarator.plainPar`). -/
def ExtDecl.richPar (e : ExtDecl) : Bool := e.proto.any fun p => p.2.2.1.any fun | .mk _ d => !d.plainPar

/-- The external declarations with names for the types of parameters
(`nameParam`), after `n` declarations that say `k` of types. -/
def protoExts (k : Known) (n : Nat) : TransUnit → TransUnit
  | [] => []
  | e :: rest =>
    (match e.proto with
      | some (l, f, ps, g) =>
        let r := ps.mapIdx fun i p => nameParam k n (ps.filterMap fun | .mk _ d => d.name?) l f i p
        r.flatMap (·.1) ++ [g (r.map (·.2))]
      | none => [e]) ++ protoExts (k.add e) (n + 1) rest

/-- The translation unit with names for the types of the parameters of its
prototypes (`protoExts`), if it has one declarator in each declaration
(`extSingle`). -/
def protoUnit (tu : TransUnit) : TransUnit :=
  if tu.any ExtDecl.richPar && tu.all extSingle && fitsUnit tu then protoExts {} 0 tu else tu

/-- A unit whose prototypes have plain parameters only is its own
`protoUnit`. -/
theorem protoUnit_same {tu : TransUnit} (h : tu.any ExtDecl.richPar = false) : protoUnit tu = tu := by
  simp [protoUnit, h]

theorem protoUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : protoUnit tu = tu := by
  simp [protoUnit, h]

/-- A message of the elaborator without the names that are not of the source:
the tag that a type defined with a typedef or a qualified object in a block gets (`tdefItems`), and the members
that are parameters (`packName`), and the typedef names of functions that are only declared (`ExtDecl.idle`) and of the types in
expressions (`TypeName.typeId`). -/
def plainMsg (m : String) : String :=
  (((m.replace ":type" "").replace ":par" "").replace ":args" "").replace ":idle" ""

end safecc.Front.Ast
