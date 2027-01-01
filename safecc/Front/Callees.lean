-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.AstTree
import safecc.Front.Split

/-!
# What a call calls, and which members are arrays

`Ast.nameUnit` keeps the value of a call of which a member is selected in an
object (`safecc.Front.NameLits`). To declare that object it has to know the
type name of the return type of what is called, before any type is checked:
from the declarations of the unit, by the identifiers that are in scope
(`Rets`). The function may be named, or be what a pointer to a function points
to: an identifier, an element of an array or a member (§6.5.2.2p1).
-/

namespace safecc.Front.Ast

/-- A type that can be named again in another declaration by one specifier: a
structure or union type with a tag (`su`: whether it is a union), or a typedef
name. -/
structure RetTy where
  su : Option Bool
  name : String
  deriving DecidableEq

/-- The type specifier that names the type. -/
def RetTy.spec : RetTy → Spec
  | ⟨some u, x⟩ => .suRef u x
  | ⟨none, x⟩ => .typedefName x

/-- The type that the declaration specifiers `specs` give, if it is a structure
or union type with a tag or a type that a typedef name names (§6.7.2.3p9,
§6.7.8p3); without the qualifiers, which the value of a call does not have
(§6.7.6.3p5, §6.5.2.2p5), and the other specifiers. -/
def retTy (specs : List Spec) : Option RetTy :=
  specs.findSome? fun
    | .su u (some tag) _ | .suRef u tag => some ⟨some u, tag⟩
    | .typedefName x => some ⟨none, x⟩
    | _ => none

/-- How a declarator derives a type (§6.7.6): a pointer, an array or a
function. -/
inductive Deriv where
  | ptr | arr | fn
  deriving DecidableEq

mutual
/-- The type derivations of a declarator, that of the declared identifier
first (§6.7.6p4 to p6): `*a[3]` is an array of pointers. -/
def Declarator.derivs : Declarator → List Deriv
  | .mk ptrs d => d.derivs ++ ptrs.map fun _ => .ptr

def DirectDecl.derivs : DirectDecl → List Deriv
  | .none | .ident _ => []
  | .paren d => d.derivs
  | .array d _ _ => d.derivs ++ [.arr]
  | .func d _ _ => d.derivs ++ [.fn]
end

/-- What is known of the type of an identifier: how many array derivations come
first, whether it is of a function, a pointer to one or an array of these, and
then the return type, if it can be named. -/
structure Shape where
  dims : Nat := 0
  fn : Bool := false
  ret : Option RetTy := none
  /-- Whether the specifiers or a typedef name in them have the qualifier `volatile`. -/
  vol : Bool := false
  /-- The number of parameters of the function, if its parameter type list ends in `, ...`
  (§6.7.6.3p9). -/
  more : Option Nat := none
  deriving DecidableEq

mutual
/-- The function derivation of a declarator next to the declared identifier (§6.7.6p4 to p6): the number of its
parameters, and whether the list of them ends in `, ...` (§6.7.6.3p9). -/
def Declarator.fnPars : Declarator → Option (Nat × Bool)
  | .mk _ d => d.fnPars

def DirectDecl.fnPars : DirectDecl → Option (Nat × Bool)
  | .none | .ident _ => none
  | .paren d => d.fnPars
  | .array d _ _ => d.fnPars
  | .func d ps v => d.fnPars <|> some (ps.length, v)
end

/-- What the declarations in scope say of the identifiers. -/
structure Rets where
  /-- Of an ordinary identifier that is an object or a function. -/
  obj : String → Option Shape := fun _ => none
  /-- Of a typedef name. -/
  ty : String → Option Shape := fun _ => none
  /-- Of the members with this name, of whatever structure or union: the
  greatest number of array derivations, and the return type if it is the same
  for all of them that can be called. -/
  mem : String → Option Shape := fun _ => none
  /-- The number of parameters of a function that is declared with an
  ellipsis (§6.7.6.3p9): where the arguments after those for them are put
  together (`nameTrailing`). -/
  variadic : String → Option Nat := fun _ => none

/-- The shape of the type that the specifiers and the declarator give. -/
def Rets.shape (r : Rets) (specs : List Spec) (d : Declarator) : Shape :=
  let ds := d.derivs
  let base : Shape := (specs.findSome? fun
    | .typedefName x => r.ty x
    | _ => none).getD {}
  let own := (ds.takeWhile (· == .arr)).length
  { dims := if ds.all (· == .arr) then own + base.dims else own,
    fn := ds.contains .fn || base.fn,
    vol := base.vol || specs.any fun
      | .qual k => k == "volatile"
      | _ => false,
    ret := match ds.dropWhile (· != .fn) with
      | [] => base.ret
      | [_] => retTy specs
      | _ => none,
    more := match d.fnPars with
      | some (k, v) => if v then some k else none
      | none => base.more }

mutual
/-- The members that a structure or union specifier declares, those of the types
in it too, with their shapes. -/
def specMems (r : Rets) : Spec → List (String × Shape)
  | .su _ _ ms => declMems r ms
  | _ => []

def specsMems (r : Rets) : List Spec → List (String × Shape)
  | [] => []
  | s :: ss => specMems r s ++ specsMems r ss

def declMems (r : Rets) : List StructDecl → List (String × Shape)
  | [] => []
  | .field specs ds :: rest =>
    ds.filterMap (fun | .mk d _ => d.name?.map fun x => (x, r.shape specs d)) ++
      specsMems r specs ++ declMems r rest
  | .assert .. :: rest => declMems r rest
end

/-- What is known of a name with these shapes. -/
def merge (ss : List Shape) : Option Shape :=
  if ss.isEmpty then none else
    let fs := ss.filter (·.fn)
    some {
      dims := (ss.map (·.dims)).foldl max 0,
      fn := !fs.isEmpty,
      vol := ss.any (·.vol),
      ret := match fs with
        | [] => none
        | f :: fs => if fs.all (·.ret == f.ret) then f.ret else none,
      more := match fs with
        | [] => none
        | f :: fs => if fs.all (·.more == f.more) then f.more else none }

/-- Whether the specifiers have a storage class `typedef`. -/
def isTypedef (specs : List Spec) : Bool := specs.any fun
  | .storage k => k == "typedef"
  | _ => false

/-- The names a declaration declares: as typedef names, as others and as
members. -/
def Rets.own (r : Rets) : Decl → List (String × Shape) × List (String × Shape) × List (String × Shape)
  | .decl specs ds =>
    let ns := ds.filterMap fun i => i.d.name?.map fun x => (x, r.shape specs i.d)
    let ms := specsMems r specs
    if isTypedef specs then (ns, [], ms) else ([], ns, ms)
  | .assert .. => ([], [], [])

/-- The function that a declaration with one declarator declares with an
ellipsis (§6.7.6.3p9): its identifier, and the number of its parameters. -/
def variadic? (specs : List Spec) : Declarator → Option (String × Nat)
  | .mk _ (.func (.ident f) ps true) => if isTypedef specs then none else some (f, ps.length)
  | _ => none

/-- What the declarations at file scope say (§6.2.1p4), all of them: a name has
one meaning there. -/
def Rets.file (ds : List Decl) : Rets :=
  let go := ds.foldl (init := (([], [], []) : List (String × Shape) × List (String × Shape) × List (String × Shape)))
    fun (ts, os, ms) d =>
      let (t, o, m) := Rets.own { ty := (ts.lookup ·) } d
      (t ++ ts, o ++ os, m ++ ms)
  let vs := ds.flatMap fun
    | .decl specs [⟨d, _⟩] => (variadic? specs d).toList
    | _ => []
  { obj := (go.2.1.lookup ·), ty := (go.1.lookup ·), variadic := (vs.lookup ·),
    mem := fun x => merge ((go.2.2.filter (·.1 == x)).map (·.2)) }

mutual
/-- The tags and the enumeration constants that a specifier declares, in the scope it is
in (§6.2.1p4, p7): with the types that it defines, those in members too. -/
def specDefs : Spec → List String × List String
  | .su _ t ms => (t.toList ++ (membersDefs ms).1, (membersDefs ms).2)
  | .enum t items _ => (t.toList, items.map fun | .mk x _ => x)
  | _ => ([], [])

def specsDefs : List Spec → List String × List String
  | [] => ([], [])
  | s :: ss => ((specDefs s).1 ++ (specsDefs ss).1, (specDefs s).2 ++ (specsDefs ss).2)

def membersDefs : List StructDecl → List String × List String
  | [] => ([], [])
  | .field ss _ :: ms => ((specsDefs ss).1 ++ (membersDefs ms).1, (specsDefs ss).2 ++ (membersDefs ms).2)
  | .assert .. :: ms => membersDefs ms
end

/-- The tags and the ordinary identifiers that a declaration declares (§6.2.3p1): by
its specifiers and its declarators, and a tag by a declaration that is only a
specifier (§6.7.2.3p7). -/
def Decl.names : Decl → List String × List String
  | .decl specs ds =>
    ((specsDefs specs).1 ++ (if ds.isEmpty then specs.filterMap fun
        | .suRef _ t | .enumRef t => some t
        | _ => none else []),
      (specsDefs specs).2 ++ ds.filterMap (·.d.name?))
  | .assert .. => ([], [])

/-- Whether an expression has a type name that defines a type. -/
def defExpr : Expr → Bool
  | .cast (.mk ss _) _ | .sizeofT (.mk ss _) | .alignofT (.mk ss _) | .compound (.mk ss _) _ _ =>
    ss.any fun
      | .su .. | .enum .. => true
      | _ => false
  | _ => false

/-- The scope after a declaration in it (§6.2.1p4): an identifier that is
declared again has its new meaning, or none that is known here; and a function
whose return type is no longer named by its tag or typedef name cannot be
declared an object for. -/
def Rets.enter (r : Rets) (d : Decl) : Rets :=
  let (ts, os, ms) := r.own d
  let (tags, ords) := d.names
  let vis (s : Shape) : Shape := match s.ret with
    | some ty => if (if ty.su.isSome then tags else ords).contains ty.name then { s with ret := none } else s
    | none => s
  { obj := fun x => match os.lookup x with
      | some s => some s
      | none => if ords.contains x then none else (r.obj x).map vis,
    ty := fun x => match ts.lookup x with
      | some s => some s
      | none => if ords.contains x then none else (r.ty x).map vis,
    mem := fun x => merge ((ms.filter (·.1 == x)).map (·.2) ++ ((r.mem x).map vis).toList),
    variadic := fun x => if ords.contains x then none else r.variadic x }

/-- The scope in a function definition, with its parameters (§6.2.1p4) and the
declarations of an identifier list. Nothing is known in a function with a type name
that defines a type (`defExpr`): its tag is in scope from there to the end of the
block. -/
def Rets.params (r : Rets) (d : Declarator) (kr : List Decl) (body : List BlockItem) : Rets :=
  if someB defExpr (fun _ => false) body then {} else
  let ps := match d with
    | .mk _ (.func (.ident _) ps _) => ps.filterMap fun
      | .mk specs d => if specs.isEmpty then none else some (Decl.decl specs [⟨d, none⟩])
    | d => [.decl [] [⟨d, none⟩]]
  (ps ++ kr).foldl Rets.enter r

/-- The return type of the function that an expression designates or points to:
an identifier, a member, or an element of these (§6.5.2.2p1), or what is converted to a type of pointers to
functions (§6.5.4p5). -/
def Rets.callee (r : Rets) : Expr → Option RetTy
  | .ident x => (r.obj x).bind (·.ret)
  | .paren e | .unary "*" e | .unary ".old" e | .index e _ => r.callee e
  | .member _ _ m => (r.mem m).bind (·.ret)
  | .cast (.mk ss d) _ => (r.shape ss d).ret
  | _ => none

/-- The number of parameters of the function that an expression designates or points to (`Rets.callee`), if its
parameter type list ends in `, ...` (§6.7.6.3p9). -/
def Rets.more (r : Rets) : Expr → Option Nat
  | .ident x => r.variadic x <|> (r.obj x).bind (·.more)
  | .paren e | .unary "*" e | .unary "&" e | .index e _ => r.more e
  | .member _ _ m => (r.mem m).bind (·.more)
  | .cast (.mk ss d) _ => (r.shape ss d).more
  | _ => none

end safecc.Front.Ast
