-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Strings

/-!
# Objects of a block with static storage duration, at file scope

An object declared in a block with `static` has static storage duration
(§6.7.1p3, §6.2.4p3): its lifetime is the whole execution of the
program, it is initialized once, before the program starts (§5.1.2p1),
with a constant initializer (§6.7.9p4), or with zero (§6.7.9p10), and
not when the execution reaches its declaration (§6.8p3: only the
initializers of objects with automatic storage duration are evaluated
there). Its identifier has no linkage (§6.2.2p6) and the scope of the
block, from just after its declarator to the end of the block (§6.2.1p4,
p7).

Such an object is thus an object of the translation unit that only its
block names. safecc declares it at file scope, just before the function
definition whose block declares it, under a name of its own that no
identifier of the source has (`hoistName`: the function's identifier,
`.` and its own), with `static` so that each unit of a program has its
own (§6.2.2p3); in its scope, the identifier in an expression is that
name (`renItems`). That is what the elaborator compiles and what the
surface semantics takes the meaning of (`unitDecls`).

The rewrite keeps the meaning only where the declaration means at file
scope what it means in the block, and the identifier, in its scope,
always designates the object. It is made only for a declaration that
`hoistOk` accepts, and is otherwise left in its block (where the surface
semantics has no meaning for it):
* `static` and one declarator, of an object type: a pointer or an array,
  or no derivation and no typedef name, which could name a function type
  (a block may not declare a function with `static`, §6.7.1p7); no other
  storage-class or function specifier, no `_Thread_local`;
* no definition of a structure, union or enumeration type in it, which
  would declare a tag or constants of the block (§6.7.2.1p8, §6.7.2.2p3);
* no compound literal in it, which in a block has automatic storage
  duration and is no constant, and at file scope static storage duration
  (§6.5.2.5p5, §6.6p9);
* none of the identifiers it names is declared in the function: neither
  the function itself, its parameters, nor any identifier, tag or
  member a declaration in the body (another than this one) or a type
  name in an expression of the body names; so each identifier in it
  denotes at file scope what it denotes in the block (§6.2.1p4), the
  identifier of the object too, which no other declaration of the body
  declares again and so no inner scope hides (§6.2.1p4);
* the function has no declaration with `inline`: an inline definition
  may not define a modifiable object with static storage duration
  (§6.7.4p3), which the elaborator checks in the block;
* the unit has one declarator in each declaration (`Ast.splitUnit`), and
  no definition of a function with an identifier list (§6.9.1p6).
A fuel runs out only on trees deeper than any of a source text; where it
does, the checks fail and nothing is rewritten.
-/

namespace safecc.Front.Ast

/-- Fuel for the depth of the syntax trees the rewrite walks. -/
def hFuel : Nat := 100000

/-- Whether an identifier, tag or member name for which `p` holds is a
leaf of the derivation tree `t`; `true` when the fuel runs out. -/
def treeAny (p : String → Bool) : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf (.ident y) => p y
  | _ + 1, .leaf _ => false
  | n + 1, .node _ kids => kids.any (treeAny p n)

/-- How many leaves of the keyword `k` the tree `t` has; `none` when the
fuel runs out. -/
def treeKw (k : String) : Nat → Tree → Option Nat
  | 0, _ => none
  | _ + 1, .leaf (.kw k') => some (if k' == k then 1 else 0)
  | _ + 1, .leaf _ => some 0
  | n + 1, .node _ kids =>
    kids.foldl (fun acc t => acc.bind fun a => (treeKw k n t).map (a + ·)) (some 0)

/-- Whether the tree `t` has a compound literal (§6.5.2.4p1: a postfix
expression that begins with `(`, of `( type-name ) { … }`); `true` when
the fuel runs out. -/
def treeCompound : Nat → Tree → Bool
  | 0, _ => true
  | _ + 1, .leaf _ => false
  | n + 1, .node x kids =>
    (x == .postfixExpression && kids.head? matches some (.leaf (.punct "("))) ||
      kids.any (treeCompound n)

mutual
/-- Whether an identifier for which `p` holds is in a type name of the
expression (a cast, `sizeof`, `_Alignof`, a compound literal or a generic
association, §6.7.7); `true` when the fuel runs out. -/
def tnE (p : String → Bool) : Nat → Expr → Bool
  | 0, _ => true
  | _ + 1, .ident _ | _ + 1, .const _ | _ + 1, .string _ => false
  | n + 1, .cast t e => treeAny p hFuel t.tree || tnE p n e
  | _ + 1, .sizeofT t | _ + 1, .alignofT t => treeAny p hFuel t.tree
  | n + 1, .compound t items _ => treeAny p hFuel t.tree || tnItems p n items
  | n + 1, .generic c as => tnE p n c || tnAssocs p n as
  | n + 1, .paren e | n + 1, .member e _ _ | n + 1, .postfix _ e | n + 1, .prefix _ e
  | n + 1, .unary _ e | n + 1, .sizeofE e => tnE p n e
  | n + 1, .index a b | n + 1, .binary _ a b | n + 1, .assign _ a b | n + 1, .comma a b =>
    tnE p n a || tnE p n b
  | n + 1, .call f as => tnE p n f || tnL p n as
  | n + 1, .cond c a b => tnE p n c || tnE p n a || tnE p n b

/-- `tnE` on each expression of a list. -/
def tnL (p : String → Bool) : Nat → List Expr → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, e :: es => tnE p n e || tnL p n es

/-- `tnE` on the generic associations, their type names too. -/
def tnAssocs (p : String → Bool) : Nat → List GenericAssoc → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, .mk t e :: rest =>
    (match t with
      | some t => treeAny p hFuel t.tree
      | none => false) || tnE p n e || tnAssocs p n rest

/-- `tnE` on the expressions of an initializer. -/
def tnI (p : String → Bool) : Nat → Init → Bool
  | 0, _ => true
  | n + 1, .expr e => tnE p n e
  | n + 1, .list items _ => tnItems p n items

/-- `tnE` on the expressions of the initializers of a list and of their
designators. -/
def tnItems (p : String → Bool) : Nat → List InitItem → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, .mk ds i :: rest =>
    ds.any (fun | .index e => tnE p n e | .field _ => false) || tnI p n i || tnItems p n rest
end

/-- `tnE` on an optional expression. -/
def tnO (p : String → Bool) (n : Nat) : Option Expr → Bool
  | some e => tnE p n e
  | none => false

/-- A declaration without its initializers: its declaration specifiers
and declarators, what it declares. -/
def Decl.noInit : Decl → Decl
  | .decl specs ds => .decl specs (ds.map fun d => ⟨d.d, none⟩)
  | d => d

/-- Whether an identifier for which `p` holds is named by what the
declaration declares (`Decl.noInit`) or in a type name of an initializer. -/
def declAny (p : String → Bool) (n : Nat) (d : Decl) : Bool :=
  treeAny p hFuel d.noInit.tree ||
    match d with
    | .decl _ ds => ds.any fun d => (d.init.map (tnI p n)).getD false
    | .assert .. => false

mutual
/-- Whether a declaration of the statement (`declAny`) or a type name of
one of its expressions names an identifier for which `p` holds; `true`
when the fuel runs out. -/
def declS (p : String → Bool) : Nat → Stmt → Bool
  | 0, _ => true
  | n + 1, .labeled _ s | n + 1, .default s => declS p n s
  | n + 1, .case e s | n + 1, .ifThen e s | n + 1, .switch e s | n + 1, .while e s
  | n + 1, .doWhile s e => tnE p n e || declS p n s
  | n + 1, .compound items => declB p n items
  | n + 1, .expr e | n + 1, .return e => tnO p n e
  | n + 1, .ifElse c t e => tnE p n c || declS p n t || declS p n e
  | n + 1, .for i c st s => tnO p n i || tnO p n c || tnO p n st || declS p n s
  | n + 1, .forDecl d c st s => declAny p n d || tnO p n c || tnO p n st || declS p n s
  | _ + 1, .goto _ | _ + 1, .continue | _ + 1, .break => false

/-- `declS` on block items. -/
def declB (p : String → Bool) : Nat → List BlockItem → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, .decl _ d :: rest => declAny p n d || declB p n rest
  | n + 1, .stmt _ s :: rest => declS p n s || declB p n rest
end

mutual
/-- The expression with the identifier `x` in it the identifier `y`
(§6.5.1p2): `x` designates the object `y` names. Type names, which
`hoistOk` has checked do not name `x`, and member names are as they
are; `none` when the fuel runs out. -/
def renE (x y : String) : Nat → Expr → Option Expr
  | 0, _ => none
  | _ + 1, .ident z => some (.ident (if z == x then y else z))
  | _ + 1, e@(.const _) | _ + 1, e@(.string _) | _ + 1, e@(.sizeofT _)
  | _ + 1, e@(.alignofT _) => some e
  | n + 1, .paren e => (renE x y n e).map .paren
  | n + 1, .member e a f => (renE x y n e).map (.member · a f)
  | n + 1, .postfix d e => (renE x y n e).map (.postfix d)
  | n + 1, .prefix d e => (renE x y n e).map (.prefix d)
  | n + 1, .unary op e => (renE x y n e).map (.unary op)
  | n + 1, .sizeofE e => (renE x y n e).map .sizeofE
  | n + 1, .cast t e => (renE x y n e).map (.cast t)
  | n + 1, .index a b => do return .index (← renE x y n a) (← renE x y n b)
  | n + 1, .binary op a b => do return .binary op (← renE x y n a) (← renE x y n b)
  | n + 1, .assign op a b => do return .assign op (← renE x y n a) (← renE x y n b)
  | n + 1, .comma a b => do return .comma (← renE x y n a) (← renE x y n b)
  | n + 1, .cond c a b => do return .cond (← renE x y n c) (← renE x y n a) (← renE x y n b)
  | n + 1, .call f as => do return .call (← renE x y n f) (← renL x y n as)
  | n + 1, .compound t items c => do return .compound t (← renItemsI x y n items) c
  | n + 1, .generic c as => do return .generic (← renE x y n c) (← renAssocs x y n as)

/-- `renE` on each expression of a list. -/
def renL (x y : String) : Nat → List Expr → Option (List Expr)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, e :: es => do return (← renE x y n e) :: (← renL x y n es)

/-- `renE` on the expressions of generic associations. -/
def renAssocs (x y : String) : Nat → List GenericAssoc → Option (List GenericAssoc)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, .mk t e :: rest => do return .mk t (← renE x y n e) :: (← renAssocs x y n rest)

/-- `renE` on the expressions of an initializer. -/
def renI (x y : String) : Nat → Init → Option Init
  | 0, _ => none
  | n + 1, .expr e => (renE x y n e).map .expr
  | n + 1, .list items c => (renItemsI x y n items).map (.list · c)

/-- `renE` on the initializers of a list and the expressions of their
designators. -/
def renItemsI (x y : String) : Nat → List InitItem → Option (List InitItem)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, .mk ds i :: rest => do
    let ds' ← ds.mapM fun
      | .index e => (renE x y n e).map .index
      | .field f => some (.field f)
    return .mk ds' (← renI x y n i) :: (← renItemsI x y n rest)
end

/-- `renE` on an optional expression. -/
def renO (x y : String) (n : Nat) : Option Expr → Option (Option Expr)
  | some e => (renE x y n e).map some
  | none => some none

/-- `renE` on the initializers of a declaration, whose declaration
specifiers and declarators `hoistOk` has checked do not name `x`. -/
def renD (x y : String) (n : Nat) : Decl → Option Decl
  | .decl specs ds => do
    let ds' ← ds.mapM fun d => do
      match d.init with
      | some i => return ⟨d.d, some (← renI x y n i)⟩
      | none => return d
    return .decl specs ds'
  | d => some d

mutual
/-- `renE` on the expressions of a statement and the initializers of its
declarations. -/
def renS (x y : String) : Nat → Stmt → Option Stmt
  | 0, _ => none
  | n + 1, .labeled l s => (renS x y n s).map (.labeled l)
  | n + 1, .default s => (renS x y n s).map .default
  | n + 1, .case e s => do return .case (← renE x y n e) (← renS x y n s)
  | n + 1, .ifThen e s => do return .ifThen (← renE x y n e) (← renS x y n s)
  | n + 1, .switch e s => do return .switch (← renE x y n e) (← renS x y n s)
  | n + 1, .while e s => do return .while (← renE x y n e) (← renS x y n s)
  | n + 1, .doWhile s e => do return .doWhile (← renS x y n s) (← renE x y n e)
  | n + 1, .compound items => (renB x y n items).map .compound
  | n + 1, .expr e => (renO x y n e).map .expr
  | n + 1, .return e => (renO x y n e).map .return
  | n + 1, .ifElse c t e => do return .ifElse (← renE x y n c) (← renS x y n t) (← renS x y n e)
  | n + 1, .for i c st s => do
    return .for (← renO x y n i) (← renO x y n c) (← renO x y n st) (← renS x y n s)
  | n + 1, .forDecl d c st s => do
    return .forDecl (← renD x y n d) (← renO x y n c) (← renO x y n st) (← renS x y n s)
  | _ + 1, s@(.goto _) | _ + 1, s@.continue | _ + 1, s@.break => some s

/-- `renS` on block items. -/
def renB (x y : String) : Nat → List BlockItem → Option (List BlockItem)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, .decl l d :: rest => do return .decl l (← renD x y n d) :: (← renB x y n rest)
  | n + 1, .stmt l s :: rest => do return .stmt l (← renS x y n s) :: (← renB x y n rest)
end

/-- A declaration in a block with `static` first and one declarator
(§6.7.1, §6.7.6): its line, the other declaration specifiers, the
declarator, its identifier, and the initializer. -/
def staticDecl : BlockItem → Option (Nat × List Spec × Declarator × String × Option Init)
  | .decl l (.decl (.storage "static" :: specs) [⟨d, i⟩]) => d.name?.map fun x => (l, specs, d, x, i)
  | _ => none

mutual
/-- The block items `items` without their `k`-th declaration with
`static` (`staticDecl`), counted in the order of the source, the
statements in them too; with that declaration, and the rest of its block
after it, in which its identifier `x` is then the name `hoistName f x`
(`renB`). `.inl k'` if there are only `k - k'` such declarations;
`none` when the fuel runs out or a rename does. -/
def takeB (f : String) : Nat → Nat → List BlockItem →
    Option (Nat ⊕ ((Nat × List Spec × Declarator × String × Option Init) × List BlockItem))
  | 0, _, _ => none
  | _ + 1, k, [] => some (.inl k)
  | n + 1, k, it :: rest =>
    match staticDecl it with
    | some c =>
      match k with
      | 0 => do return .inr (c, ← renB c.2.2.2.1 (f ++ "." ++ c.2.2.2.1) hFuel rest)
      | k + 1 =>
        match takeB f n k rest with
        | some (.inr (c', rest')) => some (.inr (c', it :: rest'))
        | r => r
    | none =>
      match it with
      | .stmt l s =>
        match takeS f n k s with
        | some (.inr (c, s')) => some (.inr (c, .stmt l s' :: rest))
        | some (.inl k') =>
          match takeB f n k' rest with
          | some (.inr (c, rest')) => some (.inr (c, it :: rest'))
          | r => r
        | none => none
      | .decl .. =>
        match takeB f n k rest with
        | some (.inr (c, rest')) => some (.inr (c, it :: rest'))
        | r => r

/-- `takeB` in the blocks of a statement. -/
def takeS (f : String) : Nat → Nat → Stmt →
    Option (Nat ⊕ ((Nat × List Spec × Declarator × String × Option Init) × Stmt))
  | 0, _, _ => none
  | n + 1, k, .labeled l s => (takeS f n k s).map (Sum.map id fun (c, s) => (c, .labeled l s))
  | n + 1, k, .default s => (takeS f n k s).map (Sum.map id fun (c, s) => (c, .default s))
  | n + 1, k, .case e s => (takeS f n k s).map (Sum.map id fun (c, s) => (c, .case e s))
  | n + 1, k, .ifThen e s => (takeS f n k s).map (Sum.map id fun (c, s) => (c, .ifThen e s))
  | n + 1, k, .switch e s => (takeS f n k s).map (Sum.map id fun (c, s) => (c, .switch e s))
  | n + 1, k, .while e s => (takeS f n k s).map (Sum.map id fun (c, s) => (c, .while e s))
  | n + 1, k, .doWhile s e => (takeS f n k s).map (Sum.map id fun (c, s) => (c, .doWhile s e))
  | n + 1, k, .for i c st s => (takeS f n k s).map (Sum.map id fun (c', s) => (c', .for i c st s))
  | n + 1, k, .forDecl d c st s =>
    (takeS f n k s).map (Sum.map id fun (c', s) => (c', .forDecl d c st s))
  | n + 1, k, .compound items => (takeB f n k items).map (Sum.map id fun (c, b) => (c, .compound b))
  | n + 1, k, .ifElse c t e =>
    match takeS f n k t with
    | some (.inr (c', t')) => some (.inr (c', .ifElse c t' e))
    | some (.inl k') => (takeS f n k' e).map (Sum.map id fun (c', e') => (c', .ifElse c t e'))
    | none => none
  | _ + 1, k, .expr _ | _ + 1, k, .return _ | _ + 1, k, .goto _ | _ + 1, k, .continue
  | _ + 1, k, .break => some (.inl k)
end

/-- The name of the object of a block of the function `f` with static
storage duration declared with the identifier `x`: `f.x`, which no
identifier of the source is (§6.4.2.1). -/
def hoistName (f x : String) : String := f ++ "." ++ x

/-- The direct declarator of an identifier as one of `y` (§6.7.6);
`none` when the fuel runs out. -/
def ddRename (y : String) : Nat → DirectDecl → Option DirectDecl
  | 0, _ => none
  | _ + 1, .ident _ => some (.ident y)
  | n + 1, .paren (.mk ps d) => (ddRename y n d).map fun d => .paren (.mk ps d)
  | n + 1, .array d q s => (ddRename y n d).map fun d => .array d q s
  | n + 1, .func d ps v => (ddRename y n d).map fun d => .func d ps v
  | _ + 1, .none => some .none

/-- Whether the declarator declares an object (§6.7.6): with a pointer,
or an array declarator outermost; or, with no typedef name among the
specifiers, which could name a function type, the identifier alone. -/
def objDeclarator (specs : List Spec) : Declarator → Bool
  | .mk (_ :: _) _ => true
  | .mk [] (.array ..) => true
  | .mk [] (.ident _) => !specs.any fun | .typedefName _ => true | _ => false
  | _ => false

/-- Whether the declaration in a block of the function definition with
the declarator `fd` and the body `body` (without the declaration) of the
object `x` with `static`, the other specifiers `specs`, the declarator
`d` and the initializer `i`, may be moved to file scope (see the module
documentation). -/
def hoistOk (fd : Declarator) (body : List BlockItem) (specs : List Spec) (d : Declarator)
    (i : Option Init) : Bool :=
  let decl : Decl := .decl (.storage "static" :: specs) [⟨d, i⟩]
  let t := decl.tree
  let refs := specs.filter fun | .suRef .. | .enumRef _ => true | _ => false
  let kws := (["struct", "union", "enum"].map fun k => treeKw k hFuel t).foldl
    (fun acc c => acc.bind fun a => c.map (a + ·)) (some 0)
  objDeclarator specs d &&
    specs.all (fun
      | .storage _ | .func _ | .su .. | .enum .. => false
      | _ => true) &&
    kws == some refs.length &&
    !treeCompound hFuel t &&
    !treeAny (fun y => treeAny (· == y) hFuel fd.tree || declB (· == y) hFuel body) hFuel t

/-- The function definition `fd`, `body` of the function `f`, with its
objects with static storage duration in blocks that may be declared at
file scope (`hoistOk`) declared there, under their names `hoistName`:
those declarations, in the order of the source, and the body without
them; from the `k`-th declaration with `static` on, with the names
`done` already taken, and `n` the most declarations left to look at. -/
def hoistBody (f : String) (fd : Declarator) :
    Nat → Nat → List String → List BlockItem → List ExtDecl × List BlockItem
  | 0, _, _, body => ([], body)
  | n + 1, k, done, body =>
    match takeB f hFuel k body with
    | some (.inr ((l, specs, .mk ps dd, x, i), body')) =>
      let y := hoistName f x
      let i' : Option (Option Init) := match i with
        | some i => (renI x y hFuel i).map some
        | none => some none
      match i', ddRename y hFuel dd with
      | some i', some dd' =>
        if hoistOk fd body' specs (.mk ps dd) i && !done.contains y then
          let r := hoistBody f fd n k (y :: done) body'
          (.decl l (.decl (.storage "static" :: specs) [⟨.mk ps dd', i'⟩]) :: r.1, r.2)
        else hoistBody f fd n (k + 1) done body
      | _, _ => hoistBody f fd n (k + 1) done body
    | _ => ([], body)

/-- Whether the specifiers have `inline` (§6.7.4). -/
def isInline (specs : List Spec) : Bool :=
  specs.any fun | .func "inline" => true | _ => false

/-- Whether a declaration of the translation unit declares the function
`f` with `inline` (§6.7.4). -/
def inlineDecl (f : String) : ExtDecl → Bool
  | .fn _ specs d _ _ => d.name? == some f && isInline specs
  | .decl _ (.decl specs ds) => isInline specs && ds.any (·.d.name? == some f)
  | .decl _ (.assert ..) => false

/-- The translation unit with the objects with static storage duration of
the blocks of its function definitions that may be declared at file
scope declared there (`hoistBody`), each just before its function, if the
unit has one declarator in each declaration (`extSingle`). -/
def hoistUnit (tu : TransUnit) : TransUnit :=
  if tu.all extSingle then
    tu.flatMap fun
      | .fn l specs d [] body =>
        match d.name? with
        | some f =>
          if tu.any (inlineDecl f) then [.fn l specs d [] body]
          else
            let r := hoistBody f d hFuel 0 [] body
            r.1 ++ [.fn l specs d [] r.2]
        | none => [.fn l specs d [] body]
      | e => [e]
  else tu

/-- The external declarations the elaborator compiles and the surface
semantics takes the meaning of, for a translation unit whose declarations
have one declarator each (`Ast.splitUnit`): the unit with the objects of
its blocks with static storage duration at file scope (`hoistUnit`), after
the declarations of the arrays of its string literals (`strDecls`). -/
def unitDecls (tu : TransUnit) : TransUnit :=
  let h := hoistUnit tu
  strDecls h ++ h

end safecc.Front.Ast
