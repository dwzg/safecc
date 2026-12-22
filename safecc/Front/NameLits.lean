-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Strings

/-!
# The objects of the compound literals of a function

A compound literal in the body of a function designates an unnamed
object with automatic storage duration (§6.5.2.5p4, p5): one object for
each literal of the source, whose lifetime is that of the innermost
enclosing block (§6.5.2.5p5, §6.2.4p6), from the entry into that block
until its execution ends, whether or not the literal is evaluated. The
object is initialized each time the literal is evaluated (§6.2.4p6: "if
an initialization is specified for the object, it is performed each time
the declaration or compound literal is reached in the execution of the
block"), and keeps its value in between: where a jump goes back in the
same block, the literal designates the same object again (§6.5.2.5p16,
example 8).

So the object is one that a declaration of the block declares, but that
its initialization is where the literal is, not where the declaration
is. safecc gives it a name that no identifier of the source is
(`Elab.litName`, §6.4.2.1p1) and declares it so (`litDecl`): in the
innermost enclosing block, before the block item with the literal, by a
declaration with the type name of the literal and its initializer list,
which gives an array of unknown size its size (§6.5.2.5p3, §6.7.9p22).
Such a declaration initializes nothing (`Elab.isLitName`). In the
literal, the abstract declarator of the type name gets the name
(`Declarator.fill`): the literal then designates the object of that name,
which it initializes. That is what the elaborator compiles and what the
surface semantics takes the meaning of (`unitDecls`).

The innermost enclosing block (§6.8p3) is not only the one of a compound
statement: a selection statement and an iteration statement are blocks,
and so are their substatements (§6.8.4p3, §6.8.5p5). The literals of the
controlling expression of `if`, `switch`, `while` or `do`, and of the
expressions of `for`, are declared in a compound statement around the
statement, and those of a substatement in one around the substatement
(`inOwnBlock`). Literals in a loop's body are so new objects in each
iteration, and those in its expressions are not.

A `for` statement whose first clause is a declaration and with a literal
in its other expressions becomes the block it is equivalent to
(§6.8.5.3p1: the scope of what the clause declares is the rest of the
statement, and the clause is reached before the first evaluation of the
controlling expression), so that the literals are in the scope of what
the declaration declares.

Not named, and left to the elaborator, which allocates an object for
each such literal where it meets it, are the literals
* of a type name, of the constant expression of a `case` label or of a
  static assertion, and of a declaration other than of an object with
  automatic storage duration;
* of a declaration whose identifier is named in one of them
  (`Tree.names`), which is not in scope before the declaration
  (§6.2.1p7);
* of an expression or declaration that defines a structure, union or
  enumeration type (`Tree.defines`), whose tag or constants a literal
  may name.
The surface semantics gives no meaning to a literal that is not named.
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

/-- The declaration of the object of the compound literal
`( specs d ) { items }` with the name `x` (§6.5.2.5p4, p5), from line `l`:
the type name with `x` as the identifier, and the initializer list, which
completes an array of unknown size (§6.7.9p22) and initializes nothing
(`Elab.isLitName`). -/
def litDecl (l : Nat) (x : String) (specs : List Spec) (d : Declarator) (items : List InitItem)
    (c : Bool) : BlockItem :=
  .decl l (.decl specs [⟨d.fill x, some (.list items c)⟩])

/-- How many literals are named, and the declarations of the objects of
those of the block item so far, in the order of the source, that of a
literal in another before that of the other. -/
abbrev NameM := StateM (Nat × List BlockItem)

mutual
/-- The expression with its compound literals named (`Elab.litName`), but
those in type names, and the declarations of their objects (`litDecl`),
from line `l`. -/
def nameE (l : Nat) : Expr → NameM Expr
  | .compound (.mk specs d) items c => do
    let items ← nameItems l items
    let (n, ds) ← get
    let x := Elab.litName n
    set (n + 1, ds ++ [litDecl l x specs d items c])
    return .compound (.mk specs (d.fill x)) items c
  | e@(.ident _) | e@(.const _) | e@(.string _) | e@(.sizeofT _) | e@(.alignofT _) => return e
  | .paren e => return .paren (← nameE l e)
  | .member e a f => return .member (← nameE l e) a f
  | .postfix d e => return .postfix d (← nameE l e)
  | .prefix d e => return .prefix d (← nameE l e)
  | .unary op e => return .unary op (← nameE l e)
  | .sizeofE e => return .sizeofE (← nameE l e)
  | .cast t e => return .cast t (← nameE l e)
  | .index a b => return .index (← nameE l a) (← nameE l b)
  | .binary op a b => return .binary op (← nameE l a) (← nameE l b)
  | .assign op a b => return .assign op (← nameE l a) (← nameE l b)
  | .comma a b => return .comma (← nameE l a) (← nameE l b)
  | .cond c a b => return .cond (← nameE l c) (← nameE l a) (← nameE l b)
  | .call f as => return .call (← nameE l f) (← nameL l as)
  | .generic c as => return .generic (← nameE l c) (← nameAssocs l as)

/-- `nameE` on each expression of a list. -/
def nameL (l : Nat) : List Expr → NameM (List Expr)
  | [] => return []
  | e :: es => return (← nameE l e) :: (← nameL l es)

/-- `nameE` on the expressions of generic associations. -/
def nameAssocs (l : Nat) : List GenericAssoc → NameM (List GenericAssoc)
  | [] => return []
  | .mk t e :: rest => return .mk t (← nameE l e) :: (← nameAssocs l rest)

/-- `nameE` on the expressions of an initializer. -/
def nameI (l : Nat) : Init → NameM Init
  | .expr e => return .expr (← nameE l e)
  | .list items c => return .list (← nameItems l items) c

/-- `nameE` on the initializers of a list; the designators, constant
expressions (§6.7.9p6), are as they are. -/
def nameItems (l : Nat) : List InitItem → NameM (List InitItem)
  | [] => return []
  | .mk ds i :: rest => return .mk ds (← nameI l i) :: (← nameItems l rest)
end

/-- `nameE` on an expression of a statement, if it has a literal to name
and defines no type. -/
def nameX (l : Nat) (e : Expr) : NameM Expr := fun s =>
  let r := nameE l e (s.1, [])
  if r.2.2.isEmpty || definesTree treeFuel (e.at 0) then (e, s) else (r.1, (r.2.1, s.2 ++ r.2.2))

/-- `nameX` on an optional expression. -/
def nameO (l : Nat) : Option Expr → NameM (Option Expr)
  | some e => return some (← nameX l e)
  | none => return none

/-- Whether the declaration specifiers are of an object with automatic
storage duration (§6.2.4p5, §6.7.1), and define no type: no storage-class
specifier but `auto` and `register`. -/
def autoSpecs (specs : List Spec) : Bool :=
  specs.all fun
    | .storage k => k == "auto" || k == "register"
    | .su .. | .enum .. => false
    | _ => true

/-- `nameE` on the initializer of a declaration in a block, if it has a
literal to name, of an object with automatic storage duration whose
identifier no literal of the initializer names. -/
def nameD (l : Nat) (d : Decl) : NameM Decl := fun s =>
  match d with
  | .decl specs [⟨dr, some i⟩] =>
    let r := (nameI l i).run (s.1, [])
    match dr.name? with
    | some x =>
      if !r.2.2.isEmpty && autoSpecs specs && !definesTree treeFuel i.tree && r.2.2.all fun
          | .decl _ d => !namesTree x treeFuel d.tree
          | .stmt .. => false then
        (.decl specs [⟨dr, some r.1⟩], (r.2.1, s.2 ++ r.2.2))
      else (d, s)
    | none => (d, s)
  | d => (d, s)

/-- The statement `p` gives, as a block of its own (§6.8.4p3, §6.8.5p5):
in a compound statement after the declarations of the objects of its
literals, if it has any. -/
def inOwnBlock (l : Nat) (p : NameM Stmt) : NameM Stmt := fun s =>
  let r := p.run (s.1, [])
  (if r.2.2.isEmpty then r.1 else .compound (r.2.2 ++ [.stmt l r.1]), (r.2.1, s.2))

/-- `nameO` on the second and third clauses of a `for` statement, if its
declaration `d` meets the constraint of §6.8.5p3. -/
def nameClauses (l : Nat) (d : Decl) (c st : Option Expr) : NameM (Option Expr × Option Expr) :=
  match d with
  | .decl specs _ =>
    if autoSpecs specs then do return (← nameO l c, ← nameO l st) else return (c, st)
  | .assert .. => return (c, st)

/-- `for ( d c ; st ) s`, with `s` as `p` gives it (§6.8.5.3p1): with a
literal in `c` or `st`, the block it is equivalent to, in which the
objects of those literals are declared after `d`. A declaration that the
constraint of §6.8.5p3 forbids is left to the elaborator, which rejects
it. -/
def nameFor (l : Nat) (d : Decl) (c st : Option Expr) (p : NameM Stmt) : NameM Stmt := fun s0 =>
  let r1 := nameD l d s0
  let r2 := nameClauses l d c st (r1.2.1, [])
  let r3 := p (r2.2.1, [])
  (if r2.2.2.isEmpty then .forDecl r1.1 r2.1.1 r2.1.2 r3.1
    else .compound (.decl l r1.1 :: r2.2.2 ++ [.stmt l (.for none r2.1.1 r2.1.2 r3.1)]),
    (r3.2.1, r1.2.2))

mutual
/-- The statement with its compound literals named, and the declarations
of the objects of those whose innermost enclosing block (§6.8p3) is the
block the statement is in. -/
def nameS (l : Nat) : Stmt → NameM Stmt
  | .labeled x s => return .labeled x (← nameS l s)
  | .case e s => return .case e (← nameS l s)
  | .default s => return .default (← nameS l s)
  | .expr e => return .expr (← nameO l e)
  | .return e => return .return (← nameO l e)
  | s@(.goto _) | s@.continue | s@.break => return s
  | .compound items => return .compound (← nameB items)
  | .ifThen c t => inOwnBlock l do return .ifThen (← nameX l c) (← inOwnBlock l (nameS l t))
  | .ifElse c t e => inOwnBlock l do
    return .ifElse (← nameX l c) (← inOwnBlock l (nameS l t)) (← inOwnBlock l (nameS l e))
  | .switch c s => inOwnBlock l do return .switch (← nameX l c) (← inOwnBlock l (nameS l s))
  | .while c s => inOwnBlock l do return .while (← nameX l c) (← inOwnBlock l (nameS l s))
  | .doWhile s c => inOwnBlock l do return .doWhile (← inOwnBlock l (nameS l s)) (← nameX l c)
  | .for i c st s => inOwnBlock l do
    return .for (← nameO l i) (← nameO l c) (← nameO l st) (← inOwnBlock l (nameS l s))
  | .forDecl d c st s => inOwnBlock l (nameFor l d c st (inOwnBlock l (nameS l s)))

/-- The block items with their compound literals named, the declarations
of the objects of those of an item (`litDecl`) before the item. -/
def nameB : List BlockItem → NameM (List BlockItem)
  | [] => return []
  | .decl l d :: rest => fun s =>
    let (d, s1) := (nameD l d).run (s.1, [])
    let (rest, s2) := (nameB rest).run (s1.1, [])
    (s1.2 ++ .decl l d :: rest, (s2.1, s.2))
  | .stmt l st :: rest => fun s =>
    let (st, s1) := (nameS l st).run (s.1, [])
    let (rest, s2) := (nameB rest).run (s1.1, [])
    (s1.2 ++ .stmt l st :: rest, (s2.1, s.2))
end

/-- The translation unit with the compound literals of its function
definitions named (`nameB`), if it has one declarator in each declaration
(`extSingle`). The literals outside the body of a function have static
storage duration (§6.5.2.5p5). -/
def nameUnit (tu : TransUnit) : TransUnit :=
  if tu.all extSingle then
    tu.map fun
      | .fn l specs d kr body => .fn l specs d kr ((nameB body).run (0, [])).1
      | e => e
  else tu

/-- The external declarations the elaborator compiles and the surface
semantics takes the meaning of, for a translation unit whose declarations
have one declarator each (`Ast.splitUnit`): those of the unit, with the
objects of the compound literals of its functions declared in their
blocks (`nameUnit`), after the declarations of the arrays of its string
literals (`strDecls`). -/
def unitDecls (tu : TransUnit) : TransUnit := strDecls tu ++ nameUnit tu

end safecc.Front.Ast
