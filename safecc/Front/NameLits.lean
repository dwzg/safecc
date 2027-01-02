-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Strings
import safecc.Front.Rewrite
import safecc.Front.Callees
import safecc.Front.Units
import safecc.Front.Sem.Cst

/-!
# The unnamed objects of a function: compound literals, values and arguments of calls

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

## The values of calls

A member may be selected of the value of a call that returns a structure
or union, `f(args).m` (§6.5.2.3p3). That value is no lvalue, and it is in
an object where the member has array type (§6.2.4p8: an object with
automatic storage duration and temporary lifetime); the implementation
keeps it in an object in any case. The object gets a name in the same way,
and is declared in the same place, by `T x = f(args);` (`callDecl`), with
the type name `T` of the return type of `f` (`Rets`), a declaration that
initializes nothing, as that of a literal; and the member is selected of
the value of the assignment `x = f(args)` (§6.5.16p3), which is the value
of the call: `(x = f(args)).m`. So the call is evaluated where it stands,
once, and its value is what the assignment stores: `x` has the type of the
value, without its qualifiers, and no expression of the source names `x`.
Nothing can modify `x` between the assignment and the selection of the
member, nor be observed of it.

It is done where the return type of what is called is a structure or union type
that has a tag, or has a typedef name, and that tag or typedef name still names
it where the call stands (`Rets.enter`, §6.2.1p4), so that `T` names the return
type there. What is called is a function, or an object, an element of an array
or a member that points to one (`Rets.callee`). Members are known by their names:
where the members with one name, of any structures, point to functions with
different return types, the call is left to the elaborator, as other calls are.

An array member of the value is converted to a pointer to its first element
(§6.3.2.1p3), which lies in the object: `(*(x = f(args), &x)).m[i]`
(`derefKept`). It is done where an element of the array is read (`keptDims`). To
modify one is undefined, and so is using a pointer to one after the full
expression (§6.2.4p8); but the object with a name is one like others, and it
is there until its block ends, so these programs would get a meaning. They
are left to the elaborator too.

## The arguments of functions that take a variable number of them

A call of a function declared with `, ...` passes the arguments after
those for its parameters (§6.5.2.2p7) so that the function can reach them
by `<stdarg.h>` (§7.16). Where they are in the meantime the standard leaves
to the implementation (§7.16p3). safecc keeps them in an object of the
calling function: an array of `unsigned long long`, one element for each
argument (`argsDecl`), or where one may need more than eight bytes an array of `long double` that is large
enough, which gets a name and is declared in the same way as
the object of a compound literal, in the innermost enclosing block. In the
call, the arguments are put together as one (`Expr.trailing`), which stores
them there, each in an element, or as many as it needs, as an object of its own type, and is the
address of the object. The object is the implementation's: no expression of
the source names it, and only `<stdarg.h>` gives a pointer into it.

It is done where the call names a function that a declaration of the unit
declares with an ellipsis (`variadic?`), whose identifier is not
declared again in the function that contains the call, or a pointer to such a function
(`Rets.more`): an object, an element of an array, a member, or what a cast gives. For other calls, and
where an argument needs more than one element, the elaborator allocates an
object of the size that is needed.
-/

namespace safecc.Front.Ast

/-- The declaration of the object of the compound literal
`( specs d ) { items }` with the name `x` (§6.5.2.5p4, p5), from line `l`:
the type name with `x` as the identifier, and the initializer list, which
completes an array of unknown size (§6.7.9p22) and initializes nothing
(`Elab.isLitName`). -/
def litDecl (l : Nat) (x : String) (specs : List Spec) (d : Declarator) (items : List InitItem)
    (c : Bool) : BlockItem :=
  .decl l (.decl specs [⟨d.fill x, some (.list items c)⟩])

/-- The type specifier for the object that keeps the value of the
expression, if it is a call that `rets` has the return type of. -/
def callRet (rets : Rets) : Expr → Option Spec
  | .call f _ => (rets.callee f).map RetTy.spec
  | _ => none

/-- The declaration of the object `x` that keeps the value of the call `e`
(§6.2.4p8), of a type that `s` names, from line `l`: `s x = e;`, which
initializes nothing (`Elab.isLitName`). -/
def callDecl (l : Nat) (x : String) (s : Spec) (e : Expr) : BlockItem :=
  .decl l (.decl [s] [⟨.mk [] (.ident x), some (.expr e)⟩])

/-- The declaration of the object `x` for `k` arguments of a call (§7.16p3),
from line `l`: `unsigned long long x[k];`. If some of them may need more than eight bytes (`Rets.wideSize`), and
`ws` are their sizes, it is an array of `long double`, which has 16 bytes and is aligned to as many: `long double x[(i + (w + 15) / 8 + … ) / 2];`,
with `i` one more than the number of the others, so that the array has for each `w` the elements of eight bytes that it takes and one more, to align it. -/
def argsDecl (l : Nat) (x : String) (k : Nat) (ws : List Expr) : BlockItem :=
  let c (n : Nat) : Expr := .const (.int n .int)
  if ws.isEmpty then
    .decl l (.decl [.prim "unsigned", .prim "long", .prim "long"]
      [⟨.mk [] (.array (.ident x) [] (some (c k))), none⟩])
  else
    let n := ws.foldl (fun e w => .binary .add e (.binary .div (.paren (.binary .add w (c 15))) (c 8))) (c (k - ws.length + 1))
    .decl l (.decl [.prim "long", .prim "double"]
      [⟨.mk [] (.array (.ident x) [] (some (.binary .div (.paren n) (c 2)))), none⟩])

/-- How many literals are named, and the declarations of the objects of
those of the block item so far, in the order of the source, that of a
literal in another before that of the other. -/
abbrev NameM := StateM (Nat × List BlockItem)

variable (rets : Rets)

/-- The expression `e`, of which a member is selected, with the values of
the calls that may be its value (§6.5.1p5, §6.5.15p4, §6.5.17p2) assigned to
objects (`callDecl`): `x = f(args)` for `f(args)` (§6.5.16p3). -/
def keepCall (l : Nat) : Expr → NameM Expr
  | .paren e => return .paren (← keepCall l e)
  | .cond c a b => return .cond c (← keepCall l a) (← keepCall l b)
  | .comma a b => return .comma a (← keepCall l b)
  | e =>
    match callRet rets e with
    | some s => do
      let (n, ds) ← get
      let x := Elab.litName n
      set (n + 1, ds ++ [callDecl l x s e])
      return .paren (.assign "=" (.ident x) e)
    | none => return e

/-- The address of the object that keeps the value of a call (`keepCall`), after
the call: `(x = f(args), &x)`; of the calls that may give the value of the
expression. -/
def addrKept : Expr → Option Expr
  | .paren (.assign "=" (.ident x) e) =>
    if Elab.isLitName x then some (.paren (.comma (.assign "=" (.ident x) e) (.unary "&" (.ident x)))) else none
  | .paren e => (addrKept e).map .paren
  | .cond c a b =>
    match addrKept a, addrKept b with
    | some a, some b => some (.paren (.cond c a b))
    | _, _ => none
  | .comma a b => (addrKept b).map fun b => .paren (.comma a b)
  | _ => none

/-- The value of a call, or a member of it, as the object that keeps it
(§6.2.4p8: a structure value with an array member is in an object):
`*(x = f(args), &x)` for `(x = f(args))`. For an array member of which an element
is read: the array is converted to a pointer into that object (§6.3.2.1p3); and for a
`volatile` member that is read, which is an access to an object (§6.7.3p7). -/
def derefKept : Expr → Expr
  | .member e false f => .member (derefKept e) false f
  | e =>
    match addrKept e with
    | some p => .paren (.unary "*" p)
    | none => e

/-- As many array derivations as any member has (§5.2.4.1p1: 12 have to be
translated), for the operand of `sizeof`. -/
def anyDims : Nat := 1000

/-- Whether the member `f` of the value of a call may be selected of the object
that keeps it (`derefKept`), where `c` array derivations of what is selected
are gone by subscripts and `*` (none: the lvalue is not read): the number of
those of the member. An array member of which no element is read is left to
the elaborator: the pointer it gives could be used after the lifetime of the
object, which is over with the full expression (§6.2.4p8), but the lifetime of
the object with a name is that of the block. -/
def keptDims (f : String) (c : Option Nat) : Option Nat :=
  match c, rets.mem f with
  | some k, some s => if s.dims ≤ k then some s.dims else none
  | _, _ => none

/-- The arguments `as` of a call of the function that `f` is, with those
after the arguments for the parameters put together as one
(`Expr.trailing`), if `f` designates or points to a function that `rets` has with an ellipsis (`Rets.more`)
and there are enough of them (§6.5.2.2p2): in an object that is declared for
them (`argsDecl`), if there are any. Their sizes are taken from `as0`, the arguments as they are in the source. -/
def nameTrailing (l : Nat) (f : Expr) (as0 as : List Expr) : NameM (List Expr) :=
  match rets.more f with
  | some k =>
    if as.length < k then return as
    else if as.length = k then return as ++ [.trailing "" []]
    else do
      let (n, ds) ← get
      let x := Elab.litName n
      set (n + 1, ds ++ [argsDecl l x (as.length - k) ((as0.drop k).filterMap rets.wideSize)])
      return as.take k ++ [.trailing x (as.drop k)]
  | none => return as

mutual
/-- The expression with its compound literals named (`Elab.litName`), but
those in type names, with the values of the calls of which a member is
selected kept in objects (`keepCall`), with the arguments after the named
ones of the calls put together (`nameTrailing`), and the declarations of
their objects (`litDecl`), from line `l`. `c` says how the expression is used
(`keptDims`): its value is read after so many subscripts and `*`, or it is
modified or its address taken (`none`). -/
def nameE (l : Nat) (c : Option Nat) : Expr → NameM Expr
  | .compound (.mk specs d) items cm => do
    let items ← nameItems l items
    let (n, ds) ← get
    let x := Elab.litName n
    set (n + 1, ds ++ [litDecl l x specs d items cm])
    return .compound (.mk specs (d.fill x)) items cm
  | e@(.ident _) | e@(.const _) | e@(.string _) | e@(.sizeofT _) | e@(.alignofT _) => return e
  | .paren e => return .paren (← nameE l c e)
  | .member e true f => return .member (← nameE l (some 0) e) true f
  | .member e false f => do
    let n := keptDims rets f c
    let e ← nameE l (n.map fun _ => 0) e
    -- the value of a call is no lvalue (§6.5.2.2p5): `->` selects a member
    -- of an object
    let e ← keepCall rets l e
    let vol := (rets.mem f).any (·.vol)
    return .member (if n.any fun n => n != 0 || vol then derefKept e else e) false f
  | .postfix d e => return .postfix d (← nameE l none e)
  | .prefix d e => return .prefix d (← nameE l none e)
  | .unary op e =>
    return .unary op (← nameE l (if op == "*" then c.map (· + 1) else if op == "&" then none else some 0) e)
  -- the operand is not evaluated (§6.5.3.4p2): of an array only the type is used
  | .sizeofE e => return .sizeofE (← nameE l (some anyDims) e)
  | .cast t e => return .cast t (← nameE l (some 0) e)
  | .index a b => return .index (← nameE l (c.map (· + 1)) a) (← nameE l (some 0) b)
  | .binary op a b => return .binary op (← nameE l (some 0) a) (← nameE l (some 0) b)
  | .assign op a b => return .assign op (← nameE l none a) (← nameE l (some 0) b)
  | .comma a b => return .comma (← nameE l (some 0) a) (← nameE l (some 0) b)
  | .cond c a b => return .cond (← nameE l (some 0) c) (← nameE l (some 0) a) (← nameE l (some 0) b)
  | .call f as => do
    let f ← nameE l (some 0) f
    let as' ← nameL l as
    return .call f (← nameTrailing rets l f as as')
  | .trailing x as => return .trailing x (← nameL l as)
  | .generic c as => return .generic (← nameE l (some 0) c) (← nameAssocs l as)

/-- `nameE` on each expression of a list. -/
def nameL (l : Nat) : List Expr → NameM (List Expr)
  | [] => return []
  | e :: es => return (← nameE l (some 0) e) :: (← nameL l es)

/-- `nameE` on the expressions of generic associations. -/
def nameAssocs (l : Nat) : List GenericAssoc → NameM (List GenericAssoc)
  | [] => return []
  | .mk t e :: rest => return .mk t (← nameE l (some 0) e) :: (← nameAssocs l rest)

/-- `nameE` on the expressions of an initializer. -/
def nameI (l : Nat) : Init → NameM Init
  | .expr e => return .expr (← nameE l (some 0) e)
  | .list items c => return .list (← nameItems l items) c

/-- `nameE` on the initializers of a list; the designators, constant
expressions (§6.7.9p6), are as they are. -/
def nameItems (l : Nat) : List InitItem → NameM (List InitItem)
  | [] => return []
  | .mk ds i :: rest => return .mk ds (← nameI l i) :: (← nameItems l rest)
end

/-- `nameE` on an expression of a statement, if there is nothing to declare
or it defines no type. -/
def nameX (l : Nat) (e : Expr) : NameM Expr := fun s =>
  let r := nameE rets l (some 0) e (s.1, [])
  if r.2.2.isEmpty || !definesTree treeFuel (e.at 0) then (r.1, (r.2.1, s.2 ++ r.2.2)) else (e, s)

/-- `nameX` on an optional expression. -/
def nameO (l : Nat) : Option Expr → NameM (Option Expr)
  | some e => return some (← nameX rets l e)
  | none => return none

/-- Whether the declaration specifiers are of an object with automatic
storage duration (§6.2.4p5, §6.7.1), and define no type: no storage-class
specifier but `auto` and `register`. -/
def autoSpecs (specs : List Spec) : Bool :=
  specs.all fun
    | .storage k => k == "auto" || k == "register"
    | .su .. | .enum .. => false
    | _ => true

/-- `nameE` on the initializer of a declaration in a block of an object with
automatic storage duration, if there is nothing to declare, or it defines no
type and what is to be declared does not name the identifier of the object. -/
def nameD (l : Nat) (d : Decl) : NameM Decl := fun s =>
  match d with
  | .decl specs [⟨dr, some i⟩] =>
    let r := (nameI rets l i).run (s.1, [])
    match dr.name? with
    | some x =>
      if autoSpecs specs && (r.2.2.isEmpty || !definesTree treeFuel i.tree && r.2.2.all fun
          | .decl _ d => !namesId x treeFuel d.tree
          | .stmt .. => false) then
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
    if autoSpecs specs then do return (← nameO rets l c, ← nameO rets l st) else return (c, st)
  | .assert .. => return (c, st)

/-- `for ( d c ; st ) s`, with `s` as `p` gives it (§6.8.5.3p1): with a
literal in `c` or `st`, the block it is equivalent to, in which the
objects of those literals are declared after `d`. A declaration that the
constraint of §6.8.5p3 forbids is left to the elaborator, which rejects
it. -/
def nameFor (l : Nat) (d : Decl) (c st : Option Expr) (p : NameM Stmt) : NameM Stmt := fun s0 =>
  let r1 := nameD rets l d s0
  let r2 := nameClauses rets l d c st (r1.2.1, [])
  let r3 := p (r2.2.1, [])
  (if r2.2.2.isEmpty then .forDecl r1.1 r2.1.1 r2.1.2 r3.1
    else .compound (.decl l r1.1 :: r2.2.2 ++ [.stmt l (.for none r2.1.1 r2.1.2 r3.1)]),
    (r3.2.1, r1.2.2))

mutual
/-- The statement with its compound literals named, and the declarations
of the objects of those whose innermost enclosing block (§6.8p3) is the
block the statement is in, in the scope `rets`. -/
def nameS (rets : Rets) (l : Nat) : Stmt → NameM Stmt
  | .labeled x s => return .labeled x (← nameS rets l s)
  | .case e s => return .case e (← nameS rets l s)
  | .default s => return .default (← nameS rets l s)
  | .expr e => return .expr (← nameO rets l e)
  | .return e => return .return (← nameO rets l e)
  | s@(.goto _) | s@.continue | s@.break => return s
  | .compound items => return .compound (← nameB rets items)
  | .ifThen c t => inOwnBlock l do return .ifThen (← nameX rets l c) (← inOwnBlock l (nameS rets l t))
  | .ifElse c t e => inOwnBlock l do
    return .ifElse (← nameX rets l c) (← inOwnBlock l (nameS rets l t)) (← inOwnBlock l (nameS rets l e))
  | .switch c s => inOwnBlock l do return .switch (← nameX rets l c) (← inOwnBlock l (nameS rets l s))
  | .while c s => inOwnBlock l do return .while (← nameX rets l c) (← inOwnBlock l (nameS rets l s))
  | .doWhile s c => inOwnBlock l do return .doWhile (← inOwnBlock l (nameS rets l s)) (← nameX rets l c)
  | .for i c st s => inOwnBlock l do
    return .for (← nameO rets l i) (← nameO rets l c) (← nameO rets l st) (← inOwnBlock l (nameS rets l s))
  | .forDecl d c st s => inOwnBlock l (nameFor (rets.enter d) l d c st (inOwnBlock l (nameS (rets.enter d) l s)))

/-- The block items with their compound literals named, the declarations
of the objects of those of an item (`litDecl`) before the item. -/
def nameB (rets : Rets) : List BlockItem → NameM (List BlockItem)
  | [] => return []
  | .decl l d :: rest => fun s =>
    let rets := rets.enter d
    let (d, s1) := (nameD rets l d).run (s.1, [])
    let (rest, s2) := (nameB rets rest).run (s1.1, [])
    (s1.2 ++ .decl l d :: rest, (s2.1, s.2))
  | .stmt l st :: rest => fun s =>
    let (st, s1) := (nameS rets l st).run (s.1, [])
    let (rest, s2) := (nameB rets rest).run (s1.1, [])
    (s1.2 ++ .stmt l st :: rest, (s2.1, s.2))
end

/-! ## Compound literals outside the bodies of functions

"If the compound literal occurs outside the body of a function, the object has
static storage duration" (§6.5.2.5p5): it is initialized once, before program
startup (§5.1.2p1), by constant expressions (§6.5.2.5p3). So it is the object
that a declaration at file scope declares, `static T x = { items };`, but that
it has no name in the source: `statUnit` puts that declaration before the one
the literal is in, with a name that no identifier is (`Elab.statLitName`,
§6.4.2.1p1), and the name in the place of the literal. A literal in the list of
another is declared before it. -/

mutual
/-- The expression with its compound literals replaced by the names of objects
that are declared for them (`statDecl`), but those of type names and of the
operands that a constant expression does not have (§6.6p3). -/
def statE (l : Nat) : Expr → NameM Expr
  | .compound (.mk specs d) items c => do
    let items ← statItems l items
    let (n, ds) ← get
    let x := Elab.statLitName n
    set (n + 1, ds ++ [.decl l (.decl (.storage "static" :: specs) [⟨d.fill x, some (.list items c)⟩])])
    return .ident x
  | .paren e => return .paren (← statE l e)
  | .member e a f => return .member (← statE l e) a f
  | .unary op e => return .unary op (← statE l e)
  | .cast t e => return .cast t (← statE l e)
  | .sizeofE e => return .sizeofE (← statE l e)
  | .index a b => return .index (← statE l a) (← statE l b)
  | .binary op a b => return .binary op (← statE l a) (← statE l b)
  | .cond c a b => return .cond (← statE l c) (← statE l a) (← statE l b)
  | e => return e

/-- `statE` on the expressions of an initializer. -/
def statI (l : Nat) : Init → NameM Init
  | .expr e => return .expr (← statE l e)
  | .list items c => return .list (← statItems l items) c

/-- `statE` on the initializers of a list. -/
def statItems (l : Nat) : List InitItem → NameM (List InitItem)
  | [] => return []
  | .mk ds i :: rest => return .mk ds (← statI l i) :: (← statItems l rest)
end

/-- The external declarations with the compound literals in the initializers of
their declarations replaced (`statE`), from the literal number `n` on. Left to
the elaborator are those of a declaration that defines a structure, union or
enumeration type, which a literal may name, and of one whose identifier is named
in a literal, which is not in scope before the declaration (§6.2.1p7). -/
def statExts : Nat → TransUnit → TransUnit
  | _, [] => []
  | n, .decl l (.decl specs [⟨d, some i⟩]) :: rest =>
    let r := (statI l i).run (n, [])
    if r.2.2.isEmpty || definesTree treeFuel (Decl.decl specs [⟨d, some i⟩]).tree ||
        r.2.2.any (fun
          | .decl _ b => namesId (d.name?.getD "") treeFuel b.tree
          | .stmt .. => true) then
      .decl l (.decl specs [⟨d, some i⟩]) :: statExts n rest
    else
      r.2.2.filterMap (fun
        | .decl l b => some (.decl l b)
        | .stmt .. => none) ++ .decl l (.decl specs [⟨d, some r.1⟩]) :: statExts r.2.1 rest
  | n, e :: rest => e :: statExts n rest

/-- Whether an initializer at file scope has a compound literal that `statE`
replaces. -/
def litAny (tu : TransUnit) : Bool := tu.any fun
  | .decl l (.decl _ [⟨_, some i⟩]) => !((statI l i).run (0, [])).2.2.isEmpty
  | _ => false

/-- The translation unit with the compound literals outside the bodies of its
functions declared (`statExts`), if it has one declarator in each declaration
(`extSingle`). -/
def statUnit (tu : TransUnit) : TransUnit :=
  if litAny tu && tu.all extSingle then statExts 0 tu else tu

/-- A unit without a compound literal at file scope is its own `statUnit`. -/
theorem statUnit_same {tu : TransUnit} (h : litAny tu = false) : statUnit tu = tu := by
  simp [statUnit, h]

/-- Nor is a unit with more than one declarator in a declaration changed. -/
theorem statUnit_multi {tu : TransUnit} (h : tu.all extSingle = false) : statUnit tu = tu := by
  simp [statUnit, h]

/-- The translation unit with the compound literals of its function
definitions, the values of calls of which a member is selected and the
arguments of calls after the named ones, named (`nameB`), if it has one declarator in each declaration
(`extSingle`). The literals outside the body of a function have static
storage duration (§6.5.2.5p5): `statUnit`. -/
def nameUnit (tu : TransUnit) : TransUnit :=
  if tu.all extSingle then
    let rets := Rets.file (tu.map fun
      | .fn _ specs d _ _ => .decl specs [⟨d, none⟩]
      | .decl _ d => d)
    tu.map fun
      | .fn l specs d kr body =>
        .fn l specs d kr ((nameB (rets.params d kr body) body).run (0, [])).1
      | e => e
  else tu

/-! ## The name of a function in it -/

/-- The declaration of `__func__` in the function `f` (§6.4.2.2p1), from
line `l`: `static const char __func__[] = "f";`. -/
def funcDecl (l : Nat) (f : String) : BlockItem :=
  .decl l (.decl [.storage "static", .qual "const", .prim "char"]
    [⟨.mk [] (.array (.ident funcName) [] none),
      some (.expr (.string (.str .char (f.toUTF8.toList.map (·.toNat)))))⟩])

/-- The function definition, or the declaration, `d`, with the identifier
`__func__` declared by the translator "as if, immediately following the
opening brace of each function definition, the declaration `static const
char __func__[] = "function-name";` appeared" (§6.4.2.2p1), in each
function whose body mentions it. Of one that does not, no expression
designates the object, so that nothing tells whether there is one. -/
def funcExt : ExtDecl → ExtDecl
  | .fn l specs d kr body =>
    if someB (fun | .ident x => x == funcName | _ => false) (fun _ => false) body then
      .fn l specs d kr (funcDecl l (d.name?.getD "") :: body)
    else .fn l specs d kr body
  | e => e

/-- The translation unit with `__func__` declared in its functions
(`funcExt`, §6.4.2.2p1). -/
def funcUnit (tu : TransUnit) : TransUnit := tu.map funcExt

/-- The declaration of `__func__` has one declarator (`extSingle`). -/
theorem funcUnit_single (tu : TransUnit) : (funcUnit tu).all extSingle = tu.all extSingle := by
  simp only [funcUnit, List.all_map]
  congr 1
  funext e
  cases e with
  | decl => rfl
  | fn l specs d kr body =>
    simp only [Function.comp_apply, funcExt]
    split
    · simp [extSingle, itemsSingle, funcDecl, declSingle, specsSingle, specSingle]
    · rfl

/-! ## Tags that a declaration declares by naming them -/

mutual
/-- The tags that a declaration specifier at file scope names before any
declaration of them (§6.7.2.3p8), each with whether it is one of a union, in
order, after those of `st.1`, where the tags `st.2` are declared; and the tags
that are declared after it. Those that parameter declarations name are not
among them, as they have a scope of their own (§6.2.1p4); nor are those of
type names in expressions. -/
def specTags (st : List (Bool × String) × List String) : Spec → List (Bool × String) × List String
  | .suRef u x =>
    -- `Elab.anonTag` is no tag of the source
    if st.2.contains x || x == Elab.anonTag then st else (st.1 ++ [(u, x)], x :: st.2)
  | .su _ x ms => fieldsTags (st.1, x.toList ++ st.2) ms
  | .enum x _ _ => (st.1, x.toList ++ st.2)
  | _ => st

/-- `specTags` for the specifiers of a list. -/
def specsTags (st : List (Bool × String) × List String) :
    List Spec → List (Bool × String) × List String
  | [] => st
  | s :: ss => specsTags (specTags st s) ss

/-- `specTags` for the specifiers of member declarations (§6.7.2.1): a member
list is no scope of its own (§6.2.1p4). -/
def fieldsTags (st : List (Bool × String) × List String) :
    List StructDecl → List (Bool × String) × List String
  | [] => st
  | .field ss _ :: rest => fieldsTags (specsTags st ss) rest
  | .assert .. :: rest => fieldsTags st rest
end

/-- The external declaration `e`, where the tags `seen` are declared, after
declarations of the tags that its specifiers declare by naming them; and the
tags that are declared after it. "If a type specifier of the form
`struct-or-union identifier` occurs other than as part of one of the above
forms, and no other declaration of the identifier as a tag is visible, then
it declares an incomplete structure or union type, and declares the
identifier as the tag of that type" (§6.7.2.3p8), as `struct x;` does
(§6.7.2.3p7). At file scope both have the scope of the rest of the unit
(§6.2.1p4), and the declaration that is put before `e` begins it only
earlier (§6.2.1p7), where nothing names the tag: so
`struct t { struct x *p; };` is `struct x; struct t { struct x *p; };`. -/
def fwdExt (seen : List String) (e : ExtDecl) : List ExtDecl × List String :=
  match e with
  | .decl _ (.decl [.suRef _ x] []) => ([e], x :: seen)
  | .decl l (.decl specs _) | .fn l specs _ _ _ =>
    let r := specsTags ([], seen) specs
    (r.1.map (fun p => .decl l (.decl [.suRef p.1 p.2] [])) ++ [e], r.2)
  | _ => ([e], seen)

/-- The translation unit with the tags that its declarations at file scope
declare by naming them declared before (`fwdExt`, §6.7.2.3p8), where the tags
`seen` are declared. -/
def fwdUnit (seen : List String) : TransUnit → TransUnit
  | [] => []
  | e :: tu => (fwdExt seen e).1 ++ fwdUnit (fwdExt seen e).2 tu

/-- A declaration of a tag has no declarator (`extSingle`). -/
theorem fwdUnit_single : ∀ (seen : List String) (tu : TransUnit),
    (fwdUnit seen tu).all extSingle = tu.all extSingle
  | _, [] => rfl
  | seen, e :: tu => by
    have h : ∀ (l : Nat) (r : List (Bool × String)),
        (r.map fun p => ExtDecl.decl l (.decl [.suRef p.1 p.2] [])).all extSingle = true := by
      intro l r
      simp [extSingle, declSingle, specsSingle, specSingle]
    simp only [fwdUnit, List.all_append, fwdUnit_single _ tu, List.all_cons, fwdExt]
    split <;> simp [h]

/-! ## The object for the address of an lvalue -/

/-- A floating constant (§6.4.4.2). -/
def floatE : Expr → Bool
  | .const (.float _) => true
  | _ => false

/-- The type specifier `float` or `double` (§6.7.2p1). -/
def floatS : Spec → Bool
  | .prim k => k == "float" || k == "double"
  | _ => false

/-- The definition of a structure or union type with a bit-field: a member
declarator with a width (§6.7.2.1p1). -/
def bitS : Spec → Bool
  | .su _ _ ms => ms.any fun
    | .field _ ds => ds.any fun | .mk _ w => w.isSome
    | .assert .. => false
  | _ => false

/-- A constant of type `long double` (§6.4.4.2p4). -/
def ldE : Expr → Bool
  | .const (.float sp) => sp.endsWith "l" || sp.endsWith "L"
  | _ => false

/-- The type specifier `long` (§6.7.2p1), which names of the type `long
double` have, and others too. -/
def longS : Spec → Bool
  | .prim k => k == "long"
  | _ => false

/-- The qualifier `volatile` (§6.7.3p1). -/
def volS : Spec → Bool
  | .qual k => k == "volatile"
  | _ => false

/-- A compound assignment, `++` or `--` (§6.5.16.2, §6.5.3.1, §6.5.2.4). -/
def updE : Expr → Bool
  | .assign op _ _ => op != "="
  | .prefix .. | .postfix .. => true
  | _ => false

/-- Whether an expression has a cast (§6.5.4), as one of a floating value to an
integer type (`Sem.volIn`). -/
def castIn (e : Expr) : Bool := someE (fun
  | .cast .. => true
  | _ => false) (fun _ => false) e

/-- One whose operand has side effects by its form (`Sem.pureE`), or, with
`vol` or if it has a cast, is not an object that the program names, nor a member
of one (`Sem.bfBase`). -/
def stepAsg (vol : Bool) : Expr → Bool
  | .assign op l _ => op != "=" && (!Sem.pureE l || (vol || castIn l) && !Sem.bfBase l)
  | .prefix _ l | .postfix _ l => !Sem.pureE l || (vol || castIn l) && !Sem.bfBase l
  | _ => false

/-- An assignment to a member of a structure or union that is not an object
the program names, nor a member of one (`Sem.bfBase`), or `++` or `--` on
such a member; or a member of a structure or union that an expression designates
that has side effects by its form (`Sem.pureE`), or, with `flt`, a cast. Only members whose identifier `m` holds
of. -/
def memAsg (m : String → Bool) (flt : Bool) : Expr → Bool
  | .assign _ (.member e a f) _ | .prefix _ (.member e a f) | .postfix _ (.member e a f) =>
    m f && !Sem.bfBase (.member e a f)
  | .member e _ f => m f && (!Sem.pureE e || flt && castIn e)
  | _ => false

/-- Whether `p` holds of one of the declaration specifiers `ss`, or one is a typedef
name of `ts`. -/
def specIn (p : Spec → Bool) (ts : List String) (ss : List Spec) : Bool := ss.any fun
  | .typedefName x => ts.contains x
  | s => p s

mutual
/-- The parameters in the function declarators of a declarator (§6.7.6.3). -/
def Declarator.allParams : Declarator → List Param
  | .mk _ d => d.allParams

def DirectDecl.allParams : DirectDecl → List Param
  | .none | .ident _ => []
  | .paren d => d.allParams
  | .array d _ _ => d.allParams
  | .func d ps _ => ps ++ d.allParams
end

/-- The declarators of a unit with their specifiers: of its declarations, in
blocks too (`ExtDecl.allDecls`), of its functions and of their parameters. -/
def allDeclrs (tu : TransUnit) : List (List Spec × Declarator) := tu.flatMap fun e =>
  (match e with
    | .fn _ ss d kr _ => (ss, d) :: d.allParams.map (fun | .mk ss d => (ss, d)) ++ kr.flatMap ofDecl
    | .decl .. => []) ++ e.allDecls.flatMap fun (_, d) => ofDecl d
where
  /-- The declarators of one declaration. -/
  ofDecl : Decl → List (List Spec × Declarator)
    | .decl ss ds => ds.map fun d => (ss, d.d)
    | .assert .. => []

/-- Whether an identifier is the implementation's: it begins with `__safecc_` (§7.1.3p1). The core program has
objects, functions and types of such names (`Elab.valueNames`, `Elab.tempVar`, `Front.Fp`, `Front.Wide`), and the safe
profile knows objects by them (`Safe.ownName`). A macro may have such a name: it is replaced before the elaborator reads
the program (§5.1.1.2p1), so it hides none of these, and what it is replaced by is checked. -/
def reservedName (x : String) : Bool := x.startsWith "__safecc_"

/-- Whether a specifier declares or names a tag, a member or an enumeration constant of such a name. -/
def reservedS : Spec → Bool
  | .su _ t ms => t.any reservedName || ms.any fun
    | .field _ ds => ds.any fun | .mk d _ => d.name?.any reservedName
    | .assert .. => false
  | .suRef _ t | .enumRef t => reservedName t
  | .enum t items _ => t.any reservedName || items.any fun | .mk x _ => reservedName x
  | _ => false

/-- What the unit declares with a name of the implementation (`reservedName`), which is undefined (§7.1.3p2): an object,
a function, a parameter or a type by its name, or a tag, a member or an enumeration constant. -/
def reservedDecl (tu : TransUnit) : Option String :=
  match (allDeclrs tu).findSome? fun (_, d) => d.name?.filter reservedName with
  | some x => some s!"the identifier '{x}'"
  | none =>
    if tu.any (someX (fun _ => false) reservedS) then some "a tag, a member or an enumeration constant" else none

/-- The identifiers that a unit declares in some scope as an object of a type that
has a specifier or qualifier for which `p` holds, or as a typedef name of one; with
`derived` also those of a type derived from one (§6.2.5p20), as an array, a pointer
or a function. -/
def specNames (p : Spec → Bool) (derived : Bool) (tu : TransUnit) : List String :=
  (allDeclrs tu).foldl (fun ts (ss, d) =>
    match d.name? with
    | some x => if (derived || d.near 0 == 0) && specIn p ts ss then x :: ts else ts
    | none => ts) []

/-- Whether a structure or union specifier has a member with the identifier `f` that is
a bit-field, with `bits`, or whose type has a specifier or qualifier for which `p`
holds (`specIn`). -/
def hasMember (p : Spec → Bool) (bits : Bool) (ds : List String) (f : String) : Spec → Bool
  | .su _ _ ms => ms.any fun
    | .field ss mds => mds.any fun | .mk d w => d.name? == some f && (bits && w.isSome || specIn p ds ss)
    | .assert .. => false
  | _ => false

/-- Whether the type of `e` may have a specifier or qualifier for which `p` holds, by
its form: `ds` are the identifiers of such types and types derived from them, `mem`
says it of the members, by their identifiers, and `c` of the constants. The type of a
subscript, a call or what a pointer points to is that of the array, the function or
the pointer, whichever it is derived from (§6.5.2.1, §6.5.2.2, §6.5.3.2). -/
def typeHas (p : Spec → Bool) (c : Expr → Bool) (mem : String → Bool) (ds : List String) : Expr → Bool
  | .ident x => ds.contains x
  | .paren e | .postfix _ e | .prefix _ e | .unary _ e | .call e _ | .index e _ | .assign _ e _ | .comma _ e =>
    typeHas p c mem ds e
  | .member e _ f => mem f || typeHas p c mem ds e
  | .cast (.mk ss _) _ | .compound (.mk ss _) _ _ => specIn p ds ss
  | .binary _ a b | .cond _ a b => typeHas p c mem ds a || typeHas p c mem ds b
  | .generic .. => true
  | e => c e

/-- The identifiers of a unit that say which assignments keep an address. -/
structure KeepNames where
  /-- The objects of a floating type (`Sem.formWay`). -/
  flt : List String
  /-- Those of a floating type or a type derived from one (`typeHas`). -/
  fltD : List String
  /-- Whether a member with this identifier may have a floating type. -/
  fltM : String → Bool
  /-- Whether a member with this identifier may be a bit-field. -/
  bitM : String → Bool
  /-- The volatile objects. -/
  vol : List String
  /-- Those of a volatile-qualified type or a type derived from one. -/
  volD : List String
  /-- Whether a member with this identifier may be volatile. -/
  volM : String → Bool

/-- Whether a declarator declares its identifier as a volatile pointer, `* volatile x`
(§6.7.6.1p1). -/
def Declarator.volPtr : Declarator → Bool
  | .mk ptrs (.ident _) => ptrs.getLast?.any (·.contains "volatile")
  | _ => false

mutual
/-- Whether a declarator has a pointer that is volatile, `* volatile` (§6.7.6.1p1), so that its
identifier has a type that is one or is derived from one. -/
def Declarator.hasVol : Declarator → Bool
  | .mk ptrs d => ptrs.any (·.contains "volatile") || d.hasVol

/-- `Declarator.hasVol` for the rest of a declarator. -/
def DirectDecl.hasVol : DirectDecl → Bool
  | .none | .ident _ => false
  | .paren d => d.hasVol
  | .array d _ _ | .func d _ _ => d.hasVol
end

/-- The identifiers that a unit declares as an object of a volatile-qualified type or of a type
derived from one, or as a typedef name of such a type (`specNames`, `Declarator.hasVol`). -/
def volNames (tu : TransUnit) : List String :=
  (allDeclrs tu).foldl (fun ts (ss, d) =>
    match d.name? with
    | some x => if specIn volS ts ss || d.hasVol then x :: ts else ts
    | none => ts) []

/-- Whether a structure or union specifier has a member, with an identifier for which `m` holds, that
is a volatile pointer or derived from one (`Declarator.hasVol`). -/
def volPtrS (m : String → Bool) : Spec → Bool
  | .su _ _ ms => ms.any fun
    | .field _ mds => mds.any fun | .mk d _ => d.name?.any m && d.hasVol
    | .assert .. => false
  | _ => false

/-- Whether a unit has the qualifier `volatile` in a declaration. -/
def hasVolatile (tu : TransUnit) : Bool :=
  tu.any (someX (fun _ => false) fun s => volS s || volPtrS (fun _ => true) s) || (allDeclrs tu).any (·.2.hasVol)

/-- The names of a unit. -/
def KeepNames.of (tu : TransUnit) : KeepNames :=
  let fd := specNames floatS true tu
  let vd := volNames tu
  let mem (q : String → Spec → Bool) (f : String) : Bool := tu.any (someX (fun _ => false) (q f))
  { flt := specNames floatS false tu, fltD := fd
    fltM := mem (hasMember floatS false fd), bitM := mem (hasMember (fun _ => false) true [])
    vol := specNames volS false tu ++ (allDeclrs tu).filterMap fun (_, d) => if d.volPtr then d.name? else none
    volD := vd, volM := mem fun f s => hasMember volS false vd f s || volPtrS (· == f) s }

/-- Whether the type of `e` may be volatile-qualified, or derived from such a type. -/
def KeepNames.isVol (ns : KeepNames) : Expr → Bool := typeHas volS (fun _ => false) ns.volM ns.volD

mutual
/-- Whether finding the object that the lvalue `e` designates may read a volatile
object (§5.1.2.3p2), by its form (`Sem.pureE`) and the names `ns`. -/
def addrReads (ns : KeepNames) : Expr → Bool
  | .ident _ => false
  | .paren e | .member e false _ => addrReads ns e
  | .member e true _ | .unary _ e => ptrReads ns e
  | .index a i => ptrReads ns a || valReads ns i
  | _ => true

/-- `addrReads` for the value of `e`, a pointer or an array. A pointer that is an
element, a member or what a pointer points to is taken for one that is not volatile
itself. -/
def ptrReads (ns : KeepNames) : Expr → Bool
  | .ident x => ns.vol.contains x
  | .const _ => false
  | .paren e | .cast _ e => ptrReads ns e
  | .member e false _ | .unary "&" e => addrReads ns e
  | .member e true _ | .unary "*" e => ptrReads ns e
  | .index a i => ptrReads ns a || valReads ns i
  | .binary _ a b => valReads ns a || valReads ns b
  | _ => true

/-- `addrReads` for the value of `e`, whose type says whether it is volatile. -/
def valReads (ns : KeepNames) : Expr → Bool
  | .ident x => ns.vol.contains x
  | .const _ => false
  | .paren e | .cast _ e => valReads ns e
  | .unary "&" e => addrReads ns e
  | .unary "*" e => ns.isVol e || ptrReads ns e
  | .unary _ e => valReads ns e
  | .member e arrow f => ns.volM f || ns.isVol e || (if arrow then ptrReads ns e else addrReads ns e)
  | .index a i => ns.isVol a || ptrReads ns a || valReads ns i
  | .binary _ a b => valReads ns a || valReads ns b
  | _ => true
end

/-- Whether the implementation keeps the address of the operand `l` of a compound
assignment, `++` or `--`, as it is a volatile object (`Elab.volatilePlace`): `l` has
side effects by its form, or may read a volatile object to find the one that it
designates. -/
def volOnce (ns : KeepNames) (l : Expr) : Bool :=
  (!Sem.pureE l || addrReads ns l) && ns.isVol l

/-- A compound assignment, `++` or `--` with an operand of the form `volOnce`. -/
def volAsg (ns : KeepNames) : Expr → Bool
  | .assign op l _ => op != "=" && volOnce ns l
  | .prefix _ l | .postfix _ l => volOnce ns l
  | _ => false

/-- Whether `e` is a member (§6.5.2.3), in parentheses or not, whose identifier `m`
holds of. -/
def bitMember (m : String → Bool) : Expr → Bool
  | .member _ _ f => m f
  | .paren e => bitMember m e
  | _ => false

/-- Whether the assignment `l op r` keeps the address of `l` in an object of the
function (`Elab.placeNm`), as far as its form and the names `ns` say:
- one of a floating type or to a bit-field, if `l` is evaluated before `r`
  (`Sem.formWay`);
- a compound assignment to a volatile object, if `l` is not evaluated twice
  (`Elab.volatilePlace`).
Where this is false for one that needs the object, there is none, and the elaborator
takes temporary objects as for a level over `Elab.keptMax`. -/
def keepsAt (ns : KeepNames) (op : String) (l r : Expr) : Bool :=
  let fl := typeHas floatS floatE ns.fltM ns.fltD
  Sem.keepsE op l r &&
    (!Sem.pureE l && !Sem.stepS (fun x => !ns.flt.contains x) l && (bitMember ns.bitM l || op != "=" && (fl l || fl r)) ||
      op != "=" && volOnce ns l)

/-- The declarations of the objects of a function that keep addresses of lvalues
while right operands are evaluated (`Elab.keptName`, `Elab.placeNm`), `void *NAME;`:
one for each level that its body uses, up to `Elab.keptMax` levels. -/
def keepDecls (ns : KeepNames) (l : Nat) (body : List BlockItem) : List BlockItem :=
  ((List.range Elab.keptMax).filter fun n => someB (fun
    | .assign op l r => keepsAt ns op l r && Sem.keepD r == n
    | _ => false) (fun _ => false) body).map fun n =>
    .decl l (.decl [.prim "void"] [⟨.mk [[]] (.ident (Elab.keptName n)), none⟩])

/-- The typedef name `x` (§6.7.8p3) as a type specifier. -/
def namedS (x : String) : Spec → Bool
  | .typedefName y => y == x
  | _ => false

/-- The declaration of `max_align_t` (§7.19p2) in the header `<stddef.h>`,
which has a member of type `long double`. -/
def alignDecl : ExtDecl → Bool
  | .decl _ (.decl _ [⟨d, _⟩]) => d.name? == some "max_align_t"
  | _ => false

/-- The unit without the declaration of `max_align_t`, if nothing names that type: a program that includes
`<stddef.h>` has no value of its members. -/
def noAlign (tu : TransUnit) : TransUnit :=
  if tu.any (someX (fun _ => false) (namedS "max_align_t")) then tu else tu.filter (!alignDecl ·)

/-- Whether the unit may have a value of type `long double`: it has a constant
of it, or a declaration with the type specifiers `long` and `double`. -/
def mayWide (tu : TransUnit) : Bool :=
  let no : Expr → Bool := fun _ => false
  tu.any (someX ldE fun _ => false) || tu.any fun e => someX no longS e && someX no floatS e

/-- What a unit has that decides which objects of the implementation its functions need (`valueDecls`): bit-fields,
floating types, the qualifier `volatile`, and values of type `long double` (`mayWide`). -/
structure ValueUse where
  bit : Bool
  flt : Bool
  vol : Bool
  wide : Bool
  /-- The identifiers with floating or volatile types. -/
  names : KeepNames

/-- What the unit `tu` has. -/
def ValueUse.of (tu : TransUnit) : ValueUse :=
  let no : Expr → Bool := fun _ => false
  let tu := noAlign tu
  { bit := tu.any (someX no bitS), flt := tu.any (someX floatE floatS), vol := hasVolatile tu, wide := mayWide tu,
    names := .of tu }

/-- An assignment, `++` or `--` whose operand may be a bit-field, by its identifier. -/
def ValueUse.setsBit (u : ValueUse) : Expr → Bool
  | .assign _ l _ | .prefix _ l | .postfix _ l => bitMember u.names.bitM l
  | _ => false

/-- Whether the type of `e` may be a floating one, by its form and the identifiers in it (`typeHas`). -/
def ValueUse.isFlt (u : ValueUse) (e : Expr) : Bool := u.flt && typeHas floatS floatE u.names.fltM u.names.fltD e

/-- A compound assignment, `++` or `--` with an operand that may have a floating type. -/
def ValueUse.updFlt (u : ValueUse) : Expr → Bool
  | .assign op l r => op != "=" && (u.isFlt l || u.isFlt r)
  | .prefix _ l | .postfix _ l => u.isFlt l
  | _ => false

/-- A compound assignment, `++` or `--` on what may be a volatile object. -/
def ValueUse.updVol (u : ValueUse) : Expr → Bool
  | .assign op l _ => op != "=" && u.vol && u.names.isVol l
  | .prefix _ l | .postfix _ l => u.vol && u.names.isVol l
  | _ => false

/-- An assignment to what may be a volatile object of a floating type. -/
def ValueUse.setsVol (u : ValueUse) : Expr → Bool
  | .assign _ l _ => u.vol && u.names.isVol l && u.isFlt l
  | _ => false

mutual
/-- Whether a list initializes an object that the statement declares (§6.7.9p16): it may have bit-fields. -/
def listS : Stmt → Bool
  | .labeled _ s | .case _ s | .default s | .ifThen _ s | .switch _ s | .while _ s | .doWhile s _ | .for _ _ _ s => listS s
  | .ifElse _ s t => listS s || listS t
  | .forDecl d _ _ s => listD d || listS s
  | .compound items => listB items
  | _ => false

/-- `listS` for a declaration. -/
def listD : Decl → Bool
  | .decl _ ds => ds.any fun d => match d.init with
    | some (.list ..) => true
    | _ => false
  | .assert .. => false

/-- `listS` for block items. -/
def listB : List BlockItem → Bool
  | [] => false
  | .decl _ d :: rest => listD d || listB rest
  | .stmt _ s :: rest => listS s || listB rest
end

/-- The declarations of the objects of a function that keep a value while an assignment is done, `u` being what its
unit has:
- `unsigned long long .scratch;` (`Elab.scratchName`), for an assignment to a bit-field or the initialization of one
  (`Elab.bitAssign`), and for `op=`, `++` and `--` where a floating type (`Elab.stashF`) or a volatile object
  (`Elab.volatileOnce`) is involved;
- `long double .wide;` (`Elab.wideName`), for `op=`, `++` and `--` with a floating type, and an assignment to
  a volatile object of one (`Elab.ldAssign`), where there are values of this type;
- `unsigned long long .unit;` (`Elab.unitName`), for `op=`, `++` and `--` on a bit-field where there are volatile objects;
- `void *.place;` (`Elab.placeName`), the address of an lvalue, for an assignment of the form `stepAsg` with a
  floating type, of the form `memAsg` to a bit-field, of the form `volAsg` to a volatile
  object, and to a volatile object of type `long double`. The types of the operands decide whether it is used (`Elab.fpPlaceOp`, `Elab.bitPlace`, `Elab.volatilePlace`,
  `Elab.ldAssign`); here the identifiers say what they may be (`KeepNames`).
They are automatic objects, so that each execution of the function has its own (§6.2.4p7), also one that
interrupts another (§5.2.3). A function for which this decides that it needs none, and which needs one all the same, takes
a temporary object (`Elab.scratchVar`). -/
def valueDecls (u : ValueUse) (l : Nat) (body : List BlockItem) : List BlockItem :=
  let has (p : Expr → Bool) := someB p (fun _ => false) body
  let ull : List Spec := [.prim "unsigned", .prim "long", .prim "long"]
  let decl (ss : List Spec) (x : String) : BlockItem := .decl l (.decl ss [⟨.mk [] (.ident x), none⟩])
  (if u.bit && (has u.setsBit || listB body || has fun | .compound .. => true | _ => false) || has u.updFlt || has u.updVol
    then [decl ull Elab.scratchName] else []) ++
  ((if u.wide && (has u.updFlt || has u.setsVol) then [decl [.prim "long", .prim "double"] Elab.wideName] else []) ++
   ((if u.bit && u.vol && has (fun e => updE e && u.setsBit e) then [decl ull Elab.unitName] else []) ++
    (if has (fun e => stepAsg u.vol e && u.updFlt e) || u.bit && has (memAsg u.names.bitM u.flt) || u.vol && has (volAsg u.names) || u.wide && has u.setsVol
      then [.decl l (.decl [.prim "void"] [⟨.mk [[]] (.ident Elab.placeName), none⟩])] else [])))

/-- A function definition with `valueDecls` and `keepDecls` at the start of its body. -/
def keepExt (u : ValueUse) (ns : KeepNames) : ExtDecl → ExtDecl
  | .fn l specs d kr body => .fn l specs d kr (valueDecls u l body ++ (keepDecls ns l body ++ body))
  | e => e

/-- Whether a unit has something of a floating type, a bit-field or the qualifier
`volatile`: no other assignment keeps an address or a value. -/
def keepAny (tu : TransUnit) : Bool :=
  tu.any (someX floatE floatS) || tu.any (someX (fun _ => false) bitS) || hasVolatile tu

/-- The translation unit with the objects that keep values and addresses declared in its
functions (`keepExt`), if one may need them (`keepAny`). -/
def keepUnit (tu : TransUnit) : TransUnit :=
  if keepAny tu then tu.map (keepExt (.of tu) (.of tu)) else tu

theorem keepUnit_single (tu : TransUnit) : (keepUnit tu).all extSingle = tu.all extSingle := by
  unfold keepUnit
  split
  · simp only [List.all_map]
    congr 1
    funext e
    cases e with
    | fn l specs d kr body =>
      have h : ∀ ns : List Nat, itemsSingle ((ns.map fun n => BlockItem.decl l (.decl [.prim "void"]
          [⟨.mk [[]] (.ident (Elab.keptName n)), none⟩])) ++ body) = itemsSingle body := by
        intro ns
        induction ns with
        | nil => rfl
        | cons n ns ih => simp [itemsSingle, declSingle, specsSingle, specSingle, ih]
      have hv : ∀ (u : ValueUse) (b : List BlockItem), itemsSingle (valueDecls u l body ++ b) = itemsSingle b := by
        intro u b
        unfold valueDecls
        dsimp only
        split <;> split <;> split <;> split <;> simp [itemsSingle, declSingle, specsSingle, specSingle]
      simp only [Function.comp_apply, keepExt, extSingle, hv, keepDecls, h]
    | _ => rfl
  · rfl

/-- The external declarations the elaborator compiles and the surface
semantics takes the meaning of, for a translation unit whose declarations
have one declarator each (`Ast.splitUnit`): those of the unit, some of them
written in another way (`orderUnit`, `parenUnit`, `volUnit`, `threadUnit`, `hoistUnit`, `idleUnit`, `laterUnit`, `dimUnit`, `defUnit`, `lateUnit`, `typeUnit`, `oldUnit`, `storeUnit`, `packUnit`,
`protoUnit`), after the
declarations of the tags that they declare by naming them (`fwdUnit`), with
`__func__` declared in the functions that mention it (`funcUnit`), the objects
of the compound literals outside them declared before (`statUnit`), the objects
that keep values and addresses in its functions (`keepUnit`) and the
objects of the compound literals of its functions declared in their
blocks (`nameUnit`), after the declarations of the arrays of its string
literals (`strDecls`). `solo` says that the unit is the whole program, so that
no other one calls its functions (`oldUnit`, `packUnit`). -/
def unitDecls (tu : TransUnit) (solo : Bool := true) : TransUnit :=
  strDecls tu ++ nameUnit (keepUnit (statUnit (protoUnit (packUnit solo (funcUnit (fwdUnit [] (storeUnit (oldUnit solo (typeUnit (lateUnit (defUnit (dimUnit (laterUnit (idleUnit (hoistUnit (threadUnit (volUnit (parenUnit (orderUnit tu)))))))))))))))))))

/-! ## Units that the rewritings leave as they are -/

/-- Whether a unit has none of the constructs that `orderUnit`, `parenUnit`, `volUnit`, `threadUnit`, `hoistUnit`, `idleUnit`, `laterUnit`, `dimUnit`, `defUnit`, `lateUnit`, `typeUnit`, `oldUnit`,
`storeUnit`, `packUnit`, `protoUnit` and `statUnit` write in another way: no storage-class specifier behind another specifier, no declarator with
parentheses that may be left out, no function that is defined with an identifier list and called with as many
arguments, no `_Thread_local`, no declaration with
linkage in a block, no function that is declared and nowhere defined or used, no pointer at file scope to a structure that is completed later, no array at file scope
that is first declared without a size and an initializer, no function that is declared with a prototype and then defined with an identifier list, no function that is first declared without a prototype and then with one that has parameters, no type name with a function or array declarator in an expression, no `register` or `auto` in a function, no type that a
function defines in a typedef, no function that is declared with `extern`, none
that is defined with more than eight parameters or more than seven before an ellipsis, no prototype with a parameter
that takes more than pointer declarators or one array declarator, and no
compound literal at file scope. -/
def plainUnit (tu : TransUnit) : Bool :=
  !orderAny tu && !parenAny tu && !needsUnits tu && !threadAny tu && (unitLinks tu).isEmpty && (idleFns tu).isEmpty && (laterMoves 0 [] [] tu).isEmpty && (openArrays tu).isEmpty && (defFns tu).isEmpty && (lateFns tu).isEmpty && !typeAny tu && (oldFns true tu).isEmpty && !storeAny tu && (manyParams tu).isEmpty && !tu.any ExtDecl.richPar && !litAny tu

theorem funcExt_fn (l : Nat) (ss : List Spec) (d : Declarator) (kr : List Decl) (body : List BlockItem) :
    ∃ b, funcExt (.fn l ss d kr body) = .fn l ss d kr b := by
  simp only [funcExt]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem funcUnit_any {P : ExtDecl → Bool} (h : ∀ e, P (funcExt e) = P e) (tu : TransUnit) :
    (funcUnit tu).any P = tu.any P := by
  rw [funcUnit, List.any_map]
  exact congrArg (fun f => tu.any f) (funext h)

theorem fwdUnit_any {P : ExtDecl → Bool} (h : ∀ l u x, P (.decl l (.decl [.suRef u x] [])) = false) :
    ∀ (seen : List String) (tu : TransUnit), (fwdUnit seen tu).any P = tu.any P
  | _, [] => rfl
  | seen, e :: tu => by
    have h1 : ∀ (l : Nat) (r : List (Bool × String)),
        (r.map fun p => ExtDecl.decl l (.decl [.suRef p.1 p.2] [])).any P = false := by
      intro l r
      simp [h]
    simp only [fwdUnit, List.any_append, fwdUnit_any h _ tu, List.any_cons, fwdExt]
    split <;> simp [h1]

theorem manyParams_any (tu : TransUnit) : (manyParams tu).isEmpty = !tu.any fun e => (manyParams [e]).isEmpty == false := by
  induction tu with
  | nil => rfl
  | cons e tu ih =>
    have h : manyParams (e :: tu) = manyParams [e] ++ manyParams tu := by
      unfold manyParams
      rw [← List.filterMap_append]; rfl
    rw [h, List.any_cons, Bool.not_or, ← ih]
    cases manyParams [e] <;> simp

/-- **A unit without these constructs** (`plainUnit`) is elaborated, and gets its
meaning, as it is written but for the steps before them: its meaning does not
depend on `safecc.Front.Rewrite`, nor on `statUnit`. -/
theorem unitDecls_plain {tu : TransUnit} (h : plainUnit tu = true) :
    unitDecls tu = strDecls tu ++ nameUnit (keepUnit (funcUnit (fwdUnit [] tu))) := by
  simp only [plainUnit, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hor, hp⟩, hv⟩, h0⟩, h1⟩, hi⟩, hl⟩, hd⟩, hdf⟩, hla⟩, ht⟩, ho⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e3 : manyParams (funcUnit (fwdUnit [] tu)) = [] := by
    rw [← List.isEmpty_iff, manyParams_any, funcUnit_any, fwdUnit_any, ← manyParams_any, h3]; rfl
    · intro l u x; rfl
    · intro e
      cases e with
      | decl => rfl
      | fn l ss d kr body =>
        obtain ⟨b, hb⟩ := funcExt_fn l ss d kr body
        rw [hb]
        rcases d with ⟨q, _ | _ | _ | _ | ⟨_ | g | _ | _ | _, ps, _ | _⟩⟩ <;> cases kr <;> rfl
  have e4 : (funcUnit (fwdUnit [] tu)).any ExtDecl.richPar = false := by
    rw [funcUnit_any, fwdUnit_any, h4]
    · intro l u x; rfl
    · intro e
      cases e with
      | decl => rfl
      | fn l ss d kr body =>
        obtain ⟨b, hb⟩ := funcExt_fn l ss d kr body
        rw [hb]; rfl
  have e5 : litAny (funcUnit (fwdUnit [] tu)) = false := by
    unfold litAny at h5 ⊢
    rw [funcUnit_any, fwdUnit_any, h5]
    · intro l u x; rfl
    · intro e
      cases e with
      | decl => rfl
      | fn l ss d kr body =>
        obtain ⟨b, hb⟩ := funcExt_fn l ss d kr body
        rw [hb]
  rw [unitDecls, orderUnit_same hor, parenUnit_same hp, volUnit_same hv, threadUnit_same h0, hoistUnit_same h1, idleUnit_same hi, laterUnit_same hl, dimUnit_same hd, defUnit_same hdf, lateUnit_same hla, typeUnit_same ht, oldUnit_same ho, storeUnit_same h2, packUnit_same e3, protoUnit_same e4, statUnit_same e5]

end safecc.Front.Ast
