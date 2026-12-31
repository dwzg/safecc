-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Safe.Layout
import safecc.Safe.Seq

/-!
# The safe profile: the check

A program of the core language is *in the profile* when `check` accepts
it. The theorem of the profile (`safecc.Safe.Thm`) is that such a program
has no undefined behaviour other than the arithmetic operations the
checked semantics ends the program at (`safecc.Compiler.cChecked`), and
that it never asks the semantics for something the core language gives no
meaning to. So the hypothesis of the compiler's theorem, that the source
program does not fail, comes down to not running out of memory
(`docs/planning/07-safe-profile.md`), which a program within its bound on
memory does not do (`safecc.Safe.memBound`).

These are the first stages of the profile: programs of integer objects
and of arrays, structures and unions of them, with parameters that point
to such objects or to the first of a number of them, and with structures
as values.

* **Objects** are the parameters, the automatic objects and the objects
  of static storage duration of integer type, and the automatic objects
  and the objects of static storage duration that are *aggregates* of
  integers (§6.2.5p21): arrays and structures whose elements and members
  are integers or such aggregates (`okType`). A parameter may be such a
  structure. They are named directly, or through a parameter that points
  to one (below).
* **Unions** (§6.7.2.1p16) whose members are of the profile and overlap
  only where they have integer objects at one offset and of one size,
  of types other than `_Bool` (`okUnion`, `Wf.union`). A store to a
  member writes every byte of the integer objects it overlaps, whose
  bytes are then a value of their type too (§6.5.2.3p3 footnote 95,
  §6.2.6.2); so the marks of `Var.done` are by offset, and a member is
  read where any member at its offset was stored. A union is not a
  value of the profile yet.
* **Structures as values** (`Ty.agg`). A structure of the profile is
  read as a whole where every integer object of it has been assigned
  (§6.3.2.1p2, `Var.holds`), and such a value is assigned to a structure
  of its type (§6.5.16.1p1, p2), which assigns every integer object of
  that one (`Scope.fill`); it is an argument for a parameter of the type
  (§6.5.2.2p4), and what a function of the type returns (§6.8.6.4p3). A
  member of the value of a call (§6.5.2.3p3) is a member of the object
  the elaborator stores the value in first (§6.5.17p2, `chkLv`).
* **Pointers** are parameters, and objects of automatic storage duration
  (§6.2.4p6), of the type pointer to an integer type or to an aggregate
  of the profile (§6.7.6.1). In the function, the object a pointer points
  to is named by `*p` (§6.5.3.2p4), and its integer objects by a path
  from there (`p->m` is `(*p).m`, §6.5.2.3p4). An argument for a pointer
  parameter (`chkPtr`) is the address of an object or of a subobject an
  lvalue of the profile designates (§6.5.3.2p3), a pointer of the calling
  function, or a null pointer constant (§6.3.2.3p3). The object is
  assigned as a whole where the function is called (`Scope.rootsOk`):
  the function reads it through the pointer without the check following
  what it has assigned. A pointer that points to a const-qualified type
  (§6.7.3p6) may point to a `const` object; another one may not, and the
  check excludes the conversion that would let it (§6.3.2.3p2).
* **Pointers assigned.** A pointer of the function that is not declared
  with `__counted_by` is assigned (§6.5.16.1p1) a null pointer constant
  or the value of a pointer the function holds, to an object of the
  type, maybe converted to add a `const` (`ptrSrc`); or the address of an
  object of static storage duration (§6.2.4p3) that is assigned, or of a
  part of one, or of a part of what a pointer of the function points to
  (§6.5.3.2p3, §6.3.2.1p3, `chkAddr`); or what a call returns
  (`chkPtrCall`); by an expression statement
  (§6.8.3), and not inside another expression, so no expression changes
  what a pointer of the program points to. A pointer is not converted or moved
  otherwise. So a pointer of the function points to an object made
  before the function was called, or is a null pointer:
  it never outlives what it points to (§6.2.4p2) and never leaves it
  (§6.5.6p8). A pointer is read where it has been assigned on every path
  (§6.3.2.1p2, `Var.obj`), like an integer object.
* **Pointers to objects of the function** (`Var.tgt`, `ownAt`). A
  pointer of the function is also assigned, by a statement, `&y` for an
  object `y` of the function declared before it, in its block or one
  around it (`Scope.pos`), so that `y` lives at least as long as the
  pointer (§6.2.4p2, p6); or the value of another such pointer. The scope
  then records which object the pointer points to and leaves the
  pointer unassigned (`Scope.point`), so that no other rule reads it;
  where two paths meet, the record stays only if both have it
  (`Scope.meet`). `*p` is that object (§6.5.3.2p4, `Scope.alias`): it is
  read, assigned and compound-assigned as `y` is (`loadVar`,
  `assignVar`, `assignOpVar`), its members are those of `y` (`chkLv`),
  and `p` passed for a pointer parameter is `&y` passed (`passPtr`).
  The sequencing check treats such an object as one whose address is
  taken (`heldStmt`).
* **Stored pointers** (`Scope.stored`). An element or a member of pointer type (§6.7.2.1p3) of an
  aggregate, and an object of static storage duration of pointer type (§6.2.4p3), hold *static pointers*:
  null pointers, or the addresses of objects of static storage duration, or of parts of them, of the type
  the pointer points to. Such an object lives as long as the program (§6.2.4p3) and is assigned from its start
  (§6.7.9p10), so the pointer may be read later, by any function, whatever happened in between: it is null
  or points to an object that is assigned (`PtrInv`). What may be stored so is (`chkRv`, `Ty.goes`): a null
  pointer constant (§6.3.2.3p3), the address of an object of static storage duration
  (§6.5.3.2p3, §6.3.2.1p3, `addrStat`), another stored pointer, what a call returns, the value of an
  assignment of one (§6.5.16p3), and one or another of such (§6.5.15p4), maybe converted to add a
  `const`. An object of static storage duration may be initialised so too
  (§6.6p9, §6.7.9p11, `initOk`, `globPtrOk`).
* **Cells** (`cellTy`). An object of pointer type of static storage duration, and one of the function or a
  parameter that is assigned such pointers only and whose value is kept (`cellsIn`), is taken for an array
  of one pointer: so what holds of a stored pointer holds of it, and an expression may assign it. A
  *static parameter* (`Sig.stat`, `statsOf`) is one that every call gives a static
  pointer, which the call checks (`chkArgs`).
  The address of a cell is taken as that of another object (§6.5.3.2p3, `objIs`), for a pointer to a pointer: what is stored
  through that is a static pointer as well.
* **Objects that stored pointers lead to** (`Scope.far`, `chkFar`). `p->m` and `p->a[i]` for a stored
  pointer `p`, checked against the null pointer, designate a part of some object of static
  storage duration. The check does not know of which, only its type and whether it
  is `const`; it is assigned, so it is read, assigned (§6.5.16p2), passed on by its address, and
  followed further.
* **Sequencing** (`seqProg`, in `safecc.Safe.Seq`). No side effect is
  unsequenced with another on its object or with a read of it (§6.5p2).
  A check of its own, run after the others (`check`, `checkCore`).
* **Pointers returned** (`Ty.ptr`, `chkRetPtr`). A function returns a
  null pointer, the address of an object of static storage duration or
  of a part of one, or what another such function returns (§6.8.6.4p3):
  a pointer to an object that lives as long as the program (§6.2.4p3),
  which its caller may hold whatever the function did; so a stored pointer, or the value of a cell. Not another
  pointer the function was given or holds, which may point to an object of its
  caller. What a call returns is assigned to a pointer of the caller,
  passed for a pointer parameter (`ptrRet`) or compared with a pointer
  the caller holds (`retCmp`).
* **Pointers to functions** (`Var.fn`, `chkFnArg`). A parameter that is
  a pointer to a function (§6.7.6.3p8) is called (§6.5.2.2p1) or passed
  on, never assigned or read as a value. A function of the program of
  the type it points to is passed for it (§6.3.2.1p4), or such a
  parameter of the caller, and the function has no parameter declared
  with `__counted_by`; a call through it checks the arguments against
  the parameter types of that type (§6.5.2.2p2, p7).
* **Null pointers.** A pointer is compared with a null pointer (`p ==
  0`, `p != NULL`, §6.5.9p3, p5, p6) and is a condition (`if (p)`,
  `!p`, §6.8.4.1p2, §6.5.3.3p5), which is that comparison. The
  elaborator writes `*p` (and `p->m`) as `*(1 / (p != 0), p)` for the
  profile (`nullGuard`): the division is undefined where `p` is a null
  pointer (§6.5.5p5), so the checked semantics ends the program there
  instead of the indirection that would be undefined (§6.5.3.2p4). The
  check accepts `*p` only in that form.
* **Equality of pointers.** Two pointers the function holds, or null
  pointers, are compared by `==` and `!=` (§6.5.9p6, `ptrOpd`,
  `ptrHeld`): each is null or points to an object that is live, so the
  comparison has a value. So is one of them with the address of an
  object of static storage duration or of a part of what a pointer of
  the function points to (`chkCmpAddr`), which is live too. Not by `<`
  and the like, which are defined only for pointers into one object
  (§6.5.8p5).
* **Out-parameters** (`Var.out`, `outsOf`). A parameter of the type
  pointer to a type of the profile that is not `const`, whose function
  assigns the whole object it points to on every path before it reads
  it and before it returns (`Scope.outsDone`), and uses the pointer for
  nothing else. Its argument is the address of an object or a subobject
  the caller names, which may be unassigned (`outVar`, `outPlace`,
  `Fills`, §6.5.3.2p3), and which is assigned after the call
  (`Scope.fillAll`, §6.5.2.2p4), so the caller may read it then
  (§6.3.2.1p2). A function may pass its own out-parameter on, or the
  address of a subobject of what it points to (`argLoad`,
  `Scope.outPtr`): the call fills that part of it.
* **Counted pointers.** A parameter declared with `__counted_by(n)`
  (`FunDef.counts`, `Var.cnt`) points to the first of `n` elements,
  where `n` is a parameter of an integer type that the function neither
  assigns nor passes the address of (`Var.frozen`), so it is the count
  of the call for as long as the function runs. A subscript of the
  pointer (§6.5.2.1p2) names an element where its index is checked
  against `n` (`cguard`): it has a value only if the value is from 0 to
  below `n`. An argument for such a parameter is an array, for its first
  element (§6.3.2.1p3, `decayPlace`) or for the elements from a constant one
  on, none of them where the pointer is one past the last (§6.5.6p8,
  `tailPlace`), a counted pointer of the calling
  function (`passPtr`), or the address of one object, and the argument
  for its count has a bound (`cbound`, `argNeeds`) that the argument for
  the pointer has the elements for (`Bound.fits`, `Bound.pass`). A
  pointer that may be null has no element: it is passed only where the
  count may be 0 (`Bound.zero`).
* **The address of an lvalue that is evaluated once** (§6.5.16p3, `Var.adr`).
  Where an assignment of the source reads and stores an object in several
  steps, a bit-field byte by byte or an object of a floating type, the
  elaborator keeps its address in an object `P` of its own, a
  `void *` of the function (`adrName`): `(P = &l, e)`, with `*P` for `l` in `e`. That is the one
  pointer an expression assigns (`chkRv`), and in `e` the check takes `*P` as
  the subobject `l` designates (`Adr.held`, `chkLv`). In `e` only functions are
  called that leave `P` alone (`Sig.quiet`, `quietOf`).
* **Subobjects.** An integer object of an aggregate is named by a path
  from the aggregate's name (`chkLv`): a member of a structure
  (§6.5.2.3p3) or an element of an array (§6.5.2.1p2), one after the
  other. The check follows the path through the layout of the types
  (`safecc.Safe.Layout`), so it knows the integer object's type and,
  where every index of the path is a constant, its offset (`Place`).
* **Subscripts** have a *checked index* (`guardBound`): an
  expression that has a value only if the value is an index of the
  array, because the arithmetic in it is undefined otherwise and the
  checked semantics ends the program there. So a subscript outside the
  array (§6.5.2.1p2, §6.5.6p8) ends the program instead, also where its
  address is taken (`&a[i]`). The elaborator
  writes subscripts this way for the profile (`Front.Elab.guardIndex`);
  the check does not rely on it.
* **Objects of static storage duration** are initialised before the
  program starts (§6.7.9p10), so they are always assigned. In a scope
  they are the outermost objects (§6.2.1p4). The check does not rely on
  the flow analysis keeping them assigned: it looks at them again where a
  function is called and where one returns (`Scope.globsOk`).
* **Definite assignment.** An object is read only where every path to
  the read has assigned it (§6.3.2.1p2, §6.2.4p6: the value of an
  automatic object without an initialiser is indeterminate). The check
  follows the flow of control: each object in scope carries a flag, and
  where two paths meet, the flags that hold on both remain (`Scope.meet`).
* **Calls** name the called function, whose type is the type of the call
  (§6.5.2.2p9), with as many arguments as parameters.
* **Returns.** A function with a return type other than `void` cannot
  reach its closing brace, unless it is `main` (§6.9.1p12, §5.1.2.2.3).
* **`switch`** (§6.8.4.2). Control enters the body at one of its labels,
  or passes it. The check goes through the body once for each label, as
  the semantics does (`chkJump`), and where the ways meet, the flags that
  hold on all of them remain. A label of a `switch` is in the compound
  statement that is the body, or in a compound statement of that one: not
  inside a loop or a selection statement. The body has no named label.
* **`goto`** (§6.8.6.1). A named label is checked from its entry
  (`entryOf`): the meet of the scope where control reaches it in order
  and the scopes of the `goto`s to it the check has met before it
  (`P`). A `goto` after its label goes outwards (`Out.gotos`) until the
  statement that has the label catches it (`Out.catch`, as the
  semantics does, `Stmt.catches`), where it must bring at least the
  entry (`labsOk`). A jump into a block makes its objects anew,
  unassigned (§6.2.4p6): a label in a block takes such a jump only if
  its entry asks nothing of them (`Out.pop`).
* **`const` objects** of static storage duration (§6.7.3p6) are read
  and not assigned: the check excludes an assignment to one (§6.5.16p2)
  itself, because the semantics makes them read-only after start-up and
  a store into one would fail.
* **Aggregates of automatic storage duration** (§6.2.4p6) start with no
  integer object assigned. An assignment to one at an offset the check
  knows assigns that one (`Var.done`), and when every one has been
  assigned the aggregate is (`Var.mark`): that is how an initialiser
  reaches the check, subobject by subobject (§6.7.9p19, p21). An integer
  object of an aggregate is read where it has been assigned; one at an
  offset the check does not know, from an aggregate that is assigned as a
  whole.
* **Loops that fill arrays** (§6.8.5.3p1, §6.8.5p4). A `for` statement
  right after the assignment of its counter, with a condition and a step
  that is a compound assignment of a constant to the counter, is checked
  iteration by iteration where it can be (`loopFrom`, `unroll`): the
  counter is pinned to its value (`Var.pin`), which the check knows
  (`Scope.eval`, `stepVal`), so `a[i]` in the body is at an offset it
  knows. At most `unrollMax` iterations, and no `goto` out of the body
  and no named label in it; otherwise the loop is checked as any other.
  A `while` or `for` statement whose condition compares two pointers at places in
  one array that the check knows is followed in the same way (`follow`), so
  `*p++ = 0` in it assigns an element that the check knows.
* **Device registers** (§6.3.2.3p5, §6.7.3p7) are read and written
  through `*(volatile T *)A`, `A` an integer constant, and the members of
  a structure there (`devAddr`), where the platform has a device that
  accepts the access (`dev`, which is `inDevice` of the platform), at an
  address aligned for the type (`devAcc`). The check computes the
  address; the program exposes no object, so the pointer reaches the
  device and no object.
* **Not in the profile yet:** pointers to objects of the function that
  may point to one of several, or that are compared, or stored, pointers to functions
  that are stored and passed for a parameter, stored pointers with a number of elements, or in a union, unions as values,
  volatile objects that are not device registers, functions with a variable number of arguments.

**What is computed once must be a value, not a function.** A definition that computes a table and gives
`fun x => ...` is compiled as one with a further argument `x`: the whole computation is done again at each call.
This has made the check 20 times slower, twice. So `statsOf` and `outsOf` give tables, and `statIn` looks into them.
-/

namespace safecc.Safe

open safecc.C

/-- The type of an expression of the profile: an integer type, a
structure type (§6.2.5p20: the value of an object of the type, §6.2.6.1),
`void` (§6.2.5), or a pointer to `U` qualified `q` (§6.2.5p20) that a
function returns: a null pointer or one to an object of static storage
duration (§6.2.4p3, `chkRetPtr`). -/
inductive Ty where
  | int (k : IntKind)
  | void
  | agg (T : CType)
  | ptr (q : Quals) (U : CType)
  deriving DecidableEq, Repr, Inhabited

/-- The type of the profile for a type of the core language. -/
def Ty.ofCType : CType → Option Ty
  | .int k => some (.int k)
  | .void => some .void
  | .composite .struct tag => some (.agg (.composite .struct tag))
  | .pointer q U => some (.ptr q U)
  | _ => none

def Ty.isInt : Ty → Bool
  | .int _ => true
  | _ => false

/-- A subobject an lvalue of the profile designates (§6.5.2.1p2,
§6.5.2.3p3): the name of the object it is in and the type of that object,
its own type, and its offset in the object where the check knows it. -/
structure Place where
  root : Ident
  ty : CType
  sub : CType
  off : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- What the check knows of the elaborator's object for an address
(`Var.adr`): nothing (`free`); that it holds the address of the subobject
`r` (`held`); that it holds the address of an object of the type `U` that a static pointer points to, or
of a part of one, which is not assigned if `ro` (`far`, `Scope.far`); or that nothing assigns it, where a function is called while it
holds an address (`lock`). -/
inductive Adr where
  | free
  | held (r : Place)
  | far (U : CType) (ro : Bool)
  | lock
  deriving DecidableEq, Repr, Inhabited

instance : DecidableEq (Bool × Option Adr × Bool) := inferInstance
instance : DecidableEq (Bool × Bool × Option Adr × Bool) := inferInstance

/-- What the check knows of a pointer that moves (`Var.mv`): a relation to
another object of the program, found by its name and its position in the scope
counted from the outermost entry (`Scope.pos`), which stays while the entry is
in scope. The elements are of the type the pointer points to. -/
inductive Fact where
  /-- The pointer points into the array `r`, an object the function names or a
  part of one at an offset the check knows (§6.5.6p8): to an element that has at
  least `b` elements before it, and with at least `e` elements from it on; so one
  past the last element for `e` zero. -/
  | arr (r : Place) (k b e : Nat)
  /-- The same for the elements that the parameter `x` counted by `c`
  points to (`__counted_by`), neither of which the function assigns. -/
  | base (x : Ident) (k : Nat) (c : Ident) (b e : Nat)
  /-- The pointer that moves `x` lies at least `e` elements behind this one, and
  there is an element at each place from this one up to `x`; both may be null, unless `nn`. -/
  | upto (x : Ident) (k e : Nat) (nn : Bool)
  /-- There are at least `e` elements from the pointer on. -/
  | own (e : Nat)
  /-- There are at least `n - i + d` elements from the pointer on, for the
  values of the integer objects `n` and, if there is one, `i`, of the type `t`; as the
  arithmetic of that type has the number (§6.2.5p9), which is at least `e`. -/
  | lin (n : Ident) (k : Nat) (i : Option (Ident × Nat)) (t : IntKind) (d : Int) (e : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a fact speaks of what the object at position `p` holds. -/
def Fact.uses (p : Nat) : Fact → Bool
  | .arr .. | .own _ => false
  | .base _ k .. | .upto _ k .. => k == p
  | .lin _ k i _ _ _ => k == p || i.any fun i => i.2 == p

/-- Whether a fact speaks of objects at positions below `n` only. -/
def Fact.below? (n : Nat) : Fact → Bool
  | .own _ => true
  | .arr _ k .. | .base _ k .. | .upto _ k .. => decide (k < n)
  | .lin _ k i _ _ _ => decide (k < n) && i.all fun i => decide (i.2 < n)

/-- Whether the fact `g` says all that `f` does. -/
def Fact.le (f g : Fact) : Bool :=
  match f, g with
  | .arr r k b e, .arr r' k' b' e' => decide (r = r' ∧ k = k' ∧ b ≤ b' ∧ e ≤ e')
  | .base x k c b e, .base x' k' c' b' e' => decide (x = x' ∧ k = k' ∧ c = c' ∧ b ≤ b' ∧ e ≤ e')
  | .upto x k e z, .upto x' k' e' z' => decide (x = x' ∧ k = k' ∧ e ≤ e' ∧ (z = true → z' = true))
  | .own e, .own e' => decide (e ≤ e')
  | .lin n k i t d e, .lin n' k' i' t' d' e' =>
    decide (n = n' ∧ k = k' ∧ i = i' ∧ t = t' ∧ d = d' ∧ e ≤ e')
  | _, _ => false

/-- What both facts say, if they are about one thing. -/
def Fact.meet (f g : Fact) : Option Fact :=
  match f, g with
  | .arr r k b e, .arr r' k' b' e' => if r = r' ∧ k = k' then some (.arr r k (min b b') (min e e')) else none
  | .base x k c b e, .base x' k' c' b' e' =>
    if x = x' ∧ k = k' ∧ c = c' then some (.base x k c (min b b') (min e e')) else none
  | .upto x k e z, .upto x' k' e' z' => if x = x' ∧ k = k' then some (.upto x k (min e e') (z && z')) else none
  | .own e, .own e' => some (.own (min e e'))
  | .lin n k i t d e, .lin n' k' i' t' d' e' =>
    if n = n' ∧ k = k' ∧ i = i' ∧ t = t' ∧ d = d' then some (.lin n k i t d (min e e')) else none
  | _, _ => none

/-- Whether every fact of `fs` is one of `gs` or follows from one. -/
def Fact.leAll (fs gs : List Fact) : Bool := fs.all fun f => gs.any f.le

/-- An object in scope: its name; its integer type, or for an aggregate
its type (`agg`: an array, §6.2.5p20, or a structure, §6.7.2.1); whether
it has been assigned on every path to this point (§6.3.2.1p2); whether it
is defined with a const-qualified type (§6.7.3p6): then the program does
not assign it; and for an aggregate that is not assigned as a whole yet,
the integer objects of it that are, by their offsets (`done`). A parameter
of pointer type has that type as `agg` (§6.2.5p20), and `ro` says whether
the type it points to is const-qualified: then the program does not
assign the object it points to through it (§6.5.16p2, §6.7.3p6). -/
structure Var where
  name : Ident
  kind : IntKind
  init : Bool
  agg : Option CType := none
  ro : Bool := false
  done : List Nat := []
  /-- The parameter says how many elements another parameter points to
  (`__counted_by`). -/
  fix : Bool := false
  /-- The parameter of pointer type points to as many elements as the
  parameter of this name says (`__counted_by`). -/
  cnt : Option Ident := none
  /-- The value of a count the check knows: the counter of a loop the
  check follows iteration by iteration (`unroll`), which an iteration
  does not assign. -/
  val : Option Int := none
  /-- The parameter of pointer type is an *out-parameter*: it points to
  an object the function fills, or it is a null pointer. The function
  assigns the object through it before it reads it, and all of it on
  every path to its end (§6.3.2.1p2); `done` has the integer objects of
  the object it has assigned, by their offsets, and `init` is false. -/
  out : Bool := false
  /-- The parameter is a pointer to a function (§6.7.6.3p8): it holds
  the pointer the call gave it, to a function of the program of its type,
  which the function calls (§6.5.2.2p1) or passes on, and does not assign
  (`init` is false, so nothing reads it otherwise). -/
  fn : Bool := false
  /-- The object of pointer type holds the address of the object named
  here, at this position of the scope counted from its outermost entry
  (`Scope.pos`), which is deeper in the scope and so lives at least as
  long (§6.2.4p2, p6): an object of the function. Only while `init` is
  false, so that nothing reads the pointer otherwise: `*p` designates
  that object (§6.5.3.2p4), and the check takes it as that object by its
  name (`Scope.target`). -/
  tgt : Option (Ident × Nat) := none
  /-- The object is the elaborator's, for the address of an lvalue that is
  evaluated once (§6.5.16p3, `adrName`), and no object of the program: an
  object of type `void *` that has no initialiser. It holds the
  address of a subobject (`Adr.held`) in the rest `e` of the expression
  `(P = l, e)` that assigned it (`chkRv`). No name finds such an entry
  (`Scope.find`), so no other rule reads or assigns the object. -/
  adr : Option Adr := none
  /-- The object of pointer type is a *pointer that moves*: a local object or a
  parameter that the function moves (§6.5.6p8, §6.5.2.4p2) or relates to
  one it moves (`moving`), with what the check knows of where it points once
  it is assigned. Its count is `movName`, of which nothing is known. -/
  mv : Option (List Fact) := none
  deriving DecidableEq, Repr, Inhabited

/-- The count of a pointer that moves (`Var.mv`), which is no name of the
program (§6.4.2.1p1): the check of the pointers declared with `__counted_by`
knows nothing of it. -/
def movName : Ident := ".mv"

/-- The name of a count that is the constant `n` (`FunDef.counts`): the parameter points to at
least `n` elements, as `T a[static n]` says (§6.7.6.3p7) or as every call shows
(`Front.Sizes`). No identifier of C starts with a dot. -/
def szName (n : Nat) : Ident := ".sz." ++ toString n

/-- The number of a count that is a constant (`szName`). -/
def szOf (c : Ident) : Option Nat :=
  if c.startsWith ".sz." then (c.drop 4).toNat? else none

/-- What a scope says of an object besides its type, and what no path
changes: whether the program may assign it, and what `__counted_by` says
of it, and the value of a count where the check knows it, and whether it
is an out-parameter or a pointer to a function, or the elaborator's object
for an address, with what that holds. -/
def Var.rof (v : Var) : Bool × Bool × Option Ident × Option Int × Bool × Bool × Option Adr × Bool :=
  (v.ro, v.fix, v.cnt, v.val, v.out, v.fn, v.adr, v.mv.isSome)

/-- Why the program may not assign the object, for a message. -/
def Var.roWhy (v : Var) : String :=
  if v.fix then "says how many elements a parameter points to (__counted_by)" else "is const"

/-- Whether the entry is a count: the parameter of an integer type that
says how many elements a parameter declared with `__counted_by` points
to. The function does not assign it and does not take its address, so it
keeps the value the call gave it (§6.9.1p10). -/
def Var.frozen (v : Var) : Bool := v.fix && v.ro && v.agg.isNone

/-- Whether the entry is an integer object of the function that no pointer
points to, as the function does not take its address: a count (`Var.frozen`), or
one that the function assigns and that says how many elements a pointer that
moves has left (`Fact.lin`). -/
def Var.hidden (v : Var) : Bool := v.fix && v.agg.isNone

/-- What the check knows of the pointer that moves. -/
def Var.facts (v : Var) : List Fact := v.mv.getD []

/-- Whether the integer object at offset `o` of the aggregate has been
assigned on every path. -/
def Var.has (v : Var) (o : Nat) : Bool := v.init || v.done.contains o

/-- Whether the integer object of the aggregate at an offset the check
knows, or at one it does not know (`none`), has been assigned on every
path. -/
def Var.reads (v : Var) : Option Nat → Bool
  | some o => v.has o
  | none => v.init

/-- The integer objects of the aggregate that are assigned once the one
at offset `c` is. -/
def Var.add (v : Var) (c : Nat) : List Nat := if v.done.contains c then v.done else c :: v.done

/-- The aggregate once its integer object at offset `c` has been assigned,
if the check knows which one that is (`c` is `none` otherwise): when every
integer object of it has been, the aggregate is assigned (§6.7.9p19: the
subobjects of an object of automatic storage duration are initialised one
after the other). For an out-parameter (`Var.out`), the integer objects
of the object it points to that are assigned, by their offsets in it. -/
def Var.mark (dm : DataModel) (tenv : TypeEnv) (v : Var) : Option Nat → Var
  | none => v
  | some c =>
    match v.agg with
    | none => v
    | some (.pointer _ _) => if v.init then v else { v with done := v.add c }
    | some T =>
      if v.init then v
      else if leafCount tenv depth T ≤ (v.add c).length ∧
          (leaves dm tenv depth T).all (fun p => (v.add c).contains p.1) then
        { v with init := true, done := [] }
      else { v with done := v.add c }

/-- Whether a pointer may point to the type `U`: one of an object of the profile (`okType`), or a
pointer type (§6.7.6.1). -/
def okPte (dm : DataModel) (tenv : TypeEnv) (U : CType) : Bool := okType dm tenv depth U || ptrOk dm U

/-- Whether every integer object of the subobject of type `U` of the
aggregate, at an offset the check knows or at one it does not know
(`none`), has been assigned on every path: then the subobject has a value
to read as a whole (§6.3.2.1p2). -/
def Var.holds (dm : DataModel) (tenv : TypeEnv) (v : Var) (o : Option Nat) (U : CType) : Bool :=
  v.init ||
    match o with
    | some o =>
      okPte dm tenv U && (leaves dm tenv depth U).all fun l => v.done.contains (o + l.1)
    | none => false

/-- The aggregate once its subobject of type `U` at offset `o` has been
assigned as a whole (§6.5.16.1p2), if the check knows the offset: every
integer object of the subobject is assigned (`Var.mark`). -/
def Var.fill (dm : DataModel) (tenv : TypeEnv) (v : Var) : Option Nat → CType → Var
  | none, _ => v
  | some o, U => (leaves dm tenv depth U).foldl (fun v l => v.mark dm tenv (some (o + l.1))) v

/-- The type of the object an lvalue that starts at the entry designates
(`Place.root`): for an aggregate, its type; for a pointer that has been
assigned, or an out-parameter, the type it points to (§6.5.3.2p4). -/
def Var.obj (v : Var) : Option CType :=
  match v.agg with
  | some (.pointer _ U) => if v.init || v.out then some U else none
  | a => a

/-- The type of the object of an entry of a scope. -/
def Var.ty (v : Var) : CType :=
  match v.agg with
  | none => .int v.kind
  | some T => T

/-- The objects in scope, the innermost declaration first: the static
picture of the interpreter's environment (`Interp.Env`). -/
abbrev Scope := List Var

/-- Whether a type is a pointer type (§6.2.5p20). -/
def isPtr : CType → Bool
  | .pointer _ _ => true
  | _ => false

/-- The type an object of pointer type is taken to have where it is a *cell*: an object of
the function, a parameter or an object of static storage duration that holds only pointers to
objects of static storage duration (§6.2.4p3), or null pointers. It is taken for an array of one
such pointer, which has the same size and alignment (§6.2.5p20, §6.5.3.4p7), so what holds
of the pointers in an aggregate holds of it. -/
def cellTy (q : Quals) (U : CType) : CType := .array (.pointer q U) 1

/-- The type of a cell for an object of the type `t`, if that is a pointer type. -/
def cellOf : CType → Option CType
  | .pointer q U => some (cellTy q U)
  | _ => none

/-- Whether two expressions of pointer type are the same, for those that a pointer is read with
from an object (`nullGuard` writes the pointer twice). -/
def sameE : Expr → Expr → Bool
  | .intConst k v, .intConst k' v' => decide (k = k' ∧ v = v')
  | .nullPtr t, .nullPtr t' => decide (t = t')
  | .var x, .var y => decide (x = y)
  | .deref a, .deref b | .addrOf a, .addrOf b | .decay a, .decay b => sameE a b
  | .load t a, .load t' b => decide (t = t') && sameE a b
  | .member a k t f, .member b k' t' f' => decide (k = k' ∧ t = t' ∧ f = f') && sameE a b
  | .cast s t a, .cast s' t' b => decide (s = s' ∧ t = t') && sameE a b
  | .unop o k a, .unop o' k' b => decide (o = o' ∧ k = k') && sameE a b
  | .binop o k a b, .binop o' k' a' b' => decide (o = o' ∧ k = k') && sameE a a' && sameE b b'
  | .ptrCmp o a b, .ptrCmp o' a' b' => decide (o = o') && sameE a a' && sameE b b'
  | .ptrAdd t a b, .ptrAdd t' a' b' => decide (t = t') && sameE a a' && sameE b b'
  | .comma a b, .comma a' b' => sameE a a' && sameE b b'
  | _, _ => false

theorem sameE_eq (a b : Expr) (h : sameE a b = true) : a = b := by
  fun_induction sameE a b <;> simp_all

/-- The type `U` of `x` in `&x` (§6.5.3.2p3), where the object `x` has the type `T` in the scope: a pointer
type for a cell (`cellTy`). -/
def refTy : CType → CType
  | .array (.pointer q U) 1 => .pointer q U
  | T => T

/-- Whether the name of an object of the type `T` in the scope designates an object of the type `U` for
`&` (§6.5.3.2p3): one of its type, or one of pointer type that is taken for a cell (`cellTy`). -/
def objIs (T U : CType) : Bool := decide (T = U ∧ isPtr U = false ∨ cellOf U = some T)

/-- Whether the type is that of a cell (`cellTy`). -/
def isCellTy : CType → Bool
  | .array (.pointer _ _) 1 => true
  | _ => false

/-- The type `t`, or no type of an argument if it is that of a cell: no parameter has an array type
(§6.7.6.3p7), and `argNeeds` says of a static parameter so. -/
def plainTy (t : CType) : CType := if isCellTy t then .void else t

/-- Whether a type is a function type (§6.2.5p20). -/
def isFn : CType → Bool
  | .function .. => true
  | _ => false

/-- Whether a type is a structure type (§6.2.5p20). -/
def isStruct : CType → Bool
  | .composite .struct _ => true
  | _ => false

/-- The object the name `x` denotes (§6.2.1p4: the innermost
declaration), but for the elaborator's object for an address (`Var.adr`),
which is no object of the program. -/
def Scope.find : Scope → Ident → Option Var
  | [], _ => none
  | v :: Γ, x => if v.name == x then (if v.adr.isNone then some v else none) else Scope.find Γ x

/-- Whether `x` denotes a cell (`cellTy`). -/
def Scope.isCell (Γ : Scope) (x : Ident) : Bool :=
  match Γ.find x with
  | some v => v.agg.any isCellTy
  | none => false

/-- Whether `x` denotes a parameter that is a pointer to a function (`Var.fn`), of the type pointer to `U`
qualified `q`. -/
def Scope.isFnVar (Γ : Scope) (x : Ident) (q : Quals) (U : CType) : Bool :=
  match Γ.find x with
  | some v => v.fn && decide (v.agg = some (.pointer q U))
  | none => false

/-- What the object the name `x` denotes holds, if it is the elaborator's
object for an address (`Var.adr`). -/
def Scope.findAdr : Scope → Ident → Option Adr
  | [], _ => none
  | v :: Γ, x => if v.name == x then v.adr else Scope.findAdr Γ x

/-- The scope with `h` for the elaborator's object `x` for an address
(`Var.adr`). -/
def Scope.setAdr : Scope → Ident → Adr → Scope
  | [], _, _ => []
  | v :: Γ, x, h => if v.name == x then { v with adr := some h } :: Γ else v :: Scope.setAdr Γ x h

/-- The position of the entry `x` denotes, counted from the outermost
entry of the scope: it stays while the entry is in scope, whatever is
declared inside it. -/
def Scope.pos : Scope → Ident → Option Nat
  | [], _ => none
  | v :: Γ, x =>
    if v.name == x then (if v.adr.isNone then some Γ.length else none) else Scope.pos Γ x

/-- The object of pointer type `p` now holds the address of the object at
`a` (`Var.tgt`), and nothing else reads it. -/
def Scope.point : Scope → Ident → Ident × Nat → Scope
  | [], _, _ => []
  | v :: Γ, p, a => if v.name == p then { v with init := false, tgt := some a } :: Γ
    else v :: Scope.point Γ p a

/-- The scope with other facts of the pointer that moves `p`. -/
def Scope.setMv : Scope → Ident → (List Fact → List Fact) → Scope
  | [], _, _ => []
  | v :: Γ, p, g =>
    if v.name == p then (if v.adr.isNone then { v with mv := v.mv.map g } else v) :: Γ
    else v :: Scope.setMv Γ p g

/-- The scope with other facts of every pointer that moves. -/
def Scope.mapMv (Γ : Scope) (g : List Fact → List Fact) : Scope :=
  Γ.map fun v => { v with mv := v.mv.map g }

/-- The same, with facts that depend on the entry. -/
def Scope.mapV (Γ : Scope) (g : Var → List Fact → List Fact) : Scope :=
  Γ.map fun v => { v with mv := v.mv.map (g v) }

/-- Whether a fact stays one of a pointer that is assigned to the object at position `k`,
which lives no longer than what the fact speaks of (`Fact.uses`). -/
def Fact.keep (k : Nat) (f : Fact) : Bool :=
  !f.uses k && (match f with
    | .arr _ k' _ _ => decide (k' < k)
    | _ => true)

/-- The scope without the facts that speak of what the object at position `k` holds:
it is assigned. -/
def Scope.unrel (Γ : Scope) (k : Nat) : Scope :=
  Γ.mapMv fun fs => fs.filter fun f => !f.uses k

/-- What a fact of another pointer says once the pointer at position `k` has moved on by
`c` elements, or back: it lies as many more, or fewer, elements behind (`Fact.upto`). -/
def Fact.shift (k : Nat) (c : Int) (f : Fact) : Option Fact :=
  match f with
  | .upto x k' e z =>
    if k' = k then if 0 ≤ (e : Int) + c then some (.upto x k' ((e : Int) + c).toNat z) else none else some f
  | f => if f.uses k then none else some f

/-- The scope with the facts that speak of objects at positions below `n` only: the
others are gone. -/
def Scope.prune (Γ : Scope) (n : Nat) : Scope :=
  Γ.mapMv fun fs => fs.filter (Fact.below? n)

/-- The scope without the facts that speak of what the object `x` holds
(`Scope.unrel`). -/
def Scope.forget (Γ : Scope) (x : Ident) : Scope :=
  match Γ.pos x with
  | some k => Γ.unrel k
  | none => Γ

/-- Whether the check knows of no address that an object of the elaborator
(`Var.adr`) holds. -/
def Scope.noAdr (Γ : Scope) : Bool :=
  Γ.all fun v => match v.adr with
    | some (.held _) | some (.far _ _) => false
    | _ => true

/-- The objects of static storage duration for a function that is called
while an object of the elaborator holds an address: the function does not
assign it (`Adr.lock`). -/
def Scope.lock (Γ : Scope) : Scope := Γ.map fun v => { v with adr := v.adr.map fun _ => .lock }

/-- What a function that is called knows of an object that holds an
address. -/
def Adr.hush : Adr → Adr
  | .held _ | .far _ _ => .lock
  | a => a

/-- The scope where such a function is called, as the function sees it. -/
def Scope.hush (Γ : Scope) : Scope := Γ.map fun v => { v with adr := v.adr.map Adr.hush }

/-- The object the pointer `p` points to (`Var.tgt`), where its name
still denotes it: `*p` is that object. -/
def Scope.target (Γ : Scope) (p : Ident) : Option Ident :=
  match Γ.find p with
  | some v =>
    match v.tgt with
    | some (x, k) => if v.init = false ∧ v.out = false ∧ Γ.pos x = some k then some x else none
    | none => none
  | none => none

/-- `*p` with the check that `p` is not a null pointer, as the elaborator
writes it for the profile (`nullGuard`): `*(1 / (p != 0), p)`. -/
def derefOf : Expr → Option Ident
  | .deref (.comma (.binop .div .int (.intConst .int 1)
      (.ptrCmp .ne (.load (.pointer _ _) (.var x')) (.nullPtr _))) (.load (.pointer _ _) (.var x))) =>
    if x' = x then some x else none
  | _ => none

/-- The integer object the name `x` denotes, if it denotes one and not an
aggregate. -/
def Scope.scalar (Γ : Scope) (x : Ident) : Option Var :=
  match Γ.find x with
  | some v => if v.agg = none then some v else none
  | none => none

/-- The integer object `lv` designates where it is `*P` for the elaborator's
object `P` that holds the address of one (`Adr.held`). -/
def Scope.heldVar (Γ : Scope) : Expr → Option Ident
  | .deref (.load (.pointer _ _) (.var x)) =>
    match Γ.findAdr x with
    | some (.held r) =>
      match r.ty, Γ.scalar r.root with
      | .int _, some v => if v.hidden = false then some r.root else none
      | _, _ => none
    | _ => none
  | _ => none

/-- The object `lv` designates where it is `*p` for a pointer that holds
the address of an object of the function (`Scope.target`), or for the
elaborator's object for an address (`Scope.heldVar`). -/
def Scope.alias (Γ : Scope) (lv : Expr) : Option Ident :=
  match (derefOf lv).bind Γ.target with
  | some y => some y
  | none => Γ.heldVar lv

/-- The bound of a checked index. In the safe profile the elaborator
writes the index `i` of an array of `n` elements as
`((i << 0) + c) - c`, in a signed type with the largest value `max`, with
`c = max - (n - 1)` (`Front.Elab`). The shift is undefined for a negative
`i` (§6.5.7p4) and the addition for `i > n - 1` (§6.5p5), and the checked
semantics ends the program there; otherwise the value is `i`. This is the
largest value the expression can have: `max - c`. An index that is a
constant needs no check: it is its own bound. -/
def guardBound (dm : DataModel) : Expr → Option Int
  -- a constant is its own bound
  | .intConst _ c => if 0 ≤ c then some c else none
  | .binop .sub k (.binop .add k1 (.binop .shl k2 _ (.intConst _ z)) (.intConst k3 c))
      (.intConst k4 c') =>
    if k1 = k ∧ k2 = k ∧ k3 = k ∧ k4 = k ∧ dm.isSigned k = true ∧ z = 0 ∧ c' = c then
      some (dm.maxValue k - c)
    else none
  | _ => none

/-- The scope once the object named `x` has been assigned. -/
def Scope.assign : Scope → Ident → Scope
  | [], _ => []
  | v :: Γ, x => if v.name == x then { v with init := true } :: Γ else v :: Scope.assign Γ x

/-- The value of an expression where the check knows it, with its type:
an integer constant (§6.4.4.1); the value of a count whose value the
check knows (`Var.val`); and the conversions (§6.3.1.3), arithmetic
operators (§6.5.5 to §6.5.7) and comparisons (§6.5.8, §6.5.9) of such
values. What the interpreter gives an expression that has a value is
this value (`eval_val`); where an operation is undefined (§6.5p5,
§6.5.7p4) the check knows nothing. -/
def Scope.eval (dm : DataModel) (Γ : Scope) : Expr → Option (IntKind × Int)
  | .intConst k c => some (k, c)
  | .load (.int k) (.var x) =>
    match Γ.find x with
    | some w => if w.frozen = true ∧ w.kind = k then w.val.map fun K => (k, K) else none
    | none => none
  | .cast _ (.int k) e => (Scope.eval dm Γ e).map fun r => (k, dm.convert k r.2)
  | .binop op k e1 e2 =>
    match Scope.eval dm Γ e1, Scope.eval dm Γ e2 with
    | some a, some b =>
      match dm.arith op k a.2 b.2 with
      | .ok r => some (k, r)
      | .error _ => none
    | _, _ => none
  | .cmp op _ e1 e2 =>
    match Scope.eval dm Γ e1, Scope.eval dm Γ e2 with
    | some a, some b => some (.int, DataModel.cmp op a.2 b.2)
    | _, _ => none
  | _ => none

/-- The counter of a loop the check follows (`unroll`), for one iteration:
a count with the value `K`, which the iteration does not assign. -/
def Var.pin (v : Var) (K : Int) : Var := { v with fix := true, ro := true, val := some K }

/-- The scope with `w` for the object named `x` (§6.2.1p4: the innermost
declaration). -/
def Scope.put : Scope → Ident → Var → Scope
  | [], _, _ => []
  | v :: Γ, x, w => if v.name == x then w :: Γ else v :: Scope.put Γ x w

/-- The value of the counter `x` of the type `k` after the third
expression of a `for` statement, where it had the value `K`: the third
expression is `x op= d` with a constant `d` (`x++` is `x += 1`,
§6.5.2.4p2, §6.5.3.1p2), which stores the result of the operation,
converted to the type of `x` (§6.5.16.2p3, §6.3.1.3). Nothing where the
operation is undefined (§6.5p5). -/
def stepVal (dm : DataModel) (x : Ident) (k : IntKind) (K : Int) : Expr → Option Int
  | .assignOp lk op ck _ (.var y) (.intConst _ d) =>
    if y = x ∧ lk = k then
      match dm.arith op ck (dm.convert ck K) d with
      | .ok r => some (dm.convert lk r)
      | .error _ => none
    else none
  | _ => none

/-- The element of an array an index designates, where the check knows
it: the value of the index, where the check knows it (`Scope.eval`). -/
def Scope.index (dm : DataModel) (Γ : Scope) (g : Expr) : Option Nat :=
  match Scope.eval dm Γ g with
  | some (_, c) => if 0 ≤ c then some c.toNat else none
  | none => none

/-- The parameter `c` of type `kc` as a count, read in the signed type
`k`: `c` itself if that is its type (`false`), or `c` converted to it
(`true`). The type has every negative value of the type of `c`, so the
conversion makes the value no greater (§6.3.1.3). -/
def cntRead (dm : DataModel) (k : IntKind) : Expr → Option (Ident × IntKind × Bool)
  | .load (.int kc) (.var c) => if kc = k then some (c, kc, false) else none
  | .cast (.int kc) (.int k') (.load (.int kc') (.var c)) =>
    if k' = k ∧ kc' = kc ∧ dm.minValue k ≤ dm.minValue kc then some (c, kc, true) else none
  | _ => none

/-- What a value is checked against where the count is a parameter:
`max - (c - 1)` for an index (`true`: it has to be less than the count
`c`), `max - c` for a count that is passed on (`false`: it may be `c`),
in the signed type `k` with the largest value `max`. With the count as
`cntRead` has it. -/
def cntTop (dm : DataModel) (k : IntKind) : Expr → Option ((Ident × IntKind × Bool) × Bool)
  | .binop .sub k1 (.intConst k2 mx) r =>
    if k1 = k ∧ k2 = k ∧ mx = dm.maxValue k then
      match r with
      | .binop .sub k3 r' (.intConst k4 one) =>
        if k3 = k ∧ k4 = k ∧ one = 1 then (cntRead dm k r').map fun p => (p, true)
        else none
      | r => (cntRead dm k r).map fun p => (p, false)
    else none
  | _ => none

/-- A value checked against a count that is a parameter (`__counted_by`).
The elaborator writes it `((i << 0) + t) - t` in a signed type, with `t`
as `cntTop` has it (`Front.Elab.guardCount`). The shift is undefined for
a negative `i` (§6.5.7p4), the addition where `i` is not less than the
count, or is greater than it (§6.5p5), and `t` itself where the count is
too small for it; the checked semantics ends the program there, and
otherwise the value is `i`. The result is the parameter, its type, and
whether the value is less than the count (or may be equal to it). -/
def cguard (dm : DataModel) : Expr → Option (Ident × IntKind × Bool)
  | .binop .sub k (.binop .add k1 (.binop .shl k2 _ (.intConst _ z)) t) t' =>
    if k1 = k ∧ k2 = k ∧ dm.isSigned k = true ∧ z = 0 then
      match cntTop dm k t, cntTop dm k t' with
      | some r, some r' => if r = r' then some (r.1.1, r.1.2.1, r.2) else none
      | _, _ => none
    else none
  | _ => none

/-- What the check knows of the value of an argument for a count: nothing;
that it is not greater than a number; that it is not greater than the
count the parameter `c` of type `k` of the calling function is; that
it is not greater than that count less `d`; or that it is not greater than the
difference of the integer objects `c` and `i` of type `k`, modulo `m` for an unsigned
type (§6.2.5p9). -/
inductive Bound where
  | any
  | lit (n : Int)
  | cnt (c : Ident) (k : IntKind)
  | sub (c : Ident) (k : IntKind) (d : Int)
  | diff (c i : Ident) (k : IntKind) (m : Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The constant a value checked against a count is (`cguard`), if it is
one: `p + K` for a pointer `p` declared with `__counted_by` is checked so
(`Front.Elab.guardCount`). -/
def guardConst : Expr → Option Int
  | .binop .sub _ (.binop .add _ (.binop .shl _ (.intConst _ K) (.intConst _ _)) _) _ => some K
  | _ => none

/-- The bound of a checked value: of a checked index (`guardBound`), which
a constant is too, or of a value checked against a count (`cguard`). -/
def gbound (dm : DataModel) (g : Expr) : Bound :=
  match guardBound dm g with
  | some ub => .lit ub
  | none =>
    match cguard dm g with
    | some (c, kc, false) => .cnt c kc
    | _ => .any

/-- Whether a bound holds in the scope: the parameter it names is a count
of that type there (`Var.frozen`), not the counter of a loop. -/
def Scope.boundOk (Γ : Scope) : Bound → Bool
  | .cnt c k | .sub c k _ =>
    match Γ.find c with
    | some w => w.frozen && w.val.isNone && decide (w.kind = k) && c != movName
    | none => false
  | .diff c i k _ =>
    match Γ.find c, Γ.find i with
    | some w, some v => w.frozen && w.val.isNone && decide (w.kind = k) &&
        v.frozen && v.val.isNone && decide (v.kind = k)
    | _, _ => false
  | _ => true

/-- The bound of an argument for a count of the type `kp` (`Bound`), that
is, of the value the parameter gets (§6.5.2.2p7): a count of the calling
function of that type, passed on as it is, or less a constant, in a
signed type, where the subtraction is undefined if it overflows
(§6.5p5); or a checked value, which a constant that is not negative is
too, also converted to the type of the parameter. The conversion makes a
value that is not negative no greater (§6.3.1.3). -/
def cbound (dm : DataModel) (kp : IntKind) : Expr → Bound
  | .binop .sub k (.load (.int k1) (.var c)) (.load (.int k2) (.var i)) =>
    if k = kp ∧ k1 = k ∧ k2 = k ∧ k ≠ .bool then
      .diff c i k (if dm.isSigned k = true then none else some (2 ^ dm.width k))
    else .any
  | .load (.int k) (.var c) => if k = kp then .cnt c k else .any
  | .binop .sub k (.load (.int k1) (.var c)) (.intConst k2 d) =>
    if k = kp ∧ k1 = k ∧ k2 = k ∧ dm.isSigned k = true then .sub c k d else .any
  | .cast (.int _) (.int k2) g => if k2 = kp then gbound dm g else .any
  | g => gbound dm g

/-- Whether the argument `e` for a parameter of the type `kp` is as
`__counted_by` asks (`need`): its bound is the one the check uses for the
pointer it counts, and it holds in the scope (`Scope.boundOk`). -/
def Scope.cntArg (Γ : Scope) (dm : DataModel) (kp : IntKind) (e : Expr) : Option Bound → Bool
  | none => true
  | some b => decide (cbound dm kp e = b) && Γ.boundOk b

/-- The scope once an integer object of the aggregate named `a` has been
assigned (`Var.mark`). -/
def Scope.mark (dm : DataModel) (tenv : TypeEnv) : Scope → Ident → Option Nat → Scope
  | [], _, _ => []
  | v :: Γ, a, c =>
    if v.name == a then v.mark dm tenv c :: Γ else v :: Scope.mark dm tenv Γ a c

/-- The scope once a subobject of type `U` of the aggregate named `a` has
been assigned as a whole (`Var.fill`). -/
def Scope.fill (dm : DataModel) (tenv : TypeEnv) : Scope → Ident → Option Nat → CType → Scope
  | [], _, _, _ => []
  | v :: Γ, a, c, U =>
    if v.name == a then v.fill dm tenv c U :: Γ else v :: Scope.fill dm tenv Γ a c U

/-- The scope where two paths meet: an object is assigned if it is on
both, and an element of an array if it is on both. The scopes must list
the same objects. -/
def Scope.meet : Scope → Scope → Option Scope
  | [], [] => some []
  | v :: Γ, w :: Δ =>
    if v.name = w.name ∧ v.kind = w.kind ∧ v.agg = w.agg ∧ v.rof = w.rof then
      (Scope.meet Γ Δ).map fun M =>
        { v with init := v.init && w.init, done := v.done.filter fun i => w.done.contains i,
                 tgt := if v.init = false ∧ w.init = false ∧ v.tgt = w.tgt then v.tgt else none,
                 mv := v.mv.map fun fs => fs.filterMap fun f => w.facts.findSome? f.meet } :: M
    else none
  | _, _ => none

/-- Whether `Δ` lists the objects of `Γ`, with every object assigned that
is assigned in `Γ`: what holds of `Γ` holds of `Δ`. -/
def Scope.le : Scope → Scope → Bool
  | [], [] => true
  | v :: Γ, w :: Δ =>
    decide (v.name = w.name ∧ v.kind = w.kind ∧ v.agg = w.agg ∧ v.rof = w.rof) &&
      (!v.init || w.init) && v.done.all (fun i => w.init || w.done.contains i) &&
      (v.init || v.tgt.isNone || (decide (w.tgt = v.tgt) && !w.init)) &&
      (!v.init || Fact.leAll v.facts w.facts) && Scope.le Γ Δ
  | _, _ => false

/-- Whether the objects of static storage duration `G`, the outermost
objects of the scope `Γ`, are in it as they are in `G`: all assigned. -/
def Scope.globsOk (G Γ : Scope) : Bool := decide (Γ.drop (Γ.length - G.length) = G)

/-- The same but for the elaborator's object for an address (`Var.adr`), which may hold one: the
objects of static storage duration of the program are assigned. -/
def Scope.globsLive (G Γ : Scope) : Bool := Scope.globsOk G.lock Γ.lock

/-- What is known where control arrives: the scope, or nothing if control
does not arrive. -/
abbrev Flow := Option Scope

/-- Where two flows meet. -/
def Flow.meet : Flow → Flow → Except String Flow
  | none, f => .ok f
  | f, none => .ok f
  | some Γ, some Δ =>
    match Scope.meet Γ Δ with
    | some M => .ok (some M)
    | none => .error "the scopes of two paths differ"

/-- Whether the flow `f` arrives with at least what `Γ` holds: a loop is
entered again from `f` (§6.8.5p4) and was checked from `Γ`. -/
def Flow.back (Γ : Scope) : Flow → Except String Unit
  | none => .ok ()
  | some Δ =>
    if Γ.le Δ then .ok () else .error "an object is assigned before a loop and not at its end"

/-- How control leaves a statement (§6.8): by completing, by a `break`, by
a `continue`, each with the scope on every such path, or by a `goto` to a
label outside it (§6.8.6.1), with the scope of each (`gotos`). `labs` has
the scope each named label inside the statement is checked from, as seen
from where the statement starts: a jump into the statement to the label
must arrive with at least that (`none`: no jump from outside may). `rets`
has the scope of each `return` in it (§6.8.6.4), where the function is
left. -/
structure Out where
  norm : Flow
  brk : Flow := none
  cont : Flow := none
  gotos : List (Ident × Scope) := []
  labs : List (Ident × Option Scope) := []
  rets : List Scope := []
  deriving Inhabited

/-- Leave a block that declared the `n` objects `vs` (§6.2.4p6: their
lifetime ends). A jump from outside the block to a label inside it makes
the objects anew, unassigned (§6.8.6.1p1, §6.2.4p6): it may if the label
is checked with them so. -/
def Out.pop (o : Out) (n : Nat) (vs : Scope) : Out :=
  let leave (Γ : Scope) : Scope := Scope.prune (Γ.drop n) (Γ.length - n)
  { norm := o.norm.map leave, brk := o.brk.map leave,
    cont := o.cont.map leave, gotos := o.gotos.map fun g => (g.1, leave g.2),
    labs := o.labs.map fun g => (g.1, g.2.bind fun e =>
      if Scope.le (e.take n) vs ∧ leave e = e.drop n then some (e.drop n) else none),
    rets := o.rets.map leave }

/-- Where two ways of leaving a statement meet, way by way; the `goto`s
and labels of both. -/
def Out.join (a b : Out) : Except String Out := do
  .ok { norm := ← Flow.meet a.norm b.norm, brk := ← Flow.meet a.brk b.brk,
        cont := ← Flow.meet a.cont b.cont, gotos := a.gotos ++ b.gotos, labs := a.labs ++ b.labs,
        rets := a.rets ++ b.rets }

/-- Whether a `goto l` that arrives with `Δ` may jump to `l`: the entry of
`l` in `labs` asks at most what `Δ` holds. -/
def labsOk (labs : List (Ident × Option Scope)) (l : Ident) (Δ : Scope) : Bool :=
  match labs.lookup l with
  | some (some e) => Scope.le e Δ
  | _ => false

/-- The `goto`s that leave the statement `s` to a label `s` catches
(`Stmt.catches`, §6.8.6.1): the semantics runs `s` again from the label,
so each must arrive with what the label asks (`labsOk`). The others go on
outwards. -/
def Out.catch (s : Stmt) (o : Out) : Except String Out :=
  if o.gotos.all (fun g => !s.catches g.1 || labsOk o.labs g.1 g.2) then
    .ok { o with gotos := o.gotos.filter fun g => !s.catches g.1 }
  else .error "a goto arrives where an object the code after its label reads may be unassigned"

/-- The scope the statement labeled `l` is checked from: what holds where
control reaches it in order (`Γ`) and where the `goto`s to it that the
check has seen so far arrive (`P`, §6.8.6.1). -/
def entryOf (P : List (Ident × Scope)) (l : Ident) (Γ : Scope) : Except String Scope :=
  P.foldlM (fun acc g =>
    if g.1 = l then
      match Scope.meet acc g.2 with
      | some M => .ok M
      | none => .error "the scopes of two paths differ"
    else .ok acc) Γ

/-- Whether `s` has no named label (§6.8.1): no `goto` jumps into it. -/
def namedFree : Stmt → Bool
  | .labeled l s => (match l with | .named _ => false | _ => true) && namedFree s
  | .seq s1 s2 | .ite _ s1 s2 => namedFree s1 && namedFree s2
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b | .switch _ _ b => namedFree b
  | _ => true

/-- The labels a `switch` with the body `s` can jump to (§6.8.4.2p5): its
`case` labels and its `default` label. -/
def switchLabels (s : Stmt) : List Label :=
  s.caseLabels.map .caseOf ++ (if s.hasLabel .defaultCase then [.defaultCase] else [])

/-- The offset of element `c` of `s` bytes of an array at offset `o`,
where the check knows both. -/
def offElem (o c : Option Nat) (s : Nat) : Option Nat :=
  match o, c with
  | some o, some c => some (o + c * s)
  | _, _ => none

section

variable (dm : DataModel) (tenv : TypeEnv)

/-- The object of the profile for a declaration of a parameter (`init`)
or of an object of automatic storage duration of a block: an integer
object; a pointer to an integer object or to an aggregate of the profile,
not volatile (§6.7.6.1); for a parameter, a structure of the profile,
which the call assigns as a whole (§6.5.2.2p4, §6.9.1p10), or a pointer
to a function (`Var.count` makes it one, `Var.fn`); or in a block an
aggregate of the profile (`okType`) that is not too large (`smallTy`), or the elaborator's object for an address, a
`void *` (`adrName`, `Var.hold`). In a block, nothing of it is
assigned yet (§6.2.4p6). -/
def declVar (init : Bool) (x : Ident) : CType → Option Var
  | .int k => some { name := x, kind := k, init }
  | .pointer q T =>
    if q.volatile = false ∧ (okPte dm tenv T = true ∨ isFn T = true) ∨ init = false ∧ x = adrName ∧ q = {} ∧ T = .void then
      some { name := x, kind := .int, init, agg := some (.pointer q T), ro := q.const }
    else none
  | t =>
    if okType dm tenv depth t = true ∧ (init = false ∨ isStruct t = true) ∧ smallTy dm tenv t = true then
      some { name := x, kind := .int, init, agg := some t }
    else none

/-- The parameters of a function of the profile, all assigned, or the
objects a block declares, all unassigned: in the order of the
interpreter's environment (the last one first). -/
def declVars (init : Bool) : List (Ident × CType) → Except String (List Var)
  | [] => .ok []
  | (x, t) :: ds =>
    match declVar dm tenv init x t with
    | some v => do
      let vs ← declVars init ds
      .ok (vs ++ [v])
    | none => .error s!"object {x} of type {t} is not in the profile"

/-- The parameter as `__counted_by` has it (`cs`: each pointer with its
count): a parameter of pointer type that points to as many elements as
another says; and a parameter of an integer type that says so, which the
function does not assign. A pointer to a function holds what the call
gave it, which nothing reads but a call through it (`Var.fn`). -/
def Var.count (cs : List (Ident × Ident)) (v : Var) : Var :=
  match v.agg with
  | none => if cs.any (fun p => p.2 == v.name) && (szOf v.name).isNone then { v with fix := true, ro := true } else v
  | some (.pointer _ U) =>
    if isFn U then { v with init := false, fn := true } else { v with cnt := cs.lookup v.name }
  | some _ => v

/-- The parameter as the function has it if it is one of the
out-parameters `os`: a pointer to an object the function assigns as a
whole on every way to its end before it reads it (§6.5.2.2p4: the
argument is the address of an object of the caller, which may be
unassigned). It holds the pointer, so lvalues may start from it
(§6.5.3.2p4, `Var.obj`), and none of the object is assigned yet
(`Var.done`, `Var.mark`). -/
def Var.outify (os : List Ident) (v : Var) : Var :=
  if os.contains v.name then { v with init := false, out := true, done := [] } else v

/-- Whether the out-parameters `os` are parameters (`ps`) of pointer type
to a type of the profile (`okType`) that is not `const` (§6.7.3p6: the
function assigns the object), and not declared with `__counted_by`. -/
def outsOk (os : List Ident) (ps : List Var) : Bool :=
  os.all fun x =>
    match ps.find? (fun v => v.name == x) with
    | some v =>
      match v.agg with
      | some (.pointer _ U) => !v.ro && v.cnt.isNone && okPte dm tenv U
      | _ => false
    | none => false

/-- Whether each out-parameter `os` of a scope has assigned the object it
points to as a whole (`Var.holds`): where the function returns
(§6.8.6.4p1, §6.9.1p12), the caller may read it (§6.3.2.1p2). -/
def Scope.outsDone (os : List Ident) (Γ : Scope) : Bool :=
  os.all fun x =>
    match Γ.find x with
    | some v =>
      v.out &&
        match v.agg with
        | some (.pointer _ U) => v.holds dm tenv (some 0) U
        | _ => false
    | none => false

/-- Whether the parameters are as `__counted_by` says (`cs`): each pair
names a parameter of pointer type and a parameter of an integer type. -/
def countsOk (cs : List (Ident × Ident)) (ps : List Var) : Bool :=
  cs.all fun p =>
    (match ps.find? (fun v => v.name == p.1) with
      | some v => isPtr v.ty && decide (v.cnt = some p.2)
      | none => false) &&
    ((szOf p.2).isSome || match ps.find? (fun v => v.name == p.2) with
      | some w => w.hidden
      | none => false)

end

/-- The objects whose addresses the arguments of a call take, by name,
each with whether the parameter points to a const-qualified type. -/
abbrev Roots := List (Ident × Bool)

/-- Whether an argument that points to one object will do for a parameter
declared with `__counted_by` whose count the check knows as `nd`: the
count is not greater than one. -/
def Bound.one : Option Bound → Bool
  | none => true
  | some (.lit n) => decide (n ≤ 1)
  | some _ => false

/-- Whether an array of `n` elements will do for such a parameter: the
count is a number that is not greater than `n`. -/
def Bound.fits : Option Bound → Nat → Bool
  | none, _ => true
  | some (.lit c), n => decide (c ≤ n)
  | some _, _ => false

/-- Whether an argument that may be a null pointer (§6.3.2.3p3) will do
for such a parameter: no element is asked for, so the count is not
greater than zero. -/
def Bound.zero : Option Bound → Bool
  | none => true
  | some (.lit n) => decide (n ≤ 0)
  | some _ => false

/-- Whether a pointer of the calling function will do for such a
parameter, where `own` is the count of that pointer if it has one: the
count is not greater than that one; or, since the pointer may be null,
not greater than zero. -/
def Bound.pass : Option Bound → Option Ident → Bool
  | some (.cnt c _), own => decide (own = some c)
  | some (.sub c _ d), own => decide (own = some c ∧ 0 ≤ d)
  | some (.lit n), own => decide (n ≤ 0) || (own.bind szOf).any fun k : Nat => decide (n ≤ (k : Int))
  | nd, _ => Bound.zero nd

/-- Whether a pointer declared with `__counted_by c` moved on by `K`
elements will do for such a parameter: the count is not greater than `c`
less `d`, for `d` not less than `K`. -/
def Bound.moved : Option Bound → Ident → Int → Bool
  | some (.sub c' _ d), c, K => decide (c' = c ∧ K ≤ d)
  | _, _, _ => false

/-- The address of the object named `x` as an argument for a parameter of
the type pointer to `U` qualified `q` (§6.5.3.2p3, §6.5.2.2p4): `x` names
an integer object or an aggregate of the type `U`. Whether the object is
assigned is looked at where the function is called (`Scope.rootsOk`). -/
def addrVar (Γ : Scope) (q : Quals) (U : CType) (x : Ident) : Except String (Scope × Roots) :=
  match Γ.find x with
  | some w =>
    if objIs w.ty U = true ∧ w.hidden = false then .ok (Γ, [(x, q.const)])
    else .error (if w.hidden = true then
      s!"the address of {x} is passed, and {x} says how many elements a parameter points \
        to (__counted_by)"
      else if isPtr w.ty = true ∧ isPtr U = true then
        s!"the address of the pointer {x} is passed, which may point to an object of a function: the function \
          called may store it (C17 6.2.4p2)"
      else s!"the address of {x} is passed for a pointer to another type")
  | none => .error s!"{x} is not an object"

/-- The address of the subobject an lvalue of the profile designates
(`Place`) as an argument for a parameter of the type pointer to `U`
qualified `q` (§6.5.3.2p3). If the lvalue starts from a pointer, the
subobject is in an object that is assigned, and the parameter points to
a const-qualified type if that pointer does (§6.3.2.3p2). Otherwise the
object the lvalue starts from is looked at where the function is called
(`Scope.rootsOk`). -/
def addrPlace (q : Quals) (U : CType) (r : Place) (Γ : Scope) : Except String (Scope × Roots) :=
  match Γ.find r.root with
  | some w =>
    if r.sub = U ∧ w.obj = some r.ty then
      if isPtr w.ty = true then
        if w.out = true then .error s!"{r.root} is an out-parameter, and a pointer into what it \
          points to is passed on"
        else if q.const = true ∨ w.ro = false then .ok (Γ, [])
        else .error s!"a pointer into a const object {r.root} points to is passed for a pointer \
          to a type that is not const (C17 6.5.2.2p2, 6.5.16.1p1)"
      else .ok (Γ, [(r.root, q.const)])
    else .error s!"the address of a part of {r.root} is passed for a pointer to another type"
  | none => .error s!"{r.root} is not an object"

/-- Element `K` of the array an lvalue of the profile designates (`Place`),
as an argument for a parameter of the type pointer to `U` qualified `q`
(§6.3.2.1p3: the array is converted to a pointer to its first element;
§6.5.6p8). Where the parameter is declared with `__counted_by` and the
check knows its count as `nd`, the count is a number that is not greater
than the number of elements from there on; then `K` may be the number of
elements of the array, and the pointer points one past its last element.
The rest is as for the address of a subobject (`addrPlace`). -/
def decayPlace (q : Quals) (U : CType) (nd : Option Bound) (K : Nat) (r : Place) (Γ : Scope) :
    Except String (Scope × Roots) :=
  match Γ.find r.root, r.sub with
  | some w, .array te n =>
    if te = U ∧ w.obj = some r.ty ∧ 0 < n ∧ K ≤ n ∧ (K < n ∨ nd ≠ none) ∧
        Bound.fits nd (n - K) = true then
      if isPtr w.ty = true then
        if w.out = true then .error s!"{r.root} is an out-parameter, and an array of what it \
          points to is passed on"
        else if q.const = true ∨ w.ro = false then .ok (Γ, [])
        else .error s!"an array of a const object {r.root} points to is passed for a pointer \
          to a type that is not const (C17 6.5.2.2p2, 6.5.16.1p1)"
      else .ok (Γ, [(r.root, q.const)])
    else .error (if te = U ∧ K = n ∧ nd = none then
      s!"a pointer one past the last element of an array of {r.root} is passed for a pointer to \
        an object; only a parameter declared with __counted_by, with the count 0, takes one \
        (C17 6.5.6p8)"
      else s!"an array of {r.root} is passed for a pointer to another type, or for more \
      elements than it has")
  | some _, _ => .error s!"a part of {r.root} that is not an array is passed as one"
  | none, _ => .error s!"{r.root} is not an object"

/-- Element `K` (a constant of the type `k`) of an array with elements of
type `te`, `a + K` or `&a[K]`, as an argument (`decayPlace`). -/
def tailPlace (dm : DataModel) (q : Quals) (U : CType) (nd : Option Bound) (te : CType)
    (k : IntKind) (K : Int) (r : Place) (Γ : Scope) : Except String (Scope × Roots) :=
  if te = U ∧ 0 ≤ K ∧ dm.inRange k K then decayPlace q U nd K.toNat r Γ
  else .error s!"a pointer into {r.root} is passed for a pointer to another type, or it points \
    before the array (C17 6.5.6p8)"

/-- `a[K]` for an array `a` (§6.5.2.1p2) with a constant `K`: `a`, the type
of the elements, and the constant with its type. -/
def constElem : Expr → Option (Expr × CType × IntKind × Int)
  | .deref (.ptrAdd te (.decay lv) (.intConst k K)) => some (lv, te, k, K)
  | _ => none

/-- The pointer the parameter `x` holds as an argument for a parameter of
the type pointer to `U` qualified `q`: `x` points to `U`, and the
parameter points to a const-qualified type if `x` does (§6.3.2.3p2).
Where the parameter is declared with `__counted_by` and the check knows
its count as `nd`, the count is not greater than the count of `x`, or
than zero, since `x` may be a null pointer (§6.3.2.3p3). The type `U` is
one of the profile. -/
def passPtr (dm : DataModel) (tenv : TypeEnv) (Γ : Scope) (q : Quals) (U : CType) (nd : Option Bound) (x : Ident) :
    Except String (Scope × Roots) :=
  -- a pointer to an object of the function passes the address of that
  -- object (`Scope.target`)
  match Γ.target x with
  | some y =>
    if Bound.one nd = true then addrVar Γ q U y
    else .error s!"{x} points to one object and is passed for more elements than one"
  | none =>
  match Γ.find x with
  | some w =>
    if w.obj = some U ∧ isPtr w.ty = true ∧ (q.const = true ∨ w.ro = false) ∧
        Bound.pass nd w.cnt = true ∧ okPte dm tenv U = true ∧ w.out = false ∧
        (w.cnt = none ∨ nd ≠ none) ∧ w.mv = none then .ok (Γ, [])
    else .error (if w.out = true then s!"{x} is an out-parameter and is passed on"
      else if w.cnt.isSome ∧ nd = none then s!"{x} is declared with __counted_by and is passed \
        for a pointer to one object: it may point one past its last element, so &{x}[i] is \
        passed (C17 6.5.6p8)"
      else if w.obj = some U ∧ isPtr w.ty = true ∧ (q.const = true ∨ w.ro = false) then
      s!"{x} is passed for more elements than it is known to point to, or it may be a null \
        pointer (__counted_by)"
      else s!"{x} is passed for a pointer to another type, or for a pointer to a type that \
        is not const (C17 6.5.2.2p2, 6.5.16.1p1)")
  | none => .error s!"{x} is not an object"

/-- The objects whose addresses the arguments of a call take for
out-parameters (`Var.out`), by name, each with the offset of the
subobject in it, if the check knows it, and the type of the subobject:
the called function assigns the subobject as a whole before it returns
(§6.5.2.2p4, §6.5.3.2p3). -/
abbrev Fills := List (Ident × Option Nat × CType)

/-- The address of the object named `x` as an argument for an
out-parameter of the type pointer to `U` (`Var.out`, §6.5.3.2p3): `x`
names an integer object or an aggregate of the type `U`, which the call
fills (`Fills`); it may be unassigned. -/
def outVar (Γ : Scope) (U : CType) (x : Ident) : Except String (Scope × Roots × Fills) :=
  match Γ.find x with
  | some w =>
    if objIs w.ty U = true ∧ w.hidden = false then .ok (Γ, [], [(x, some 0, U)])
    else .error (if w.hidden = true then
      s!"the address of {x} is passed, and {x} says how many elements a parameter points to \
        (__counted_by)"
      else s!"the address of {x} is passed for an out-parameter of another type")
  | none => .error s!"{x} is not an object"

/-- The address of the subobject an lvalue of the profile designates
(`Place`) as an argument for an out-parameter of the type pointer to `U`
qualified `q` (§6.5.3.2p3): a subobject of the type `U` of an aggregate
the caller names, or of the object an out-parameter of the caller points
to, which the call fills (`Fills`). If the lvalue starts from another
pointer, the subobject is in an object that is assigned, as for any
other parameter (`addrPlace`). -/
def outPlace (q : Quals) (U : CType) (r : Place) (Γ : Scope) :
    Except String (Scope × Roots × Fills) :=
  match Γ.find r.root with
  | some w =>
    if (isPtr w.ty = false ∨ w.out = true) ∧ r.sub = U ∧ w.obj = some r.ty then
      .ok (Γ, [], [(r.root, r.off, U)])
    else if isPtr w.ty = true ∧ w.out = false then
      (addrPlace q U r Γ).map fun r => (r.1, r.2, [])
    else .error s!"the address of a part of {r.root} is passed for an out-parameter of another \
      type"
  | none => .error s!"{r.root} is not an object"

/-- Whether `x` names an out-parameter (`Var.out`) of the calling function
that points to the type `U`. -/
def Scope.outPtr (Γ : Scope) (x : Ident) (U : CType) : Bool :=
  match Γ.find x with
  | some w =>
    match w.agg with
    | some (.pointer _ U') => w.out && decide (U' = U)
    | _ => false
  | none => false

/-- The argument `e` loaded with the type `t` (§6.3.2.1p2) for a parameter
of the type pointer to `U` qualified `q`: the pointer a parameter `x`
holds. For an out-parameter (`o`) it may be an out-parameter of the
calling function that points to `U` (`Scope.outPtr`), which hands the
object it points to on: the call fills that object as a whole (`Fills`).
Otherwise it is as for any other parameter (`passPtr`). -/
def argLoad (dm : DataModel) (tenv : TypeEnv) (Γ : Scope) (q : Quals) (U : CType) (nd : Option Bound) (o : Bool) (t : CType)
    (e : Expr) : Except String (Scope × Roots × Fills) :=
  match t, e with
  | .pointer _ _, .var x =>
    if o = true ∧ q.const = false ∧ nd = none ∧ Γ.outPtr x U = true then
      .ok (Γ, [], [(x, some 0, U)])
    else (passPtr dm tenv Γ q U nd x).map fun r => (r.1, r.2, [])
  | _, _ => .error "an argument for a pointer that is not in the profile"

/-- Whether a conversion from the type `src` to a pointer type qualified
`q` keeps a `const` of the type pointed to (§6.3.2.3p2 adds qualifiers;
taking one away lets the program assign an object defined `const`,
§6.7.3p6). -/
def constKept (src : CType) (q : Quals) : Bool :=
  match src with
  | .pointer qs _ => !qs.const || q.const
  | _ => false

/-- Whether the objects whose addresses the arguments of a call take are
assigned as a whole where the function is called, and may be assigned by
the program unless the parameter points to a const-qualified type
(§6.7.3p6): the called function reads and assigns the object through the
pointer as an object that is assigned. -/
def Scope.rootsOk (Γ : Scope) (rs : Roots) : Bool :=
  rs.all fun r =>
    match Γ.find r.1 with
    | some w => !isPtr w.ty && w.init && (r.2 || !w.ro) && !w.hidden
    | none => false

/-- Whether the objects of `fs` (`Fills`) may be assigned by the program
where the function is called (§6.7.3p6): the called function assigns
them through the pointer. -/
def Scope.fillsOk (Γ : Scope) (fs : Fills) : Bool :=
  fs.all fun f =>
    match Γ.find f.1 with
    | some w => (!isPtr w.ty || w.out) && !w.ro && !w.hidden
    | none => false

/-- The scope once the subobject of `f` (`Fills`) is assigned as a whole
(§6.5.2.2p4, the called function assigned it): an integer object is
assigned, and the integer objects of a subobject of an aggregate at an
offset the check knows are (`Var.fill`). -/
def Scope.fillOne (dm : DataModel) (tenv : TypeEnv) (Γ : Scope) (f : Ident × Option Nat × CType) :
    Scope :=
  match Γ.find f.1 with
  | some w => if w.agg = none then Γ.assign f.1 else Scope.fill dm tenv Γ f.1 f.2.1 f.2.2
  | none => Γ

/-- The scope once every subobject of `fs` is assigned (`Scope.fillOne`,
§6.5.2.2p4). -/
def Scope.fillAll (dm : DataModel) (tenv : TypeEnv) (Γ : Scope) (fs : Fills) : Scope :=
  fs.foldl (Scope.fillOne dm tenv) Γ

/-- The bound of the argument of a call of `fd` with the arguments `args`
for the parameter `c` of an integer type (`cbound`). -/
def argBound (dm : DataModel) (fd : FunDef) (args : List Expr) (c : Ident) : Bound :=
  match szOf c with
  | some n => .lit n
  | none =>
  match fd.params.findIdx? (fun r => r.1 == c) with
  | some j =>
    match fd.params[j]?, args[j]? with
    | some (_, .int kp), some e => cbound dm kp e
    | _, _ => .any
  | none => .any

/-- What `__counted_by` asks of the argument for the parameter `p` of
`fd` in a call with the arguments `args`: for a parameter of pointer type
that is declared with it, and for the parameter that is its count, the
bound of the argument for the count (`argBound`). The argument for the
pointer has to point to as many elements as that bound allows, and the
argument for the count has to have that bound. -/
def argNeed (dm : DataModel) (fd : FunDef) (args : List Expr) (p : Ident × CType) :
    Option Bound :=
  match p.2 with
  | .pointer _ _ => (fd.counts.lookup p.1).map (argBound dm fd args)
  | _ => if fd.counts.any (fun r => r.2 == p.1) then some (argBound dm fd args p.1) else none

/-- The type an argument for the parameter `p` is checked with: for one of the static parameters
`st` (`Sig.stat`) that of a cell (`cellTy`). -/
def argTy (st : List Ident) (p : Ident × CType) : CType :=
  match p.2 with
  | .pointer q U => if st.contains p.1 = true ∧ isFn U = false then cellTy q U else .pointer q U
  | t => plainTy t

/-- The parameters of `fd` for the arguments `args` of a call: their
types, each with what `__counted_by` asks of its argument (`argNeed`),
and whether it is one of the out-parameters `os` of `fd` (`Var.out`). The types are those of `argTy`. -/
def argNeeds (dm : DataModel) (fd : FunDef) (os st : List Ident) (args : List Expr) :
    List (CType × Option Bound × Bool) :=
  fd.params.map fun p => (argTy st p, argNeed dm fd args p, os.contains p.1)

/-- The address of a device register that the lvalue `lv` designates:
`*(volatile T *)A`, the object a pointer made from the integer constant
`A` points to (§6.5.3.2p4), or a member of a structure such an lvalue
designates (§6.5.2.3p3, `U->f` with `U` such a pointer). A pointer made
from an integer has the provenance of an exposed object at its address
(§6.3.2.3p5, TS 6010), and a program of the profile exposes none
(§6.3.2.3p6), so the pointer designates no object: an access through it
goes to a device, if the platform has one there (`inDevice`), and is
undefined otherwise. The address is not 0, the null pointer
(§6.3.2.3p3). -/
def devAddr (dm : DataModel) (tenv : TypeEnv) : Expr → Option Nat
  | .deref (.cast _ (.pointer _ _) (.intConst k A)) =>
    if decide (dm.inRange k A) && (dm.convert .ulong A).toNat != 0 then
      some (dm.convert .ulong A).toNat
    else none
  | .member lv .struct tag f =>
    match devAddr dm tenv lv, memberOffset? tenv .struct tag f with
    | some a, some (o, _) => some ((a + o) % 2 ^ (8 * dm.sizeofPointer))
    | _, _ => none
  | _ => none

/-- An address in hexadecimal, for a message. -/
def hexAddr (a : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 a)

/-- Whether an access to an integer object of kind `k` at `a` reaches a
device register the platform has (`dev`, `inDevice`), at an address
aligned for the kind (§6.2.8p1), in one access: no kind larger than a register, as
one of 64 bits on a target of 32 bits, where such an access is undefined
(`Interp.isDeviceAccess`). -/
def devAcc (dm : DataModel) (dev : Nat → Nat → Bool) (k : IntKind) (a : Nat) : Bool :=
  dev a (dm.sizeOf k) && a % dm.sizeOf k == 0 && decide (dm.sizeOf k ≤ dm.sizeofPointer)

/-- What the check knows of the functions of the program, by name: their
out-parameters (`Var.out`), and whether a function is *quiet*: it may be
called while an object of the elaborator holds an address (`Var.adr`), as
neither it nor a function it calls assigns that object (`quietOf`), and it
has no parameter of pointer type (`plainParams`). `stat` has for a function its *static
parameters*: those of pointer type that every call gives a pointer to an object of static
storage duration (§6.2.4p3) or a null pointer, so that the function may store or return them. With `calls`
a function may call one through a stored pointer (`Ty.ptr`): the functions that are checked are all those of the
program. -/
structure Sig where
  outs : Ident → List Ident
  quiet : Ident → Bool := fun _ => false
  stat : Ident → List Ident := fun _ => []
  calls : Bool := true

instance : CoeFun Sig (fun _ => Ident → List Ident) := ⟨Sig.outs⟩

section

variable (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (G : Scope)
  (dev : Nat → Nat → Bool) (outs : Sig)

/-- An operand of an equality of pointers (§6.5.9p2) the check takes: the
pointer an object of the function holds, `some x`, or a null pointer
constant (§6.3.2.3p3), `none`. -/
def ptrOpd : Expr → Option (Option Ident)
  | .load (.pointer _ _) (.var x) => some (some x)
  | .nullPtr _ => some none
  | _ => none

/-- The object of pointer type of the function that is not a cell (`cellTy`) and whose value
`e` is. -/
def heldVar? (Γ : Scope) : Expr → Option Ident
  | .load (.pointer _ _) (.var x) => if Γ.isCell x then none else some x
  | _ => none

/-- Whether the operand `o` (`ptrOpd`) is a null pointer constant or an
object of pointer type that has been assigned (§6.3.2.1p2). -/
def ptrHeld (Γ : Scope) : Option Ident → Bool
  | none => true
  | some x =>
    match Γ.find x with
    | some w => isPtr w.ty && w.init && !w.out && w.cnt.isNone
    | none => false

/-- Whether `e` is a pointer an object of pointer type to `U` qualified
`q` may be assigned (§6.5.16.1p1): a null pointer constant (§6.3.2.3p3),
or the value of an object of pointer type the function holds that has
been assigned and points to an object of the type `U`, converted where
the conversion adds a `const` (§6.3.2.3p2) and takes none away. -/
def ptrSrc (Γ : Scope) (q : Quals) (U : CType) : Expr → Bool
  | .nullPtr _ => true
  | .load (.pointer _ _) (.var y) =>
    match Γ.find y with
    | some w =>
      isPtr w.ty && decide (w.obj = some U) && (q.const || !w.ro) && !w.out && w.cnt.isNone
    | none => false
  | .cast src dst e => decide (dst = .pointer q U) && constKept src q && ptrSrc Γ q U e
  | _ => false

/-- The assignment `x = e` to an object `x` of the type pointer to `U`
qualified `q`, if `e` is one (§6.5.16.1) and `x` is not a cell (`cellTy`), which an expression may
assign. -/
def ptrSet (Γ : Scope) : Expr → Option (Ident × Quals × CType × Expr)
  | .assign (.pointer q U) (.var x) e => if Γ.isCell x then none else some (x, q, U, e)
  | _ => none

/-- Why an equality of the pointers `o1` and `o2` (`ptrOpd`) is not in the
profile. -/
def ptrCmpMsg (Γ : Scope) (op : DataModel.CmpOp) (o1 o2 : Option Ident) : String :=
  if op = .eq ∨ op = .ne then
    match (if ptrHeld Γ o1 then o2 else o1) with
    | some x => s!"{x} is not a pointer that has been assigned"
    | none => "a comparison of pointers"
  else "a relational comparison of pointers (§6.5.8p5)"

/-- Check the argument `e` for a parameter of the type pointer to the
function type `U` (§6.5.2.2p2, §6.3.2.1p4): a function of the program of
that type (§6.5.2.2p9), without parameters declared with `__counted_by`,
since the call through the pointer knows nothing of them; or a pointer to
a function the calling function was given (`Var.fn`) of that type. Its
scope after the evaluation, which takes no addresses and fills nothing. -/
def chkFnArg (Γ : Scope) (U : CType) : Expr → Except String (Scope × Roots × Fills)
  | .funcAddr g =>
    match funs.find? (fun fd => fd.name == g) with
    | some fd =>
      if fd.type = U ∧ fd.counts = [] then .ok (Γ, [], [])
      else .error s!"{g} is passed for a pointer to a function of another type \
        (C17 6.5.2.2p9), or it has a parameter declared with __counted_by"
    | none => .error s!"{g} is not defined in the program"
  | .load (.pointer q V) (.var x) =>
    match Γ.find x with
    | some v =>
      if v.fn = true ∧ v.agg = some (.pointer q V) ∧ V = U then .ok (Γ, [], [])
      else .error s!"{x} is passed for a pointer to a function, and it is not a pointer to a \
        function of that type the function was given"
    | none => .error s!"{x} is not an object"
  | _ => .error "an argument for a pointer to a function that is not the name of a function or \
      a pointer to a function the function was given"

mutual

/-- Whether the value of the expression `e` of pointer type is one the check takes for a *static
pointer* (`Ty.ptr`): null, or to an object of static storage duration (§6.2.4p3). It is what a call
returns (§6.8.6.4p3), the value of a cell or of an element or a member of pointer type, or of an
assignment to one (§6.5.16p3), or the address of a part of an object that such a pointer
points to; maybe converted. -/
def Scope.stored (Γ : Scope) : Expr → Bool
  | .call .. => true
  | .funcAddr _ => true
  | .load (.pointer q U) (.var x) => Γ.isCell x || Γ.isFnVar x q U
  | .load (.pointer _ _) _ => true
  | .assign (.pointer _ _) (.var x) _ => Γ.isCell x
  | .assign (.pointer _ _) _ _ => true
  | .addrOf lv | .decay lv => Γ.far lv
  | .cast _ (.pointer _ _) e | .comma _ e => Γ.stored e
  | .cond _ a b => Γ.stored a || Γ.stored b
  | _ => false
termination_by structural e => e

/-- Whether the lvalue `lv` designates an object that a static pointer points to
(`Scope.stored`), or a part of one: the check does not know which object it is. -/
def Scope.far (Γ : Scope) : Expr → Bool
  | .member lv _ _ _ => Γ.far lv
  | .deref (.ptrAdd _ (.decay lv) _) => Γ.far lv
  | .deref (.comma _ e) => Γ.stored e
  | .deref (.load (.pointer _ _) (.var x)) =>
    match Γ.findAdr x with
    | some (.far _ _) => true
    | _ => false
  | _ => false
termination_by structural e => e

end

/-- Whether a value of the type `τ` may be assigned to an object of the type pointer to `U`
qualified `q` (§6.5.16.1p1): a static pointer to `U` that the conversion takes no `const`
from. -/
def Ty.goes (τ : Ty) (q : Quals) (U : CType) : Bool :=
  match τ with
  | .ptr q' U' => decide (U' = U) && (!q'.const || q.const)
  | _ => false

/-- Whether the subobject an lvalue designates is one of pointer type to `U` qualified `q`, or
a cell of that type (`cellTy`). -/
def Place.isPtr (r : Place) (q : Quals) (U : CType) : Bool :=
  decide (r.sub = .pointer q U ∨ r.sub = cellTy q U)

/-- What a call returns, `r` its type and the scope after it, as an
operand of an equality of pointers (§6.5.9p2): a pointer (`Ty.ptr`), null
or to an object of static storage duration, where every object of static
storage duration is assigned after the call (`Scope.globsOk`), so it is
live. -/
def retCmp (r : Ty × Scope) : Except String Scope :=
  match r.1 with
  | .ptr _ _ => if Scope.globsOk G r.2 then .ok r.2
    else .error "an object of static storage duration is unassigned where a call returns"
  | _ => .error "a call that does not return a pointer is compared with a pointer"

/-- What a call returns, `r` its type and the scope after it, as the
argument for a parameter of the type pointer to `U` qualified `q` that is
not declared with `__counted_by` (`nd`): a pointer to `U` (`Ty.ptr`) that
the conversion to the parameter's type takes no `const` from, where every
object of static storage duration is assigned after the call. -/
def ptrRet (r : Ty × Scope) (q : Quals) (U : CType) (nd : Option Bound) :
    Except String (Scope × Roots × Fills) :=
  match r.1 with
  | .ptr q' U' =>
    if nd = none ∧ isFn U = false ∧ U' = U ∧ (q'.const = false ∨ q.const = true) ∧ Scope.globsOk G r.2 = true then
      .ok (r.2, [], [])
    else .error "what a call returns is passed for a pointer to another type, or for elements \
      (__counted_by), or the conversion takes const away (C17 6.5.16.1p1), or an object of \
      static storage duration is unassigned where the call returns"
  | _ => .error "a call that does not return a pointer is passed for a pointer"

/-- Whether an object of static storage duration (§6.2.4p3) is named `x`
in the scope `Γ`: no object of the function hides it (§6.2.1p4). Its
lifetime is the whole execution, so a pointer to it never dangles. -/
def Scope.isStatic (Γ : Scope) (x : Ident) : Bool :=
  (List.find? (fun v => v.name == x) (Γ.take (Γ.length - G.length))).isNone

/-- Whether an object of pointer type of the function may hold the address
of the subobject an lvalue designates (`Place`, `chkLv`), as a pointer to
`U` qualified `q`, in the scope `Δ` after the lvalue (§6.5.16.1p1): the
subobject, or its first element where it is an array converted to a
pointer (`dc`, §6.3.2.1p3), has the type `U`; and the object it is part of
is one that a pointer of the function may point to whatever the function
does later. That is an object a pointer the function holds points to, or
an object of static storage duration (`Scope.isStatic`) that is assigned,
all of it (§6.3.2.1p2). It may be assigned by the program unless `q` is
`const` (§6.7.3p6). -/
def addrOk (Δ : Scope) (st : Bool) (q : Quals) (U : CType) (dc : Bool) (r : Place) : Bool :=
  match Δ.find r.root with
  | some w =>
    decide (w.obj = some r.ty) &&
    (if dc then
      (match r.sub with
        | .array te n => decide (te = U ∧ 0 < n)
        | _ => false)
     else decide (r.sub = U)) &&
    (q.const || !w.ro) &&
    (if isPtr w.ty then !st && !w.out else w.init && Scope.isStatic G Δ r.root)
  | none => false

/-! ### Pointers that move -/

/-- The value of a pointer that an expression without side effects has, as
far as the check of pointers that move knows it: its type, what it knows of where
the pointer points (`Fact`), whether it is known not to be null, the
object of pointer type it was read from (§6.5.6p8: an integer added to it
leads into the same array), and whether it is just what that object holds. -/
structure MV where
  q : Quals
  U : CType
  facts : List Fact
  nn : Bool
  src : Option Ident
  ex : Bool
  deriving Inhabited

/-- How many elements a fact says there are at least from the pointer on. -/
def Fact.ahead : Fact → Nat
  | .arr _ _ _ e | .base _ _ _ _ e | .upto _ _ e _ | .own e | .lin _ _ _ _ _ e => e

/-- How many elements a fact says there are at least before the pointer. -/
def Fact.behind : Fact → Nat
  | .arr _ _ b _ | .base _ _ _ b _ => b
  | _ => 0

/-- Whether a fact says that the pointer is not null. -/
def Fact.notNull (f : Fact) : Bool :=
  decide (0 < f.ahead + f.behind) || match f with
    | .upto _ _ _ z => z
    | _ => false

/-- What a fact says of the pointer `c` elements on, or before if `c` is
negative, where it says that there are as many (§6.5.6p8). -/
def Fact.step (dm : DataModel) (c : Int) (f : Fact) : Option Fact :=
  if 0 ≤ c then
    match f with
    | .arr r k b e => if c.toNat ≤ e then some (.arr r k (b + c.toNat) (e - c.toNat)) else none
    | .base x k n b e => if c.toNat ≤ e then some (.base x k n (b + c.toNat) (e - c.toNat)) else none
    | .upto x k e z => if c.toNat ≤ e then some (.upto x k (e - c.toNat) z) else none
    | .own e => if c.toNat ≤ e then some (.own (e - c.toNat)) else none
    | .lin n k i t d e =>
      if c.toNat ≤ e ∨ dm.isSigned t = true then some (.lin n k i t (d - c) (e - c.toNat)) else none
  else
    match f with
    | .arr r k b e => if c.natAbs ≤ b then some (.arr r k (b - c.natAbs) (e + c.natAbs)) else none
    | .base x k n b e => if c.natAbs ≤ b then some (.base x k n (b - c.natAbs) (e + c.natAbs)) else none
    | _ => none

/-- Whether the facts `fs` say that the pointer `c` elements on is in the array or
one past its last element. -/
def stepOk (c : Int) (fs : List Fact) : Bool :=
  fs.any fun f => if 0 ≤ c then decide (c.toNat ≤ f.ahead) else decide (c.natAbs ≤ f.behind)

/-- What a fact says of the pointer `v` elements on, for an unknown `v` from 0
to `u`. -/
def Fact.range (u : Nat) : Fact → Option Fact
  | .arr r k b e => if u ≤ e then some (.arr r k b (e - u)) else none
  | .base x k n b e => if u ≤ e then some (.base x k n b (e - u)) else none
  | .own e => if u ≤ e then some (.own (e - u)) else none
  | _ => none

/-- The number `n - i + d` an expression computes in the type `t`, of integer
objects `n` and `i` of that type. -/
def linOf : Expr → Option (Ident × Option Ident × IntKind × Int)
  | .load (.int t) (.var n) => some (n, none, t, 0)
  | .binop .sub t (.load (.int t1) (.var n)) (.load (.int t2) (.var i)) =>
    if t1 = t ∧ t2 = t then some (n, some i, t, 0) else none
  | .binop .add t a (.intConst t1 d) =>
    match linOf a with
    | some (n, i, t', d') => if t1 = t ∧ t' = t then some (n, i, t, d' + d) else none
    | none => none
  | .binop .sub t a (.intConst t1 d) =>
    match linOf a with
    | some (n, i, t', d') => if t1 = t ∧ t' = t then some (n, i, t, d' - d) else none
    | none => none
  | _ => none

/-- An integer expression without side effects on objects of integer type
that have been assigned (§6.3.2.1p2), and its type: its value is the same
wherever nothing is stored in between. -/
def stillInt (dm : DataModel) (Γ : Scope) : Expr → Option IntKind
  | .intConst k v => if dm.inRange k v then some k else none
  | .load (.int k) (.var x) =>
    match Γ.scalar x with
    | some w => if w.kind = k ∧ w.init = true then some k else none
    | none => none
  | .cast _ (.int k) e => (stillInt dm Γ e).map fun _ => k
  | .unop _ k e => if stillInt dm Γ e = some k then some k else none
  | .binop op k a b =>
    match stillInt dm Γ a, stillInt dm Γ b with
    | some ka, some kb => if ka = k ∧ (kb = k ∨ op.isShift = true) then some k else none
    | _, _ => none
  | _ => none

/-- Whether the name `x` denotes the object at position `k`, if there is one. -/
def Scope.isAt (Γ : Scope) : Option Ident → Option (Ident × Nat) → Bool
  | none, none => true
  | some x, some (y, k) => decide (x = y ∧ Γ.pos x = some k)
  | _, _ => false

/-- The facts after the check that `n - i + d`, computed in the type `t`, is at
least `c`. -/
def Fact.atLeast (Γ : Scope) (r : Ident × Option Ident × IntKind × Int) (c : Nat) (f : Fact) : Fact :=
  match f with
  | .lin n k i t d e =>
    if n = r.1 ∧ Γ.pos n = some k ∧ Γ.isAt r.2.1 i = true ∧ t = r.2.2.1 ∧ d = r.2.2.2 then
      .lin n k i t d (max e c)
    else f
  | f => f

/-- The object of pointer type and the constant that is not negative of the
expression `p + c`, or `p` with 0. -/
def varOff : Expr → Option (Ident × Nat)
  | .load (.pointer _ _) (.var p) => some (p, 0)
  | .ptrAdd _ (.load (.pointer _ _) (.var p)) (.intConst _ c) => if 0 ≤ c then some (p, c.toNat) else none
  -- `p` with the check that it is not null
  | .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne _ (.nullPtr _))) (.load (.pointer _ _) (.var p)) => some (p, 0)
  | _ => none

/-- The array a fact places the pointer in, if it names one. -/
def Fact.sameArray : Fact → Fact → Bool
  | .arr r k _ _, .arr r' k' _ _ => decide (r = r' ∧ k = k')
  | .base x k c _ _, .base x' k' c' _ _ => decide (x = x' ∧ k = k' ∧ c = c')
  | _, _ => false

/-- What is known of the pointer `p` once `p + c` was found to be less than a
pointer with the facts `gs` (§6.5.8p5), the value of the object `x` if there is one. -/
def Fact.below (Γ : Scope) (c : Nat) (x : Option Ident) (gs : List Fact) (f : Fact) : Fact :=
  match f with
  | .upto y k e z => if x = some y ∧ Γ.pos y = some k then .upto y k (max e (c + 1)) z else f
  | .arr r k b e =>
    match gs.find? f.sameArray with
    | some g => .arr r k b (max e (g.ahead + c + 1))
    | none => f
  | .base y k n b e =>
    match gs.find? f.sameArray with
    | some g => .base y k n b (max e (g.ahead + c + 1))
    | none => f
  | f => f

/-- What is known of a pointer that was found to be greater than one with the
facts `gs`. -/
def Fact.above (gs : List Fact) (f : Fact) : Fact :=
  match f with
  | .arr r k b e =>
    match gs.find? f.sameArray with
    | some g => .arr r k (max b (g.behind + 1)) e
    | none => f
  | .base y k n b e =>
    match gs.find? f.sameArray with
    | some g => .base y k n (max b (g.behind + 1)) e
    | none => f
  | f => f

/-- The object an lvalue designates that is a name or a member or an element with
a constant index of one, at an offset the check knows: evaluating it again gives
the same object. -/
def fixLv (dm : DataModel) (tenv : TypeEnv) (Γ : Scope) : Expr → Option Place
  | .var x =>
    match Γ.find x with
    | some v =>
      match v.agg with
      | some T => if isPtr T = false then some { root := x, ty := T, sub := T, off := some 0 } else none
      | none => none
    | none => none
  | .member lv ck tag f =>
    match fixLv dm tenv Γ lv, memberOffset? tenv ck tag f with
    | some r, some (mo, tm) =>
      if r.sub = .composite ck tag then some { r with sub := tm, off := r.off.map (· + mo) } else none
    | _, _ => none
  | .deref (.ptrAdd te (.decay lv) (.intConst k c)) =>
    match fixLv dm tenv Γ lv, sizeAlign dm tenv te with
    | some r, some (s, _) =>
      match r.sub with
      | .array U n =>
        if U = te ∧ 0 ≤ c ∧ c < n ∧ dm.inRange k c then
          some { r with sub := U, off := r.off.map (· + c.toNat * s) }
        else none
      | _ => none
    | _, _ => none
  | _ => none

/-- Whether two pointers `a` and `b`, the second the value of the expression `eb`,
are known to point into one array or one past its last element, so that `<` is
defined for them (§6.5.8p5). -/
def sameArr (Γ : Scope) (eb : Expr) (a b : MV) : Bool :=
  a.facts.any (fun f => b.facts.any fun g => f.sameArray g &&
    (match f with
      | .arr .. => true
      | _ => a.nn || b.nn)) ||
  (match varOff eb with
    | some (y, 0) => (a.nn || b.nn) && a.facts.any fun f => match f with
      | .upto x k .. => decide (x = y ∧ Γ.pos y = some k)
      | _ => false
    | _ => false)

/-- Whether another pointer to elements of the type `U`, not `const` unless `ro`, says that
there are at least `n` elements right before where the pointer `x` points (`Fact.upto`). -/
def Scope.back (Γ : Scope) (x : Option Ident) (U : CType) (ro : Bool) (n : Nat) : Bool :=
  match x.bind Γ.pos with
  | some k => Γ.any fun w => match w.agg, w.mv with
    | some (.pointer q U'), some fs => decide (w.init = true ∧ U' = U ∧ (ro = true ∨ q.const = false)) &&
        fs.any fun f => match f with
          | .upto _ k' e _ => decide (k' = k ∧ n ≤ e)
          | _ => false
    | _, _ => false
  | none => false

/-- The scope after the check that the pointer `a` is less than `b` (`sameArr`),
with the values they have in it. -/
def Scope.less (Γ : Scope) (ea eb : Expr) (a b : MV) : Scope :=
  let Γ1 := match varOff ea with
    | some (p, c) => Γ.setMv p fun fs => fs.map (Fact.below Γ c ((varOff eb).bind fun r => if r.2 = 0 then some r.1 else none) b.facts)
    | none => Γ
  match varOff eb with
  | some (p, 0) => Γ1.setMv p fun fs => fs.map (Fact.above a.facts)
  | _ => Γ1

/-! ### Which pointers move -/

/-- Whether the index `g` is checked to be one of an element that the parameter `x` points to,
which has a constant number of elements of the type `te` (`szOf`): in the scope `Γ`, in which the pointer
is read, and in the scope `Δ` after the index (§6.5.2.1p2). -/
def Scope.sized (dm : DataModel) (Γ Δ : Scope) (x : Ident) (te : CType) (g : Expr) : Bool :=
  match guardBound dm g, Γ.find x, Δ.find x with
  | some ub, some v0, some v =>
    match v.cnt.bind szOf with
    | some n => decide (v0.obj = some te ∧ isPtr v0.ty = true ∧ v0.out = false ∧ v0.mv = none ∧
        v.obj = some te ∧ isPtr v.ty = true ∧ v.out = false ∧ ub < (n : Int))
    | none => false
  | _, _, _ => false

mutual

/-- Whether `p` holds of `e` or of an expression in it. -/
def exprAny (p : Expr → Bool) (e : Expr) : Bool :=
  p e || match e with
    | .intConst .. | .nullPtr _ | .funcAddr _ | .var _ => false
    | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e
    | .cast _ _ e | .vload _ e => exprAny p e
    | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b
    | .logAnd a b | .logOr a b | .assign _ a b | .assignOp _ _ _ _ a b | .ptrAssignAdd _ _ a b
    | .vstore _ a b | .comma a b => exprAny p a || exprAny p b
    | .cond c a b => exprAny p c || exprAny p a || exprAny p b
    | .call _ f args => exprAny p f || exprsAny p args
termination_by structural e

/-- `exprAny` for one of a list. -/
def exprsAny (p : Expr → Bool) (es : List Expr) : Bool :=
  match es with
  | [] => false
  | e :: es => exprAny p e || exprsAny p es
termination_by structural es

end

/-- Whether `p` holds of an expression in the statement. -/
def stmtAny (p : Expr → Bool) : Stmt → Bool
  | .expr e | .return (some e) => exprAny p e
  | .seq a b => stmtAny p a || stmtAny p b
  | .ite c a b => exprAny p c || stmtAny p a || stmtAny p b
  | .while c a | .doWhile a c | .switch _ c a => exprAny p c || stmtAny p a
  | .for c st a => c.any (exprAny p) || st.any (exprAny p) || stmtAny p a
  | .block _ a | .labeled _ a => stmtAny p a
  | _ => false

mutual

/-- What `f` gives for `e` and for each expression in it. -/
def exprAll {α : Type} (f : Expr → List α) (e : Expr) : List α :=
  f e ++ match e with
    | .intConst .. | .nullPtr _ | .funcAddr _ | .var _ => []
    | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e
    | .cast _ _ e | .vload _ e => exprAll f e
    | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b
    | .logAnd a b | .logOr a b | .assign _ a b | .assignOp _ _ _ _ a b | .ptrAssignAdd _ _ a b
    | .vstore _ a b | .comma a b => exprAll f a ++ exprAll f b
    | .cond c a b => exprAll f c ++ exprAll f a ++ exprAll f b
    | .call _ f' args => exprAll f f' ++ exprsAll f args
termination_by structural e

/-- `exprAll` for a list. -/
def exprsAll {α : Type} (f : Expr → List α) (es : List Expr) : List α :=
  match es with
  | [] => []
  | e :: es => exprAll f e ++ exprsAll f es
termination_by structural es

end

/-- The object of pointer type that `e` is the value of, maybe converted or
checked. -/
def ptrVar : Expr → Option Ident
  | .load (.pointer _ _) (.var x) => some x
  | .cast _ (.pointer _ _) e | .comma _ e => ptrVar e
  | _ => none

/-- Whether `e` is a pointer an integer was added to, maybe converted. -/
def isPtrAdd : Expr → Bool
  | .ptrAdd .. => true
  | .cast _ (.pointer _ _) e | .comma _ e => isPtrAdd e
  | _ => false

/-- Whether the expression moves the pointer `x`, or relates it to one of `S`,
pointers that move, or as only a pointer that moves is: it compares it by `<` or
the like, subtracts it, or assigns it a sum. -/
def moves (S : List Ident) (x : Ident) : Expr → Bool
  | .ptrAssignAdd _ _ (.var y) _ => y == x
  | .ptrCmp op a b =>
    (ptrVar a == some x || ptrVar b == some x) &&
      ((op != .eq && op != .ne) || S.any fun y => ptrVar a == some y || ptrVar b == some y)
  | .ptrDiff _ a b => ptrVar a == some x || ptrVar b == some x
  | .assign (.pointer _ _) (.var y) e =>
    (y == x && (isPtrAdd e || S.any fun z => ptrVar e == some z)) ||
      (S.contains y && ptrVar e == some x)
  | _ => false

/-- Those of the objects of pointer type `xs` that move (`moves`) in the statement
`s`, where the pointers `S` move. -/
def moving (s : Stmt) (xs S : List Ident) : List Ident :=
  let rec go : Nat → List Ident → List Ident
    | 0, S => S
    | n + 1, S =>
      match xs.filter fun x => !S.contains x && stmtAny (moves S x) s with
      | [] => S
      | new => go n (new ++ S)
  (go xs.length S).filter xs.contains

/-- Whether the statement compares the integer object `x` with one of `ns`, if pointers
`own` that they count, or subtracts it from one, and takes the address of `x`
nowhere: then a check of a pointer that moves may use it (`Fact.lin`). -/
def counts (own : Bool) (ns : List Ident) (x : Ident) (s : Stmt) : Bool :=
  stmtAny (fun e => match e with
    | .cmp _ _ (.load _ (.var a)) (.load _ (.var b)) =>
      own && ((a == x && ns.contains b) || (b == x && ns.contains a))
    | .binop .sub _ (.load _ (.var a)) (.load _ (.var b)) => b == x && ns.contains a
    | _ => false) s &&
  !stmtAny (fun e => match e with
    | .addrOf (.var y) => y == x
    | _ => false) s

/-! ### The objects that hold static pointers

Which objects of pointer type are cells (`cellTy`) is decided from the form of the program: those
that are assigned only static pointers (`Scope.stored`) and whose value is stored in an object that
lives on, returned, or passed for a static parameter (`Sig.stat`). The check does not
rely on the decision: a cell that is assigned another pointer is an error. -/

/-- What a statement does with pointers. -/
inductive PtrUse where
  /-- The object `x` is assigned the value of `e`. -/
  | set (x : Ident) (e : Expr)
  /-- The object `x` is assigned inside an expression, or its address is taken, which only that of a cell may
  be. -/
  | inner (x : Ident)
  /-- The value of `e` is stored in an object with another lvalue, or returned. -/
  | keep (e : Expr)
  /-- The function `g` is called with the arguments `es`. -/
  | arg (g : Ident) (es : List Expr)
  /-- The function `g` is named: called, or its address is taken. -/
  | name (g : Ident)
  /-- The object `x` is moved or indexed. -/
  | bad (x : Ident)

/-- What the expression itself does with pointers, without those in it. -/
def PtrUse.of : Expr → List PtrUse
  | .assign (.pointer _ _) (.var x) e => [.set x e, .inner x]
  | .assign (.pointer _ _) _ e => [.keep e]
  | .call _ (.funcAddr g) es => [.arg g es]
  | .funcAddr g => [.name g]
  | .ptrAssignAdd _ _ (.var x) _ => [.bad x]
  | .addrOf (.var x) => [.inner x]
  | .ptrAdd _ a _ => (ptrVar a).toList.map .bad
  | .ptrDiff _ a b => ((ptrVar a).toList ++ (ptrVar b).toList).map .bad
  | .ptrCmp op a b =>
    if op == .eq || op == .ne then [] else ((ptrVar a).toList ++ (ptrVar b).toList).map .bad
  | _ => []

/-- What a statement does with pointers, and the objects its blocks declare. -/
def PtrUse.all : Stmt → List PtrUse × List (Ident × CType)
  | .expr (.assign (.pointer _ _) (.var x) e) => (.set x e :: exprAll PtrUse.of e, [])
  | .expr e => (exprAll PtrUse.of e, [])
  | .return (some e) => (.keep e :: exprAll PtrUse.of e, [])
  | .seq a b =>
    let r := PtrUse.all a
    let s := PtrUse.all b
    (r.1 ++ s.1, r.2 ++ s.2)
  | .ite c a b =>
    let r := PtrUse.all a
    let s := PtrUse.all b
    (exprAll PtrUse.of c ++ r.1 ++ s.1, r.2 ++ s.2)
  | .while c a | .doWhile a c | .switch _ c a =>
    let r := PtrUse.all a
    (exprAll PtrUse.of c ++ r.1, r.2)
  | .for c st a =>
    let r := PtrUse.all a
    (c.toList.flatMap (exprAll PtrUse.of) ++ st.toList.flatMap (exprAll PtrUse.of) ++ r.1, r.2)
  | .block ds a =>
    let r := PtrUse.all a
    (r.1, ds ++ r.2)
  | .labeled _ a => PtrUse.all a
  | _ => ([], [])

mutual

/-- Whether the form of the pointer `e` is that of a static one where the objects that hold only
such are those of `cell`, and those of static storage duration those of `glob`. -/
def statPtr (cell glob : Ident → Bool) : Expr → Bool
  | .nullPtr _ | .call .. | .funcAddr _ => true
  | .load (.pointer _ _) (.var x) => cell x
  | .load (.pointer _ _) _ => true
  | .assign (.pointer _ _) _ e | .cast _ (.pointer _ _) e | .comma _ e => statPtr cell glob e
  | .addrOf lv | .decay lv => statLv cell glob lv
  | .cond _ a b => statPtr cell glob a && statPtr cell glob b
  | _ => false
termination_by structural e => e

/-- The same for the object an lvalue designates. -/
def statLv (cell glob : Ident → Bool) : Expr → Bool
  | .var x => glob x
  | .member lv _ _ _ | .deref (.ptrAdd _ (.decay lv) _) => statLv cell glob lv
  | .deref e => statPtr cell glob e
  | _ => false
termination_by structural e => e

end

mutual

/-- The objects of pointer type whose value `e` may be, or that `e` is the address of a part of what they point
to. -/
def ptrVals : Expr → List Ident
  | .load (.pointer _ _) (.var x) => [x]
  | .cast _ (.pointer _ _) e | .comma _ e | .assign (.pointer _ _) _ e => ptrVals e
  | .cond _ a b => ptrVals a ++ ptrVals b
  | .addrOf lv | .decay lv => lvVals lv
  | _ => []
termination_by structural e => e

/-- The objects of pointer type that the lvalue starts from. -/
def lvVals : Expr → List Ident
  | .member lv _ _ _ | .deref (.ptrAdd _ (.decay lv) _) => lvVals lv
  | .deref e => ptrVals e
  | _ => []
termination_by structural e => e

end

/-- Those of the objects `xs` that `us` assigns static pointers only (`statPtr`), and neither
moves nor takes the address of. -/
def statOnly (us : List PtrUse) (cell glob : Ident → Bool) (xs : List Ident) : List Ident :=
  let rec go : Nat → List Ident → List Ident
    | 0, _ => []
    | n + 1, C =>
      let no := us.filterMap fun u => match u with
        | .set x e => if C.contains x && !statPtr (fun y => C.contains y || cell y) glob e then some x else none
        | .bad x => if C.contains x then some x else none
        | _ => none
      if no.isEmpty then C else go n (C.filter fun x => !no.contains x)
  go (xs.length + 1) xs

/-- The static parameters of the function `g` among its arguments `es` in a call, by `stat`. -/
def statArgs (stat : Ident → List Ident) (funs : List FunDef) (g : Ident) (es : List Expr) : List Expr :=
  match stat g with
  | [] => []
  | xs => match funs.find? fun fd => fd.name == g with
    | some fd => (fd.params.zip es).filterMap fun r => if xs.contains r.1.1 then some r.2 else none
    | none => []

/-- Those of the objects `xs` whose value `us` stores in an object that lives on, returns, or
passes for a static parameter, or assigns to one of those or to a cell. -/
def kept (stat : Ident → List Ident) (funs : List FunDef) (us : List PtrUse) (cell : Ident → Bool)
    (xs : List Ident) : List Ident :=
  let base := us.flatMap fun u => match u with
    | .keep e => ptrVals e
    | .inner x => [x]
    | .set x e => if cell x then ptrVals e else []
    | .arg g es => (statArgs stat funs g es).flatMap ptrVals
    | _ => []
  let rec go : Nat → List Ident → List Ident
    | 0, N => N
    | n + 1, N =>
      let new := us.flatMap fun u => match u with
        | .set x e => if N.contains x then (ptrVals e).filter fun y => xs.contains y && !N.contains y else []
        | _ => []
      match new.eraseDups with
      | [] => N
      | new => go n (new ++ N)
  go (xs.length + 1) (base.filter xs.contains).eraseDups

/-- The names of the objects of pointer type among the declared ones `ds`: with `fns` of those that point to
functions, else of the others. -/
def ptrNames (fns : Bool) (ds : List (Ident × CType)) : List Ident :=
  ds.filterMap fun d => match d.2 with
    | .pointer _ U => if isFn U = fns then some d.1 else none
    | _ => none

/-- Those of the objects `ds` a block with the body `s` declares in the scope `Γ` that are cells: also each that
points to functions, which cannot point to an object of a function. -/
def cellsIn (stat : Ident → List Ident) (funs : List FunDef) (G Γ : Scope) (s : Stmt)
    (ds : List (Ident × CType)) : List Ident :=
  match ptrNames false ds ++ ptrNames true ds with
  | [] => []
  | ps =>
    let r := PtrUse.all s
    let own := (ds ++ r.2).map (·.1)
    let xs := ps ++ ptrNames false r.2 ++ ptrNames true r.2
    let cell := fun x => !own.contains x && (Γ.isCell x || (Γ.find x).any (·.fn))
    let glob := fun x => !own.contains x &&
      (List.find? (fun v => v.name == x) (Γ.take (Γ.length - G.length))).isNone
    let C := statOnly r.1 cell glob xs
    let N := kept stat funs r.1 cell C
    -- the elaborator's object for an address is no pointer of the program
    ps.filter fun x => x != adrName && (N.contains x || (C.contains x && (ptrNames true ds).contains x))

/-- What the search for the static parameters knows of a function: what it does with pointers,
the objects it declares, its parameters of pointer type, those that point to functions, and the objects that may be
cells. -/
structure PtrFun where
  name : Ident
  params : List Ident
  uses : List PtrUse
  own : List Ident
  fns : List Ident
  xs : List Ident

/-- The static parameters of each function of a program (`Sig.stat`): those of pointer type that
the function assigns static pointers only and every call gives one, and whose value the function
keeps (`kept`). A function that is used other than by a direct call has none. -/
def statsOf (funs : List FunDef) (G : Scope) : List (Ident × List Ident) :=
  let fs : List PtrFun := funs.map fun fd =>
    let r := PtrUse.all fd.body
    let ps := (ptrNames false fd.params).filter fun x => (fd.counts.lookup x).isNone
    { name := fd.name, params := ps, uses := r.1, own := (fd.params ++ r.2).map (·.1), fns := ptrNames true fd.params,
      xs := ps ++ ptrNames false r.2 ++ ptrNames true r.2 }
  if fs.all fun f => f.params.isEmpty then [] else
  let taken (f : PtrFun) : Bool := fs.any fun h =>
    h.uses.countP (fun u => match u with | .name g => g == f.name | _ => false) !=
      h.uses.countP fun u => match u with | .arg g _ => g == f.name | _ => false
  let cell (f : PtrFun) := fun x => if f.own.contains x then f.fns.contains x else G.isCell x
  let glob (f : PtrFun) := fun x => !f.own.contains x
  let args := funs.map fun fd => (fd.name, fd.params.map (·.1))
  -- the parameters a call gives another pointer
  let rec cut : Nat → List PtrFun → List PtrFun
    | 0, _ => []
    | n + 1, fs =>
      let fs := fs.map fun f => { f with xs := statOnly f.uses (cell f) (glob f) f.xs }
      let no := fs.flatMap fun f => f.uses.flatMap fun u => match u with
        | .arg g es => (((args.lookup g).getD []).zip es).filterMap fun r =>
          if statPtr (fun y => f.xs.contains y || cell f y) (glob f) r.2 then none else some (g, r.1)
        | _ => []
      let fs' := fs.map fun f => { f with xs := f.xs.filter fun x => !(f.params.contains x && no.contains (f.name, x)) }
      if (fs'.map (·.xs.length)) == (fs.map (·.xs.length)) then fs' else cut n fs'
  let fs := cut ((fs.map (·.xs.length)).sum + 1)
    (fs.map fun f => if taken f then { f with xs := f.xs.filter fun x => !f.params.contains x } else f)
  let rec grow : Nat → List (Ident × List Ident) → List (Ident × List Ident)
    | 0, M => M
    | n + 1, M =>
      let stat := fun g => (M.lookup g).getD []
      let M' := fs.map fun f => (f.name, (kept stat funs f.uses (cell f) f.xs).filter f.params.contains)
      if M' == M then M else grow n M'
  grow ((fs.map (·.xs.length)).sum + 1) []

/-- The parameters of the function `g` in what `statsOf` or `outsOf` found. -/
def statIn (S : List (Ident × List Ident)) (g : Ident) : List Ident := (S.lookup g).getD []

/-- The integer objects that a fact of the scope speaks of as a number of elements. -/
def Scope.linNames (Γ : Scope) : List Ident :=
  Γ.flatMap fun v => v.facts.filterMap fun f => match f with
    | .lin n _ _ _ _ _ => some n
    | _ => none

/-- The entry `v` of a block or a parameter as a pointer that moves, if it is one of
`ms`, and as an integer object that a fact may speak of, if it is one of `ns` or a count
that is one of `cs`: a count that the function assigns. A pointer declared with
`__counted_by` has as many elements as its count says, of the type `kind` has for
it. A pointer that is one of `cl` is a cell (`cellTy`). -/
def Var.move (dm : DataModel) (tenv : TypeEnv) (ms ns cs cl : List Ident) (kind : Ident → Option IntKind) (v : Var) : Var :=
  match v.agg with
  | some (.pointer q U) =>
    if cl.contains v.name = true ∧ v.out = false ∧ v.fn = false ∧ v.cnt = none ∧
        (okType dm tenv depth (cellTy q U) = true ∧ smallTy dm tenv (cellTy q U) = true) then
      { v with agg := some (cellTy q U), ro := false }
    else if ms.contains v.name = true ∧ isFn U = false ∧ isPtr U = false ∧ v.out = false ∧ v.fn = false then
      { v with
        cnt := some movName
        mv := some (match v.cnt.bind szOf with
          | some n => [.own n]
          | none => match v.cnt.bind fun c => (kind c).map fun k => (c, k) with
            | some (c, k) => [.lin c 0 none k 0 0]
            | none => []) }
    else v
  | none =>
    if ns.contains v.name = true ∧ v.ro = false ∨ cs.contains v.name = true ∧ v.frozen = true then
      { v with fix := true, ro := false }
    else v
  | _ => v

/-- The entry `v` of a block as the elaborator's object for an address (`Var.adr`), if it is that by its name
(`adrName`) and its type, `void *`: the check knows nothing of what it holds. -/
def Var.hold (v : Var) : Var :=
  if v.name = adrName ∧ v.agg = some (.pointer {} .void) ∧ v.init = false ∧ v.mv = none ∧ v.tgt = none then
    { v with agg := none, adr := some .free }
  else v

/-- The entries `vs` of a block with the body `s` in the scope `Γ`, of which `cl` are cells. -/
def moveVars (dm : DataModel) (tenv : TypeEnv) (Γ : Scope) (s : Stmt) (cl : List Ident) (vs : List Var) : List Var :=
  let S := Γ.filterMap fun v => if v.mv.isSome then some v.name else none
  let ns := Γ.linNames ++ Γ.filterMap fun v => if v.frozen && v.val.isNone then some v.name else none
  let ints := vs.filterMap fun v =>
    if v.agg.isNone && !ns.isEmpty && counts (!Γ.linNames.isEmpty) ns v.name s then some v.name else none
  -- the elaborator's object for an address is no pointer of the program, so not one that moves
  let ms := moving s (vs.filterMap fun v => if isPtr v.ty && v.name != adrName then some v.name else none) S
  (vs.map (Var.move dm tenv ms ints [] cl fun _ => none)).map Var.hold

/-- The parameters `ps` of a function with the body `s`, with the pointers `cs` that
are declared with `__counted_by`, each with its count. A count that the function
assigns is no longer the number of elements of the pointers it counts, but it
says how many are left (`Fact.lin`); they are pointers that move then, and so is one that
the function reads through as `*p`, of which it asks that the count is not 0. One with a count
that the function assigns neither of stays the first of its elements, for pointers that
move over them (`Fact.base`). Those of `cl` are cells. -/
def moveParams (dm : DataModel) (tenv : TypeEnv) (cs : List (Ident × Ident)) (s : Stmt) (cl : List Ident) (ps : List Var) : List Var :=
  let set (c : Ident) : Bool := stmtAny (fun e => match e with
    | .assign _ (.var y) _ | .assignOp _ _ _ _ (.var y) _ => y == c
    | _ => false) s
  let star (x : Ident) : Bool := stmtAny (fun e => match e with
    | .deref e => ptrVar e == some x
    | _ => false) s
  let seed := cs.filterMap fun p => if (szOf p.2).isNone && (set p.2 || star p.1) then some p.1 else none
  let put (x : Ident) : Bool := stmtAny (fun e => match e with
    | .assign _ (.var y) _ | .ptrAssignAdd _ _ (.var y) _ => y == x
    | _ => false) s
  let ms := (moving s ((ps.filterMap fun v => if isPtr v.ty then some v.name else none).filter
    fun x => !seed.contains x && (put x || !cs.any fun p => p.1 == x)) seed) ++ seed
  let ints := ps.filterMap fun v =>
    if v.agg.isNone && !cs.isEmpty && !v.ro &&
      counts (cs.any fun p => ms.contains p.1) (cs.map (·.2)) v.name s then some v.name else none
  ps.map (Var.move dm tenv ms ints ((cs.map (·.2)).filter set) cl fun c =>
    (ps.find? fun w => w.name == c).map (·.kind))

/-- The facts of the parameters with the positions of the counts in the scope. -/
def Scope.placeLin (Γ : Scope) : Scope :=
  Γ.mapMv fun fs => fs.filterMap fun f => match f with
    | .lin n _ none t 0 0 =>
      match Γ.find n, Γ.pos n with
      | some w, some k => if w.hidden = true ∧ w.kind = t ∧ t ≠ .bool then some (.lin n k none t 0 0) else none
      | _, _ => none
    | .own e => some (.own e)
    | _ => none

/-- The fact `g` with 0 for a number of elements that is less than the one `f` has:
an iteration of a loop that moves a pointer changes it each time. -/
def Fact.widen (f g : Fact) : Fact :=
  match f, g with
  | .arr _ _ b e, .arr r k b' e' => .arr r k (if b' < b then 0 else b') (if e' < e then 0 else e')
  | .base _ _ _ b e, .base x k c b' e' => .base x k c (if b' < b then 0 else b') (if e' < e then 0 else e')
  | .upto _ _ e _, .upto x k e' z => .upto x k (if e' < e then 0 else e') z
  | .own e, .own e' => .own (if e' < e then 0 else e')
  | .lin _ _ _ _ _ e, .lin n k i t d e' => .lin n k i t d (if e' < e then 0 else e')
  | _, g => g

/-- `Fact.widen` for each fact of `gs`, with the one of `fs` that is about the same. -/
def Fact.widenAll (fs gs : List Fact) : List Fact :=
  gs.map fun g => match fs.find? fun f => (f.meet g).isSome with
    | some f => f.widen g
    | none => g

/-- The scope from which a loop is checked that is entered with `Γ`: what the check
knows of the pointers that move, as far as an iteration keeps it. `run` gives the scope
in which an iteration ends that starts in a scope. (That the result says no more than `Γ` is
looked at where it is used.) -/
def Scope.loopHead (run : Scope → Except String Flow) : Nat → Scope → Scope
  | 0, Γ => if Γ.any (·.mv.isSome) then Γ.mapMv fun _ => [] else Γ
  | b + 1, Γ =>
    if Γ.any (·.mv.isSome) then
      match run Γ with
      | .ok (some Δ) =>
        if Scope.le Γ Δ then Γ else
        match Scope.meet Γ Δ with
        | some M => Scope.loopHead run b (Γ.zipWith (fun v w => { v with mv := w.mv.map (Fact.widenAll v.facts) }) M)
        | none => Γ
      | _ => Γ
    else Γ

section

variable (dm : DataModel) (tenv : TypeEnv)

/-- The integer object an index is the value of, maybe converted to a signed type that
is not shorter (`Front.Moves.toDiff`), and its type. -/
def idxVar (dm : DataModel) : Expr → Option (IntKind × Ident)
  | .load (.int k) (.var i) => some (k, i)
  | .cast _ (.int k2) (.load (.int k) (.var i)) =>
    if dm.isSigned k2 = true ∧ dm.width k ≤ dm.width k2 then some (k, i) else none
  | _ => none

/-- The parameter declared with `__counted_by(c)` that `V` is the value of, and its
position. -/
def MV.counted (Γ : Scope) (V : MV) (c : Ident) : Option (Ident × Nat) :=
  match V.src with
  | some x =>
    match Γ.find x, Γ.pos x with
    | some w, some k =>
      if V.ex = true ∧ w.mv = none ∧ w.cnt = some c ∧ w.init = true then some (x, k) else none
    | _, _ => none
  | none => none

/-- What is known of a pointer that has `c + d` elements left, for an integer object
`c` of the type `kc`, moved on by an index that is checked (`cguard`) and is the
value of an integer object of that type that no pointer points to. -/
def linIdx (dm : DataModel) (Γ : Scope) (c : Ident) (kc : IntKind) (d : Int) : Expr → List Fact
  | .binop .sub _ (.binop .add _ (.binop .shl _ g (.intConst _ _)) _) _ =>
    match idxVar dm g, Γ.pos c with
    | some (k, i), some p =>
      match Γ.scalar i, Γ.pos i, Γ.scalar c with
      | some v, some q, some w =>
        if k = kc ∧ kc ≠ .bool ∧ v.hidden = true ∧ v.kind = k ∧ v.init = true ∧ w.hidden = true ∧
            w.kind = kc ∧ w.init = true then [.lin c p (some (i, q)) kc d 0]
        else []
      | _, _, _ => []
    | _, _ => []
  | _ => []

/-- The number `d` of a fact that there are `c + d` elements, not fewer than `c`, for
the integer object `c` of the type `kc`. -/
def Fact.linOff (dm : DataModel) (Γ : Scope) (c : Ident) (kc : IntKind) : Fact → Option Int
  | .lin n k none t d _ =>
    if n = c ∧ Γ.pos n = some k ∧ t = kc ∧ 0 ≤ d ∧ (d = 0 ∨ dm.isSigned t = true) then some d
    else none
  | _ => none

/-- The value of an expression of pointer type without side effects, if the
check of pointers that move knows it: a pointer that moves or a parameter declared
with `__counted_by`; an array converted to a pointer (§6.3.2.1p3); `&*e`
(§6.5.3.2p3); such a value moved on by a constant or by an index that is checked
(`guardBound`, `cguard`), so that it stays in the array or one past its last element
(§6.5.6p8); or one after a check of the elaborator, `1 / (c), e`, which ends the program where
`c` is zero (§6.5.5p5), and in `e` the check knows that `c` holds. -/
def mvStill (Γ : Scope) : Expr → Option MV
  | .load (.pointer q U) (.var x) =>
    match Γ.find x, Γ.pos x with
    | some w, some k =>
      if w.agg = some (.pointer q U) ∧ w.init = true ∧ w.out = false ∧ w.fn = false then
        match w.mv, w.cnt with
        | some fs, _ => some ⟨q, U, fs, fs.any Fact.notNull, some x, true⟩
        | none, some c =>
          match szOf c with
          | some n => if okType dm tenv depth U = true then
              some ⟨q, U, [.base x k c 0 n], decide (0 < n), some x, true⟩ else none
          | none =>
          match Γ.find c, Γ.pos c with
          | some wc, some kc =>
            if Γ.boundOk (.cnt c wc.kind) = true ∧ wc.kind ≠ .bool ∧ okType dm tenv depth U = true then
              some ⟨q, U, [.base x k c 0 0, .lin c kc none wc.kind 0 0], false, some x, true⟩
            else none
          | _, _ => none
        | none, none => none
      else none
    | _, _ => none
  | .decay lv =>
    match fixLv dm tenv Γ lv with
    | some r =>
      match r.sub, Γ.find r.root, Γ.pos r.root with
      | .array U n, some w, some k =>
        if r.off.isSome = true then some ⟨{ const := w.ro }, U, [.arr r k 0 n], true, none, false⟩ else none
      | _, _, _ => none
    | none => none
  | .addrOf (.deref e) => mvStill Γ e
  | .cast _ (.pointer q U) e =>
    match mvStill Γ e with
    | some V => if U = V.U ∧ (q.const = true ∨ V.q.const = false) then some { V with q } else none
    | none => none
  | .ptrAdd te e g =>
    match mvStill Γ e with
    | some V =>
      if te = V.U then
        match g with
        | .intConst k c =>
          if dm.inRange k c ∧ stepOk c V.facts = true ∧ (c ≠ 0 ∨ V.nn = true) then
            some { V with facts := V.facts.filterMap (Fact.step dm c), nn := true, ex := false }
          else if dm.inRange k c ∧ c < 0 ∧ V.ex = true ∧ Γ.back V.src V.U V.q.const c.natAbs = true then
            some { V with facts := [.own c.natAbs], nn := true, ex := false }
          else none
        | g =>
          if (stillInt dm Γ g).isSome = true ∧ V.nn = true then
            match guardBound dm g, cguard dm g with
            | some ub, _ =>
              if 0 ≤ ub ∧ V.facts.any (fun f => (f.range ub.toNat).isSome) = true then
                some { V with facts := V.facts.filterMap (Fact.range ub.toNat), ex := false }
              else none
            | none, some (c, kc, st) =>
              -- `x + i` for a parameter `x` declared with `__counted_by(c)`
              match V.counted Γ c with
              | some (x, k) =>
                if Γ.boundOk (.cnt c kc) = true then
                  some { V with
                    facts := .base x k c 0 (if st = true then 1 else 0) :: linIdx dm Γ c kc 0 g
                    ex := false }
                else none
              | none =>
                match V.facts.findSome? (Fact.linOff dm Γ c kc) with
                | some d => some { V with
                    facts := .own (if st = true then 1 else 0) :: linIdx dm Γ c kc d g
                    ex := false }
                | none => none
            | none, none => none
          else none
      else none
    | none => none
  | .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne a (.nullPtr _))) e =>
    match mvStill Γ a, mvStill Γ e with
    | some A, some V =>
      if A.src.isSome = true ∧ A.src = V.src ∧ A.ex = true ∧ V.ex = true then some { V with nn := true }
      else none
    | _, _ => none
  | .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .lt a b)) e =>
    match mvStill Γ a, mvStill Γ b with
    | some A, some B => if sameArr Γ b A B = true then mvStill (Γ.less a b A B) e else none
    | _, _ => none
  | .comma (.binop .div .int (.intConst .int 1) (.cmp .ge t a (.intConst t' c))) e =>
    match linOf a, stillInt dm Γ a with
    | some r, some t1 =>
      if t1 = t ∧ t' = t ∧ 0 ≤ c ∧ dm.inRange t c then
        mvStill (Γ.mapMv fun fs => fs.map (Fact.atLeast Γ r c.toNat)) e
      else none
    | _, _ => none
  | _ => none

/-- The scope in which `e` is checked in `1 / (c), e`, a check of the elaborator:
what is known where `c` is not zero (`mvStill`). -/
def Scope.assume (Γ : Scope) : Expr → Option Scope
  | .ptrCmp .lt a b =>
    match mvStill dm tenv Γ a, mvStill dm tenv Γ b with
    | some A, some B => if sameArr Γ b A B = true then some (Γ.less a b A B) else none
    | _, _ => none
  | .cmp .ge t a (.intConst t' c) =>
    match linOf a, stillInt dm Γ a with
    | some r, some t1 =>
      if t1 = t ∧ t' = t ∧ 0 ≤ c ∧ dm.inRange t c then
        some (Γ.mapMv fun fs => fs.map (Fact.atLeast Γ r c.toNat))
      else none
    | _, _ => none
  | _ => none

/-- Whether there are elements at the places that a pointer with the facts `fs` passes when
it moves by `c` elements, and it is not known by an array. -/
def passes (c : Int) (fs : List Fact) : Bool :=
  decide (c ≤ 0) || fs.any fun f => match f with
    | .arr .. | .base .. => false
    | f => decide (c.toNat ≤ f.ahead)

/-- The facts of the entry `v` once the pointer to elements of the type `te`, `const` if
`ro`, at position `k`, with the facts `fs`, is moved by `g`: a pointer to such elements
that lies before it still does, if `g` is constant and there are elements at the places it
passes (`Fact.shift`). -/
def Var.slid (k : Nat) (te : CType) (ro : Bool) (fs : List Fact) (g : Expr) (v : Var) (hs : List Fact) : List Fact :=
  match g, v.agg with
  | .intConst _ c, some (.pointer q U) =>
    if U = te ∧ (q.const = true ∨ ro = false) ∧ passes c fs = true then hs.filterMap (Fact.shift k c)
    else hs.filter fun f => !f.uses k
  | _, _ => hs.filter fun f => !f.uses k

/-- The scope once that pointer is moved (`Var.slid`). -/
def Scope.slide (Γ : Scope) (k : Nat) (te : CType) (ro : Bool) (fs : List Fact) (g : Expr) : Scope :=
  Γ.mapV (Var.slid k te ro fs g)

/-- The value of an expression of pointer type that may move a pointer that moves
(§6.5.2.4p2, §6.5.3.1p2, §6.5.16.2p3), and the scope after it: `p++`, `p--`, `++p`,
`--p` and `p += i`, also after a check (`Scope.assume`); the pointer stays in the array
or one past its last element (§6.5.6p8). -/
def mvMove (Γ : Scope) : Expr → Option (MV × Scope)
  | .comma (.binop .div .int (.intConst .int 1) c) e =>
    match Γ.assume dm tenv c with
    | some Δ => mvMove Δ e
    | none => (mvStill dm tenv Γ (.comma (.binop .div .int (.intConst .int 1) c) e)).map (·, Γ)
  | .ptrAssignAdd te post (.var p) g =>
    match Γ.find p, Γ.pos p with
    | some w, some k =>
      match w.agg, w.mv, mvStill dm tenv Γ (.ptrAdd te (.load w.ty (.var p)) g) with
      | some (.pointer q U), some fs, some V =>
        if te = U ∧ w.init = true ∧ V.q = q ∧ V.U = U ∧ V.src = some p then
          let gs := V.facts.filter (Fact.keep k)
          some (if post = true then ⟨q, U, fs.filter (Fact.keep k), true, some p, false⟩
              else ⟨q, U, gs, true, some p, true⟩,
            ((Γ.slide k te q.const fs g).setMv p fun _ => gs).assign p)
        else none
      | _, _, _ => none
    | _, _ => none
  | e => (mvStill dm tenv Γ e).map (·, Γ)

/-- The element that a pointer with the value `V` points to, as an lvalue of the scope: of
the array a fact names, at its offset if it is known; or of what the object the pointer was
read from points to (§6.5.3.2p4). The names denote the objects that the facts are about. -/
def MV.elem (V : MV) (Γ : Scope) : Option Place :=
  match V.facts.find? fun f => decide (0 < f.ahead) with
  | some (.arr r k b e) =>
    match Γ.find r.root, r.sub, r.off, sizeAlign dm tenv V.U with
    | some w, .array _ n, some o, some (s, _) =>
      if Γ.pos r.root = some k ∧ w.obj = some r.ty ∧ isPtr w.ty = false then
        some { r with sub := V.U, off := if b + e = n then some (o + b * s) else none }
      else none
    | _, _, _, _ => none
  | some (.base x k c _ _) =>
    match Γ.find x with
    | some w =>
      if Γ.pos x = some k ∧ w.cnt = some c ∧ w.mv = none ∧ isPtr w.ty = true ∧ w.obj = some V.U ∧
          w.out = false then
        some { root := x, ty := V.U, sub := V.U, off := some 0 }
      else none
    | none => none
  | some _ =>
    match V.src with
    | some p =>
      match Γ.find p with
      | some w =>
        if w.mv.isSome = true ∧ w.ro = V.q.const ∧ w.obj = some V.U then
          some { root := p, ty := V.U, sub := V.U, off := some 0 }
        else none
      | none => none
    | none => none
  | none => none

/-- Why the check does not take `*e`. -/
def lvMsg (e : Expr) : String :=
  match e with
  | .load _ (.var x) | .comma _ (.load _ (.var x)) =>
    s!"{x} is not checked not to be a null pointer, or the check does not know where it points"
  | .call .. | .cast _ _ (.call ..) =>
    "the pointer that a call returns is dereferenced, and is not checked against the null pointer: \
      assign it to an object first (C17 6.5.3.2p4)"
  | _ => "an lvalue that is not in the profile (pointers)"

/-- Check `*e` for a pointer that moves (§6.5.3.2p4): the element it points to. -/
def mvLv (Γ : Scope) : Expr → Except String (Place × Scope)
  | .deref e =>
    match mvMove dm tenv Γ e with
    | some (V, Δ) =>
      match V.elem dm tenv Δ with
      | some r => .ok (r, Δ)
      | none => .error "a pointer that moves is read through or stored through where it may point \
          one past the last element (C17 6.5.6p8)"
    | none => .error (lvMsg e)
  | _ => .error "an lvalue that is not in the profile (pointers)"

/-- Whether a comparison of pointers (§6.5.8p5, §6.5.9p6) is one of pointers
that move, or of one and a null pointer, that is defined: both are null or point
into a live object or one past it; for `<` and the like, one object. -/
def mvCmp (Γ : Scope) (op : DataModel.CmpOp) (a b : Expr) : Bool :=
  match op, mvStill dm tenv Γ a, mvStill dm tenv Γ b, a, b with
  | .eq, some _, some _, _, _ | .ne, some _, some _, _, _ => true
  | .eq, some _, none, _, .nullPtr _ | .ne, some _, none, _, .nullPtr _ => true
  | .eq, none, some _, .nullPtr _, _ | .ne, none, some _, .nullPtr _, _ => true
  | .eq, _, _, _, _ | .ne, _, _, _, _ => false
  | _, some A, some B, _, _ => sameArr Γ b A B || sameArr Γ a B A
  | _, _, _, _, _ => false

/-- Whether `a - b` is the difference of two pointers into one array with elements of type
`te` (`sameArr`, §6.5.6p9). An object of the profile is at most as large as a value of
`ptrdiff_t` can say (`small`), so the distance is one. -/
def mvDiff (Γ : Scope) (te : CType) (a b : Expr) : Bool :=
  match mvStill dm tenv Γ a, mvStill dm tenv Γ b with
  | some A, some B => decide (A.U = te ∧ B.U = te) && (sameArr Γ b A B || sameArr Γ a B A) &&
      (match sizeAlign dm tenv te with
        | some (s, _) => small dm s
        | none => false)
  | _, _ => false

/-- Whether a fact says that there are `n` elements from the pointer on, which may be
assigned unless `c`; the names it speaks of denote the objects it is about. -/
def Fact.fits (Γ : Scope) (c : Bool) (n : Int) : Fact → Bool
  | .arr r k _ e => decide (Γ.pos r.root = some k ∧ n ≤ e)
  | .base x k cn _ e => decide (n ≤ e) && (c || match Γ.find x with
      | some w => decide (Γ.pos x = some k ∧ w.cnt = some cn ∧ w.mv = none ∧ w.init = true ∧ w.ro = false)
      | none => false)
  | f => decide (n ≤ f.ahead)

/-- Whether a fact of a pointer that moves says that it has as many elements left as the
bound `nd` of the argument for a count allows (`__counted_by`), or, if there is no
count, one. The counts the bound names are those of the scope `Γ`, in which nothing
assigns them (`Scope.still`). -/
def mvEnough (Γ : Scope) (c : Bool) (nd : Option Bound) (f : Fact) : Bool :=
  match nd with
  | none => f.fits Γ c 1
  | some (.lit n) => decide (n ≤ 0) || f.fits Γ c n
  | some (.cnt x k) => Γ.boundOk (.cnt x k) && match f with
    | .lin n p none t d _ => decide (n = x ∧ Γ.pos x = some p ∧ t = k ∧ 0 ≤ d ∧ (d = 0 ∨ dm.isSigned t = true))
    | _ => false
  | some (.sub x k d') => Γ.boundOk (.sub x k d') && match f with
    | .lin n p none t d _ => decide (n = x ∧ Γ.pos x = some p ∧ t = k ∧ -d' ≤ d ∧ dm.isSigned t = true)
    | _ => false
  | some (.diff x i k m) => Γ.boundOk (.diff x i k m) && match f with
    | .lin n p (some (i', p')) t d _ => decide (n = x ∧ i' = i ∧ Γ.pos x = some p ∧ Γ.pos i = some p' ∧ t = k ∧
        0 ≤ d ∧ (d = 0 ∨ dm.isSigned t = true) ∧ m = if dm.isSigned k = true then none else some (2 ^ dm.width k))
    | _ => false
  | some .any => false

/-- A pointer that moves as an argument for a parameter of the type pointer to `U`
qualified `q` (§6.5.2.2p4), whose count has the bound `nd` if it is declared with
`__counted_by`: the objects it points into that the caller names (`Roots`). -/
def mvArg (Γ : Scope) (q : Quals) (U : CType) (nd : Option Bound) (e : Expr) : Option Roots :=
  match mvStill dm tenv Γ e with
  | some V =>
    if V.U = U ∧ okType dm tenv depth U = true ∧ (q.const = true ∨ V.q.const = false) ∧
        V.facts.any (mvEnough dm Γ q.const nd) = true then
      some (V.facts.filterMap fun f => match f with
        | .arr r _ _ _ => some (r.root, q.const)
        | _ => none)
    else none
  | none => none

/-- For `p + g`, where the pointer that moves `p` is known by the elements from it on
only: `p`, and a number that `g` is at least, up to which and further there are elements
from `p` on. For `p` itself, 0. -/
def mvFarAdd (Γ : Scope) : Expr → Option (Ident × Nat × Bool)
  | .load (.pointer q U) (.var p) =>
    match Γ.find p, mvStill dm tenv Γ (.load (.pointer q U) (.var p)) with
    | some w, some V =>
      if V.src = some p ∧ w.mv.isSome = true ∧ V.facts.all (fun f => match f with
          | .arr .. | .base .. => false
          | _ => true) = true then some (p, 0, V.nn) else none
    | _, _ => none
  | .ptrAdd te e g =>
    match mvStill dm tenv Γ e with
    | some V =>
      match V.src with
      | some p =>
        match Γ.find p with
        | some w =>
          if te = V.U ∧ (stillInt dm Γ g).isSome = true ∧ V.ex = true ∧ V.nn = true ∧ w.mv.isSome = true ∧ w.agg = some (.pointer V.q V.U) ∧
              V.facts.all (fun f => match f with
                | .arr .. | .base .. => false
                | _ => true) = true then
            match g with
            | .intConst _ c =>
              if 0 ≤ c ∧ V.facts.any (fun f => decide (c.toNat ≤ f.ahead)) = true then some (p, c.toNat, true) else none
            | g =>
              match guardBound dm g with
              | some ub => if V.facts.any (fun f => decide (ub ≤ f.ahead)) = true then some (p, 0, true) else none
              | none =>
                match cguard dm g with
                | some (c, kc, _) =>
                  if (V.facts.findSome? (Fact.linOff dm Γ c kc)).isSome = true then some (p, 0, true) else none
                | none => none
          else none
        | none => none
      | none => none
    | none => none
  | _ => none

/-- Where a pointer is in the array `r` at position `k`, if the fact says it exactly: there
is no more room in the array than for the elements the fact tells of. -/
def Fact.exact : Fact → Option (Place × Nat × Nat)
  | .arr r k b e => match r.sub with
    | .array _ n => if b + e = n then some (r, k, b) else none
    | _ => none
  | _ => none

/-- The value of the comparison of two pointers that the check knows to be at certain
elements of one array, or one past its last (§6.5.8p5, §6.5.9p6). -/
def mvKnow (Γ : Scope) (op : DataModel.CmpOp) (a b : Expr) : Option Bool :=
  match mvStill dm tenv Γ a, mvStill dm tenv Γ b with
  | some A, some B => A.facts.findSome? fun f => B.facts.findSome? fun g =>
      match f.exact, g.exact with
      | some (r, k, i), some (r', k', i') => if r = r' ∧ k = k' then some (DataModel.cmpBool op i i') else none
      | _, _ => none
  | _, _ => none

/-- `mvFarAdd`, also for a sum converted to another type of pointer to such elements. -/
def mvFar (Γ : Scope) : Expr → Option (Ident × Nat × Bool)
  | .cast _ (.pointer _ U) e =>
    match mvStill dm tenv Γ e with
    | some V => if V.U = U then mvFarAdd dm tenv Γ e else none
    | none => none
  | e => mvFarAdd dm tenv Γ e

/-- Whether an object with the value `V` lives as long as the one at position `k`, or
longer (§6.2.4p2). -/
def MV.lives (V : MV) (Γ : Scope) (k : Nat) : Bool :=
  (match V.src.bind Γ.pos with
    | some k' => decide (k' ≤ k)
    | none => false) ||
  V.facts.any fun f => match f with
    | .arr _ k' _ _ => decide (k' < k)
    | f => decide (0 < f.ahead)

/-- The assignment, by a statement, of the value of `rhs` to the object `x`
of the type pointer to `U` qualified `q` that is a pointer that moves (§6.5.16.1p1): it
points to an object that lives as long as `x`, or it is null. If
`rhs` is `p + i` for a pointer `p` that moves and is known by the elements from it on
only, `x` tells from now on where they end (`Fact.upto`, `mvFar`). -/
def mvSet (Γ : Scope) (x : Ident) (q : Quals) (U : CType) (rhs : Expr) : Option Scope :=
  match mvMove dm tenv Γ rhs with
  | none => none
  | some (V, Δ) =>
  match Δ.find x, Δ.pos x with
  | some w, some k =>
    if w.agg = some (.pointer q U) ∧ w.mv.isSome = true ∧ V.U = U ∧
        (q.const = true ∨ V.q.const = false) ∧ V.lives Δ k = true ∧ Γ.pos x = some k then
      let gs := V.facts.filter (Fact.keep k)
      let Δ1 := ((Δ.unrel k).setMv x fun _ => gs).assign x
      match mvFar dm tenv Γ rhs with
      | some (p, c, z) => if p ≠ x ∧ Δ.pos p = Γ.pos p then some (Δ1.setMv p fun fs => .upto x k c z :: fs) else some Δ1
      | none => some Δ1
    else none
  | _, _ => none

end

mutual

/-- Whether `e` has no side effect and calls no function: evaluating it leaves the
memory as it is (§5.1.2.3p2). A conversion of a pointer to an integer is left out: it
exposes the object (§6.3.2.3p6). -/
def still : Expr → Bool
  | .intConst .. | .nullPtr _ | .funcAddr _ | .var _ => true
  | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e => still e
  | .cast (.pointer _ _) (.int _) _ => false
  | .cast _ (.int _) e => still e && intForm e
  | .cast _ _ e => still e
  | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b
  | .logAnd a b | .logOr a b | .comma a b => still a && still b
  | .cond c a b => still c && still a && still b
  | _ => false

/-- Whether the value of `e`, if it has one, is no pointer, as its form says. -/
def intForm : Expr → Bool
  | .intConst .. | .load (.int _) _ | .unop .. | .lnot _ | .binop .. | .cmp .. | .ptrCmp ..
  | .ptrDiff .. | .cast _ (.int _) _ | .logAnd .. | .logOr .. => true
  | _ => false

end

/-- Whether the integer object `v` of the scope can be a count while an expression without
side effects is evaluated: it holds a value, and it is the only object of its name, and
no pointer is counted by that name. -/
def Var.stills (Γ : Scope) (v : Var) : Bool :=
  v.hidden && !v.ro && v.init && v.val.isNone && v.adr.isNone && v.name != movName && (szOf v.name).isNone &&
    (Γ.filter fun w => w.name == v.name).length == 1 &&
    Γ.all fun w => w.cnt != some v.name && w.facts.all fun f => match f with
      | .base _ _ c _ _ => c != v.name
      | _ => true

/-- The scope in which arguments without side effects are checked (`still`): no
integer object that a pointer that moves is related to is assigned while they are
evaluated. -/
def Scope.still (Γ : Scope) : Scope := Γ.map fun v => if v.stills Γ = true then { v with ro := true } else v

/-- What an assignment to an integer object makes of its value: one the check does
not know, a constant, or the value it had and a constant (§6.5.16.2p3). -/
inductive Write where
  | any
  | const (c : Int)
  | add (d : Int)

/-- What a fact says after the integer object `x` of the type `k` at position `p`
has been assigned: nothing if it speaks of its value, unless that changed by a
constant; and if `x` is now a constant, `n - x` is known. -/
def Fact.write (x : Ident) (k : IntKind) (p : Nat) (u : Write) (f : Fact) : List Fact :=
  match f, f.uses p with
  | .lin n kn i t d e, true =>
    match u with
    | .add δ =>
      if t = k then
        if kn = p then (if i.any (fun i => i.2 == p) = true then [] else [.lin n kn i t (d - δ) e])
        else [.lin n kn i t (d + δ) e]
      else []
    | _ => []
  | .lin n kn none t d e, false =>
    match u with
    | .const c => if t = k then [f, .lin n kn (some (x, p)) t (d + c) e] else [f]
    | _ => [f]
  | f, false => [f]
  | _, true => []

/-- The scope after an assignment to the integer object `x`. Only the facts of
pointers that move know of its value, and only if no pointer points to it
(`Var.hidden`). -/
def Scope.wrote (Γ : Scope) (x : Ident) (u : Write) : Scope :=
  match Γ.scalar x, Γ.pos x with
  | some v, some p => if v.hidden = true then Γ.mapMv fun fs => fs.flatMap (Fact.write x v.kind p u) else Γ
  | _, _ => Γ

/-- What `e` gives an integer object of the type `k` that it is assigned to
(§6.5.16.1p2). -/
def writeOf (dm : DataModel) (k : IntKind) (e : Expr) : Write :=
  match Scope.eval dm [] e with
  | some (_, c) => .const (dm.convert k c)
  | none => .any

/-- What `x op= e`, computed in the type `ck`, makes of the value of `x` of the type
`lk`. -/
def stepOf (dm : DataModel) (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (e : Expr) : Write :=
  match op, Scope.eval dm [] e with
  | .add, some (k, d) => if lk = ck ∧ k = ck then .add d else .any
  | .sub, some (k, d) => if lk = ck ∧ k = ck then .add (-d) else .any
  | _, _ => .any

/-- The value of the integer object `x` with the type `k` (§6.3.2.1p2):
it has been assigned on every path. -/
def loadVar (Γ : Scope) (k : IntKind) (x : Ident) : Except String (Ty × Scope) :=
  match Γ.scalar x with
  | some v =>
    if v.kind = k ∧ v.init = true then .ok (.int k, Γ)
    else if v.kind = k then .error s!"{x} may be read before it is assigned (C17 6.3.2.1p2)"
    else .error s!"{x} is read with another type"
  | none => .error s!"{x} is not an integer object"

/-- An assignment to the integer object `x` of the type `k` (§6.5.16.1),
whose right operand checks as `r`. -/
def assignVar (Γ : Scope) (k : IntKind) (x : Ident) (u : Write) (r : Except String (Ty × Scope)) :
    Except String (Ty × Scope) :=
  match Γ.scalar x with
  | some _ => do
    let r ← r
    -- the object as the scope after the right operand has it
    match r.2.scalar x with
    | some v =>
      if v.kind = k ∧ v.ro = false then
        if r.1.isInt then .ok (.int k, (r.2.assign x).wrote x u) else .error "assignment of a void expression"
      else if v.kind = k then .error s!"{x} {v.roWhy} and is assigned (C17 6.5.16p2)"
      else .error s!"{x} is assigned with another type"
    | none => .error s!"{x} is not an integer object"
  | none => .error s!"{x} is not an integer object"

/-- A compound assignment to the integer object `x` of the type `lk`
(§6.5.16.2), whose right operand checks as `r`. The object is read after
the right operand (§6.5.16.2p3), so it must hold a value then too. -/
def assignOpVar (Γ : Scope) (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (x : Ident)
    (u : Write) (r : Except String (Ty × Scope)) : Except String (Ty × Scope) :=
  match Γ.scalar x with
  | some v =>
    if v.kind = lk ∧ v.init = true then do
      let r ← r
      match r.2.scalar x with
      | some w =>
        if w.kind = lk ∧ w.init = true ∧ w.ro = false ∧
            (r.1 = .int ck ∨ (op.isShift = true ∧ r.1.isInt = true)) then
          .ok (.int lk, (r.2.assign x).wrote x u)
        else .error s!"{x} {w.roWhy} and is assigned (C17 6.5.16p2), or an operand has the wrong type"
      | none => .error s!"{x} is not an integer object"
    else .error s!"{x} may be read before it is assigned (C17 6.3.2.1p2)"
  | none => .error s!"{x} is not an integer object"

/-- The integer object `lv` designates by its name or through a pointer that
holds its address (`Scope.alias`), as a place. -/
def Scope.varAdr (Γ : Scope) (lv : Expr) : Option Place :=
  match (match lv with
    | .var x => some x
    | lv => Γ.alias lv) with
  | some y =>
    match Γ.scalar y with
    | some v =>
      if v.hidden = false then some { root := y, ty := .int v.kind, sub := .int v.kind, off := some 0 }
      else none
    | none => none
  | none => none

/-- The aggregate the name `x` denotes, as an lvalue (§6.5.1p2). -/
def varPlace (Γ : Scope) (x : Ident) : Except String (Place × Scope) :=
  match Γ.find x with
  | some v =>
    match v.agg with
    | some T =>
      if isPtr T = false then .ok ({ root := x, ty := T, sub := T, off := some 0 }, Γ)
      else .error s!"the pointer {x} may point to an object of a function, as it is \
        assigned the address of one, or a call gives it one, or its address is taken; such a pointer is not \
        stored, returned, assigned inside an expression or passed to a function that keeps it (C17 6.2.4p2)"
    | none => .error s!"{x} is not an array or a structure"
  | none => .error s!"{x} is not an object"

/-- Whether the object of pointer type `p`, to `U` qualified `q`, may be
assigned `rhs` as the address of an object of the function (§6.5.3.2p3,
§6.5.16.1p1): `&y`, maybe converted to add a `const` (§6.3.2.3p2), of an
object `y` of the function of the type `U` that is deeper in the scope
than `p` (`Scope.pos`), so that it lives at least as long (§6.2.4p2, p6);
or the pointer of another such object of pointer type, deeper than `p`
too. The object it then points to, with its position (`Var.tgt`). -/
def ownAt (Γ : Scope) (p : Ident) (q : Quals) (U : CType) (rhs : Expr) : Option (Ident × Nat) :=
  match Γ.find p, Γ.pos p with
  | some v, some i =>
    if v.agg = some (.pointer q U) ∧ v.ro = q.const ∧ v.cnt = none ∧ v.out = false ∧
        v.fn = false then
      let addr : Ident → Option (Ident × Nat) := fun y =>
        match Γ.find y, Γ.pos y with
        | some w, some k =>
          if w.ty = U ∧ isPtr U = false ∧ w.hidden = false ∧ (q.const = true ∨ w.ro = false) ∧
              k < i ∧ G.length ≤ k then some (y, k) else none
        | _, _ => none
      match rhs with
      | .addrOf (.var y) => addr y
      | .cast src dst (.addrOf (.var y)) =>
        if dst = .pointer q U ∧ src = .pointer {} U then addr y else none
      | .load (.pointer _ _) (.var r) =>
        match Γ.find r with
        | some w =>
          match w.tgt with
          | some (y, k) =>
            if w.init = false ∧ w.out = false ∧ w.agg = some (.pointer q U) ∧ k < i ∧
                G.length ≤ k then some (y, k) else none
          | none => none
        | none => none
      | _ => none
    else none
  | _, _ => none

/-- Why the check does not take `e` for a parameter of pointer type. -/
def argMsg : Expr → String
  | .ptrAdd _ e _ =>
    match ptrVar e with
    | some x => s!"{x} is moved on by a value that is not a constant and passed for more elements \
        than are known to be left: in f({x} + i, n - i), i is an integer object of the type of the \
        count n (__counted_by, C17 6.5.6p8)"
    | none => "an argument for a pointer that is not in the profile"
  | _ => "an argument for a pointer that is not in the profile"

/-- Whether `lv` is a parameter that is a pointer to a function (`Scope.isFnVar`). -/
def fnVarOf (Γ : Scope) (q : Quals) (U : CType) : Expr → Bool
  | .var x => Γ.isFnVar x q U
  | _ => false

/-- A call through a pointer to a function of the type `fty`, which returns `ret` (§6.5.2.2p1, p9): `r`
checks the arguments against its parameter types (§6.5.2.2p2). No function it may point to has a static
parameter (`Sig.stat`), and the objects whose addresses are passed are assigned. -/
def ptrFnCall (outs : Sig) (fty ret : CType) (r : Except String (Scope × Roots × Fills)) : Except String (Ty × Scope) :=
  match Ty.ofCType ret with
  | some τ => do
    let r ← r
    if Scope.globsOk G r.1 = true ∧ r.1.rootsOk r.2.1 = true ∧ r.2.2 = [] ∧
        funs.all (fun fd => decide (fd.type = fty → outs.stat fd.name = [])) = true then
      .ok (τ, r.1)
    else .error (match funs.find? (fun fd => decide (fd.type = fty) && !(outs.stat fd.name).isEmpty) with
      | some fd => s!"{fd.name}, which has the type of a function called through a pointer, stores or returns \
          the pointer {String.intercalate ", " (outs.stat fd.name)} it is given: it is only called by its name (C17 6.2.4p2)"
      | none => "the address of an object that may be unassigned, or of a const object for a pointer to a type \
          that is not const, is passed through a pointer to a function, or an object of static storage duration is \
          unassigned where it is called (C17 6.3.2.1p2, 6.7.3p6)")
  | none => .error "the return type of a function that is called through a pointer is not in the profile"

/-- Whether `a` is the address of an object a static pointer points to, or of a part of one
(`Scope.far`), or such an array converted to a pointer. -/
def Scope.farAdr (Γ : Scope) : Expr → Bool
  | .addrOf lv | .decay lv => Γ.far lv
  | _ => false

/-- The rest `e` of `(P = l, e)`, where the elaborator's object `x` holds the address of an
object that a static pointer points to, or of a part of one (`Adr.far`): `rl` checks the lvalue and `rest`
the rest. -/
def farHold (x : Ident) (rl : Except String ((CType × Bool) × Scope)) (rest : Scope → Except String (Ty × Scope)) :
    Except String (Ty × Scope) := do
  let rl ← rl
  if rl.2.findAdr x = some .free ∧ rl.2.noAdr = true then do
    let r ← rest (rl.2.setAdr x (.far rl.1.1 rl.1.2))
    if r.2.findAdr x = some (.far rl.1.1 rl.1.2) ∧ (r.2.setAdr x .free).noAdr = true then
      .ok (r.1, r.2.setAdr x .free)
    else .error "elaboration: an address is assigned twice"
  else .error "elaboration: an address is assigned twice"

/-! ### Static pointers

What the check says of an object a static pointer points to (`Scope.far`): its type, and whether
the pointer is to a `const` type. The object is one of static storage duration, all of it
assigned, where every object of static storage duration is (`Scope.globsOk`). The functions take the
results of the checks of the operands. -/

/-- The value of an object of the type `t` that a static pointer points to (§6.3.2.1p2). -/
def farLoad (t : CType) (r : Except String ((CType × Bool) × Scope)) : Except String (Ty × Scope) := do
  let r ← r
  if r.1.1 = t ∧ Scope.globsLive G r.2 = true then
    match t with
    | .int k => .ok (.int k, r.2)
    | .pointer q U => .ok (.ptr q U, r.2)
    | .composite .struct tag => .ok (.agg (.composite .struct tag), r.2)
    | _ => .error "only integer objects, pointers and structures are read"
  else .error "an object that a stored pointer points to is read with another type, or an object of \
    static storage duration is unassigned"

/-- The type of the value of an assignment of a value of the type `τ` to an object of the type
`t` (§6.5.16.1p1). -/
def storeTy (t : CType) (τ : Ty) : Option Ty :=
  match t with
  | .int k => if τ.isInt = true then some (.int k) else none
  | .pointer q U => if τ.goes q U = true then some (.ptr q U) else none
  | .composite .struct tag => if τ = .agg (.composite .struct tag) then some τ else none
  | _ => none

/-- An assignment to such an object (§6.5.16p2, p3), of the value that `rhs` checks. -/
def farAssign (t : CType) (rl : Except String ((CType × Bool) × Scope)) (rhs : Scope → Except String (Ty × Scope)) :
    Except String (Ty × Scope) := do
  let rl ← rl
  let r ← rhs rl.2
  if rl.1.1 = t ∧ rl.1.2 = false ∧ Scope.globsLive G r.2 = true then
    match storeTy t r.1 with
    | some τ => .ok (τ, r.2)
    | none => .error "a value of another type is assigned to an object that a stored pointer points to, \
        or the conversion of a pointer takes const away (C17 6.5.16.1p1)"
  else .error "an object that a stored pointer points to is assigned and is const (C17 6.5.16p2), or \
    is assigned with another type"

/-- A compound assignment to such an object (§6.5.16.2p3), or `++` or `--` (§6.5.2.4p2). -/
def farAssignOp (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (rl : Except String ((CType × Bool) × Scope))
    (rhs : Scope → Except String (Ty × Scope)) : Except String (Ty × Scope) := do
  let rl ← rl
  if rl.1.1 = .int lk ∧ rl.1.2 = false ∧ Scope.globsLive G rl.2 = true then do
    let r ← rhs rl.2
    if Scope.globsLive G r.2 = true ∧ (r.1 = .int ck ∨ (op.isShift = true ∧ r.1.isInt = true)) then
      .ok (.int lk, r.2)
    else .error "operand of the wrong type"
  else .error "an object that a stored pointer points to is assigned and is const (C17 6.5.16p2), or \
    is assigned with another type"

/-- The address of such an object (§6.5.3.2p3). -/
def farAddr (r : Except String ((CType × Bool) × Scope)) : Except String (Ty × Scope) := do
  let r ← r
  .ok (.ptr { const := r.1.2 } r.1.1, r.2)

/-- Such an array converted to a pointer to its first element (§6.3.2.1p3). -/
def farDecay (r : Except String ((CType × Bool) × Scope)) : Except String (Ty × Scope) := do
  let r ← r
  match r.1.1 with
  | .array te n =>
    if 0 < n ∧ Scope.globsLive G r.2 = true then .ok (.ptr { const := r.1.2 } te, r.2)
    else .error "an array without elements"
  | _ => .error "an object that is not an array is converted to a pointer"

/-- The pointer to `U` qualified `q` that an aggregate or a cell holds (§6.3.2.1p2) in the
subobject that `r` checks. -/
def ptrLoad (q : Quals) (U : CType) (r : Except String (Place × Scope)) : Except String (Ty × Scope) := do
  let r ← r
  match r.2.find r.1.root with
  | some w =>
    if r.1.isPtr q U = true ∧ w.obj = some r.1.ty then
      if w.reads r.1.off = true then .ok (.ptr q U, r.2)
      else .error s!"a pointer in {r.1.root} may be read before it is assigned (C17 6.3.2.1p2)"
    else .error s!"a pointer in {r.1.root} is read with another type"
  | none => .error s!"{r.1.root} is not an object"

/-- An assignment to such a subobject (§6.5.16.1p1) of the static pointer that `rhs` checks. -/
def ptrAssign (q : Quals) (U : CType) (rl : Except String (Place × Scope))
    (rhs : Scope → Except String (Ty × Scope)) : Except String (Ty × Scope) := do
  let rl ← rl
  let r ← rhs rl.2
  match r.2.find rl.1.root with
  | some w =>
    if rl.1.isPtr q U = true ∧ w.obj = some rl.1.ty ∧ r.1.goes q U = true ∧ Scope.globsLive G r.2 = true then
      if w.ro = false then .ok (.ptr q U, Scope.mark dm tenv r.2 rl.1.root rl.1.off)
      else .error s!"{rl.1.root} is const and is assigned (C17 6.5.16p2)"
    else .error s!"a pointer that is stored in {rl.1.root} points to another type, or the conversion \
      takes const away (C17 6.5.16.1p1)"
  | none => .error s!"{rl.1.root} is not an object"

/-- The address of the object of static storage duration `x` (§6.5.3.2p3), which is assigned. -/
def addrStatVar (Γ : Scope) (x : Ident) : Except String (Ty × Scope) :=
  match Γ.find x with
  | some w =>
    if isPtr w.ty = false ∧ w.hidden = false ∧ w.init = true ∧ Scope.isStatic G Γ x = true ∧
        Scope.globsOk G Γ = true then
      .ok (.ptr { const := w.ro } (refTy w.ty), Γ)
    else .error s!"the address of {x} is stored or returned, and {x} is not an object of static \
      storage duration that has been assigned (C17 6.2.4p2)"
  | none => .error s!"{x} is not an object"

/-- The address of the part of an object of static storage duration that `r` checks. -/
def addrStat (r : Except String (Place × Scope)) : Except String (Ty × Scope) := do
  let r ← r
  match r.2.find r.1.root with
  | some w =>
    if addrOk G r.2 true { const := w.ro } r.1.sub false r.1 = true ∧ Scope.globsOk G r.2 = true then
      .ok (.ptr { const := w.ro } r.1.sub, r.2)
    else .error s!"the address of a part of {r.1.root} is stored or returned, and {r.1.root} is not \
      an object of static storage duration that has been assigned (C17 6.2.4p2)"
  | none => .error s!"{r.1.root} is not an object"

/-- Such an array converted to a pointer to its first element (§6.3.2.1p3). -/
def decayStat (r : Except String (Place × Scope)) : Except String (Ty × Scope) := do
  let r ← r
  match r.2.find r.1.root, r.1.sub with
  | some w, .array te _ =>
    if addrOk G r.2 true { const := w.ro } te true r.1 = true ∧ Scope.globsOk G r.2 = true then
      .ok (.ptr { const := w.ro } te, r.2)
    else .error s!"an array of {r.1.root} is stored or returned as a pointer, and {r.1.root} is not \
      an object of static storage duration that has been assigned (C17 6.2.4p2)"
  | _, _ => .error s!"{r.1.root} is not an array"

/-- An equality of static pointers (§6.5.9p5, p6), of which the first is checked by `r1` and the
second by `r2`. Each is null or points to an object, which is live. -/
def statCmp (op : DataModel.CmpOp) (r1 : Except String (Ty × Scope)) (r2 : Scope → Except String (Ty × Scope)) :
    Except String (Ty × Scope) := do
  let r1 ← r1
  let r2 ← r2 r1.2
  match r1.1, r2.1 with
  | .ptr _ _, .ptr _ _ =>
    if (op = .eq ∨ op = .ne) ∧ Scope.globsLive G r2.2 = true then .ok (.int .int, r2.2)
    else .error "a relational comparison of pointers (§6.5.8p5), or an object of static storage \
      duration is unassigned where pointers are compared"
  | _, _ => .error "operand of the wrong type"

/-- The check `r` of an argument, or, if it fails, that of the argument as a pointer that
moves (`mvArg`). -/
def orMoved (Γ : Scope) (o : Option Roots) (r : Except String (Scope × Roots × Fills)) :
    Except String (Scope × Roots × Fills) :=
  match r, o with
  | .error _, some rs => .ok (Γ, rs, [])
  | r, _ => r

mutual

/-- Check the rvalue `e` in scope `Γ`: its type and the scope after its
evaluation. -/
def chkRv (Γ : Scope) : Expr → Except String (Ty × Scope)
  | .intConst k v =>
    if decide (dm.inRange k v) then .ok (.int k, Γ) else .error "constant out of range"
  | .load t e =>
    -- an object a static pointer points to (`chkFar`): it is assigned
    if Γ.far e = true then farLoad G t (chkFar Γ e)
    else match t, e with
    | .int k, .var x => loadVar Γ k x
    -- `*p` for a pointer to an object of the function (`Scope.alias`)
    | .int k, lv =>
      match Γ.alias lv with
      | some y => loadVar Γ k y
      | none => do
        let r ← chkLv Γ lv
        -- the aggregate as the scope after the lvalue has it
        match r.2.find r.1.root with
        | some w =>
          if r.1.sub = .int k ∧ w.obj = some r.1.ty then
            if w.reads r.1.off = true then .ok (.int k, r.2)
            else .error s!"an element or a member of {r.1.root} may be read before it is \
              assigned (C17 6.3.2.1p2)"
          else .error s!"an element or a member of {r.1.root} is read with another type"
        | none => .error s!"{r.1.root} is not an object"
    -- the value of a structure (§6.3.2.1p2): every integer object of it
    -- has been assigned
    | .composite .struct tag, lv => do
      let r ← chkLv Γ lv
      match r.2.find r.1.root with
      | some w =>
        if r.1.sub = .composite .struct tag ∧ w.obj = some r.1.ty then
          if w.holds dm tenv r.1.off r.1.sub = true then .ok (.agg (.composite .struct tag), r.2)
          else .error s!"a structure of {r.1.root} may be read before it is assigned \
            (C17 6.3.2.1p2)"
        else .error s!"a structure of {r.1.root} is read with another type"
      | none => .error s!"{r.1.root} is not an object"
    -- a pointer an aggregate or a cell holds (§6.3.2.1p2): one to an object of static storage
    -- duration, or a null pointer
    | .pointer q U, lv =>
      -- the pointer to a function that a parameter holds (`Var.fn`)
      if fnVarOf Γ q U lv = true then .ok (.ptr q U, Γ) else ptrLoad q U (chkLv Γ lv)
    | _, _ => .error "only integer objects, pointers and structures are read"
  -- a null pointer (§6.3.2.3p3), and the address of an object of static storage duration
  -- (§6.5.3.2p3) or of its first element (§6.3.2.1p3), which is assigned
  | .nullPtr t =>
    match t with
    | .pointer q U => .ok (.ptr q U, Γ)
    | _ => .error "a null pointer of a type that is not a pointer type"
  -- a function of the program (§6.3.2.1p4), without parameters declared with `__counted_by`
  | .funcAddr g =>
    match funs.find? (fun fd => fd.name == g) with
    | some fd =>
      if fd.counts = [] then .ok (.ptr {} fd.type, Γ)
      else .error s!"{g} is stored as a pointer to a function, and it has a parameter declared with __counted_by"
    | none => .error s!"{g} is not defined in the program"
  | .addrOf lv =>
    match lv with
    | .var x => addrStatVar G Γ x
    | lv => if Γ.far lv = true then farAddr (chkFar Γ lv) else addrStat G (chkLv Γ lv)
  | .decay lv => if Γ.far lv = true then farDecay G (chkFar Γ lv) else decayStat G (chkLv Γ lv)
  | .unop _ k e => do
    let r ← chkRv Γ e
    if r.1 = .int k then .ok (.int k, r.2) else .error "operand of the wrong type"
  | .lnot e => do
    let r ← chkRv Γ e
    if r.1.isInt then .ok (.int .int, r.2) else .error "operand of the wrong type"
  | .binop op k e1 e2 => do
    let r1 ← chkRv Γ e1
    let r2 ← chkRv r1.2 e2
    if r1.1 = .int k ∧ (r2.1 = .int k ∨ (op.isShift = true ∧ r2.1.isInt = true)) then
      .ok (.int k, r2.2)
    else .error "operand of the wrong type"
  | .cmp _ k e1 e2 => do
    let r1 ← chkRv Γ e1
    let r2 ← chkRv r1.2 e2
    if r1.1 = .int k ∧ r2.1 = .int k then .ok (.int .int, r2.2)
    else .error "operand of the wrong type"
  -- pointers the function holds and null pointers compared for equality
  -- (§6.5.9p5, p6); a pointer as a condition is that too (§6.8.4.1p2,
  -- `Front.Elab.truth`)
  | .ptrCmp op e1 e2 =>
    -- pointers that move (`mvCmp`)
    if mvCmp dm tenv Γ op e1 e2 = true then .ok (.int .int, Γ) else
    -- static pointers, or one and a null pointer or the address of an object of static storage
    -- duration (`Scope.stored`)
    if (Γ.stored e1 = true ∧ heldVar? Γ e2 = none) ∨ (Γ.stored e2 = true ∧ heldVar? Γ e1 = none) then
      statCmp G op (chkRv Γ e1) fun Δ => chkRv Δ e2
    else
    match ptrOpd e1, ptrOpd e2 with
    | some o1, some o2 =>
      if (op = .eq ∨ op = .ne) ∧ ptrHeld Γ o1 = true ∧ ptrHeld Γ o2 = true then
        .ok (.int .int, Γ)
      else .error (ptrCmpMsg Γ op o1 o2)
    -- one of them the address of an object a pointer of the function may
    -- point to (`chkCmpAddr`)
    -- or what a call returns (`retCmp`)
    | some o1, none =>
      if (op = .eq ∨ op = .ne) ∧ ptrHeld Γ o1 = true then do
        let Δ ← (if Γ.stored e2 then do retCmp G (← chkRv Γ e2) else chkCmpAddr Γ e2)
        .ok (.int .int, Δ)
      else .error (ptrCmpMsg Γ op o1 none)
    | none, some o2 => do
      let Δ ← (if Γ.stored e1 then do retCmp G (← chkRv Γ e1) else chkCmpAddr Γ e1)
      if (op = .eq ∨ op = .ne) ∧ ptrHeld Δ o2 = true then .ok (.int .int, Δ)
      else .error (ptrCmpMsg Δ op none o2)
    | none, none => .error "a comparison of pointers neither of which the function holds or is \
      a null pointer"
  | .cast _ dst e => do
    let r ← chkRv Γ e
    match dst with
    | .void => .ok (.void, r.2)
    | .int k => if r.1.isInt then .ok (.int k, r.2) else .error "conversion of a void expression"
    -- a conversion of a static pointer that adds a `const` (§6.3.2.3p2)
    | .pointer q U =>
      if r.1.goes q U = true ∧ Scope.globsLive G r.2 = true then .ok (.ptr q U, r.2)
      else .error "a conversion of a pointer that takes const away or changes the type it points \
        to (C17 6.5.16.1p1)"
    | _ => .error s!"conversion to {dst} is not in the profile"
  | .logAnd e1 e2 | .logOr e1 e2 => do
    let r1 ← chkRv Γ e1
    let r2 ← chkRv r1.2 e2
    -- the second operand may not be evaluated (§6.5.13p4, §6.5.14p4)
    if r1.1.isInt ∧ r2.1.isInt then
      match Scope.meet r1.2 r2.2 with
      | some M => .ok (.int .int, M)
      | none => .error "the scopes of two paths differ"
    else .error "operand of the wrong type"
  | .cond c e1 e2 => do
    let rc ← chkRv Γ c
    let r1 ← chkRv rc.2 e1
    let r2 ← chkRv rc.2 e2
    if rc.1.isInt ∧ r1.1 = r2.1 then
      match Scope.meet r1.2 r2.2 with
      | some M => .ok (r1.1, M)
      | none => .error "the scopes of two paths differ"
    else .error "operand of the wrong type"
  | .assign t lhs rhs =>
    -- an object a static pointer points to (`chkFar`)
    if Γ.far lhs = true then farAssign G t (chkFar Γ lhs) fun Δ => chkRv Δ rhs
    else match t, lhs with
    | .int k, .var x => assignVar Γ k x (writeOf dm k rhs) (chkRv Γ rhs)
    | .int k, lv =>
      match Γ.alias lv with
      | some y => assignVar Γ k y .any (chkRv Γ rhs)
      | none => do
        let rl ← chkLv Γ lv
        let r ← chkRv rl.2 rhs
        -- the aggregate as the scope has it after the right operand, where
        -- the integer object is stored; the aggregate need not be assigned
        -- yet, and a store to an integer object of it the check knows
        -- assigns that one
        match r.2.find rl.1.root with
        | some w =>
          if rl.1.sub = .int k ∧ w.obj = some rl.1.ty ∧ r.1.isInt = true then
            if w.ro = false then .ok (.int k, Scope.mark dm tenv r.2 rl.1.root rl.1.off)
            else .error s!"{rl.1.root} is const and is assigned (C17 6.5.16p2)"
          else .error s!"an assignment to an element or a member of {rl.1.root} that is not in \
            the profile"
        | none => .error s!"{rl.1.root} is not an object"
    -- a structure is assigned as a whole (§6.5.16.1p1, p2): every integer
    -- object of it is assigned after that
    | .composite .struct tag, lv => do
      let rl ← chkLv Γ lv
      let r ← chkRv rl.2 rhs
      match r.2.find rl.1.root with
      | some w =>
        if rl.1.sub = .composite .struct tag ∧ w.obj = some rl.1.ty ∧
            r.1 = .agg (.composite .struct tag) then
          if w.ro = false then
            .ok (.agg (.composite .struct tag),
              Scope.fill dm tenv r.2 rl.1.root rl.1.off (.composite .struct tag))
          else .error s!"{rl.1.root} is const and is assigned (C17 6.5.16p2)"
        else .error s!"an assignment to a structure of {rl.1.root} that is not in the profile"
      | none => .error s!"{rl.1.root} is not an object"
    -- a pointer is stored in an aggregate or a cell (§6.5.16.1p1): a static pointer
    | .pointer q U, lv => ptrAssign dm tenv G q U (chkLv Γ lv) fun Δ => chkRv Δ rhs
    | _, _ => .error "only integer objects, pointers and structures are assigned"
  | .assignOp lk op ck _ lhs rhs =>
    if Γ.far lhs = true then farAssignOp G lk op ck (chkFar Γ lhs) fun Δ => chkRv Δ rhs
    else match lhs with
    | .var x => assignOpVar Γ lk op ck x (stepOf dm lk op ck rhs) (chkRv Γ rhs)
    | lv =>
      match Γ.alias lv with
      | some y => assignOpVar Γ lk op ck y .any (chkRv Γ rhs)
      | none => do
        let rl ← chkLv Γ lv
        match rl.2.find rl.1.root with
        | some w0 =>
          if rl.1.sub = .int lk ∧ w0.obj = some rl.1.ty ∧ w0.reads rl.1.off = true then do
            let r ← chkRv rl.2 rhs
            match r.2.find rl.1.root with
            | some w =>
              if w.obj = some rl.1.ty ∧ w.reads rl.1.off = true ∧ w.ro = false ∧
                  (r.1 = .int ck ∨ (op.isShift = true ∧ r.1.isInt = true)) then
                .ok (.int lk, r.2)
              else .error s!"{rl.1.root} is const and is assigned (C17 6.5.16p2), or an operand \
                has the wrong type"
            | none => .error s!"{rl.1.root} is not an object"
          else .error s!"an element or a member of {rl.1.root} may be read before it is \
            assigned (C17 6.3.2.1p2), or it is read with another type"
        | none => .error s!"{rl.1.root} is not an object"
  -- the elaborator keeps the address of an lvalue that `e2` uses more than
  -- once (§6.5.16p3), in its own object `x` (`Var.adr`): there `*x` is that
  -- lvalue (`chkLv`)
  | .comma (.assign (.pointer qx Ux) (.var x) a) e2 =>
    if Γ.findAdr x = some .free then
      if Γ.farAdr a = true then
        farHold x (match a with
          | .addrOf lv | .decay lv => chkFar Γ lv
          | _ => .error "elaboration: an address that is not one of an lvalue") fun Δ => chkRv Δ e2
      else do
      let rl ← (match a with
        | .decay lv => chkLv Γ lv
        | .addrOf lv =>
          match Γ.varAdr lv with
          | some r => .ok (r, Γ)
          | none => chkLv Γ lv
        | _ => .error "elaboration: an address that is not one of an lvalue")
      if rl.2.findAdr x = some .free ∧ rl.2.noAdr = true then do
        let r ← chkRv (rl.2.setAdr x (.held rl.1)) e2
        if r.2.findAdr x = some (.held rl.1) ∧ (r.2.setAdr x .free).noAdr = true then
          .ok (r.1, r.2.setAdr x .free)
        else .error "elaboration: an address is assigned twice"
      else .error "elaboration: an address is assigned twice"
    -- a cell may be assigned inside an expression
    else if Γ.isCell x = true then do
      let r1 ← chkRv Γ (.assign (.pointer qx Ux) (.var x) a)
      chkRv r1.2 e2
    else .error s!"{x} is a pointer that is assigned inside an expression"
  -- a check of the elaborator for a pointer that moves (`Scope.assume`)
  | .comma (.binop .div .int (.intConst .int 1) c) e2 =>
    match Γ.assume dm tenv c with
    | some Δ => chkRv Δ e2
    | none => do
      let r1 ← chkRv Γ (.binop .div .int (.intConst .int 1) c)
      chkRv r1.2 e2
  | .comma e1 e2 => do
    let r1 ← chkRv Γ e1
    chkRv r1.2 e2
  -- the difference of two pointers that move, into one array
  | .ptrDiff te a b =>
    if mvDiff dm tenv Γ te a b = true then .ok (.int .long, Γ)
    else .error "a difference of pointers that the check does not know to point into one array the \
      function names (C17 6.5.6p9)"
  -- a pointer that moves is moved (`mvMove`), and its value is not used
  | .ptrAssignAdd te post lv g =>
    match mvMove dm tenv Γ (.ptrAssignAdd te post lv g) with
    | some r => .ok (.void, r.2)
    | none => .error "a pointer is moved that the check does not know to stay in its array \
        (C17 6.5.6p8)"
  | .call fty f args =>
    match f with
    | .funcAddr g =>
      match funs.find? (fun fd => fd.name == g) with
      | some fd =>
        if fd.type = fty then
          match Ty.ofCType fd.ret with
          | some τ => do
            let r ← (if args.all still = true ∧ Γ.still ≠ Γ then do
                let r ← chkArgs Γ.still (argNeeds dm fd (outs g) (outs.stat g) args) args
                if r.2.2 = [] then .ok (Γ, r.2) else .error "an argument that changes an object"
              else chkArgs Γ (argNeeds dm fd (outs g) (outs.stat g) args) args)
            if Scope.globsOk G r.1 = true ∨
                (outs.quiet g = true ∧ outs.stat g = [] ∧ Scope.globsOk G.lock r.1.hush = true) then
              if r.1.rootsOk r.2.1 ∧ r.1.fillsOk r.2.2 then .ok (τ, r.1.fillAll dm tenv r.2.2)
              else .error s!"the address of an object that may be unassigned, or of a const \
                object for a pointer to a type that is not const, is passed to {g} \
                (C17 6.3.2.1p2, 6.7.3p6); only an out-parameter, which {g} assigns as a whole \
                on every path before it reads it, may point to an unassigned object"
            else .error s!"an object of static storage duration is unassigned where {g} is called"
          | none => .error s!"the return type of {g} is not in the profile"
        else .error s!"{g} is called with another type (C17 6.5.2.2p9)"
      | none => .error s!"{g} is not defined in the program"
    -- a call through a pointer to a function the function was given
    -- (`Var.fn`): to a function of the program of the type `fty`, whose
    -- parameters are not declared with `__counted_by` (`chkFnArg`), so
    -- the type of the pointer says what the call asks of its arguments
    -- (§6.5.2.2p2, p9); out-parameters among them are passed objects
    -- that are assigned
    | .load (.pointer q U) (.var x) =>
      match Γ.find x, fty with
      | some v, .function ret ps false =>
        if v.fn = true ∧ v.agg = some (.pointer q U) ∧ U = fty then
          ptrFnCall funs G outs fty ret (chkArgs Γ (ps.map fun t => (plainTy t, none, false)) args)
        else .error s!"{x} is called and is not a pointer to a function the function was given"
      | _, _ => .error s!"{x} is called and is not a pointer to a function the function was given"
    -- a call through a stored pointer to a function (`Scope.stored`), checked not to be null: to a function of
    -- the program of the type `fty`
    | .comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne e' (.nullPtr _))) e =>
      if sameE e' e = true ∧ still e = true ∧ outs.calls = true then do
        let rf ← chkRv Γ e
        match rf.1, fty with
        | .ptr _ U, .function ret ps false =>
          if U = fty ∧ Scope.globsLive G rf.2 = true then
            ptrFnCall funs G outs fty ret (chkArgs rf.2 (ps.map fun t => (plainTy t, none, false)) args)
          else .error "a call through a pointer to a function of another type (C17 6.5.2.2p9)"
        | _, _ => .error "a call through a value that is not a pointer to a function of the profile"
      else .error "a call through a pointer that is not checked against the null pointer"
    | _ => .error "a call through a pointer that is not the value of an object, or whose evaluation changes an object (C17 6.5.2.2p1)"
  -- a read of a device register (§6.7.3p7, §5.1.2.3p6); a register read
  -- as `_Bool` may hold another value than 0 or 1 (§6.2.6.1p5)
  | .vload (.int k) lv =>
    match devAddr dm tenv lv with
    | some a =>
      if devAcc dm dev k a = true ∧ k ≠ .bool then .ok (.int k, Γ)
      else .error s!"a volatile read at {hexAddr a} that is not of a device register of the platform, \
        aligned for its type and no larger than a register of the processor, or that is of a _Bool (C17 6.7.3p7)"
    | none => .error "a volatile read that is not of a device register: a volatile object, or \
      a register reached by another way than *(volatile T *)ADDRESS and its members"
  -- a write of a device register: the lvalue, then the value
  -- (§6.5.16p3)
  | .vstore (.int k) lv rhs =>
    match devAddr dm tenv lv with
    | some a => do
      let r ← chkRv Γ rhs
      if r.1.isInt ∧ devAcc dm dev k a = true then .ok (.int k, r.2)
      else .error s!"a volatile write at {hexAddr a} that is not of a device register of the platform, \
        aligned for its type and no larger than a register of the processor, or of a void expression (C17 6.7.3p7)"
    | none => .error "a volatile write that is not of a device register: a volatile object, or \
      a register reached by another way than *(volatile T *)ADDRESS and its members"
  -- no device register holds a pointer
  | .vload .. => .error "a volatile read of a pointer, which is not of a device register"
  | .vstore .. => .error "a volatile write of a pointer, which is not of a device register"
  | _ => .error "an expression that is not in the profile (pointers, aggregates, volatile objects)"

/-- Check the arguments of a call against the parameter types, left to
right (§6.5.2.2p2, p4): the scope after their evaluation, the objects
whose addresses they take (`Roots`), and those the call fills (`Fills`):
the address of an object the caller names, for an out-parameter. An
argument for a parameter of pointer type may be converted to the
parameter's type, if that takes no `const` away (§6.3.2.3p2,
`constKept`). -/
def chkArgs (Γ : Scope) :
    List (CType × Option Bound × Bool) → List Expr → Except String (Scope × Roots × Fills)
  | [], [] => .ok (Γ, [], [])
  | (t, nd, o) :: ts, e :: es =>
    match t with
    | .int kp => do
      let r ← chkRv Γ e
      -- an argument for a count: what bounds it holds where it is passed
      if r.1.isInt ∧ r.2.cntArg dm kp e nd = true then chkArgs r.2 ts es
      else .error "argument of the wrong type, or a count that is not checked"
    | .pointer q U => do
      -- what a call returns (`ptrRet`); a pointer to a function
      -- (`chkFnArg`)
      let r ← orMoved Γ (mvArg dm tenv Γ q U nd e) (if isFn U then chkFnArg funs Γ U e else if Γ.stored e then chkRv Γ e >>= fun r => ptrRet G r q U nd else match e with
        -- for an out-parameter, the address of an object the caller names,
        -- which may be unassigned: the call fills it
        | .addrOf lv =>
          if o = true ∧ q.const = false ∧ nd = none then
            match lv with
            | .var x => outVar Γ U x
            | lv => do
              let r ← chkLv Γ lv
              outPlace q U r.1 r.2
          else if nd ≠ none ∧ (constElem lv).isSome = true then
            match lv with
            | .deref (.ptrAdd te (.decay lv) (.intConst k K)) => do
              let r ← chkLv Γ lv
              (tailPlace dm q U nd te k K r.1 r.2).map fun r => (r.1, r.2, [])
            | _ => .error "an argument for a pointer that is not in the profile"
          else if Bound.one nd = true then
            match lv with
            | .var x => (addrVar Γ q U x).map fun r => (r.1, r.2, [])
            | lv => do
              let r ← chkLv Γ lv
              (addrPlace q U r.1 r.2).map fun r => (r.1, r.2, [])
          else .error "the address of one object is passed for more elements than one"
        | .cast src dst e' =>
          if dst = .pointer q U ∧ constKept src q = true then
            (chkPtr Γ q U nd e').map fun r => (r.1, r.2, [])
          else .error "an argument is converted to another type than the parameter's, or the \
            conversion takes const away (C17 6.3.2.3p2, 6.7.3p6)"
        | .load t e' => argLoad dm tenv Γ q U nd o t e'
        | e' => (chkPtr Γ q U nd e').map fun r => (r.1, r.2, []))
      let rs ← chkArgs r.1 ts es
      .ok (rs.1, r.2.1 ++ rs.2.1, r.2.2 ++ rs.2.2)
    | .composite .struct tag => do
      let r ← chkRv Γ e
      if r.1 = .agg (.composite .struct tag) then chkArgs r.2 ts es
      else .error "argument of the wrong type"
    -- a static parameter (`Sig.stat`)
    | .array (.pointer q U) 1 => do
      let r ← chkRv Γ e
      if nd = none ∧ r.1.goes q U = true then chkArgs r.2 ts es
      else .error "a pointer that is passed points to another type, or the conversion takes const \
        away (C17 6.5.16.1p1)"
    | _ => .error s!"a parameter of type {t} is not in the profile"
  | _, _ => .error "wrong number of arguments (C17 6.5.2.2p2)"

/-- Check the argument `e` for a parameter of the type pointer to `U`
qualified `q`: the address of an object or of a subobject an lvalue of
the profile designates (§6.5.3.2p3), or the pointer a parameter holds. -/
def chkPtr (Γ : Scope) (q : Quals) (U : CType) (nd : Option Bound) :
    Expr → Except String (Scope × Roots)
  | .addrOf lv =>
    -- `&a[K]` for a parameter declared with `__counted_by`: element `K` of
    -- the array and those after it, or one past the last (§6.5.6p8)
    if nd ≠ none ∧ (constElem lv).isSome = true then
      match lv with
      | .deref (.ptrAdd te (.decay lv) (.intConst k K)) => do
        let r ← chkLv Γ lv
        tailPlace dm q U nd te k K r.1 r.2
      | _ => .error "an argument for a pointer that is not in the profile"
    else if Bound.one nd = true then
      match lv with
      | .var x => addrVar Γ q U x
      | lv => do
        let r ← chkLv Γ lv
        addrPlace q U r.1 r.2
    else .error "the address of one object is passed for more elements than one"
  -- a null pointer (§6.3.2.3p3), for a parameter that is not asked for
  -- elements
  | .nullPtr _ =>
    if Bound.zero nd = true ∧ okPte dm tenv U = true then .ok (Γ, [])
    else .error "a null pointer is passed for a parameter that points to elements (__counted_by)"
  -- an array, for its first element (§6.3.2.1p3)
  | .decay lv => do
    let r ← chkLv Γ lv
    decayPlace q U nd 0 r.1 r.2
  -- an array moved on by a constant: as `&a[K]`
  | .ptrAdd te (.decay lv) (.intConst k K) => do
    let r ← chkLv Γ lv
    tailPlace dm q U nd te k K r.1 r.2
  | .load t e =>
    match t, e with
    | .pointer _ _, .var x => passPtr dm tenv Γ q U nd x
    | _, _ => .error "an argument for a pointer that is not in the profile"
  -- a parameter declared with `__counted_by` moved on by a constant `K`
  -- that is checked against its count (`cguard`, `guardConst`), so that it
  -- points to an element or one past the last (§6.5.6p8), for a parameter
  -- counted by no more than the count less `K` (`Bound.moved`)
  | .ptrAdd te (.load (.pointer _ _) (.var x)) g => do
    let ri ← chkRv Γ g
    -- the pointer is read before the constant is evaluated
    match cguard dm g, guardConst g, Γ.find x, ri.2.find x with
    | some (c, kc, false), some K, some v0, some v =>
      if v0.obj = some te ∧ isPtr v0.ty = true ∧ v0.out = false ∧ v0.mv = none ∧ v.cnt = some c ∧
          v.obj = some te ∧ isPtr v.ty = true ∧ v.out = false ∧
          ri.2.boundOk (.cnt c kc) = true ∧ te = U ∧ 1 ≤ K ∧
          (q.const = true ∨ v.ro = false) ∧ Bound.moved nd c K = true then
        .ok (ri.2, [])
      else .error s!"{x} + {K} is passed for more elements than are left, or for a pointer to \
        another type (__counted_by, C17 6.5.6p8)"
    | _, _, _, _ => .error s!"{x} is moved on by a value that is not a constant checked \
      against its count (__counted_by)"
  | e => .error (argMsg e)

/-- The keyword of a structure or union type, for a message. -/
def ckName : CompositeKind → String
  | .struct => "struct"
  | .union => "union"

/-- Check `e` as an operand of an equality of pointers (§6.5.9p2) that is
an address: of an object of static storage duration (§6.2.4p3) or of a
subobject of one, or of a subobject of what a pointer the function holds
points to, or such an array converted to a pointer to its first element
(§6.3.2.1p3), as `chkAddr` takes it for a pointer to the type of the
subobject, `const` (`addrOk`). Such an object is live while the function
runs, so the pointer is not indeterminate (§6.2.4p2). The scope after its
evaluation. -/
def chkCmpAddr (Γ : Scope) : Expr → Except String Scope
  | .addrOf (.var x) =>
    match Γ.find x with
    | some w =>
      if isPtr w.ty = false ∧ w.hidden = false ∧ w.init = true ∧ Scope.isStatic G Γ x = true then
        .ok Γ
      else .error s!"the address of {x} is compared, and {x} is not an object of static storage \
        duration that has been assigned (C17 6.2.4p2, 6.5.9p6)"
    | none => .error s!"{x} is not an object"
  | .addrOf lv => do
    let r ← chkLv Γ lv
    if addrOk G r.2 false { const := true } r.1.sub false r.1 then .ok r.2
    else .error s!"the address of a part of {r.1.root} is compared, and {r.1.root} is not an \
      object of static storage duration that has been assigned or one a pointer points to \
      (C17 6.2.4p2, 6.5.9p6)"
  | .decay lv => do
    let r ← chkLv Γ lv
    match r.1.sub with
    | .array te _ =>
      if addrOk G r.2 false { const := true } te true r.1 then .ok r.2
      else .error s!"an array of {r.1.root} is compared, and {r.1.root} is not an object of \
        static storage duration that has been assigned or one a pointer points to, or the array \
        is empty (C17 6.2.4p2, 6.3.2.1p3, 6.5.9p6)"
    | _ => .error s!"{r.1.root} is not an array"
  | _ => .error "a pointer compared that is not in the profile: not one the function holds, a \
      null pointer, or the address of an object of static storage duration or of one a pointer \
      points to (C17 6.5.9p6)"

/-- Check the lvalue `lv` in scope `Γ`: the subobject it designates of
the object it starts from, and the scope after its evaluation. It is the
name of an aggregate; the object a parameter of pointer type points to
(§6.5.3.2p4); a member of a structure or a union such an lvalue
designates (§6.5.2.3p3; `p->f` is `(*p).f`, §6.5.2.3p4); or an element of an array
such an lvalue designates, by a checked index (§6.5.2.1p2: `a[g]` is
`*(a + g)`, and the array is converted to a pointer to its first element,
§6.3.2.1p3); or such an lvalue after an expression that is evaluated
first (§6.5.17p2). -/
def chkLv (Γ : Scope) : Expr → Except String (Place × Scope)
  | .var x => varPlace Γ x
  -- `*p` with the check that `p` is not a null pointer: `1 / (p != 0)` is
  -- undefined where it is (§6.5.5p5), and there the checked semantics
  -- ends the program (`nullGuard`)
  | .deref (.comma (.binop .div .int (.intConst .int 1)
      (.ptrCmp .ne (.load (.pointer _ _) (.var x')) (.nullPtr _))) (.load (.pointer _ _) (.var x))) =>
    -- a pointer to an object of the function designates that object
    -- (`Scope.target`)
    match (if x' = x then Γ.target x else none) with
    | some y => varPlace Γ y
    | none =>
    match Γ.find x with
    | some v =>
      match v.obj with
      | some T =>
        if isPtr v.ty = true ∧ x' = x ∧ v.cnt = none then
          .ok ({ root := x, ty := T, sub := T, off := some 0 }, Γ)
        else .error (if v.mv.isSome then s!"{x} is a pointer that moves, and the check does not know \
            an element that it points to (C17 6.5.6p8)"
          else if v.cnt.isSome then s!"{x} is declared with __counted_by: it may point \
          one past its last element, so its elements are read as {x}[i] (C17 6.5.6p8)"
          else s!"{x} is not a pointer")
      | none => .error s!"{x} is not a pointer to an object of the profile"
    | none => .error s!"{x} is not an object"
  -- `*&lv` is `lv` (§6.5.3.2p3, p4)
  | .deref (.addrOf lv) => chkLv Γ lv
  | .member lv ck tag f => do
    let r ← chkLv Γ lv
    match memberOffset? tenv ck tag f with
    | some (mo, tm) =>
      if r.1.sub = .composite ck tag then
        .ok ({ r.1 with sub := tm, off := r.1.off.map (· + mo) }, r.2)
      else .error s!"a member {f} of an object that is not a {ckName ck} {tag}"
    | none => .error s!"{ckName ck} {tag} has no member {f}"
  -- an element of what a parameter declared with `__counted_by` points
  -- to, by an index checked against its count (`cguard`)
  | .deref (.ptrAdd te (.load (.pointer q U) (.var x)) g) =>
    match mvLv dm tenv Γ (.deref (.ptrAdd te (.load (.pointer q U) (.var x)) g)) with
    | .ok r => .ok r
    | .error _ => do
    let ri ← chkRv Γ g
    -- a parameter with a constant number of elements (`szOf`)
    if Scope.sized dm Γ ri.2 x te g = true then
      .ok ({ root := x, ty := te, sub := te, off := some 0 }, ri.2) else
    -- the pointer is read before the index is evaluated (§6.5.2.1p2)
    match cguard dm g, Γ.find x, ri.2.find x with
    | some (c, kc, true), some v0, some v =>
      if v0.obj = some te ∧ isPtr v0.ty = true ∧ v0.out = false ∧ v0.mv = none ∧ v.cnt = some c ∧
          v.obj = some te ∧ isPtr v.ty = true ∧ v.out = false ∧ ri.2.boundOk (.cnt c kc) = true then
        .ok ({ root := x, ty := te, sub := te, off := some 0 }, ri.2)
      else .error s!"a subscript of {x} that is not checked against the parameter that says \
        how many elements it points to (__counted_by)"
    | _, _, _ => .error s!"a subscript of the pointer {x} that is not in the profile: {x} is not \
      declared with __counted_by, or the index is not checked"
  | .deref (.ptrAdd te (.decay lv) g) => do
    let r ← chkLv Γ lv
    let ri ← chkRv r.2 g
    -- the aggregate as the scope after the index has it
    match r.1.sub, guardBound dm g, sizeAlign dm tenv te, ri.2.find r.1.root with
    | .array te' n, some ub, some (s, _), some w =>
      if te' = te ∧ ub < n ∧ w.obj = some r.1.ty then
        .ok ({ r.1 with sub := te, off := offElem r.1.off (r.2.index dm g) s }, ri.2)
      else .error (s!"an index of {r.1.root} that may be outside the array" ++
        if ub = n then ": it is one past the last element, and only a parameter declared with \
          __counted_by, with the count 0, takes a pointer there (C17 6.5.6p8)" else "")
    | .array _ _, none, _, _ => .error s!"an index of {r.1.root} that is not checked"
    | _, _, _, _ => .error s!"a subscript of {r.1.root} that is not in the profile"
  -- the subobject whose address the elaborator's object holds (`Var.adr`),
  -- `*x` in the rest of the expression that assigned it
  | .deref (.load (.pointer q U) (.var x)) =>
    match Γ.findAdr x with
    | some (.held r) =>
      match Γ.find r.root with
      | some w =>
        if w.obj = some r.ty then .ok (r, Γ) else .error s!"{r.root} is not an object of the profile"
      | none => .error s!"{r.root} is not an object"
    | _ => mvLv dm tenv Γ (.deref (.load (.pointer q U) (.var x)))
  -- an object the expression before the comma has assigned (§6.5.17p2):
  -- so the elaborator designates a member of the value of a call
  -- (§6.5.2.3p3), which it has stored in an object of its own
  | .deref (.comma e (.addrOf lv)) => do
    let r ← chkRv Γ e
    chkLv r.2 lv
  -- the same after several such expressions, as the assignments that give a compound literal
  -- its value (§6.5.2.5p4, p5)
  | .deref (.comma a (.comma b e)) =>
    match mvLv dm tenv Γ (.deref (.comma a (.comma b e))) with
    | .ok r => .ok r
    | .error _ => do
      let r ← chkRv Γ a
      chkAfter r.2 (.comma b e)
  -- an element a pointer that moves points to
  | lv => mvLv dm tenv Γ lv

/-- Check the pointer `e` as expressions that are evaluated for their side effects and then
the address of an lvalue (§6.5.17p2): the subobject it designates, and the scope after it. -/
def chkAfter (Γ : Scope) : Expr → Except String (Place × Scope)
  | .comma a e => do
    let r ← chkRv Γ a
    chkAfter r.2 e
  | .addrOf lv => chkLv Γ lv
  | _ => .error "an lvalue that is not in the profile (pointers)"

/-- Check the lvalue `lv` that designates an object a static pointer points to, or a part of one
(`Scope.far`): the type of the subobject, whether the pointer is to a `const` type (§6.7.3p6), and
the scope after the evaluation. The object is one of static storage duration, all of it assigned
(§6.2.4p3, §6.7.9p10), but the check does not know which. The pointer is checked not to be
null (`nullGuard`): it is evaluated twice then, so its evaluation changes nothing (`still`). -/
def chkFar (Γ : Scope) : Expr → Except String ((CType × Bool) × Scope)
  | .deref (.comma (.binop .div .int (.intConst .int 1) (.ptrCmp .ne e' (.nullPtr _))) e) =>
    if sameE e' e = true ∧ still e = true then do
      let r ← chkRv Γ e
      match r.1 with
      | .ptr q U =>
        if Scope.globsLive G r.2 = true then .ok ((U, q.const), r.2)
        else .error "an object of static storage duration is unassigned where a stored pointer is used"
      | _ => .error "a value that is not a pointer is dereferenced"
    else .error "a pointer is dereferenced that is not checked against the null pointer"
  | .member lv ck tag f => do
    let r ← chkFar Γ lv
    match memberOffset? tenv ck tag f with
    | some (_, tm) =>
      if r.1.1 = .composite ck tag ∧ Scope.globsLive G r.2 = true then .ok ((tm, r.1.2), r.2)
      else .error s!"a member {f} of an object that is not a {ckName ck} {tag}"
    | none => .error s!"{ckName ck} {tag} has no member {f}"
  | .deref (.ptrAdd te (.decay lv) g) => do
    let r ← chkFar Γ lv
    let ri ← chkRv r.2 g
    match r.1.1, guardBound dm g with
    | .array te' n, some ub =>
      if te' = te ∧ ub < n ∧ Scope.globsLive G ri.2 = true then .ok ((te, r.1.2), ri.2)
      else .error "an index of an array a stored pointer leads to that may be outside the array"
    | _, _ => .error "an index of an array a stored pointer leads to that is not checked"
  | .deref (.addrOf lv) => chkFar Γ lv
  -- the object whose address the elaborator's object holds (`Adr.far`)
  | .deref (.load (.pointer _ _) (.var x)) =>
    match Γ.findAdr x with
    | some (.far U ro) =>
      if Scope.globsLive G Γ = true then .ok ((U, ro), Γ)
      else .error "an object of static storage duration is unassigned where a stored pointer is used"
    | _ => .error s!"{x} is dereferenced and is not checked against the null pointer"
  | _ => .error "an lvalue that is not in the profile (pointers)"

end

/-- Check `e` as the address an object of pointer type to `U` qualified
`q` of the function is assigned (§6.5.16.1p1), where it is not a pointer
the function holds (`ptrSrc`): the scope after its evaluation. It is the
address of an object of static storage duration (§6.5.3.2p3) or of a
subobject of one, or of one a pointer the function holds points to, or
such an array converted to a pointer to its first element (§6.3.2.1p3),
maybe converted to add a `const` (§6.3.2.3p2) and take none away
(`addrOk`). A string literal is an array of static storage duration
(§6.4.5p6). -/
def chkAddr (st : Bool) (Γ : Scope) (q : Quals) (U : CType) : Expr → Except String Scope
  | .addrOf (.var x) =>
    match Γ.find x with
    | some w =>
      if objIs w.ty U = true ∧ w.hidden = false ∧ w.init = true ∧
          (q.const = true ∨ w.ro = false) ∧ Scope.isStatic G Γ x = true then .ok Γ
      else .error s!"the address of {x} is assigned to a pointer, and {x} is not an object of \
        static storage duration that has been assigned{if st then "" else
          ", nor an object of the function declared before the pointer, in its block or one \
          around it"}, or it is of another type, or the conversion takes const away \
        (C17 6.2.4p2, 6.5.16.1p1)"
    | none => .error s!"{x} is not an object"
  | .addrOf lv => do
    let r ← chkLv dm tenv funs G dev outs Γ lv
    if addrOk G r.2 st q U false r.1 then .ok r.2
    else .error s!"the address of a part of {r.1.root} is assigned to a pointer, and {r.1.root} \
      is not an object of static storage duration that has been assigned or one a pointer \
      points to, or the part is of another type, or the conversion takes const away \
      (C17 6.2.4p2, 6.5.16.1p1)"
  | .decay lv => do
    let r ← chkLv dm tenv funs G dev outs Γ lv
    if addrOk G r.2 st q U true r.1 then .ok r.2
    else .error s!"an array of {r.1.root} is assigned to a pointer, and {r.1.root} is not an \
      object of static storage duration that has been assigned or one a pointer points to, or \
      the array is empty or of another type, or the conversion takes const away \
      (C17 6.2.4p2, 6.3.2.1p3, 6.5.16.1p1)"
  | .cast src dst e =>
    if dst = .pointer q U ∧ constKept src q = true then chkAddr st Γ q U e
    else .error "a conversion of a pointer that takes const away or changes the type it points \
      to (C17 6.5.16.1p1)"
  | _ => .error "a pointer that is not in the profile is assigned: one that does not point to \
      an object the function holds a pointer to, or to an object of static storage duration \
      (C17 6.5.16.1p1)"

/-- Check `e` as a static pointer (`Scope.stored`) to `U` qualified `q`: null or to an object of
static storage duration, where every object of static storage duration is assigned after its
evaluation (`Scope.globsOk`), or, for the value a function returns (`ret`), to a function. The scope after its
evaluation. -/
def chkPtrCall (ret : Bool) (Γ : Scope) (q : Quals) (U : CType) (e : Expr) : Except String Scope := do
  let r ← chkRv dm tenv funs G dev outs Γ e
  if r.1.goes q U = true ∧ Scope.globsOk G r.2 = true ∧ (ret = true ∨ isFn U = false) then .ok r.2
  else .error (if isFn U = true ∧ ret = false then "a pointer to a function is assigned to a parameter, or to an \
      object whose address is taken (C17 6.5.16.1p1)"
    else "a pointer that a call returns or that is stored points to another type, or the conversion \
      takes const away (C17 6.5.16.1p1), or an object of static storage duration is unassigned after it")

/-- Check `e` as the pointer an object of pointer type to `U` qualified
`q` of the function is assigned (§6.5.16.1p1): one the function holds or
a null pointer (`ptrSrc`), the pointer a call returns (`chkPtrCall`), or
an address `chkAddr` takes. The scope after its evaluation. -/
def chkPtrSet (Γ : Scope) (q : Quals) (U : CType) (e : Expr) : Except String Scope :=
  if ptrSrc Γ q U e = true then .ok Γ
  else if Γ.stored e then chkPtrCall dm tenv funs G dev outs false Γ q U e
  else chkAddr dm tenv funs G dev outs false Γ q U e

/-- Check `e` as the pointer to `U` qualified `q` a function returns
(§6.8.6.4p3): a null pointer (§6.3.2.3p3), the address of an object of
static storage duration or of a part of one (`chkAddr` with `st`), or
what a call returns (`chkPtrCall`). So it is a null pointer or one to an
object of static storage duration, which lives as long as the program
(§6.2.4p3), whatever the caller does with it. The scope after its
evaluation. -/
def chkRetPtr (Γ : Scope) (q : Quals) (U : CType) (e : Expr) : Except String Scope :=
  if Γ.stored e then chkPtrCall dm tenv funs G dev outs true Γ q U e else
  match e with
  | .nullPtr _ => .ok Γ
  | .load (.pointer _ _) (.var x) => .error s!"the pointer {x} is returned, which may point to \
      an object of the caller or of the function (C17 6.2.4p2): only a null pointer or the \
      address of an object of static storage duration is returned"
  | _ => chkAddr dm tenv funs G dev outs true Γ q U e

/-- Check the controlling expression of a loop, if it has one: the scope
after its evaluation (§6.8.5p2). -/
def chkCond (Γ : Scope) : Option Expr → Except String Scope
  | some c => do
    let rc ← chkRv dm tenv funs G dev outs Γ c
    if rc.1.isInt then .ok rc.2 else .error "controlling expression of the wrong type"
  | none => .ok Γ

/-- Check the way from the end of the body of a `for` statement, reached
with the flow `f`, back to its controlling expression, through its third
expression if it has one (§6.8.5.3p1). The loop was checked from `Γ`. -/
def chkStep (Γ : Scope) : Option Expr → Flow → Except String Unit
  | some st, some Γs => do
    let rs ← chkRv dm tenv funs G dev outs Γs st
    Flow.back Γ (some rs.2)
  | none, f => Flow.back Γ f
  | some _, none => .ok ()

/-- The scope after an iteration of a loop the check follows, with the
counter `vi` again, which had the value `K` in the iteration
(`Var.pin`): the counter has to be as it was. -/
def unpin (vi : Var) (K : Int) (Δ : Scope) : Except String Scope :=
  if Δ.find vi.name = some (vi.pin K) then .ok ((Δ.forget vi.name).put vi.name vi)
  else .error s!"the counter {vi.name} of a loop is not as it was"

/-- The flow after an iteration, with the counter again (`unpin`). -/
def unpinF (vi : Var) (K : Int) : Flow → Except String Flow
  | none => .ok none
  | some Δ => (unpin vi K Δ).map some

/-- Whether the scope `Γ` a loop is checked from (`Scope.loopHead`) says no more than
the one it is entered with. -/
def headOk (Γ Γ0 : Scope) : Except String Unit :=
  if Γ = Γ0 ∨ Scope.le Γ Γ0 = true then .ok () else .error "the scopes of a loop differ"

/-- How many iterations of a loop the check follows at most. -/
def unrollMax : Nat := 1024

/-- A body of a loop the check follows that no `goto` leaves. -/
def noGotos (o : Out) : Except String Unit :=
  if o.gotos = [] then .ok () else .error "a goto leaves a loop the check follows"

/-- Check the iterations of `for (; c; st) body` one by one, from the
scope `Γ`, where the counter `vi` has the value `K` (§6.8.5.3p1). In an
iteration the counter is a count of that value (`Var.pin`), which the
controlling expression and the body read and do not assign; the check
knows the value of the controlling expression (`Scope.eval`), so it knows
whether the body is executed (§6.8.5p4), and an element of an array the
counter indexes is one the check knows (`Scope.index`). The third
expression then gives the counter its next value (`stepVal`). `body`
checks the body; `b` bounds the iterations. -/
def unroll (body : Scope → Except String Out) (c st : Expr) (vi : Var) :
    Nat → Scope → Int → Except String Out
  | 0, _, _ => .error "a loop with more iterations than the check follows"
  | b + 1, Γ, K =>
    if Γ.find vi.name = some vi then
      match Scope.eval dm (Γ.put vi.name (vi.pin K)) c with
      | some (_, C) => do
        let rc ← chkRv dm tenv funs G dev outs (Γ.put vi.name (vi.pin K)) c
        if rc.1.isInt then
          if C = 0 then do
            let Δ ← unpin vi K rc.2
            .ok { norm := some Δ }
          else do
            let ob ← body rc.2
            let _ ← noGotos ob
            let brk ← unpinF vi K ob.brk
            let rets ← ob.rets.mapM (unpin vi K)
            let f ← Flow.meet ob.norm ob.cont
            match f with
            | none => .ok { norm := brk, rets }
            | some Γs => do
              let Γs' ← unpin vi K Γs
              match stepVal dm vi.name vi.kind K st with
              | some K' => do
                let rs ← chkRv dm tenv funs G dev outs Γs' st
                let o ← unroll body c st vi b rs.2 K'
                let n ← Flow.meet o.norm brk
                .ok { norm := n, rets := rets ++ o.rets }
              | none => .error "the third expression of a loop is not one the check follows"
        else .error "controlling expression of the wrong type"
      | none => .error "a loop whose controlling expression the check does not know"
    else .error s!"the counter {vi.name} of a loop is not as it was"

/-- Check `x = e0; for (; c; st) body` from the scope `Γ`, following the
iterations of the loop (`unroll`) where the check knows the value of `e0`
and `x` is an integer object of the function that is not const, of the
type `k`. -/
def loopFrom (body : Scope → Except String Out) (k : IntKind) (x : Ident) (e0 c st : Expr)
    (Γ : Scope) : Except String Out := do
  let r ← chkRv dm tenv funs G dev outs Γ (.assign (.int k) (.var x) e0)
  match Scope.eval dm Γ e0, Γ.scalar x, Scope.find (r.2.take (r.2.length - G.length)) x with
  | some (_, K), some vx, some vi =>
    if vx.ro = false ∧ vx.kind = k ∧ vi.agg = none ∧ vi.kind = k ∧ vi.ro = false ∧
        vi.fix = false ∧ vi.cnt = none ∧ vi.val = none then
      unroll dm tenv funs G dev outs body c st vi unrollMax r.2 (dm.convert k K)
    else .error s!"{x} is not a counter the check follows"
  | _, _, _ => .error s!"{x} is not a counter the check follows"

/-- Whether the scope has an array or a structure of the function of which something is
unassigned. -/
def Scope.partly (Γ : Scope) : Bool :=
  Γ.any fun w => !w.init && w.agg.any fun T => !isPtr T

/-- Whether the check follows the loop with the body `body` iteration by iteration before it tries the rule
for any loop (`loopFrom`): a pointer moves, or the body names an object other than the counter `x` that is not
assigned, or not all of it, or a pointer to one (`Var.tgt`). Otherwise there is nothing to learn from the iterations. -/
def Scope.follows (Γ : Scope) (x : Ident) (body : Stmt) : Bool :=
  Γ.any fun w => w.mv.isSome || (!w.init && w.name != x &&
    stmtAny (fun e => match e with | .var x => x == w.name | _ => false) body)

/-- The scope after the third expression of a `for` statement, if it has one (§6.8.5.3p1). -/
def chkThird (Γ : Scope) : Option Expr → Except String Scope
  | some e => do .ok (← chkRv dm tenv funs G dev outs Γ e).2
  | none => .ok Γ

/-- Whether the comparison `c` of two pointers holds, if the check knows it (`mvKnow`). -/
def Scope.known (Γ : Scope) : Expr → Option Bool
  | .ptrCmp op a b => mvKnow dm tenv Γ op a b
  | _ => none

/-- Check the iterations of a loop with the controlling expression `c`, the third
expression `st`, if it has one, and a body that `body` checks, one by one from the scope
`Γ` (§6.8.5p4), where `c` compares two pointers that the check knows the places of
(`mvKnow`). So an element that is assigned through a pointer that moves, `*p = v` or
`*p++ = v`, is one the check knows. `b` bounds the iterations. -/
def follow (body : Scope → Except String Out) (c : Expr) (st : Option Expr) : Nat → Scope → Except String Out
  | 0, _ => .error "a loop with more iterations than the check follows"
  | b + 1, Γ =>
    match Γ.known dm tenv c with
    | some d => do
      let rc ← chkRv dm tenv funs G dev outs Γ c
      if d = true then do
        let ob ← body rc.2
        let _ ← noGotos ob
        let f ← Flow.meet ob.norm ob.cont
        match f with
        | none => .ok { norm := ob.brk, rets := ob.rets }
        | some Γs => do
          let Γ' ← chkThird dm tenv funs G dev outs Γs st
          let o ← follow body c st b Γ'
          let n ← Flow.meet o.norm ob.brk
          .ok { norm := n, rets := ob.rets ++ o.rets }
      else .ok { norm := some rc.2 }
    | none => .error "a loop whose controlling expression the check does not know"

mutual

/-- Check the statement `s` of a function returning `ret`, in scope `Γ`:
how control leaves it. `P` has the `goto`s the check has met before `s`
whose labels it has not yet met, with the scope each arrives with
(§6.8.6.1). -/
def chkStmt (ret : Ty) (P : List (Ident × Scope)) (Γ : Scope) : Stmt → Except String Out
  | .skip => .ok { norm := some Γ }
  -- an object of pointer type of the function, not one of `__counted_by`,
  -- assigned a pointer that points to an object of its type or a null
  -- pointer (§6.5.16.1p1, `ptrSrc`): a statement, so no expression
  -- changes what a pointer of the function points to (`FrameS`)
  | .expr e =>
    match ptrSet Γ e with
    -- the address of an object of the function deeper in the scope
    -- (`ownAt`), which the object then holds (`Scope.point`)
    | some (x, q, U, rhs) =>
      -- a pointer that moves
      match mvSet dm tenv Γ x q U rhs with
      | some Δ => .ok { norm := some Δ }
      | none =>
      match ownAt G Γ x q U rhs with
      | some a => .ok { norm := some ((Γ.forget x).point x a) }
      | none => do
      -- the address of an object of static storage duration, or into what
      -- a pointer the function holds points to (`chkAddr`)
      let Δ ← chkPtrSet dm tenv funs G dev outs Γ q U rhs
      match Scope.find (Γ.take (Γ.length - G.length)) x,
          Scope.find (Δ.take (Δ.length - G.length)) x with
      | some _, some w =>
        if w.agg = some (.pointer q U) ∧ w.ro = q.const ∧ w.cnt = none ∧ w.out = false ∧
            w.fn = false then
          .ok { norm := some ((Δ.forget x).assign x) }
        else .error (if w.out = true then s!"{x} is an out-parameter and is assigned"
          else if w.fn = true then s!"{x} is a pointer to a function and is assigned"
          else if w.mv ≠ none then
          s!"{x} is a pointer that moves and is assigned one that the check does not follow: it \
            follows an array that the function names, or a part of one at a constant place, a \
            parameter declared with __counted_by, and another pointer that moves, a constant \
            number of elements on (C17 6.5.6p8)"
          else if w.cnt = none then
          s!"{x} is assigned a pointer that is not in the profile: one that does not point to an \
            object the function holds a pointer to, or to an object of another type, or that \
            takes const away (C17 6.5.16.1p1)"
          else s!"{x} is declared with __counted_by and is assigned")
      | _, _ => .error s!"{x} is not an object of pointer type of the function"
    | none => do
      let r ← chkRv dm tenv funs G dev outs Γ e
      .ok { norm := some r.2 }
  | .seq s1 s2 =>
    let gen : Except String Out := do
      let o1 ← chkStmt ret P Γ s1
      match o1.norm, namedFree s2 with
      | none, true => Out.catch (.seq s1 s2) o1
      | f, _ => do
        -- `s2` is checked even if `s1` does not complete, where a `goto`
        -- may jump into it; the `goto`s of `s1` to its labels arrive there
        let o2 ← chkStmt ret (P ++ o1.gotos.filter fun g => s2.hasLabel (.named g.1))
          (f.getD Γ) s2
        Out.catch (.seq s1 s2)
          { norm := o2.norm, brk := ← Flow.meet o1.brk o2.brk,
            cont := ← Flow.meet o1.cont o2.cont, gotos := o1.gotos ++ o2.gotos,
            labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets }
    -- a loop the check follows iteration by iteration (`loopFrom`), else
    -- as any other; or the other way round (`Scope.follows`)
    match s1, s2 with
    | .expr (.assign (.int k) (.var x) e0), .for (some c) (some st) body =>
      if namedFree body then
        if Γ.follows x body then
          match loopFrom dm tenv funs G dev outs (fun Δ => chkStmt ret [] Δ body) k x e0 c st Γ with
          | .ok o => .ok o
          | .error _ => gen
        else
          match gen with
          | .ok o => .ok o
          | .error e =>
            match loopFrom dm tenv funs G dev outs (fun Δ => chkStmt ret [] Δ body) k x e0 c st Γ with
            | .ok o => .ok o
            | .error _ => .error e
      else gen
    | _, _ => gen
  | .ite c s1 s2 => do
    let rc ← chkRv dm tenv funs G dev outs Γ c
    if rc.1.isInt then do
      let o1 ← chkStmt ret P rc.2 s1
      let o2 ← chkStmt ret (P ++ o1.gotos.filter fun g => s2.hasLabel (.named g.1)) rc.2 s2
      Out.catch (.ite c s1 s2)
        { norm := ← Flow.meet o1.norm o2.norm, brk := ← Flow.meet o1.brk o2.brk,
          cont := ← Flow.meet o1.cont o2.cont, gotos := o1.gotos ++ o2.gotos,
          labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets }
    else .error "controlling expression of the wrong type"
  | .while c body =>
    let gen : Except String Out := do
      let Γ0 := Γ
      let Γ := Γ0.loopHead (fun Γ => do
        let rc ← chkRv dm tenv funs G dev outs Γ c
        let ob ← chkStmt ret P rc.2 body
        Flow.meet ob.norm ob.cont) 8
      headOk Γ Γ0
      let rc ← chkRv dm tenv funs G dev outs Γ c
      if rc.1.isInt then do
        let ob ← chkStmt ret P rc.2 body
        Flow.back Γ ob.norm
        Flow.back Γ ob.cont
        .ok { norm := ← Flow.meet (some rc.2) ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
      else .error "controlling expression of the wrong type"
    -- a loop that assigns what is unassigned, followed iteration by iteration
    if namedFree body && Γ.partly then
      match follow dm tenv funs G dev outs (fun Δ => chkStmt ret [] Δ body) c none unrollMax Γ with
      | .ok o => .ok o
      | .error _ => gen
    else gen
  | .doWhile body c => do
    let Γ0 := Γ
    let Γ := Γ0.loopHead (fun Γ => do
      let ob ← chkStmt ret P Γ body
      match ← Flow.meet ob.norm ob.cont with
      | some Γk => do .ok (some (← chkRv dm tenv funs G dev outs Γk c).2)
      | none => .ok none) 8
    headOk Γ Γ0
    let ob ← chkStmt ret P Γ body
    match ← Flow.meet ob.norm ob.cont with
    | none => .ok { norm := ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
    | some Γk => do
      let rc ← chkRv dm tenv funs G dev outs Γk c
      if rc.1.isInt then do
        Flow.back Γ (some rc.2)
        .ok { norm := ← Flow.meet (some rc.2) ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
      else .error "controlling expression of the wrong type"
  | .for cond step body =>
    let gen : Except String Out := do
      let Γ0 := Γ
      let Γ := Γ0.loopHead (fun Γ => do
        let Γc ← chkCond dm tenv funs G dev outs Γ cond
        let ob ← chkStmt ret P Γc body
        match step, ← Flow.meet ob.norm ob.cont with
        | some st, some Γs => do .ok (some (← chkRv dm tenv funs G dev outs Γs st).2)
        | _, f => .ok f) 8
      headOk Γ Γ0
      let Γc ← chkCond dm tenv funs G dev outs Γ cond
      let ob ← chkStmt ret P Γc body
      -- the flow into the third expression, and from it back to the second
      let f ← Flow.meet ob.norm ob.cont
      chkStep dm tenv funs G dev outs Γ step f
      match cond with
      | some _ => .ok { norm := ← Flow.meet (some Γc) ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
      | none => .ok { norm := ob.brk, gotos := ob.gotos, labs := ob.labs, rets := ob.rets }
    match cond with
    | some c =>
      if namedFree body && Γ.partly then
        match follow dm tenv funs G dev outs (fun Δ => chkStmt ret [] Δ body) c step unrollMax Γ with
        | .ok o => .ok o
        | .error _ => gen
      else gen
    | none => gen
  | .break => .ok { norm := none, brk := some Γ }
  | .continue => .ok { norm := none, cont := some Γ }
  | .return none =>
    if ret = .void then
      if Scope.globsOk G Γ then .ok { norm := none, rets := [Γ] }
      else .error "an object of static storage duration is unassigned at a return"
    else .error "return without a value in a function that returns one (C17 6.8.6.4p1)"
  -- a pointer: null or to an object of static storage duration
  -- (`chkRetPtr`)
  | .return (some e) =>
    match ret with
    | .ptr q U => do
      let Δ ← chkRetPtr dm tenv funs G dev outs Γ q U e
      if Scope.globsOk G Δ then .ok { norm := none, rets := [Δ] }
      else .error "an object of static storage duration is unassigned at a return"
    | _ => do
      let r ← chkRv dm tenv funs G dev outs Γ e
      if r.1 = ret ∧ ret ≠ .void then
        if Scope.globsOk G r.2 then .ok { norm := none, rets := [r.2] }
        else .error "an object of static storage duration is unassigned at a return"
      else .error "return of a value of another type (C17 6.8.6.4p1)"
  | .block decls body => do
    let vs ← declVars dm tenv false decls
    let vs := moveVars dm tenv Γ body (cellsIn outs.stat funs G Γ body decls) vs
    let o ← chkStmt ret (P.map fun g => (g.1, vs ++ g.2)) (vs ++ Γ) body
    .ok (o.pop decls.length vs)
  -- §6.2.4p6: an object of the function whose declaration is reached; the
  -- objects of static storage duration are the last entries of the scope
  | .uninit x t =>
    match Scope.find (Γ.take (Γ.length - G.length)) x with
    | some v =>
      match v.agg with
      | none =>
        if t = .int v.kind ∧ v.init = false ∧ v.ro = false then .ok { norm := some (Γ.forget x) }
        else .error s!"the declaration of {x} is reached again"
      | some T =>
        if (t = T ∧ isPtr T = false ∨ cellOf t = some T) ∧ v.init = false ∧ v.done = [] ∧ v.ro = false then
          .ok { norm := some (Γ.forget x) }
        else if t = T ∧ isPtr T = true ∧ v.init = false ∧ v.out = false ∧ v.fn = false ∧
            v.tgt = none then
          .ok { norm := some (Γ.forget x) }
        else .error s!"the declaration of {x} is reached again"
    | none =>
      -- the elaborator's object for an address, of which the check knows nothing
      if Scope.findAdr (Γ.take (Γ.length - G.length)) x = some .free ∧ t = .pointer {} .void then .ok { norm := some Γ }
      else .error s!"object {x} is not in the profile"
  -- a label does nothing where control reaches it (§6.8.1p4); a statement
  -- with a named label is checked from what every way to it has (`entryOf`),
  -- and a `goto` inside it to its label runs it again (`Out.catch`)
  | .labeled l s =>
    match l with
    | .named x => do
      let e ← entryOf P x Γ
      let os ← chkStmt ret P e s
      Out.catch (.labeled l s) { os with labs := (x, some e) :: os.labs }
    | _ => chkStmt ret P Γ s
  -- §6.8.4.2: control jumps to one of the labels of the body, or past the
  -- body if no label matches and there is no `default`; a `break` in the
  -- body ends the `switch`
  | .switch _ e body => do
    let r ← chkRv dm tenv funs G dev outs Γ e
    match r.1 with
    | .int k =>
      if body.caseLabels.all (fun c => decide (dm.inRange k c)) ∧ namedFree body then do
        let o0 : Out := { norm := if body.hasLabel .defaultCase then none else some r.2 }
        let o ← (switchLabels body).foldlM (init := o0) fun acc l => do
          let ol ← chkJump ret l r.2 body
          acc.join ol
        .ok { norm := ← Flow.meet o.norm o.brk, cont := o.cont, gotos := o.gotos, rets := o.rets }
      else .error "a case constant outside the type of the controlling expression (C17 6.8.4.2p5), \
        or a named label in the body of a switch"
    | _ => .error "controlling expression of the wrong type"
  -- §6.8.6.1: control jumps to the label, which a statement around catches
  | .goto l => .ok { norm := none, gotos := [(l, Γ)] }

/-- Check the statement `s` entered by a jump to its label `l` (§6.8.4.2p5,
`execStmt` with a target). The profile has the labels of a `switch` in the
compound statement that is its body, or in a compound statement of that
one, and not inside a loop or a selection statement, and no named label
there. The objects of a block entered so are unassigned (§6.8.4.2p7,
§6.2.4p6). -/
def chkJump (ret : Ty) (l : Label) (Γ : Scope) : Stmt → Except String Out
  | .seq s1 s2 =>
    if s1.hasLabel l then do
      let o1 ← chkJump ret l Γ s1
      match o1.norm with
      | none => .ok o1
      | some Γ1 => do
        let o2 ← chkStmt ret [] Γ1 s2
        .ok { norm := o2.norm, brk := ← Flow.meet o1.brk o2.brk, cont := ← Flow.meet o1.cont o2.cont,
              gotos := o1.gotos ++ o2.gotos, labs := o1.labs ++ o2.labs, rets := o1.rets ++ o2.rets }
    else chkJump ret l Γ s2
  | .labeled l' s => if l' == l then chkStmt ret [] Γ s else chkJump ret l Γ s
  | .block decls body => do
    let vs ← declVars dm tenv false decls
    let vs := moveVars dm tenv Γ body (cellsIn outs.stat funs G Γ body decls) vs
    let o ← chkJump ret l (vs ++ Γ) body
    .ok (o.pop decls.length vs)
  | _ => .error "a case label inside a loop or a selection statement is not in the profile"

end

/-- Whether the objects of static storage duration are assigned where
control reaches the end of a function. -/
def chkEnd : Flow → Bool
  | some Δ => Scope.globsOk G Δ
  | none => true

/-- Check a function definition (§6.9.1). Its parameters are in scope
inside the objects of static storage duration (§6.2.1p4). -/
def chkFun (main : Ident) (fd : FunDef) : Except String Unit := do
  let some ret := Ty.ofCType fd.ret
    | .error s!"{fd.name}: the return type {fd.ret} is not in the profile"
  if !decide (fd.params.map (·.1)).Nodup then
    .error s!"{fd.name}: two parameters have one name (C17 6.9.1p6)"
  let ps ← (declVars dm tenv true fd.params).mapError fun e => s!"{fd.name}: {e}"
  let ps := ps.map (Var.count fd.counts)
  if !countsOk fd.counts ps then
    .error s!"{fd.name}: __counted_by is for a parameter of pointer type, with a parameter of \
      an integer type the target has in a register as its count"
  if !outsOk dm tenv (outs fd.name) ps then
    .error s!"{fd.name}: an out-parameter that is not a pointer to an object of the profile \
      that is not const, or that is declared with __counted_by"
  let ps := ps.map (Var.outify (outs fd.name))
  let ps := moveParams dm tenv fd.counts fd.body (outs.stat fd.name) ps
  let o ← (chkStmt dm tenv funs G dev outs ret [] (Scope.placeLin (ps ++ G)) fd.body).mapError fun e => s!"{fd.name}: {e}"
  if o.brk.isSome || o.cont.isSome then
    .error s!"{fd.name}: break or continue outside a loop (C17 6.8.6.2p1, 6.8.6.3p1)"
  if !o.gotos.isEmpty then
    .error s!"{fd.name}: a goto to a label the function does not have (C17 6.8.6.1p1)"
  if !chkEnd G o.norm then
    .error s!"{fd.name}: an object of static storage duration is unassigned at the end"
  if !(o.norm.all (Scope.outsDone dm tenv (outs fd.name)) &&
      o.rets.all (Scope.outsDone dm tenv (outs fd.name))) then
    .error s!"{fd.name}: the function may return before it has assigned what an out-parameter \
      points to"
  -- reaching the closing brace of `main` returns 0 (§5.1.2.2.3)
  if o.norm.isSome && ret != .void && !(fd.name == main && ret == .int .int) then
    .error s!"{fd.name}: control may reach the end of the function without a return (C17 6.9.1p12)"

end

/-- Whether the initialiser `i` is one the profile has for an object of static storage duration
of the type `T`: a value for a whole integer object of it, or for an object of pointer type in it a
null pointer (§6.3.2.3p3), whose bytes are zero, or an address (§6.6p9, `globPtrOk`). -/
def initOk (dm : DataModel) (tenv : TypeEnv) (T : CType) : InitItem → Bool
  | .int off k x => leafKind dm tenv depth T off == some k ||
      ((leafPtr dm tenv depth T off).isSome && decide (x = 0 ∧ dm.sizeOf k = dm.sizeofPointer))
  | .addr off _ _ => (leafPtr dm tenv depth T off).isSome

/-- The type of the object of the profile for an object of static storage duration of the type
`t`: for one of pointer type that of a cell (`cellTy`). -/
def globTy (t : CType) : CType := (cellOf t).getD t

/-- The object of the profile for an object of static storage duration
(§6.2.4p3): of integer type or an aggregate of the profile (`okType`), or of pointer type, which is
a cell (`cellTy`); with no initialiser (§6.7.9p10: it is zero, and a pointer is a null pointer) or
those of the profile (`initOk`). It is assigned from the start, and if it is `const`
it stays as it is (§6.7.3p6). -/
def globVar (dm : DataModel) (tenv : TypeEnv) (g : GlobalVar) : Except String Var :=
  match g.ty with
  | .int k =>
    if g.init.all (fun i => match i with
        | .int off k' _ => decide (off = 0 ∧ k' = k)
        | _ => false) then
      .ok { name := g.name, kind := k, init := true, ro := g.readOnly }
    else .error s!"{g.name}: an initialiser that is not in the profile"
  | t =>
    -- of type `void *` and without an initialiser: the check knows nothing of what
    -- it holds, as of the elaborator's object for an address (`Var.adr`), and no rule reads it
    if t = .pointer {} .void ∧ g.readOnly = false ∧ g.init = [] then
      .ok { name := g.name, kind := .int, init := false, adr := some .free }
    else if okType dm tenv depth (globTy t) = true ∧ smallTy dm tenv (globTy t) = true then
      if g.init.all (initOk dm tenv (globTy t)) then
        .ok { name := g.name, kind := .int, init := true, agg := some (globTy t), ro := g.readOnly }
      else .error s!"{g.name}: an initialiser that is not in the profile"
    else .error s!"object {g.name} of type {t} is not in the profile"

/-- The scope of a list of objects of static storage duration (§6.2.1p4),
in the order of the list. -/
def globVars (dm : DataModel) (tenv : TypeEnv) : List GlobalVar → Except String Scope
  | [] => .ok []
  | g :: gs => do
    let v ← globVar dm tenv g
    let Γ ← globVars dm tenv gs
    .ok (v :: Γ)

/-- Whether each address in the initialisers of an object of static storage duration (`globVar`)
is that of an object of the type that the object of pointer type at that offset points
to (§6.7.9p11, §6.5.16.1p1): an object of static storage duration
of the scope `G`, or a part of one at the offset of a subobject of
that type (`subAt`), and not a `const` object unless the pointer points
to a `const` type (§6.3.2.3p2). It lives as long as the program
(§6.2.4p3). Or it is that of a function of the program of that type (§6.3.2.1p4), without parameters declared
with `__counted_by`. -/
def globPtrOk (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (G : Scope) (g : GlobalVar) : Bool :=
  g.init.all fun i =>
    match i with
    | .addr off x d =>
      match leafPtr dm tenv depth (globTy g.ty) off, G.find x with
      | some (q, U), some w => !isPtr w.ty && !w.hidden && subAt dm tenv depth w.ty d U && (q.const || !w.ro)
      | some (_, U), none =>
        decide (d = 0) && G.all (fun w => w.name != x) &&
          (match funs.find? (fun fd => fd.name == x) with
            | some fd => decide (fd.type = U ∧ fd.counts = [])
            | none => false)
      | _, _ => false
    | _ => true

/-- The objects of static storage duration of a program, as a scope: the
last one first, as start-up lists them (`startup`). -/
def globScope (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (gs : List GlobalVar) : Except String Scope := do
  let G ← globVars dm tenv gs.reverse
  match gs.find? (fun g => !globPtrOk dm tenv funs G g) with
  | some g => .error s!"{g.name} is initialised with an address that is not that of an object \
      of static storage duration of the type it points to, nor that of a function of that type without counted parameters, \
      or that takes const away (C17 6.7.9p11, 6.5.16.1p1)"
  | none => .ok G

/-- The structure and union types of a program (§6.7.2.1), laid out one
after the other, as start-up lays them out (`startup`). -/
def typeEnv (dm : DataModel) (cs : List CompositeDef) : Except String TypeEnv :=
  cs.foldlM (init := ([] : TypeEnv)) fun env d =>
    match TypeEnv.define dm env d with
    | some env' => .ok env'
    | none => .error s!"invalid composite definition {d.tag}"

/-- The types of the objects that are declared without an initializer in the statement (§6.2.4p6). -/
def blankTypes : Stmt → List CType
  | .uninit _ t => [t]
  | .seq a b | .ite _ a b => blankTypes a ++ blankTypes b
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b | .labeled _ b | .switch _ _ b => blankTypes b
  | _ => []

/-- Whether an object of the type `U` is a part of one of the type `t`, or all of it. -/
def hasPart (tenv : TypeEnv) (U : CType) : Nat → CType → Bool
  | 0, _ => false
  | n + 1, t => t == U || match t with
    | .array e _ => hasPart tenv U n e
    | .composite k tag => match tenv.find? k tag with
      | some ci => ci.decl.members.any fun m => hasPart tenv U n m.ty
      | none => false
    | _ => false

/-- The parameters of `fd` that may be out-parameters (`Var.outify`):
of pointer type (§6.7.6.1) to a type of the profile that is not `const`
(§6.7.3p6), and not declared with `__counted_by`. One to a type with many scalars only
if an object without an initializer has such a part (`ts` are the types of those):
to follow what is assigned of it takes long, and is needed for such an object only. -/
def outCands (dm : DataModel) (tenv : TypeEnv) (ts : List CType) (fd : FunDef) : List Ident :=
  fd.params.filterMap fun p =>
    match p.2 with
    | .pointer q U =>
      if !q.const && !fd.counts.any (fun r => r.1 == p.1) && okPte dm tenv U &&
          (leafCount tenv depth U ≤ 64 || ts.any (hasPart tenv U depth)) then some p.1
      else none
    | _ => none

/-- The out-parameters of each function of a program, as the check finds
them: each parameter that may be one (`outCands`) with which, alone,
the function passes the check, with the other functions taken to have
those found so far. The search starts from every parameter that may be
one and drops those with which the function does not pass, until none
is dropped, so that a function may pass its out-parameter on to one of
another function, or of itself. The argument for such a parameter (§6.5.2.2p4) may then be the
address of an object that is not assigned (§6.3.2.1p2). A table (`statIn` looks into it), not a function, which would
make this search again at each call. -/
def outsOf (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (G : Scope)
    (dev : Nat → Nat → Bool) (quiet : Ident → Bool) (stat : Ident → List Ident) (main : Ident) :
    List (Ident × List Ident) :=
  let step (M : List (Ident × List Ident)) : List (Ident × List Ident) :=
    funs.map fun fd =>
      (fd.name, ((M.lookup fd.name).getD []).filter fun x =>
        match chkFun dm tenv funs G dev
            { outs := fun g => if g == fd.name then [x] else (M.lookup g).getD [], quiet, stat } main fd with
        | .ok () => true
        | .error _ => false)
  let rec iter : Nat → List (Ident × List Ident) → List (Ident × List Ident)
    | 0, M => M
    | k + 1, M =>
      let M' := step M
      if M' == M then M else iter k M'
  let ts := funs.flatMap fun fd => blankTypes fd.body
  let M0 := funs.map fun fd =>
    (fd.name, (outCands dm tenv ts fd).filter fun x => !(stat fd.name).contains x)
  iter ((M0.map fun r => r.2.length).sum + 1) M0

/-- The parameters of `fd` are of integer or structure types. -/
def plainParams (fd : FunDef) : Bool := fd.params.all fun p => !isPtr p.2

/-- The functions of a program that leave the elaborator's object for an
address alone, as the check finds them: of those that compute an operator of
the source (`Safe.ownFun`), the ones that pass the check in a scope where
nothing may assign that object (`Scope.lock`), with only each other to call.
-/
def quietOf (dm : DataModel) (tenv : TypeEnv) (funs : List FunDef) (G : Scope)
    (dev : Nat → Nat → Bool) (main : Ident) : List FunDef :=
  let rec iter : Nat → List FunDef → List FunDef
    | 0, _ => []
    | k + 1, fs =>
      let M := outsOf dm tenv fs G.lock dev (fun _ => false) (fun _ => []) main
      let fs' := fs.filter fun fd =>
        match chkFun dm tenv fs G.lock dev { outs := statIn M, calls := false } main fd with
        | .ok () => true
        | .error _ => false
      if fs'.length = fs.length then fs else iter k fs'
  let fs := funs.filter fun fd => ownFun fd.name
  iter (fs.length + 1) fs

/-- Check a program for target `t`: its objects of static storage
duration and its functions are in the profile, their names are distinct
(§6.9p3, §6.9p5), and `main` is `int main(void)` (§5.1.2.2.1). The
accesses to device registers it may make are those `dev` allows: `dev a s`
for an access of `s` bytes at `a`; by default none. For a platform the
platform's devices (`inDevice`) are the ones to give. The theorem of the
profile is proved from this check. -/
def checkCore (t : safecc.Target) (prog : Program) (dev : Nat → Nat → Bool := fun _ _ => false) :
    Except String Unit := do
  let tenv ← typeEnv t.dataModel prog.composites
  let G ← globScope t.dataModel tenv prog.funs prog.globals
  if !decide (prog.globals.map (·.name)).Nodup then
    .error "two objects of static storage duration have one name"
  if !decide (prog.funs.map (·.name)).Nodup then
    .error "two functions have one name"
  let Q := quietOf t.dataModel tenv prog.funs G dev prog.main
  let quiet : Ident → Bool := fun g => Q.any fun fd => fd.name == g && plainParams fd
  let S := statsOf prog.funs G
  let stat := statIn S
  let M := outsOf t.dataModel tenv prog.funs G dev quiet stat prog.main
  match prog.funs.forM (chkFun t.dataModel tenv prog.funs G dev { outs := statIn M, quiet, stat } prog.main) with
  | .ok () => pure ()
  | .error e =>
    (prog.funs.forM (chkFun t.dataModel tenv prog.funs G dev { outs := fun _ => [], quiet, stat }
      prog.main)).mapError fun _ => e
  match prog.funs.find? (fun fd => fd.name == prog.main) with
  | some fd =>
    if fd.type = mainType then .ok () else .error "main is not int main(void) (C17 5.1.2.2.1)"
  | none => .error "the program has no main function"

/-- Check a program for target `t`: `checkCore`, and no unsequenced side
effects (§6.5p2, `seqProg`), which make the program mean in the semantics
what it means in C. The proof does not need the second. -/
def check (t : safecc.Target) (prog : Program) (dev : Nat → Nat → Bool := fun _ _ => false) :
    Except String Unit := do
  checkCore t prog dev
  seqProg prog

end safecc.Safe
