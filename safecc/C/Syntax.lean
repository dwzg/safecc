-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.C.Types
import safecc.C.Integers
import safecc.C.Memory

/-!
# The elaborated core language

The front end translates C into this core language, and the compiler
consumes it. It is C after elaboration (see `docs/planning/03-semantics.md`,
decision 1):

* **Lvalues and rvalues are explicit.**
  - Lvalue expressions (`var`, `deref`, `member`) denote locations.
  - `load` performs lvalue conversion (§6.3.2.1p2).
  - `decay` performs array-to-pointer conversion (§6.3.2.1p3).
  - `funcAddr` performs function-to-pointer conversion (§6.3.2.1p4).
* **Conversions are explicit.** The integer promotions and the usual
  arithmetic conversions appear as `cast` nodes, so an integer operator's
  operands already have its operation kind.
* **Pointer arithmetic is separate from integer arithmetic.**
* **Constant expressions such as `sizeof` are folded** by the elaborator.

Not yet included (see the design note): floating point, variadic calls,
bit-fields.
-/

namespace safecc.C

/-- Identifiers of objects and functions. -/
abbrev Ident := String

/-- Unary integer operators. Operands are already promoted (§6.5.3.3). -/
inductive UnOp where
  | neg
  | bnot
  deriving DecidableEq, Repr, Inhabited

/-- Expressions of the core language. -/
inductive Expr where
  /-- An integer constant of kind `k`. -/
  | intConst (k : IntKind) (v : Int)
  /-- A null pointer of pointer type `t` (§6.3.2.3p3). -/
  | nullPtr (t : CType)
  /-- Lvalue: the object named `x`. -/
  | var (x : Ident)
  /-- Lvalue: `*e`, where `e` is a pointer (§6.5.3.2p4). -/
  | deref (e : Expr)
  /-- Lvalue: member `f` of the struct or union lvalue `e` (§6.5.2.3). `e->f`
  is `member (deref e) ..`. -/
  | member (e : Expr) (kind : CompositeKind) (tag : String) (f : String)
  /-- Lvalue conversion: the value stored in the lvalue `e` of type `t`. -/
  | load (t : CType) (e : Expr)
  /-- `&e` for an lvalue `e` (§6.5.3.2p3). -/
  | addrOf (e : Expr)
  /-- Array-to-pointer conversion of the array lvalue `e` (§6.3.2.1p3). -/
  | decay (e : Expr)
  /-- Pointer to function `f` (§6.3.2.1p4). -/
  | funcAddr (f : Ident)
  /-- Unary integer operator at kind `k`. -/
  | unop (op : UnOp) (k : IntKind) (e : Expr)
  /-- Logical negation `!e` of a scalar (§6.5.3.3p5). The result is an `int`. -/
  | lnot (e : Expr)
  /-- Binary integer operator at kind `k`. For shifts, `k` is the promoted left
  operand type, and the right operand may have any integer type. -/
  | binop (op : DataModel.ArithOp) (k : IntKind) (e1 e2 : Expr)
  /-- Integer comparison at kind `k`. The result is an `int`. -/
  | cmp (op : DataModel.CmpOp) (k : IntKind) (e1 e2 : Expr)
  /-- Pointer comparison. The result is an `int` (§6.5.8, §6.5.9). -/
  | ptrCmp (op : DataModel.CmpOp) (e1 e2 : Expr)
  /-- `p + n`: pointer to `elem` plus an integer (§6.5.6p8). -/
  | ptrAdd (elem : CType) (p n : Expr)
  /-- `p - q`: element distance, of type `ptrdiff_t` (`long`) (§6.5.6p9). -/
  | ptrDiff (elem : CType) (p q : Expr)
  /-- Conversion of a scalar from type `src` to type `dst`, or to `void`
  (§6.3, §6.5.4). -/
  | cast (src dst : CType) (e : Expr)
  /-- `e1 && e2` and `e1 || e2` (§6.5.13, §6.5.14). The result is an `int`. -/
  | logAnd (e1 e2 : Expr)
  | logOr (e1 e2 : Expr)
  /-- `c ? e1 : e2` (§6.5.15). Both branches already have the result type. -/
  | cond (c e1 e2 : Expr)
  /-- Simple assignment of `rhs` (already converted to `t`) to the lvalue
  `lhs` of type `t` (§6.5.16.1). The value is the stored value. -/
  | assign (t : CType) (lhs rhs : Expr)
  /-- Compound assignment `lhs op= rhs` on an integer lvalue of kind `lk`,
  with operation kind `ck` (§6.5.16.2). The lvalue is evaluated once, before
  `rhs`, and the object is read after `rhs` (§6.5.16.2p3). If
  `post` is true, the value is the old value (`x++`, `x--`); otherwise it is
  the new value. -/
  | assignOp (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool)
      (lhs rhs : Expr)
  /-- `lhs += n` (or `++`, `--`) on a pointer lvalue to `elem`. `post` as in
  `assignOp`. -/
  | ptrAssignAdd (elem : CType) (post : Bool) (lhs n : Expr)
  /-- Lvalue conversion of a `volatile`-qualified lvalue of type `t`, an integer
  or a pointer type: an observable read (§6.7.3p7, §5.1.2.3p6). -/
  | vload (t : CType) (e : Expr)
  /-- Assignment to a `volatile`-qualified lvalue of type `t`, an integer or a
  pointer type: an observable write. The value is the value written; the object is not read
  back (that would be a second access). Compound assignment to a volatile
  lvalue is elaborated into a `vload` and a `vstore`. -/
  | vstore (t : CType) (lhs rhs : Expr)
  /-- `e1, e2` (§6.5.17). -/
  | comma (e1 e2 : Expr)
  /-- A call through the function pointer `f` of type `fty` (§6.5.2.2).
  The arguments are already converted to the parameter types. -/
  | call (fty : CType) (f : Expr) (args : List Expr)
  deriving Inhabited

/-- Statement labels (§6.8.1). `case` labels carry the value of their
constant expression, already converted to the promoted type of the
controlling expression (§6.8.4.2p5). -/
inductive Label where
  /-- An ordinary label `l:`, the target of `goto l` (§6.8.6.1). -/
  | named (l : Ident)
  /-- `case v:` in the innermost enclosing `switch`. -/
  | caseOf (v : Int)
  /-- `default:` in the innermost enclosing `switch`. -/
  | defaultCase
  deriving DecidableEq, Repr, Inhabited

/-- Statements of the core language. -/
inductive Stmt where
  | skip
  | expr (e : Expr)
  | seq (s1 s2 : Stmt)
  | ite (c : Expr) (s1 s2 : Stmt)
  | while (c : Expr) (body : Stmt)
  | doWhile (body : Stmt) (c : Expr)
  /-- `for (; cond; step) body`. A missing condition is true (§6.8.5.3). An
  initialiser clause is elaborated into an enclosing block. -/
  | for (cond : Option Expr) (step : Option Expr) (body : Stmt)
  | «break»
  | «continue»
  | «return» (e : Option Expr)
  /-- A block declaring automatic objects. Their lifetime is the whole block
  (§6.2.4p6). Initialisers are elaborated into assignments in the body. -/
  | block (decls : List (Ident × CType)) (body : Stmt)
  /-- A labeled statement `l: s` (§6.8.1). -/
  | labeled (l : Label) (s : Stmt)
  /-- `switch (e) body` (§6.8.4.2). `e` already has the promoted type `k`,
  and the `case` labels of `body` carry values of that type. -/
  | switch (k : IntKind) (e : Expr) (body : Stmt)
  /-- `goto l` (§6.8.6.1). -/
  | goto (l : Ident)
  /-- Execution reaches the declaration of the automatic object `x` of type
  `t`, which has no initialiser: its value becomes indeterminate
  (§6.2.4p6). The elaborator places it where the declaration was. It only
  matters when a `goto` jumps back over the declaration. -/
  | uninit (x : Ident) (t : CType)
  deriving Inhabited

namespace Stmt

/-- Whether `l` labels a statement inside `s` that a jump from inside `s`
can reach. `case` and `default` labels belong to the innermost enclosing
`switch`, so the search for them does not enter a nested `switch`
(§6.8.4.2p3). -/
def hasLabel (l : Label) : Stmt → Bool
  | .labeled l' s => l' == l || s.hasLabel l
  | .seq s1 s2 | .ite _ s1 s2 => s1.hasLabel l || s2.hasLabel l
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => b.hasLabel l
  | .switch _ _ b =>
    match l with
    | .named _ => b.hasLabel l
    | _ => false
  | _ => false

/-- The constants of the `case` labels `switchTarget` can find in `s`: those
not inside a nested `switch` (§6.8.4.2p3). -/
def caseLabels : Stmt → List Int
  | .labeled l s => (match l with | .caseOf c => [c] | _ => []) ++ s.caseLabels
  | .seq s1 s2 | .ite _ s1 s2 => s1.caseLabels ++ s2.caseLabels
  | .while _ b | .doWhile b _ | .for _ _ b | .block _ b => b.caseLabels
  | _ => []

theorem mem_caseLabels (c : Int) (s : Stmt) :
    c ∈ s.caseLabels ↔ s.hasLabel (.caseOf c) = true := by
  induction s with
  | labeled l s ih => cases l <;> simp [caseLabels, hasLabel, ih, @eq_comm _ c]
  | seq s1 s2 ih1 ih2 => simp [caseLabels, hasLabel, ih1, ih2]
  | ite _ s1 s2 ih1 ih2 => simp [caseLabels, hasLabel, ih1, ih2]
  | «while» _ b ih => simp [caseLabels, hasLabel, ih]
  | doWhile b _ ih => simp [caseLabels, hasLabel, ih]
  | «for» _ _ b ih => simp [caseLabels, hasLabel, ih]
  | block _ b ih => simp [caseLabels, hasLabel, ih]
  | switch => simp [caseLabels, hasLabel]
  | _ => simp [caseLabels, hasLabel]

/-- Whether `s` handles `goto l` raised inside it. A `goto` travels outwards
until it reaches the smallest statement containing both the `goto` and the
label. That statement is a sequence, an `if` (jumping from one branch into
the other), or the labeled statement itself. Loops, blocks and `switch`
never qualify: when both ends lie inside one, they lie inside its body. -/
def catches (s : Stmt) (l : Ident) : Bool :=
  match s with
  | .seq .. | .ite .. => s.hasLabel (.named l)
  | .labeled l' _ => l' == .named l
  | _ => false

end Stmt

/-- A function definition (§6.9.1), with a body of type `B`: `Stmt` for
the core language; the compiler's intermediate languages reuse the
structure with their own bodies.

`counts` records the parameters the source declares with
`__counted_by`: a parameter of pointer type, and the parameter that says
how many elements it points to. It is an annotation, not a part of the
language of the standard, and it has no meaning in the semantics: the
check of the safe profile (`safecc.Safe.check`) reads it. -/
structure Fun (B : Type) where
  name : Ident
  ret : CType
  params : List (Ident × CType)
  body : B
  counts : List (Ident × Ident) := []
  deriving Inhabited

/-- A function definition of the core language. -/
abbrev FunDef := Fun Stmt

/-- The C type of a function definition. -/
def Fun.type {B : Type} (f : Fun B) : CType := .function f.ret (f.params.map (·.2)) false

/-- A function may be called through its own type (§6.5.2.2p9). -/
@[simp] theorem callable_type {B : Type} (f : Fun B) : callable f.type f.type = true := callable_refl ..

/-- A constant initialiser item for an object with static storage duration
(§6.7.9p4): a scalar written at a byte offset. -/
inductive InitItem where
  | int (off : Nat) (k : IntKind) (v : Int)
  /-- Address of `x` plus `delta` bytes, as a pointer. -/
  | addr (off : Nat) (x : Ident) (delta : Nat)
  deriving Inhabited

/-- An object with static storage duration (§6.2.4p3). Unlisted bytes are
zero (§6.7.9p10). -/
structure GlobalVar where
  name : Ident
  ty : CType
  readOnly : Bool := false
  init : List InitItem := []
  /-- The strictest alignment its declarations ask for (`_Alignas`,
  §6.7.5p6), or 0 if they ask for none: the object is at an address that is a
  multiple of it and of the alignment of its type. -/
  align : Nat := 0
  deriving Inhabited

/-- A complete program: composite definitions in order, objects with static
storage duration, function definitions with bodies of type `B`, and the
name of the entry point. -/
structure Prog (B : Type) where
  composites : List CompositeDef := []
  globals : List GlobalVar := []
  funs : List (Fun B) := []
  main : Ident := "main"
  deriving Inhabited

/-- A program of the core language. -/
abbrev Program := Prog Stmt

end safecc.C
