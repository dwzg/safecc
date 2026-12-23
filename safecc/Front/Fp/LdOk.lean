-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Fp

/-!
# A program that has `long double` has the structure for it

`Elab.Fp.coreProgram` replaces `long double` by the structure `.ld`, so a
program in which the type occurs, or that calls a function that takes or
returns it, has to define that structure, before the types that have a
member of it. `Elab.link` gives such programs; `ldOk` checks it, and
`Elab.elabProgram` gives no program that fails the check.
-/

namespace safecc.Front.Fp

open safecc.C safecc.Front.Elab.Fp

/-! ## The types that occur -/

/-- Whether `long double` does not occur in a type, but for the types of
the parameters and the result of a function type, whose sizes nothing
needs. -/
def noLd : CType → Bool
  | .float .longDouble => false
  | .pointer _ t | .array t _ => noLd t
  | _ => true

/-- Whether a type may occur in a program: any, if the program defines
the structure that holds a `long double` (`ld`); else one without `long
double`. -/
def tyOk (ld : Bool) (t : CType) : Bool := ld || noLd t

mutual
/-- `tyOk` of every type in an expression whose size its evaluation
needs. -/
def exprOk (ld : Bool) : Expr → Bool
  | .deref e | .member e _ _ _ | .addrOf e | .decay e | .unop _ _ e | .lnot e | .vload _ e => exprOk ld e
  | .load t e | .cast _ t e => tyOk ld t && exprOk ld e
  | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .logAnd a b | .logOr a b | .comma a b
  | .assignOp _ _ _ _ a b | .vstore _ a b => exprOk ld a && exprOk ld b
  | .ptrAdd t a b | .ptrDiff t a b | .assign t a b | .ptrAssignAdd t _ a b =>
    tyOk ld t && exprOk ld a && exprOk ld b
  | .cond c a b => exprOk ld c && exprOk ld a && exprOk ld b
  | .call _ f args => exprOk ld f && exprsOk ld args
  | _ => true
def exprsOk (ld : Bool) : List Expr → Bool
  | [] => true
  | e :: es => exprOk ld e && exprsOk ld es
end

/-- `exprOk` of the expressions of a statement, and `tyOk` of the types of
its objects. -/
def stmtOk (ld : Bool) : Stmt → Bool
  | .expr e | .return (some e) => exprOk ld e
  | .seq a b => stmtOk ld a && stmtOk ld b
  | .ite c a b => exprOk ld c && stmtOk ld a && stmtOk ld b
  | .while c b | .doWhile b c | .switch _ c b => exprOk ld c && stmtOk ld b
  | .for c s b => c.all (exprOk ld) && s.all (exprOk ld) && stmtOk ld b
  | .block ds b => ds.all (fun d => tyOk ld d.2) && stmtOk ld b
  | .labeled _ s => stmtOk ld s
  | .uninit _ t => tyOk ld t
  | _ => true

/-- Whether every type in a program may occur in it (`tyOk`). -/
def typesOk (ld : Bool) (p : Program) : Bool :=
  p.composites.all (fun d => d.members.all fun m => tyOk ld m.ty) &&
  p.globals.all (fun g => tyOk ld g.ty) &&
  p.funs.all fun f => stmtOk ld f.body && f.params.all fun d => tyOk ld d.2

/-- The functions that take or return a `long double` (`eval`). -/
def ldFuns : List String :=
  ["mk128", "lo128", "hi128", "neg128", "add128", "sub128", "mul128", "div128", "radd128", "rsub128",
   "rmul128", "rdiv128", "eq128", "ne128",
   "lt128", "le128", "gt128", "ge128", "nz128", "f2q", "d2q", "q2f", "q2d", "q2i", "q2u", "i2q", "u2q"]

/-- Whether the program defines the structure that holds a `long double`
first of all types. -/
def hasLd (p : Program) : Bool := p.composites.head? == some ldDef

/-- Whether the program defines the structure that holds a `long double`,
or has no `long double` and uses none of the functions on it. -/
def ldOk (p : Program) (used : List String) : Bool :=
  hasLd p || typesOk false p && used.all fun f => !ldFuns.contains f

end safecc.Front.Fp
