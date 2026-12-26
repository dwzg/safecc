-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Elab.Conv

/-!
# Automatic objects that are set to zero

An automatic object without an initializer has an indeterminate value (§6.2.4p6, §6.7.9p10): an
unspecified value or a trap representation (§3.19.2). Where its address is taken and its type has no trap
representation, reading it is not undefined (§6.3.2.1p2, §6.2.6.1p5): it gives some value, and the
implementation may choose 0 each time. For `_Bool` and for pointers, which may have trap representations,
0 and the null pointer define what may be undefined; that is a hardening, as the checks of the profile are.
(Annex J.2, which is informative, lists every use of an indeterminate value as undefined; so such a read is a
mistake of the program in any case, and the driver names the object.)

`put` puts the assignments of 0 after the point where the declaration is reached (`Stmt.uninit`), so they are
repeated each time it is. `safecc.Front.Guard.ZeroSim` proves that what the program returns stays the same, wherever
the semantics gives it a result.
-/

namespace safecc.Front.Zero

open safecc.C

/-- `f` of each element, one after the other, if all have a result. -/
def collect {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a, collect f as with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- The most scalars of one object that are set to 0, each by an assignment of its own. -/
def most : Nat := 1024

variable (dm : DataModel) (T : TypeEnv)

/-- The assignments of 0 to the scalars of the object `lv` of the type `t` (§6.2.5p21), which lies `o` bytes
after the start of one of `S` bytes with the alignment `A`. That each scalar lies in it and is aligned is
looked at here, so the proof needs nothing of the layout. `none` if a scalar has a type that the core program for the profile does
not have, or if there are too many (`most`). -/
def zeros (S A : Nat) : Nat → CType → Expr → Nat → Option (List Expr)
  | 0, _, _, _ => none
  | n + 1, t, lv, o =>
    match t with
    | .int k =>
      let s := dm.sizeOf k
      if o + s ≤ S ∧ o % s = 0 ∧ A % s = 0 ∧ dm.inRange k 0 then some [.assign t lv (.intConst k 0)] else none
    | .pointer _ _ =>
      let s := dm.sizeofPointer
      if o + s ≤ S ∧ o % s = 0 ∧ A % s = 0 then some [.assign t lv (.nullPtr t)] else none
    | .array e len =>
      match sizeAlign dm T e with
      | some (s, _) =>
        if len ≤ most ∧ o + len * s ≤ S then
          collect (fun i : Nat =>
            if dm.inRange (Elab.ptrdiffKind dm) i then zeros S A n e (Elab.elemLv dm e lv i) (o + i * s) else none) (List.range len)
        else none
      | none => none
    | .composite k tag =>
      match T.find? k tag with
      | some ci => collect (fun m : Member =>
          match memberOffset? T k tag m.name with
          | some (mo, mt) => if o + mo ≤ S then zeros S A n mt (.member lv k tag m.name) (o + mo) else none
          | none => none) ci.decl.members
      | none => none
    | _ => none

/-- The assignments of 0 to all of the object `x` of the type `t`. -/
def zeroVar (x : Ident) (t : CType) : Option (List Expr) :=
  match sizeAlign dm T t with
  | some (s, a) => match zeros dm T s a 16 t (.var x) 0 with
    | some z => if 0 < a ∧ z.length ≤ most then some z else none
    | none => none
  | none => none

/-- The statement with the objects of `xs` set to 0 where their declarations are reached (§6.2.4p6). -/
def put (xs : List Ident) : Stmt → Stmt
  | .uninit x t =>
    match (if xs.contains x then zeroVar dm T x t else none) with
    | some z => .seq (.uninit x t) (z.foldr (fun e s => .seq (.expr e) s) .skip)
    | none => .uninit x t
  | .seq a b => .seq (put xs a) (put xs b)
  | .ite c a b => .ite c (put xs a) (put xs b)
  | .while c b => .while c (put xs b)
  | .doWhile b c => .doWhile (put xs b) c
  | .for c s b => .for c s (put xs b)
  | .block d b => .block d (put xs b)
  | .labeled l b => .labeled l (put xs b)
  | .switch k e b => .switch k e (put xs b)
  | s => s

/-- The function with the objects `(f, x)` of `xs` set to 0 for which `f` is its name. -/
def putFun (xs : List (Ident × Ident)) (fd : FunDef) : FunDef :=
  { fd with body := put dm T ((xs.filter (·.1 == fd.name)).map (·.2)) fd.body }

/-- The program with the objects of `xs` set to 0. -/
def putProg (xs : List (Ident × Ident)) (p : Program) : Program :=
  { p with funs := p.funs.map (putFun dm T xs) }

end safecc.Front.Zero
