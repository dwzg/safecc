-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Trans
import safecc.Compiler.Select

/-!
# The programs for which the lowering of 64-bit integers is proved

`okProg` asks of a core program what the elaborator gives anyway: the type
that a conversion names is that of its operand, both arms of `?:` have one
type, arguments have the types of the parameters, and there is no floating
type, which `Elab.Fp.coreProgram` has replaced. It excludes three things
that C has (`docs/planning/11-wide.md`): volatile objects of 64 bits
(§6.7.3p7), whose accesses the lowering makes two; objects of 2 GB or
more, whose elements an `int` does not count (the elaborator's fragment
has none); and programs that both convert a pointer to an integer and copy
a structure or union whose alignment is below that of a word. In such a
program a pointer could be put together from bytes of a pointer and bytes
that went through a 64-bit integer, and the lowered program would not
know from which object it came. Most programs do not do both, so the
predicates have a parameter `st`: with it no such structure is copied, and
without it no pointer becomes an integer.
-/

namespace safecc.Front.Wide

open safecc.C

mutual
/-- A type without floating types and without the structure of the
lowering. -/
def tyOk : CType → Bool
  | .float _ => false
  | .composite _ tg => tg != tag
  | .pointer _ t | .array t _ => tyOk t
  | .function r ps _ => tyOk r && tysOk ps
  | _ => true
def tysOk : List CType → Bool
  | [] => true
  | t :: ts => tyOk t && tysOk ts
end

section
variable (dm : DataModel) (E : TypeEnv) (st : Bool)

/-- A value of the type `t` consists of whole words, if it is one of a
structure or union type (§6.2.6.1p4). -/
def valOk (t : CType) : Bool :=
  match t with
  | .composite .. => match sizeAlign dm E t with
    | some (s, a) => s % 4 == 0 && a % 4 == 0 && a != 0
    | none => true
  | _ => true

/-- A value of the type `t` may be read and stored in the mode `st`. -/
def copyOk (t : CType) : Bool := !st || valOk dm E t

/-- The conversion from `s` to `d` makes no integer of an address, unless
the mode `st` allows it (§6.3.2.3p6). -/
def castOk (s d : CType) : Bool :=
  match s, d with
  | .pointer .., .int k => st || k == .bool
  | _, _ => true

/-- An object of the type `t` is smaller than 2 GB (§6.2.6.1p4). -/
def objOk (t : CType) : Bool :=
  match sizeAlign dm E t with
  | some (s, _) => decide (s < 2147483648)
  | none => true

/-- The value of `e` fits an object of type `t` as far as the translation
is concerned: a wide integer in a wide object, and another in another; and
one of character type, which may carry a byte (`Interp.decodeIntVal`), in
one of character type. -/
def fits (t : CType) (e : Expr) : Bool :=
  match t, kindOf e with
  | .int k, some k' => wide dm k == wide dm k' && (!k'.isChar || k.isChar)
  | _, _ => true

def fitsAll : List CType → List Expr → Bool
  | t :: ts, e :: es => fits dm t e && fitsAll ts es
  | _, _ => true

/-- The integer promotions were done on `e`: it has no character type
(§6.3.1.1p2). -/
def promoted (e : Expr) : Bool :=
  match kindOf e with
  | some k => !k.isChar
  | none => true

/-- The type `s` that a conversion to `d` names is that of its operand: an
integer type or a pointer type, or any if the value is not used
(§6.3.2.2). -/
def srcOk (s d : CType) (e : Expr) : Bool :=
  match s with
  | .int k => kindOf e == some k
  | .pointer .. => kindOf e == none
  | _ => d == .void

mutual
/-- Whether the lowering of an expression is proved. -/
def okE : Expr → Bool
  | .intConst .. | .var _ | .funcAddr _ | .nullPtr _ => true
  | .deref e | .addrOf e | .decay e | .lnot e => okE e
  | .unop _ k e => !k.isChar && okE e
  | .member e _ tg _ => tg != tag && okE e
  | .load t e => tyOk t && copyOk dm E st t && okE e
  | .ptrCmp _ a b | .logAnd a b | .logOr a b | .comma a b => okE a && okE b
  | .binop _ k a b => !k.isChar && promoted b && okE a && okE b
  | .cmp _ k a b => !k.isChar && okE a && okE b
  | .assignOp _ _ ck _ l r => !ck.isChar && promoted r && okE l && okE r
  | .ptrAdd t a b | .ptrDiff t a b | .ptrAssignAdd t _ a b => tyOk t && okE a && okE b
  | .cast s d e => srcOk s d e && tyOk d && castOk st s d && okE e
  | .cond c a b => kindOf a == kindOf b && okE c && okE a && okE b
  | .assign t l r => tyOk t && copyOk dm E st t && fits dm t r && okE l && okE r
  | .vload k e => !wide dm k && okE e
  | .vstore k l r => !wide dm k && fits dm (.int k) r && okE l && okE r
  | .call t f args => tyOk t && (match t with | .function _ ps _ => fitsAll dm ps args | _ => true) &&
      okE f && okEs args
def okEs : List Expr → Bool
  | [] => true
  | e :: es => okE e && okEs es
end

/-- Whether the lowering of a statement is proved. `rv` says whether the
function returns a value (§6.8.6.4p1). -/
def okS (rv : Bool) : Stmt → Bool
  | .skip | .break | .continue | .goto _ | .return none => true
  | .expr e => okE dm E st e
  | .return (some e) => rv && okE dm E st e
  | .seq a b => okS rv a && okS rv b
  | .ite c a b => okE dm E st c && okS rv a && okS rv b
  | .while c b | .doWhile b c => okE dm E st c && okS rv b
  | .for c s b => c.all (okE dm E st) && s.all (okE dm E st) && okS rv b
  | .block ds b => ds.all (fun d => tyOk d.2 && objOk dm E d.2) && okS rv b
  | .labeled _ s => okS rv s
  | .switch k e b => !k.isChar && kindOf e == some k && decide (b.caseLabels.length < 2147483647) && okE dm E st e && okS rv b
  | .uninit _ t => tyOk t

/-- The types that a function returns (§6.7.6.3p1). -/
def retOk : CType → Bool
  | .int _ | .pointer .. | .composite .. | .void => true
  | _ => false

/-- Whether the lowering of a function is proved; `main` returns an `int`
(§5.1.2.2.1p1). -/
def okFn (main : Ident) (f : FunDef) : Bool :=
  retOk f.ret && tyOk f.ret && f.params.all (fun d => tyOk d.2 && copyOk dm E st d.2 && objOk dm E d.2) && okS dm E st (f.ret != .void) f.body &&
    (f.name != main || f.ret == I)

/-- **The programs for which the lowering is proved.** -/
def okProg (p : Program) : Bool :=
  let E := safecc.Compiler.Select.tenvOf dm p.composites
  p.composites.all (fun d => d.members.all fun m => tyOk m.ty) &&
    p.globals.all (fun g => tyOk g.ty && objOk dm E g.ty) &&
    (p.funs.all (okFn dm E true p.main) || p.funs.all (okFn dm E false p.main))

end

end safecc.Front.Wide
