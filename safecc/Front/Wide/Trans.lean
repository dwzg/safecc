-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import safecc.Front.Wide.Types
import safecc.Front.Wide.Core
import safecc.Front.Fp.Link

/-!
# 64-bit integers on RV32: the translation

The lowering of `safecc.Front.Wide`, as a function on expressions and
statements. With `chk` it is the one for the compiler with run-time
checks: an operation that is undefined on its operands (§6.5p5) is a call
of a function that divides by zero there, so it ends the program as the
core program does (`safecc.Compiler.cChecked`). The program gets no
objects of its own: what an operation needs besides its operands is in
the objects of a function that is called, which are gone when it returns
(§6.2.4p6). So every object of the program keeps its address
(`docs/planning/11-wide.md`).

Some functions are made for the program (`Gen`): a compound assignment for
a combination of types, the selection of a `case` label for a list of
constants, and the accesses to volatile objects.
-/

namespace safecc.Front.Wide

open safecc.C

/-- A call of the function `name` of `Core.funs`. -/
def callF (name : String) (ret : CType) (ps : List CType) (args : List Expr) : Expr :=
  .call (.function ret ps false) (.funcAddr ("__safecc_ll_" ++ name)) args

/-- The low word of a translated wide integer. -/
def loE (e : Expr) : Expr := callF "lo" U [S] [e]

/-- A wide constant (§6.4.4.1). -/
def constE (v : Int) : Expr :=
  let n := (v % 2 ^ 64).toNat
  callF "mk" S [U, U] [.intConst .uint (n % 2 ^ 32 : Nat), .intConst .uint (n / 2 ^ 32 : Nat)]

section
variable (dm : DataModel) (chk : Bool)

/-- The address that the pointer `e'` holds, as an integer (§6.3.2.3p6). -/
def addrE (e' : Expr) : Expr := .cast (.pointer {} .void) U e'

/-- The translation `e'` of the scalar `e`, where a scalar is tested
against zero (§6.5.3.3p5, §6.5.13–§6.5.15, §6.8.4.1, §6.8.5). Of a pointer
the address is tested: in the lowered program a pointer may have a
provenance that it does not have in the core program, if its bytes went
through a 64-bit integer, and the comparison of a pointer to an object
whose lifetime has ended is undefined (§6.2.4p2,
`docs/planning/11-wide.md`). -/
def scalarE (e e' : Expr) : Expr :=
  match kindOf e with
  | some k => if wide dm k then callF "nz" I [S] [e'] else e'
  | none => addrE e'

/-- The lvalue `l'` for a volatile access (§6.7.3p7), through a pointer
made from its address: that is the same for an object (TS 6010), and for a
register of a device a pointer without provenance, as the core semantics
asks for (`Interp.isDeviceAccess`). -/
def freshE (l' : Expr) : Expr :=
  match l' with
  | .var x => .var x
  | l' => .deref (.cast U (.pointer {} .void) (addrE (.addrOf l')))

/-- The translation `e'` of a wide count of a shift, as an `unsigned`. A
count for which a shift is defined (§6.5.7p3) is below 64, and in its low
word. With `chk`, any other count stays one for which it is undefined. -/
def countW (e' : Expr) : Expr :=
  match chk with
  | true => callF "count" U [S] [e']
  | false => loE e'

/-- The translation `e'` of the integer `e`, as an integer that fits a
register: the count of a shift (§6.5.7) or the integer added to a pointer
(§6.5.6p8). For the values for which the operation is defined, this is
the same value. -/
def narrowE (e e' : Expr) : Expr := if wideE dm e then .cast U I (countW chk e') else e'

/-- The conversion from `src` to `dst` of the translated value `e'`
(§6.3.1.2, §6.3.1.3, §6.3.2.3p5–p6). -/
def castE (src dst : CType) (e' : Expr) : Expr :=
  match src, dst with
  | _, .void => .cast (ty dm src) .void e'
  | .int ks, .int kd =>
    if wide dm ks then
      if wide dm kd then e'
      else if kd == .bool then .cast I (.int .bool) (callF "nz" I [S] [e'])
      else if kd == .uint then loE e'
      else .cast U (.int kd) (loE e')
    else if wide dm kd then
      if dm.isSigned ks then
        callF "sext" S [I] [if ks == .int then e' else .cast (.int ks) I e']
      else callF "zext" S [U] [if ks == .uint then e' else .cast (.int ks) U e']
    else .cast src dst e'
  | .int ks, .pointer .. =>
    if wide dm ks then .cast U (ty dm dst) (loE e') else .cast src (ty dm dst) e'
  | .pointer .., .int kd =>
    if kd == .bool then .cast U dst (addrE e')
    else if wide dm kd then callF "zext" S [U] [.cast (ty dm src) U e'] else .cast (ty dm src) dst e'
  | _, _ => .cast (ty dm src) (ty dm dst) e'

/-- The count `e` of a shift whose left operand is wide, translated to
`e'`: an `unsigned`. A count for which the shift is defined (§6.5.7p3) is
below 64 and keeps its value. -/
def countE (e e' : Expr) : Expr :=
  if wideE dm e then countW chk e'
  else match kindOf e with
    | some .uint => e'
    | some k => .cast (.int k) U e'
    | none => e'

/-- The function for a binary operator at a wide kind, signed with `sg`.
With `chk`, those that are undefined for some operands (§6.5p5, §6.5.5p5,
§6.5.5p6, §6.5.7p3, §6.5.7p4) divide by zero there. -/
def opName (op : DataModel.ArithOp) (sg : Bool) : String :=
  match op with
  | .shl => if chk then (if sg then "cshls" else "cshlu") else "shl"
  | .shr => if chk then (if sg then "csars" else "cshru") else if sg then "sar" else "shr"
  | .add => if chk && sg then "cadds" else "add"
  | .sub => if chk && sg then "csubs" else "sub"
  | .mul => if chk && sg then "cmuls" else "mul"
  | .div => if chk then (if sg then "cdivs" else "cdivu") else if sg then "divs" else "divu"
  | .rem => if chk then (if sg then "crems" else "cremu") else if sg then "rems" else "remu"
  | .band => "band"
  | .bor => "bor"
  | .bxor => "bxor"

/-- The function for a unary operator at a wide kind (§6.5.3.3p3, p4). -/
def unName (op : UnOp) (sg : Bool) : String :=
  match op with
  | .neg => if chk && sg then "cnegs" else "neg"
  | .bnot => "bnot"

/-- A binary operator at the kind `k`, on translated operands; `e2` is the
right operand before translation. -/
def arithE (op : DataModel.ArithOp) (k : IntKind) (a b : Expr) (e2 : Expr) : Expr :=
  if wide dm k then
    if op.isShift then callF (opName chk op (dm.isSigned k)) S [S, U] [a, countE dm chk e2 b]
    else callF (opName chk op (dm.isSigned k)) S [S, S] [a, b]
  else .binop op k a (if op.isShift then narrowE dm chk e2 b else b)

/-- The function for a comparison at a wide kind. -/
def cmpName (op : DataModel.CmpOp) (sg : Bool) : String :=
  match op with
  | .eq => "eq"
  | .ne => "ne"
  | .lt => if sg then "lts" else "ltu"
  | .le => if sg then "les" else "leu"
  | .gt => if sg then "gts" else "gtu"
  | .ge => if sg then "ges" else "geu"

end

/-! ## Words of an expression without side effects -/

section
variable (dm : DataModel) (chk : Bool)

/-- The count of a shift by a constant for which the shift is defined (§6.5.7p3), at a kind of `w` bits. -/
def constCount (w : Nat) : Expr → Option Nat
  | .intConst _ c => if 0 ≤ c ∧ c < w then some c.toNat else none
  | _ => none

/-- Whether an operator cannot end the program, which one that is undefined on its operands (§6.5p5) does with `chk`. -/
def safeOp (op : DataModel.ArithOp) (k : IntKind) (b : Expr) : Bool :=
  !chk || match op with
    | .band | .bor | .bxor => true
    | .add | .sub | .mul => !dm.isSigned k
    | .shl => !dm.isSigned k && (constCount (dm.width k) b).isSome
    | .shr => (constCount (dm.width k) b).isSome
    | .div | .rem => false

mutual
/-- An expression that changes nothing (§5.1.2.3p2) and cannot end the program: it may be evaluated twice, or later. -/
def pureE : Expr → Bool
  | .intConst .. => true
  | .load _ l | .addrOf l | .decay l => pureLv l
  | .binop op k a b => safeOp dm chk op k b && pureE a && pureE b
  | .lnot e => pureE e
  | .cmp _ _ a b | .ptrAdd _ a b => pureE a && pureE b
  | .cast (.int _) (.int _) e => pureE e
  | _ => false
/-- An lvalue of which the same holds. -/
def pureLv : Expr → Bool
  | .var _ => true
  | .member l _ _ _ => pureLv l
  | .deref e => pureE e
  | _ => false
end

/-- Whether the two words of a wide integer are translated each by an expression of its own (`loW`, `hiW`). -/
def wordsE : Expr → Bool
  | .intConst k _ => wide dm k
  | .load (.int k) _ => wide dm k
  | .binop op k a b => wide dm k && wordsE a && (match op with
    | .add | .sub | .band | .bor | .bxor => wordsE b
    | .shl | .shr => (constCount 64 b).isSome || (kindOf b).any fun k => !wide dm k
    | _ => false)
  | .cast (.int ks) (.int kd) e => wide dm kd && (!wide dm ks || wordsE e)
  | _ => false

/-- A bound for how often the words evaluate an object. -/
def cost : Expr → Nat
  | .binop op _ a b => match op with
    | .add | .sub => 2 * (cost a + cost b)
    | .shl | .shr => 2 * (cost a + if (constCount 64 b).isSome then 0 else cost b)
    | _ => cost a + cost b
  | .cast _ _ e => cost e
  | _ => 1

/-- Whether a wide integer is computed on words where only its words are asked for. -/
def fastE (e : Expr) : Bool := pureE dm chk e && wordsE dm e && decide (cost e ≤ 12)

end

/-- A constant word. -/
def wordC (n : Nat) : Expr := .intConst .uint n
/-- An operator on words. -/
def wop (op : DataModel.ArithOp) (a b : Expr) : Expr := .binop op .uint a b
/-- 1 if the word `a` is less than `b`, and otherwise 0. -/
def lessW (a b : Expr) : Expr := .cast I U (.cmp .lt .uint a b)
/-- The word `h` shifted to the right by `n`, with copies of its sign if `sg` (§6.5.7p5). -/
def shrW (sg : Bool) (h : Expr) (n : Nat) : Expr :=
  if sg then .cast I U (.binop .shr .int (.cast U I h) (wordC n)) else wop .shr h (wordC n)

/-- `a` if the count `c` is below 32, and otherwise `b`. -/
def low32 (c a b : Expr) : Expr := .cond (.cmp .lt .uint c (wordC 32)) a b
/-- The low word of a shift by the `unsigned` count `c`, which is below 64 (§6.5.7p3). -/
def loSh (op : DataModel.ArithOp) (sg : Bool) (la ha c : Expr) : Expr :=
  match op with
  | .shl => low32 c (wop .shl la c) (wordC 0)
  | _ => low32 c (wop .bor (wop .shr la c) (wop .shl (wop .shl ha (wordC 1)) (wop .sub (wordC 31) c)))
      (if sg then .cast I U (.binop .shr .int (.cast U I ha) (wop .sub c (wordC 32))) else wop .shr ha (wop .sub c (wordC 32)))
/-- The high word. -/
def hiSh (op : DataModel.ArithOp) (sg : Bool) (la ha c : Expr) : Expr :=
  match op with
  | .shl => low32 c (wop .bor (wop .shl ha c) (wop .shr (wop .shr la (wordC 1)) (wop .sub (wordC 31) c)))
      (wop .shl la (wop .sub c (wordC 32)))
  | _ => low32 c (if sg then .cast I U (.binop .shr .int (.cast U I ha) c) else wop .shr ha c)
      (if sg then shrW sg ha 31 else wordC 0)

/-- The low word of `a op b`, from the words of the operands; `n` is the count of a shift. -/
def loOp (op : DataModel.ArithOp) (sg : Bool) (la ha lb : Expr) (n : Nat) : Expr :=
  match op with
  | .shl => if n = 0 then la else if n < 32 then wop .shl la (wordC n) else wordC 0
  | .shr =>
    if n = 0 then la else if n < 32 then wop .bor (wop .shr la (wordC n)) (wop .shl ha (wordC (32 - n)))
    else shrW sg ha (n - 32)
  | op => wop op la lb

/-- The high word. -/
def hiOp (op : DataModel.ArithOp) (sg : Bool) (la ha lb hb : Expr) (n : Nat) : Expr :=
  match op with
  | .add => wop .add (wop .add ha hb) (lessW (wop .add la lb) la)
  | .sub => wop .sub (wop .sub ha hb) (lessW la lb)
  | .shl =>
    if n = 0 then ha else if n < 32 then wop .bor (wop .shl ha (wordC n)) (wop .shr la (wordC (32 - n)))
    else wop .shl la (wordC (n - 32))
  | .shr => if n = 0 then ha else if n < 32 then shrW sg ha n else if sg then shrW sg ha 31 else wordC 0
  | op => wop op ha hb

/-- The low word of `a op b` at the kind `k`, from the words of the operands and the translation `b'` of `b`. -/
def loB (dm : DataModel) (op : DataModel.ArithOp) (k : IntKind) (la ha lb b b' : Expr) : Expr :=
  if op.isShift && (constCount 64 b).isNone then loSh op (dm.isSigned k) la ha (countE dm false b b')
  else loOp op (dm.isSigned k) la ha lb ((constCount 64 b).getD 0)
/-- The high word. -/
def hiB (dm : DataModel) (op : DataModel.ArithOp) (k : IntKind) (la ha lb hb b b' : Expr) : Expr :=
  if op.isShift && (constCount 64 b).isNone then hiSh op (dm.isSigned k) la ha (countE dm false b b')
  else hiOp op (dm.isSigned k) la ha lb hb ((constCount 64 b).getD 0)
/-- A wide integer made of its two words. -/
def pairE (l h : Expr) : Expr := callF "mk" S [U, U] [l, h]
/-- A scalar as a condition (`scalarE`): of a wide integer that is computed on words, both together. -/
def tstE (dm : DataModel) (chk : Bool) (e l h e' : Expr) : Expr :=
  if fastE dm chk e then wop .bor l h else scalarE dm e e'

/-- A comparison of wide integers, signed with `sg`, on their words: of the low ones if the high ones are equal. -/
def cmpWords (op : DataModel.CmpOp) (sg : Bool) (la ha lb hb : Expr) : Expr :=
  .cond (.cmp .eq .uint ha hb) (.cmp op .uint la lb)
    (if sg then .cmp op .int (.cast U I ha) (.cast U I hb) else .cmp op .uint ha hb)

/-- The conversion of a wide integer to the kind `kd` of a register (§6.3.1.2, §6.3.1.3), on its words. -/
def narrowW (kd : IntKind) (l h : Expr) : Expr :=
  if kd == .bool then .cast I (.int .bool) (.cmp .ne .uint (wop .bor l h) (wordC 0))
  else if kd == .uint then l else .cast U (.int kd) l

/-! ## Functions made for the program -/

/-- What a function made for the program does. -/
inductive Gen where
  /-- The compound assignment `*p op= r` (§6.5.16.2) to an object of kind
  `lk`, with the operation at `ck`, and a right operand of kind `rk`. With
  `post`, the value is the old one (§6.5.2.4p2). -/
  | upd (lk : IntKind) (op : DataModel.ArithOp) (ck : IntKind) (post : Bool) (rk : IntKind)
  /-- The number of the first of the constants that is the value, counted
  from 1, or 0 if there is none (§6.8.4.2p5). -/
  | sel (cs : List Int)
  /-- A read of a volatile wide integer (§6.7.3p7): of its two words, the
  low one first. -/
  | vld
  /-- A write to a volatile wide integer, in the same order. -/
  | vst
  deriving DecidableEq, Repr

def kindName : IntKind → String
  | .bool => "bool" | .char => "char" | .schar => "schar" | .uchar => "uchar"
  | .short => "short" | .ushort => "ushort" | .int => "int" | .uint => "uint"
  | .long => "long" | .ulong => "ulong" | .llong => "llong" | .ullong => "ullong"

def arithName : DataModel.ArithOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"
  | .shl => "shl" | .shr => "shr" | .band => "band" | .bor => "bor" | .bxor => "bxor"

def Gen.name : Gen → String
  | .upd lk op ck post rk =>
    tag ++ "_upd_" ++ "_".intercalate
      [kindName lk, arithName op, kindName ck, kindName rk, if post then "old" else "new"]
  | .sel cs => tag ++ "_sel_" ++ "_".intercalate (cs.map toString)
  | .vld => tag ++ "_vld"
  | .vst => tag ++ "_vst"

/-- The word `m` of the structure that `e` designates. -/
def word (e : Expr) (m : String) : Expr := .member e .struct tag m

/-- The number of the constant of `cs`, counted from `i`, that the object
`v` holds, or 0. -/
def selE (v : Expr) : Nat → List Int → Expr
  | _, [] => .intConst .int 0
  | i, c :: cs =>
    let n := (c % 2 ^ 64).toNat
    .cond (.logAnd (.cmp .eq .uint (.load U (word v "lo")) (.intConst .uint (n % 2 ^ 32 : Nat)))
        (.cmp .eq .uint (.load U (word v "hi")) (.intConst .uint (n / 2 ^ 32 : Nat))))
      (.intConst .int (i : Nat)) (selE v (i + 1) cs)

section
variable (dm : DataModel) (chk : Bool)

def Gen.ty (g : Gen) : CType :=
  match g with
  | .upd lk _ _ _ rk =>
    let T := Wide.ty dm (.int lk)
    .function T [.pointer {} T, Wide.ty dm (.int rk)] false
  | .sel _ => .function I [S] false
  | .vld => .function S [.pointer {} S] false
  | .vst => .function S [.pointer {} S, S] false

/-- The new value of a compound assignment: the old value, as `old` gives
it, converted to `ck` (§6.5.16.2p3), and the right operand in the
parameter `r` of kind `rk`. -/
def updNew (lk : IntKind) (op : DataModel.ArithOp) (ck rk : IntKind) (old : Expr) : Expr :=
  let r : Expr := .load (.int rk) (.var "r")
  castE dm (.int ck) (.int lk)
    (arithE dm chk op ck (castE dm (.int lk) (.int ck) old) (.load (ty dm (.int rk)) (.var "r")) r)

/-- Whether the operator is computed on the two words of the operands, without a call: it is short, and defined for all
operands or not checked. -/
def onWords (op : DataModel.ArithOp) (sg : Bool) : Bool :=
  match op with
  | .add | .sub => !(chk && sg)
  | .band | .bor | .bxor => true
  | _ => false

/-- `x = y op r` on the words of the objects `x`, `y` and `r`, for the operators of `onWords`, and then `k`: as the
functions `add`, `sub` and so on compute it. -/
def wordsS (op : DataModel.ArithOp) (x y r : Expr) (k : Stmt) : Stmt :=
  let ld (e : Expr) (m : String) : Expr := .load U (word e m)
  let less (e : Expr) : Expr := .cast I U (.cmp .lt .uint (ld e "lo") (ld r "lo"))
  match op with
  | .add =>
    .seq (.expr (.assign U (word x "lo") (.binop .add .uint (ld y "lo") (ld r "lo"))))
      (.seq (.expr (.assign U (word x "hi") (.binop .add .uint (.binop .add .uint (ld y "hi") (ld r "hi")) (less x)))) k)
  | .sub =>
    .seq (.expr (.assign U (word x "hi") (.binop .sub .uint (.binop .sub .uint (ld y "hi") (ld r "hi")) (less y))))
      (.seq (.expr (.assign U (word x "lo") (.binop .sub .uint (ld y "lo") (ld r "lo")))) k)
  | op =>
    .seq (.expr (.assign U (word x "lo") (.binop op .uint (ld y "lo") (ld r "lo"))))
      (.seq (.expr (.assign U (word x "hi") (.binop op .uint (ld y "hi") (ld r "hi")))) k)

/-- The function that `g` stands for. -/
def Gen.fn (g : Gen) : FunDef :=
  match g with
  | .upd lk op ck post rk =>
    let T := Wide.ty dm (.int lk)
    let obj : Expr := .deref (.load (.pointer {} T) (.var "p"))
    { name := g.name, ret := T, params := [("p", .pointer {} T), ("r", Wide.ty dm (.int rk))],
      body :=
        if post then
          .block [("o", T)] (.seq (.expr (.assign T (.var "o") (.load T obj)))
            (.seq (.expr (.assign T obj (updNew dm chk lk op ck rk (.load T (.var "o")))))
              (.return (some (.load T (.var "o"))))))
        else if wide dm lk && wide dm ck && wide dm rk && onWords chk op (dm.isSigned ck) then
          -- one call for the assignment, and none in it
          .block [("o", T)] (wordsS op (.var "o") obj (.var "r") (.return (some (.assign T obj (.load T (.var "o"))))))
        else .return (some (.assign T obj (updNew dm chk lk op ck rk (.load T obj)))) }
  | .sel cs =>
    { name := g.name, ret := I, params := [("v", S)], body := .return (some (selE (.var "v") 1 cs)) }
  | .vld =>
    let obj : Expr := .deref (.load (.pointer {} S) (.var "p"))
    { name := g.name, ret := S, params := [("p", .pointer {} S)],
      body := .block [("r", S)]
        (.seq (.expr (.assign U (word (.var "r") "lo") (.vload U (word obj "lo"))))
          (.seq (.expr (.assign U (word (.var "r") "hi") (.vload U (word obj "hi"))))
            (.return (some (.load S (.var "r")))))) }
  | .vst =>
    let obj : Expr := .deref (.load (.pointer {} S) (.var "p"))
    { name := g.name, ret := S, params := [("p", .pointer {} S), ("v", S)],
      body :=
        .seq (.expr (.vstore U (word obj "lo") (.load U (word (.var "v") "lo"))))
          (.seq (.expr (.vstore U (word obj "hi") (.load U (word (.var "v") "hi"))))
            (.return (some (.load S (.var "v"))))) }

/-- A call of a function made for the program. -/
def Gen.call (g : Gen) (args : List Expr) : Expr := .call (g.ty dm) (.funcAddr g.name) args

/-- The function for the operator `op` at a wide kind with its operands the
other way round, for the operators that have one. -/
def swapName (op : DataModel.ArithOp) (sg : Bool) : Option String :=
  match op with
  | .add => some (if chk && sg then "cadds" else "add")
  | .sub => some (if chk && sg then "crsubs" else "rsub")
  | .mul => some (if chk && sg then "cmuls" else "mul")
  | .band => some "band"
  | .bor => some "bor"
  | .bxor => some "bxor"
  | .shl => some (if chk then (if sg then "crshls" else "crshlu") else "rshl")
  | .shr => some (if chk then (if sg then "crsars" else "crshru") else if sg then "rsar" else "rshr")
  | .div | .rem => none

/-- The type of the first argument of that function: the right operand, or
the count of a shift. -/
def swapTy (op : DataModel.ArithOp) : CType := if op.isShift then U else S

/-- The first argument of that function, `r'` being the translation of the
right operand `r`. -/
def swapArg (op : DataModel.ArithOp) (r r' : Expr) : Expr := if op.isShift then countE dm chk r r' else r'

/-- An lvalue that designates the same object whatever the memory holds: a
variable (§6.5.1p2) or a member of one (§6.5.2.3p3). -/
def fixedLv : Expr → Bool
  | .var _ => true
  | .member e _ _ _ => fixedLv e
  | _ => false

/-- The function of a compound assignment that evaluates its left operand
twice, as `l = r op l` with the operands of `op` the other way round. So
`r` is evaluated before the value of the object is read, as in the core
program: `r` may change it, and the program may end in `r` while the object
has no value (§6.5.16.2p3). -/
def twice (post : Bool) (op : DataModel.ArithOp) (ck : IntKind) (l : Expr) : Option String :=
  if !post && wide dm ck && fixedLv l then swapName chk op (dm.isSigned ck) else none

/-- The kind of the right operand of a compound assignment: that of the
operation, unless the operator is a shift (§6.5.7p3). -/
def rkOf (r : Expr) (ck : IntKind) : IntKind := (kindOf r).getD ck

mutual
/-- The translation of an expression. -/
def expr : Expr → Expr
  | .intConst k v => if wide dm k then constE v else .intConst k v
  | .nullPtr t => .nullPtr (ty dm t)
  | .var x => .var x
  | .deref e => .deref (expr e)
  | .member e k t f => .member (expr e) k t f
  | .load t e => .load (ty dm t) (expr e)
  | .addrOf e => .addrOf (expr e)
  | .decay e => .decay (expr e)
  | .funcAddr f => .funcAddr f
  | .unop op k e =>
    if wide dm k then callF (unName chk op (dm.isSigned k)) S [S] [expr e]
    else .unop op k (expr e)
  | .lnot e => .lnot (tstE dm chk e (loW e) (hiW e) (expr e))
  | .binop op k e1 e2 =>
    if fastE dm chk (.binop op k e1 e2) then
      -- one call, where it would take one for each operator
      pairE (loB dm op k (loW e1) (hiW e1) (loW e2) e2 (expr e2)) (hiB dm op k (loW e1) (hiW e1) (loW e2) (hiW e2) e2 (expr e2))
    else arithE dm chk op k (expr e1) (expr e2) e2
  | .cmp op k e1 e2 =>
    if wide dm k then
      if fastE dm chk e1 && fastE dm chk e2 then cmpWords op (dm.isSigned k) (loW e1) (hiW e1) (loW e2) (hiW e2)
      else callF (cmpName op (dm.isSigned k)) I [S, S] [expr e1, expr e2]
    else .cmp op k (expr e1) (expr e2)
  | .ptrCmp op e1 e2 =>
    if op == .eq || op == .ne then .cmp op .uint (addrE (expr e1)) (addrE (expr e2))
    else .ptrCmp op (expr e1) (expr e2)
  | .ptrAdd elem p n => .ptrAdd (ty dm elem) (expr p) (narrowE dm false n (expr n))
  | .ptrDiff elem p q => .ptrDiff (ty dm elem) (expr p) (expr q)
  | .cast src dst e =>
    match src, dst with
    | .int ks, .int kd =>
      if wide dm ks && !wide dm kd && fastE dm chk e then narrowW kd (loW e) (hiW e) else castE dm (.int ks) (.int kd) (expr e)
    | src, dst => castE dm src dst (expr e)
  | .logAnd e1 e2 => .logAnd (tstE dm chk e1 (loW e1) (hiW e1) (expr e1)) (tstE dm chk e2 (loW e2) (hiW e2) (expr e2))
  | .logOr e1 e2 => .logOr (tstE dm chk e1 (loW e1) (hiW e1) (expr e1)) (tstE dm chk e2 (loW e2) (hiW e2) (expr e2))
  | .cond c e1 e2 => .cond (tstE dm chk c (loW c) (hiW c) (expr c)) (expr e1) (expr e2)
  | .assign t l r => .assign (ty dm t) (expr l) (expr r)
  | .assignOp lk op ck post l r =>
    if !wide dm lk && !wide dm ck then
      .assignOp lk op ck post (expr l) (if op.isShift then narrowE dm chk r (expr r) else expr r)
    else match twice dm chk post op ck l with
      | some g =>
        if lk == ck && fastE dm chk (.binop op ck (.load (.int lk) l) r) then
          let lo : Expr := .load U (word (expr l) "lo")
          let hi : Expr := .load U (word (expr l) "hi")
          .assign (ty dm (.int lk)) (expr l)
            (pairE (loB dm op ck lo hi (loW r) r (expr r)) (hiB dm op ck lo hi (loW r) (hiW r) r (expr r)))
        else .assign (ty dm (.int lk)) (expr l) (castE dm (.int ck) (.int lk)
          (callF g S [swapTy op, S] [swapArg dm chk op r (expr r),
            castE dm (.int lk) (.int ck) (.load (ty dm (.int lk)) (expr l))]))
      | none => (Gen.upd lk op ck post (rkOf r ck)).call dm [.addrOf (expr l), expr r]
  | .ptrAssignAdd elem post l n => .ptrAssignAdd (ty dm elem) post (expr l) (narrowE dm false n (expr n))
  | .vload t e =>
    if wideT dm t then Gen.vld.call dm [.addrOf (expr e)] else .vload (ty dm t) (freshE (expr e))
  | .vstore t l r =>
    if wideT dm t then Gen.vst.call dm [.addrOf (expr l), expr r]
    else .vstore (ty dm t) (freshE (expr l)) (expr r)
  | .comma e1 e2 => .comma (expr e1) (expr e2)
  | .call fty f args => .call (ty dm fty) (expr f) (exprs args)
/-- The translations of the arguments of a call. -/
def exprs : List Expr → List Expr
  | [] => []
  | e :: es => expr e :: exprs es
/-- The low word of a wide integer with `fastE` (§6.2.6.2p2). -/
def loW : Expr → Expr
  | .intConst _ v => wordC ((v % 2 ^ 64).toNat % 2 ^ 32)
  | .load _ l => .load U (word (expr l) "lo")
  | .binop op k a b => loB dm op k (loW a) (hiW a) (loW b) b (expr b)
  | .cast (.int ks) _ e => if wide dm ks then loW e else if ks == .uint then expr e else .cast (.int ks) U (expr e)
  | _ => wordC 0
/-- The high word. -/
def hiW : Expr → Expr
  | .intConst _ v => wordC ((v % 2 ^ 64).toNat / 2 ^ 32)
  | .load _ l => .load U (word (expr l) "hi")
  | .binop op k a b => hiB dm op k (loW a) (hiW a) (loW b) (hiW b) b (expr b)
  | .cast (.int ks) _ e =>
    if wide dm ks then hiW e
    else if dm.isSigned ks then
      -- all ones for a negative number
      wop .sub (wordC 0) (.cast I U (.cmp .lt .int (if ks == .int then expr e else .cast (.int ks) I (expr e))
        (.intConst .int 0)))
    else wordC 0
  | _ => wordC 0
end

mutual
/-- The functions made for an expression. -/
def gensE : Expr → List Gen
  | .intConst .. | .nullPtr _ | .var _ | .funcAddr _ => []
  | .deref e | .member e _ _ _ | .load _ e | .addrOf e | .decay e | .unop _ _ e | .lnot e
  | .cast _ _ e => gensE e
  | .binop _ _ a b | .cmp _ _ a b | .ptrCmp _ a b | .ptrAdd _ a b | .ptrDiff _ a b | .logAnd a b
  | .logOr a b | .assign _ a b | .ptrAssignAdd _ _ a b | .comma a b => gensE a ++ gensE b
  | .cond c a b => gensE c ++ gensE a ++ gensE b
  | .assignOp lk op ck post l r =>
    (if (wide dm lk || wide dm ck) && (twice dm false post op ck l).isNone then [Gen.upd lk op ck post (rkOf r ck)] else []) ++
      gensE l ++ gensE r
  | .vload t e => (if wideT dm t then [.vld] else []) ++ gensE e
  | .vstore t a b => (if wideT dm t then [.vst] else []) ++ gensE a ++ gensE b
  | .call _ f args => gensE f ++ gensEs args
def gensEs : List Expr → List Gen
  | [] => []
  | e :: es => gensE e ++ gensEs es
end

/-- An expression whose value is not used (§6.8.3p2, §6.8.5.3p1): `x++` is
`++x` then. -/
def unused : Expr → Expr
  | .assignOp lk op ck post l r =>
    if wide dm lk || wide dm ck then .assignOp lk op ck false l r else .assignOp lk op ck post l r
  | e => e

/-- The body of a `switch` on a wide integer, with the number of each
`case` label in place of its constant. The `case` labels of a `switch`
inside belong to that one (§6.8.4.2p3). -/
def relabel (cs : List Int) : Stmt → Stmt
  | .labeled (.caseOf c) s => .labeled (.caseOf (cs.idxOf c + 1 : Nat)) (relabel cs s)
  | .labeled l s => .labeled l (relabel cs s)
  | .seq a b => .seq (relabel cs a) (relabel cs b)
  | .ite c a b => .ite c (relabel cs a) (relabel cs b)
  | .while c b => .while c (relabel cs b)
  | .doWhile b c => .doWhile (relabel cs b) c
  | .for c s b => .for c s (relabel cs b)
  | .block ds b => .block ds (relabel cs b)
  | s => s

/-- The translation of a controlling expression. -/
def testE (c : Expr) : Expr :=
  tstE dm chk c (loW dm chk c) (hiW dm chk c) (expr dm chk c)

/-- The translation of a statement. -/
def stmt : Stmt → Stmt
  | .skip => .skip
  | .expr e => .expr (expr dm chk (unused dm e))
  | .seq a b => .seq (stmt a) (stmt b)
  | .ite c a b => .ite (testE dm chk c) (stmt a) (stmt b)
  | .while c b => .while (testE dm chk c) (stmt b)
  | .doWhile b c => .doWhile (stmt b) (testE dm chk c)
  | .for c s b => .for (c.map (testE dm chk)) (s.map fun e => expr dm chk (unused dm e)) (stmt b)
  | .break => .break
  | .continue => .continue
  | .return e => .return (e.map (expr dm chk))
  | .block ds b => .block (ds.map fun d => (d.1, ty dm d.2)) (stmt b)
  | .labeled l s => .labeled l (stmt s)
  | .switch k e b =>
    if wide dm k then
      .switch .int ((Gen.sel b.caseLabels).call dm [expr dm chk e]) (relabel b.caseLabels (stmt b))
    else .switch k (expr dm chk e) (stmt b)
  | .goto l => .goto l
  | .uninit x t => .uninit x (ty dm t)

/-- The functions made for a statement. -/
def gensS : Stmt → List Gen
  | .skip | .break | .continue | .goto _ | .uninit .. | .return none => []
  | .expr e => gensE dm (unused dm e)
  | .return (some e) => gensE dm e
  | .seq a b => gensS a ++ gensS b
  | .ite c a b => gensE dm c ++ gensS a ++ gensS b
  | .while c b | .doWhile b c => gensE dm c ++ gensS b
  | .for c s b => (c.elim [] (gensE dm)) ++ (s.elim [] fun e => gensE dm (unused dm e)) ++ gensS b
  | .block _ b | .labeled _ b => gensS b
  | .switch k e b => (if wide dm k then [.sel b.caseLabels] else []) ++ gensE dm e ++ gensS b

/-- The translation of a function definition. -/
def fn (f : FunDef) : FunDef :=
  { f with ret := ty dm f.ret, params := f.params.map fun p => (p.1, ty dm p.2), body := stmt dm chk f.body }

/-- The structure of two words. Its alignment is that of the integer
type. -/
def sDef : CompositeDef :=
  { tag, kind := .struct, members := [{ name := "lo", ty := U }, { name := "hi", ty := U }],
    align := dm.sizeOf .llong }

def defn (d : CompositeDef) : CompositeDef :=
  { d with members := d.members.map fun m => { m with ty := ty dm m.ty } }

def global (g : GlobalVar) : GlobalVar := { g with ty := ty dm g.ty, init := g.init.flatMap (item dm) }

/-- The functions made for a program. -/
def gens (prog : Program) : List Gen := (prog.funs.flatMap fun f => gensS dm f.body).eraseDups

/-- The functions of the lowering that a program needs: of `Core.funs`
those it calls and those these call, then those made for it. -/
def inFront (prog : Program) : List FunDef :=
  let gs := (gens dm prog).map (Gen.fn dm chk)
  (Fp.needs ((gs ++ prog.funs.map (fn dm chk)).flatMap fun f => Fp.calleesS f.body) Core.funs).2 ++ gs

/-- The program without integers wider than a register. -/
def lowered (prog : Program) : Program :=
  { prog with
    composites := sDef dm :: prog.composites.map (defn dm)
    globals := prog.globals.map (global dm)
    funs := inFront dm chk prog ++ prog.funs.map (fn dm chk) }

end

end safecc.Front.Wide
